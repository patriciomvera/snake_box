import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2753263 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125358553464916) (lf 57349) (lf 57349)) (lf 101716705222821) (lf 7449731143) (lf 2039991)) (node (lf 92368641532036) (lf 3288702993) (lf 999917878962077846) (lf 3178773)) (node (lf 954862087049461892) (lf 1548349) (lf 69825364451415) (lf 3277139)) (node (lf 417827) (lf 1026932878448541828) (lf 56631426072614) (lf 12214255651))) (node (node (node (lf 2483101701) (lf 136354475212896) (lf 2483101701) (lf 2483101701)) (lf 1925293) (lf 6510223437) (lf 8523833403)) (node (lf 13892968591) (lf 92484965266054652776169490) (lf 14967070875) (lf 3326245)) (node (lf 1543675913) (lf 95509714816837451367415836) (lf 14967038159) (lf 3178861)) (node (lf 99517413531813) (lf 1035941177349128326) (lf 68726792429613) (lf 16912449571))) (node (node (node (lf 7231862348606289805445) (lf 139654620758136) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12685025453) (lf 5839151123) (lf 1153060608667254972)) (node (lf 1812127763) (lf 1499191) (lf 51132995575837) (lf 3326257)) (node (lf 51131384569877) (lf 69823216705591) (lf 141302345441489) (lf 92368640737296)) (node (lf 30239321546759) (lf 1679555) (lf 1648386740299874350) (lf 100067638165556))) (node (node (lf 1122313) (lf 7449600047) (lf 120960776315028) (lf 141304224751841)) (node (lf 3556941829) (lf 101717040857256) (lf 123709890928797) (lf 3260743)) (node (lf 12819112091) (lf 1614019) (lf 55531914428452) (lf 98966515908636)) (node (lf 127005875298439) (lf 3984911095072614285324) (lf 1153052362330144976) (lf 126456051843126)))) (node (node (node (node (lf 1106053) (lf 138552693194836) (lf 1106053) (lf 1106053)) (lf 6789194545579406164104) (lf 4058707078566841466894) (lf 1892567)) (node (lf 95117487743109) (lf 11879702697) (lf 136904298930389) (lf 3162391)) (node (lf 3691175943) (lf 68723570860085) (lf 12913288357382577635406) (lf 3277149)) (node (lf 1351717) (lf 6912860231) (lf 128108608659625) (lf 14227767331))) (node (node (node (lf 4630683653) (lf 15772450916) (lf 4630683653) (lf 4630683653)) (lf 1925307) (lf 15101206735) (lf 68727731888189)) (node (lf 360314359609655304) (lf 32988906012708) (lf 68725987057755) (lf 3309863)) (node (lf 163848) (lf 103915996946589) (lf 53332690051153) (lf 3342701)) (node (lf 125906229469349) (lf 5436399625) (lf 1639378441399271468) (lf 98967321215016))) (node (node (lf 4764803079) (lf 11611185293) (lf 51132995625029) (lf 69827243532351)) (node (lf 10134659219) (lf 34088551858198) (lf 105181121531399715726983196) (lf 3244349)) (node (lf 103914654638235) (lf 17114325179) (lf 9445746397716005126304) (lf 116557896908816)) (node (lf 56628540137479) (lf 1794255) (lf 17114718415) (lf 123157382692916))) (node (node (lf 1140924421) (lf 16040468655) (lf 1761367) (lf 3162371)) (node (lf 46732801187861) (lf 1531963) (lf 139103053717709) (lf 3195211)) (node (lf 999887088542466190) (lf 6778626117) (lf 130307497435301) (lf 117658213859356)) (node (lf 1384489) (lf 14832738501) (lf 1153052362061512880) (lf 139650191573046)))) (node (node (node (node (lf 1204359) (lf 126458199326806) (lf 1204359) (lf 1204359)) (lf 8560118009301034123400) (lf 14966972615) (lf 17249018073)) (node (lf 918828891648401540) (lf 11879686289) (lf 1794139) (lf 3326231)) (node (lf 47832446984199) (lf 8389107765) (lf 123710025162959) (lf 3244383)) (node (lf 55528894308389) (lf 56630687948871) (lf 15638241449) (lf 15033720928))) (node (node (node (lf 11074084997) (lf 15772467302) (lf 11074084997) (lf 11074084997)) (lf 4094042157) (lf 123709085556881) (lf 68727664771132)) (node (lf 7674638247921714299016) (lf 103916265447589) (lf 68725718605853) (lf 3244331)) (node (lf 10537361555) (lf 851282596235411612) (lf 6510329936) (lf 3285391)) (node (lf 125906229436549) (lf 4698177544) (lf 16980484301) (lf 117659019165736))) (node (node (lf 10134560903) (lf 1433647) (lf 50583239802948) (lf 69827176415294)) (node (lf 1946329107) (lf 12819308727) (lf 123709890978005) (lf 3350935)) (node (lf 103914654638229) (lf 1144019321196298414) (lf 1594330349893869602) (lf 126453501706256)) (node (lf 100617059377319) (lf 1053962173398220994) (lf 17248936173) (lf 136351522422836))) (node (node (lf 2751602697) (lf 16040583343) (lf 52232641372183) (lf 3252619)) (node (lf 117108525670547) (lf 4228341811) (lf 9298167940976811344028) (lf 3342667)) (node (lf 999903581216882830) (lf 6778560517) (lf 129757741613220) (lf 15771861020)) (node (lf 26940786647049) (lf 14832738445) (lf 1007667) (lf 15302418532)))) (node (node (node (node (lf 1597587) (lf 139652339056726) (lf 1597587) (lf 1597587)) (lf 483375) (lf 8781650092566125265038) (lf 8523849851)) (node (lf 11745239183) (lf 3959857203) (lf 6376087635) (lf 3326235)) (node (lf 12282159239) (lf 33538661785629) (lf 15101321423) (lf 3342687)) (node (lf 55528894275589) (lf 118211393151111) (lf 1941739) (lf 15436374118))) (node (node (node (lf 13221601413) (lf 16644923512) (lf 13221601413) (lf 13221601413)) (lf 3020201997) (lf 5839167571) (lf 140754468831452)) (node (lf 1204243) (lf 103366442524820) (lf 68725987057741) (lf 3178801)) (node (lf 12550627475) (lf 8523341883) (lf 123709890961617) (lf 3187075)) (node (lf 8412526040113556504708) (lf 745549) (lf 1957999) (lf 15771959336))) (node (node (lf 13355835527) (lf 4228243495) (lf 121510599237829) (lf 141304359002337)) (node (lf 46732801122323) (lf 101717107974313) (lf 121510733455517) (lf 3342661)) (node (lf 8117414157133615939732) (lf 507964) (lf 55531981545509) (lf 139647641436176)) (node (lf 127005875314855) (lf 7315529805) (lf 17248919729) (lf 116560447045686))) (node (node (lf 92918464454791) (lf 3288719401) (lf 51682885550102) (lf 3326211)) (node (lf 117110136348821) (lf 4501284810151336230938) (lf 69825498701915) (lf 3293521)) (node (lf 123705863938193) (lf 125908377247941) (lf 56631493189671) (lf 11274616867)) (node (lf 26391030824968) (lf 5436465223) (lf 67076786634802) (lf 16913031292))))) (node (node (node (node (node (lf 155653) (lf 126458065109076) (lf 155653) (lf 155653)) (lf 101716168319113) (lf 5302181903) (lf 2089191)) (node (lf 1155085) (lf 3288670225) (lf 123709622509781) (lf 3227925)) (node (lf 1237015) (lf 4094124085) (lf 69825364418639) (lf 3342675)) (node (lf 811043) (lf 1026937276495052932) (lf 60480052314150) (lf 12215148598))) (node (node (node (lf 4630585349) (lf 138553498501216) (lf 4630585349) (lf 4630585349)) (lf 1532079) (lf 53331750395921) (lf 2072701)) (node (lf 1187857) (lf 1482805) (lf 122060556427418) (lf 3162407)) (node (lf 180244) (lf 103916399665309) (lf 17114587343) (lf 3195245)) (node (lf 95119098552453) (lf 1035945575395639430) (lf 59930162339885) (lf 16912769148))) (node (node (node (lf 1105927) (lf 139654889193596) (lf 1105927) (lf 1105927)) (lf 11879686285) (lf 6107586579) (lf 2089087)) (node (lf 3422740499) (lf 30239992635415) (lf 68725718556701) (lf 3195187)) (node (lf 270231922305826828) (lf 69823216672815) (lf 9445746397716005191888) (lf 98965710602256)) (node (lf 56628540153895) (lf 1794253) (lf 17114718439) (lf 13087703092))) (node (node (lf 1140924423) (lf 4058562945784431820814) (lf 118761551593620) (lf 17249050849)) (node (lf 5704425477) (lf 136351858475188) (lf 139103322218701) (lf 3293511)) (node (lf 12819112079) (lf 1630403) (lf 59380406452260) (lf 100066027552796)) (node (lf 8486322024707362447522) (lf 14027432133) (lf 1153052362330144944) (lf 15772074038)))) (node (node (node (node (lf 1204357) (lf 139652204838996) (lf 1204357) (lf 1204357)) (lf 8560118009301034123428) (lf 14027448519) (lf 1892535)) (node (lf 95118293082253) (lf 11879702673) (lf 136354006221012) (lf 3227927)) (node (lf 5838659591) (lf 68723570860061) (lf 123710025195735) (lf 3293533)) (node (lf 29140078370853) (lf 6912925767) (lf 16712016103) (lf 14228414548))) (node (node (node (lf 4630814725) (lf 136354743648356) (lf 4630814725) (lf 4630814725)) (lf 1053944579064430754) (lf 123709085573265) (lf 68726792364093)) (node (lf 97316511015053) (lf 32988906012692) (lf 53332555816989) (lf 3326247)) (node (lf 1270046982634954770) (lf 139100905971885) (lf 53332622934096) (lf 3162479)) (node (lf 125905424130181) (lf 5436383241) (lf 16980484325) (lf 100066832859176))) (node (node (lf 2617434119) (lf 15906218149) (lf 51132995624981) (lf 69826438225983)) (node (lf 10403094675) (lf 30239925518358) (lf 105181121531399715726917660) (lf 3277117)) (node (lf 103914386186381) (lf 12819292335) (lf 9445746397715736690848) (lf 117657408552976)) (node (lf 88858040197222780681601030) (lf 1925327) (lf 17114718383) (lf 125356405981236))) (node (node (lf 2751537157) (lf 11745419407) (lf 52232641470535) (lf 3187075)) (node (lf 46732801122309) (lf 4228358203) (lf 121510330736797) (lf 3244363)) (node (lf 999903581619568790) (lf 5167947781) (lf 129757943210180) (lf 123155772080156)) (node (lf 26940786663461) (lf 15906480325) (lf 1153051262549885104) (lf 14228676692)))) (node (node (node (node (lf 1335431) (lf 15772336214) (lf 1335431) (lf 1335431)) (lf 8560118009301034107016) (lf 16040714439) (lf 17249018041)) (node (lf 918828892453707908) (lf 11879653521) (lf 6376104027) (lf 3162395)) (node (lf 10256777044238822162438) (lf 4094009373) (lf 140202833862871) (lf 3277151)) (node (lf 55528088969221) (lf 56630687883271) (lf 136904835899561) (lf 15301640227))) (node (node (node (lf 13221568645) (lf 136354877866086) (lf 13221568645) (lf 13221568645)) (lf 3288702989) (lf 14027432081) (lf 68726725247036)) (node (lf 7674638256168252850316) (lf 103916265447573) (lf 53332555767885) (lf 3260715)) (node (lf 12550643867) (lf 1135011022429847708) (lf 6510313552) (lf 3309935)) (node (lf 6641602578041397330052) (lf 5369282568) (lf 16980484269) (lf 123156577386536))) (node (node (lf 11208302727) (lf 3288719399) (lf 50583239802900) (lf 69826371108926)) (node (lf 3556941843) (lf 12416639127) (lf 139103322218715) (lf 3178821)) (node (lf 121506572181645) (lf 4228358193) (lf 1876069) (lf 15771762704)) (node (lf 96218610196615) (lf 1679437) (lf 16040960209) (lf 138550545711156))) (node (node (lf 139273) (lf 16040452239) (lf 51682885648454) (lf 3260675)) (node (lf 117110136283283) (lf 4228341787) (lf 9298167940976408625308) (lf 3178833)) (node (lf 10805813393) (lf 55531042086981) (lf 1062977070777794724) (lf 136349911810076)) (node (lf 26391030841380) (lf 15906480269) (lf 811091) (lf 15436636262)))) (node (node (node (node (lf 873787397950718084) (lf 125359358771296) (lf 873787397950718084) (lf 873787397950718084)) (lf 1342104577880981538) (lf 1712209) (lf 8389615707)) (node (lf 13892722831) (lf 3557187603) (lf 8255168603) (lf 3178789)) (node (lf 14429642887) (lf 68723570810925) (lf 17114603743) (lf 3195235)) (node (lf 88253503491431971867082756) (lf 127008023044231) (lf 1958123) (lf 1925155))) (node (node (node (lf 11074183301) (lf 16913358972) (lf 11074183301) (lf 11074183301)) (lf 7315234853) (lf 6107603027) (lf 140754468831420)) (node (lf 1543675923) (lf 101167217803412) (lf 53332555702301) (lf 3211569)) (node (lf 14698373275) (lf 4228309039) (lf 123709890961569) (lf 3219847)) (node (lf 1368103) (lf 745551) (lf 69826438291535) (lf 136350717116456))) (node (node (lf 13355901063) (lf 3154436111) (lf 121510599237781) (lf 17249067257)) (node (lf 1946329093) (lf 136901614297269) (lf 139103053766813) (lf 3162439)) (node (lf 8117414157133615890572) (lf 4161241136) (lf 59930162274341) (lf 10469269532)) (node (lf 127004935774343) (lf 6241755205) (lf 15906513073) (lf 117659958689846))) (node (node (lf 92918464454789) (lf 3288719377) (lf 14564384967) (lf 3350935)) (node (lf 117110136283269) (lf 12819341499) (lf 53332690001999) (lf 3342673)) (node (lf 1335331) (lf 117111747289221) (lf 61029808136231) (lf 11275624488)) (node (lf 97318121824421) (lf 6376005711) (lf 2089209) (lf 17047249022))))) (node (node (node (node (node (lf 155655) (lf 15772319828) (lf 155655) (lf 155655)) (lf 128105521160357) (lf 7449862223) (lf 2089175)) (node (lf 9887797121270329483268) (lf 11215841098488869093392) (lf 136903762043093) (lf 3277077)) (node (lf 3691175955) (lf 4094124061) (lf 12913153249393756520526) (lf 3178845)) (node (lf 1351843) (lf 1630279) (lf 1071984270166769830) (lf 1597475))) (node (node (node (lf 1409392645) (lf 139653010145376) (lf 1409392645) (lf 1409392645)) (lf 1925295) (lf 6510223377) (lf 68727732019293)) (node (lf 44533509398537) (lf 29140480991253) (lf 1810525) (lf 3211559)) (node (lf 1476558856) (lf 139100906021045) (lf 9371954918371161194702) (lf 3244397)) (node (lf 125905692598437) (lf 5436399685) (lf 68726792233005) (lf 17046683683))) (node (node (lf 1543577607) (lf 15906250925) (lf 12470404365078758055954) (lf 69827243663455)) (node (lf 5570224147) (lf 34638307581975) (lf 68725718491165) (lf 3227955)) (node (lf 414364153013288980) (lf 11732696719070832541742) (lf 8302034753247350751392) (lf 100065222246416)) (node (lf 56627600613383) (lf 1925325) (lf 16040911055) (lf 116560312827956))) (node (node (lf 2751537159) (lf 12819243183) (lf 120960574849172) (lf 17249018081)) (node (lf 5704687637) (lf 136351858475176) (lf 123709890863261) (lf 3342663)) (node (lf 14966595727) (lf 1613893) (lf 130307766132933) (lf 13087506460)) (node (lf 8486285992611741450374) (lf 14832771277) (lf 1071986469257216176) (lf 136351656640566)))) (node (node (node (node (lf 1335429) (lf 123159664394326) (lf 1335429) (lf 1335429)) (lf 8560081976655523119240) (lf 14966989007) (lf 1761463)) (node (lf 112710479126669) (lf 97318390276241) (lf 136354476007638) (lf 3277079)) (node (lf 5838921751) (lf 4094074925) (lf 140202833862875) (lf 3342685)) (node (lf 55528357437477) (lf 5839052807) (lf 15638257833) (lf 14362001443))) (node (node (node (lf 9463472261) (lf 138553766936676) (lf 9463472261) (lf 9463472261)) (lf 1417261) (lf 14027448465) (lf 68727664902236)) (node (lf 6493974569610265067656) (lf 29140413874196) (lf 68725718605909) (lf 3162411)) (node (lf 1270064574820999186) (lf 139100905971869) (lf 6510329948) (lf 3211631)) (node (lf 99517413499013) (lf 5369282628) (lf 15906676941) (lf 13087604776))) (node (node (lf 4764917767) (lf 15906349229) (lf 46734814781461) (lf 69827176546398)) (node (lf 84672462880915) (lf 34088551759894) (lf 105181121517887267174711324) (lf 3211583)) (node (lf 121506572230797) (lf 17114325175) (lf 9445746396616225063072) (lf 123154966773776)) (node (lf 88859811084653856798556166) (lf 1794243) (lf 16040714415) (lf 126455917625396))) (node (node (lf 73733) (lf 16040452263) (lf 52232641470487) (lf 3195139)) (node (lf 83418980840616371454885892) (lf 4094124083) (lf 139103053717661) (lf 3260747)) (node (lf 999903581619568782) (lf 6778691653) (lf 129757943210148) (lf 125354795368476)) (node (lf 22542605918217) (lf 13758931085) (lf 1007715) (lf 14362894422)))) (node (node (node (node (lf 1597575) (lf 136353804124246) (lf 1597575) (lf 1597575)) (lf 385069) (lf 13893165199) (lf 16711884985)) (node (lf 1216014783430647814) (lf 797232803100295312) (lf 6241869907) (lf 3244315)) (node (lf 12282159251) (lf 8389107757) (lf 15101321431) (lf 3293535)) (node (lf 55528894341157) (lf 12027736550504854511622) (lf 16712016041) (lf 15302156388))) (node (node (node (lf 10000375941) (lf 138553901154406) (lf 10000375941) (lf 10000375941)) (lf 7315267629) (lf 15101206673) (lf 141304224522429)) (node (lf 7674638256168252850312) (lf 103915996881045) (lf 68725987057749) (lf 3309867)) (node (lf 14698127515) (lf 1564735) (lf 141302345490641) (lf 3342703)) (node (lf 8412490009117514285188) (lf 5369266184) (lf 139104127590573) (lf 125355600674856))) (node (node (lf 13355786375) (lf 4228259887) (lf 46734747664404) (lf 1153061708313116862)) (node (lf 5704425491) (lf 12282290327) (lf 123709890977949) (lf 3227973)) (node (lf 6936696433977169445004) (lf 4161241136) (lf 59930162520133) (lf 136349106503696)) (node (lf 127005338443943) (lf 5436448837) (lf 17248936145) (lf 139650057355316))) (node (node (lf 2751602697) (lf 8781505959783715618958) (lf 51682885648406) (lf 3293443)) (node (lf 99516339626117) (lf 8254906427) (lf 1826911) (lf 3211601)) (node (lf 15100813469) (lf 55531042021381) (lf 1892455) (lf 138548935098396)) (node (lf 22542538801160) (lf 8707854109071898083468) (lf 811059) (lf 1925315)))) (node (node (node (node (lf 1089541) (lf 126458870415456) (lf 1089541) (lf 1089541)) (lf 1433773) (lf 6510223439) (lf 8389615675)) (node (lf 11745222791) (lf 3959873587) (lf 4501428942933745877018) (lf 3227941)) (node (lf 14429905047) (lf 68723570810909) (lf 14967070935) (lf 3309923)) (node (lf 88255274378863047984037892) (lf 1035945575865442498) (lf 1941613) (lf 1925283))) (node (node (node (lf 13221666949) (lf 17047576702) (lf 13221666949) (lf 13221666949)) (lf 7315365933) (lf 5704933395) (lf 140754468700348)) (node (lf 3422724115) (lf 103366241058964) (lf 68725987057693) (lf 3244337)) (node (lf 1286173) (lf 8523341879) (lf 141302345474257) (lf 85771570872336)) (node (lf 30239724216359) (lf 181425459019852) (lf 69826438291503) (lf 138549740404776))) (node (node (lf 13356032135) (lf 7449468967) (lf 119311307415701) (lf 17249067233)) (node (lf 3557007381) (lf 136901614297257) (lf 123709890928845) (lf 3211591)) (node (lf 10805797015) (lf 507952) (lf 59380406698052) (lf 10940022812)) (node (lf 100617059360903) (lf 7315497029) (lf 17248886961) (lf 123157516910646))) (node (node (lf 92368171745412) (lf 3288703017) (lf 119311441649815) (lf 3244301)) (node (lf 810733704834072708) (lf 12685107355) (lf 69825498701911) (lf 3162451)) (node (lf 303139) (lf 125908377182341) (lf 60480052543558) (lf 12080021539)) (node (lf 101716705222823) (lf 7449747535) (lf 2040039) (lf 117661971955796))))) (node (node (node (node (node (lf 1161947396767268868) (lf 136353669906516) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 128105521225897) (lf 7449731087) (lf 2089143)) (node (lf 86321394720901) (lf 97318524493969) (lf 136904298930391) (lf 3293461)) (node (lf 5838659603) (lf 8389107771) (lf 12913288357932669026382) (lf 3195229)) (node (lf 1368227) (lf 5839118407) (lf 15638257893) (lf 1597603))) (node (node (node (lf 2483200005) (lf 126459138850916) (lf 2483200005) (lf 2483200005)) (lf 1532067) (lf 12396644407632502292496) (lf 68727732019261)) (node (lf 360297316978098184) (lf 33538661720085) (lf 53332555817045) (lf 3227943)) (node (lf 180232) (lf 139100906021021) (lf 1843297) (lf 3309933)) (node (lf 99517145063557) (lf 4765294601) (lf 1639370194458083372) (lf 17046986878))) (node (node (lf 2617319431) (lf 12684992677) (lf 1744981) (lf 69827243663423)) (node (lf 3025491222364862709779) (lf 34088551858214) (lf 105180088500219139439820828) (lf 3309875)) (node (lf 414364153013239820) (lf 12819325111) (lf 9445746397716005191840) (lf 13087408144)) (node (lf 56628540203047) (lf 1695939) (lf 16040911023) (lf 117659824472116))) (node (node (lf 73735) (lf 11879702671) (lf 990910679573102740) (lf 1157564759124410592)) (node (lf 46731190509573) (lf 136351858458792) (lf 139103322218653) (lf 3162443)) (node (lf 855771900466610318) (lf 5704884293) (lf 128108474179749) (lf 116558702215196)) (node (lf 8486322024707295297670) (lf 15906513101) (lf 1153052362329948336) (lf 138550679928886)))) (node (node (node (node (lf 1597573) (lf 125358687682646) (lf 1597573) (lf 1597573)) (lf 8560118005452542083208) (lf 16040730831) (lf 2039929)) (node (lf 112710479093893) (lf 11879686313) (lf 136354476007636) (lf 3293463)) (node (lf 47832446984211) (lf 4094074909) (lf 15101321435) (lf 3211615)) (node (lf 29139809902597) (lf 6912794631) (lf 16712016101) (lf 14362632278))) (node (node (node (lf 10000343173) (lf 139653278580836) (lf 10000343173) (lf 10000343173)) (lf 3288703013) (lf 15101206733) (lf 68727664902204)) (node (lf 7674566190327676371080) (lf 32988905898004) (lf 51133398294557) (lf 3195179)) (node (lf 1270064576834265106) (lf 139100905906333) (lf 53332622934096) (lf 3244399)) (node (lf 125906229502117) (lf 43985163288584) (lf 15906676909) (lf 116559507521576))) (node (node (lf 4765048839) (lf 15906218125) (lf 51132995510293) (lf 69827176546366)) (node (lf 1220629) (lf 105015777091751) (lf 105181121531399715324264476) (lf 3277119)) (node (lf 121508719730843) (lf 17114325167) (lf 6913040483) (lf 125353990062096)) (node (lf 88859811120685952352403462) (lf 1925339) (lf 9372022478413690945710) (lf 15772057652))) (node (node (lf 2751537157) (lf 12819226767) (lf 47834326425623) (lf 3227907)) (node (lf 99516339626131) (lf 8254890043) (lf 139103053652125) (lf 3293515)) (node (lf 999903581619536014) (lf 5704818693) (lf 127558718357668) (lf 126454307012636)) (node (lf 26940786663433) (lf 15906611405) (lf 1007699) (lf 15033983072)))) (node (node (node (node (lf 1335443) (lf 138552827412566) (lf 1335443) (lf 1335443)) (lf 483373) (lf 16040845519) (lf 1153058409375531192)) (node (lf 9731956871) (lf 3691421747) (lf 8255152219) (lf 3277083)) (node (lf 14429642899) (lf 8389107741) (lf 140202833862863) (lf 3318163)) (node (lf 55528357404677) (lf 127008023109831) (lf 1117020816129425576) (lf 15435874339))) (node (node (node (lf 11074117765) (lf 139653412798566) (lf 11074117765) (lf 11074117765)) (lf 4094009381) (lf 1008921229322190992) (lf 139104127525053)) (node (lf 7674638256168252833928) (lf 103366442524836) (lf 53332555767837) (lf 3326251)) (node (lf 120409073885339) (lf 4228341815) (lf 123710025113761) (lf 3252619)) (node (lf 8412526037914533249156) (lf 647245) (lf 9298226494919463764140) (lf 126455112319016))) (node (node (lf 11208351879) (lf 7449485359) (lf 50583239688212) (lf 17249067261)) (node (lf 46731190509587) (lf 855785096552431766) (lf 139103053766869) (lf 3293509)) (node (lf 8117288054694580748428) (lf 4161241136) (lf 59930162520101) (lf 138548129792016)) (node (lf 100616656707719) (lf 6241787981) (lf 17248919785) (lf 13087719478))) (node (node (lf 335881) (lf 1450033) (lf 47834259308566) (lf 3318163)) (node (lf 117108525670533) (lf 3959840795) (lf 53332690034775) (lf 3244369)) (node (lf 15100813457) (lf 11953940565911115702276) (lf 61029808365607) (lf 139648446742556)) (node (lf 26391030841352) (lf 1695823) (lf 679987) (lf 16644595832)))) (node (node (node (node (lf 1409359877) (lf 15772418144) (lf 1409359877) (lf 1409359877)) (lf 1417379) (lf 53331750412305) (lf 8523833435)) (node (lf 13892706439) (lf 3691405331) (lf 14967087323) (lf 3309861)) (node (lf 963870385950048390) (lf 68723570745373) (lf 17114587355) (lf 3342691)) (node (lf 88255274414894044026257412) (lf 963883583311200390) (lf 68726792429645) (lf 16644333688))) (node (node (node (lf 13221798021) (lf 138555109113976) (lf 13221798021) (lf 13221798021)) (lf 11879686309) (lf 6107619411) (lf 139104060407996)) (node (lf 5570207763) (lf 846777897163456660) (lf 68725718556749) (lf 3309873)) (node (lf 33537050976269) (lf 8523341871) (lf 123709890896033) (lf 10939924496)) (node (lf 56628003282983) (lf 1695949) (lf 1648378493358686254) (lf 139649252048936))) (node (node (lf 7305658333200028598407) (lf 4228243471) (lf 120960776315076) (lf 17249050873)) (node (lf 5704491029) (lf 136901614280873) (lf 139103322218709) (lf 3227975)) (node (lf 10805797007) (lf 491568) (lf 59380406698020) (lf 92369446043676)) (node (lf 127005875364007) (lf 7315628109) (lf 15638077617) (lf 125356540198966))) (node (node (lf 92368641532038) (lf 26941055115281) (lf 14564384919) (lf 3326223)) (node (lf 954848892909928580) (lf 104466222637210) (lf 69825498701903) (lf 3227987)) (node (lf 319523) (lf 954875284410613892) (lf 60480052543526) (lf 12080930868)) (node (lf 128104984289447) (lf 6375989319) (lf 2040023) (lf 123159530176596))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xafa422c38b08e5 0x6b607a81ad0652 0x11d2423c6190ca1 0x17bc22848498872) (w 0x17bc328484b8c5a 0x213e07282aa909b 0x17d41654851852e 0x39409148538b02)) (q (w 0xd0c0de82c690ab 0x1a6c358819d0436 0x19a4337866b0ce2 0x4340914857800e) (w 0x16ac01e838090b3 0x216e31c845f08c2 0xb2242ec073024d 0x2186328885f8be2))) (q (q (w 0x218e28c850f07a1 0xb22432c5f708e9 0x10e42294867852e 0xc3c06e82aa90d3) (w 0x16ac3e5486b8bee 0x153c2be486d8fa6 0x21c62d5863890df 0xb5a439c73b0dd1)) (q (w 0x17cc2b04875869a 0x21e62d5856a90ef 0x11cc43dc5ef0c99 0x6a4414822a90fb) (w 0x194243fc1850342 0x76c02f4881867a 0x221632c863c9107 0x96e12f825b058d)))) (q (q (q (w 0x206212fc2970559 0x22262fd88878bfe 0x1a3a445c5ab0c81 0x1c5c37746778cee) (w 0x1a3e10d83bd0d6a 0x21f2446c0f30571 0x18f2201c403080e 0x19ec35b44078602)) (q (w 0x17d42b046b78436 0x223e196863c90fb 0x1a2a448c33506b9 0x13b4230468b8e6e) (w 0x1a4633d86909127 0x1fde3cf87f70035 0x225627785b10c81 0xae244bc1310035))) (q (q (w 0x226e07c8899865a 0x190244ec1d105ad 0x10e422a489f8b3a 0x228e30f86509143) (w 0x150a452c5ab0bc1 0x129431e48a789c6 0x22ae2fb84549153 0x221235ac6b50435)) (q (w 0x139c44748ad89be 0x22c64268474915f 0xd7a459c60d0f05 0xcf416348b584ee) (w 0x12862508524916f 0x1cb245cc5f70555 0x16fc45dc3bd10e6 0x22fe0c481f2917b))))) (q (q (q (q (w 0x13f445b85f11101 0x230e39b866e9183 0x8aa462c0070d62 0x129423248c78656) (w 0x231e19288c69193 0xef400388c30dd5 0x232e14b82a89187 0x17b42af48cd8622)) (q (w 0x2346180862e919f 0xd72469c4fd08e5 0x136c25148d5867a 0xc041ad48d7826a) (w 0x236e2fa82c691b3 0x8aa46ec297058d 0x1582193c327065e 0x19ec33c48df8322))) (q (q (w 0x19ee2f9855c8cf3 0x3bc15c48e188a2 0x239607a889891c7 0x18b2473c43908e5) (w 0xcf446e48e98c32 0x23b607a815a91d7 0xaaa477c5f308a9 0x43416648f18622)) (q (w 0x23d60b980b491e7 0xeca47bc10d08f1 0x40c09348f980ee 0x23f61b6845691f7) (w 0x1d8247fc36d08a1 0x106c299490181be 0x15b42ce862c9207 0x241e47e87de920b)))) (q (q (q (w 0x19be338866f000d 0x16da338c3110c61 0x24262f185e907ce 0x17a2485c0770251) (w 0x4cc0b5490d8836 0x24462ad81f4921f 0x239a489c3010c61 0x1dc1d8491589fa)) (q (w 0x24661b687ca922f 0x1f7a48dc6b70e69 0xf74316491d86da 0x248613b835c923f) (w 0x1f02491c41b0bc9 0x754115492581ca 0x24a6072825e924f 0xada462c8c50435))) (q (q (w 0xb6c15d492b835e 0x24be1b2856e925b 0x394498c5f10555 0x1ea4338c6710622) (w 0x24d625a86709267 0x18b2358c6b10435 0x157249bc4530bde 0x1bac1de49398bda)) (q (w 0xca4191822a8dd7 0x24f621287589277 0x114449fc5ef0c61 0x196c32f88429283) (w 0x251609a84a29287 0x18409449478a3e 0x252e2d5856c9293 0xae24a6c8ab0559)))))) (q (q (q (q (q (w 0x394156494f848e 0x2406072890092a3 0x1d024a9c13305fd 0x19424aac07700e6) (w 0x256645b89578be2 0x1a4adc4b308a1 0x114a334c66b0cd2 0x12dc296466b896e)) (q (w 0x244e48982b892bb 0x257e0be818112a1 0x49a4b0c31706b1 0xeac29849638212) (w 0x259e09a83d092cb 0x1d8a4b4c0cf0245 0xd8c1cf496b896e 0xbf41268330873f))) (q (q (w 0x16fc19c891a92db 0x246e326865104c2 0xb2a4b7c06d0251 0x17dc1654971852e) (w 0xdf42b7497388ee 0x25de03b812692eb 0x18ba4bcc6190c61 0x384094497b8622)) (q (w 0x25fe0c881f492fb 0x2ca4c0c13102b1 0x17c431849838116 0x1a4e39c8692930b) (w 0x56c0ac8087112d 0x119a44bc45d08b2 0x5cc3ac498786fa 0x262e03b897e9313)))) (q (q (q (w 0x26363d884fd0f7d 0x3c44c7c1310199 0x264e32f85e89323 0xaaa4cac13502b1) (w 0xa0c1af499781d2 0xef4439870e9333 0x234a4cdc50910e7 0x1864440499d8be6)) (q (w 0x259a4d0c4fd133f 0x218c0b7816b082a 0x17bc22a486386c6 0x15bc1f5856c92cf) (w 0x26961b284669347 0x21624d3c40b0a89 0x1dc09249a981be 0x26b618b835e9357))) (q (q (w 0xab44d7c5f50abd 0x26ce26188689363 0x15f24dac07703ed 0x1d8a4dbc4770be6) (w 0x137c22f49b981be 0x26f604c80b49377 0x11524dfc4c308a5 0x18c24e0c36d10ee)) (q (w 0x1a3a4e1c6190986 0x16024e2c5bb0b7a 0x167431d49c78be6 0x272e214854a9393) (w 0x273621485110a95 0x11424e7c09904e9 0x271c23b48a99152 0x274e1c5847893a3))))) (q (q (q (q (w 0x15824eac3850b01 0x16ac31d49d786ca 0x276e1c5847693b3 0x1a4eec3650769) (w 0x9142b846798cf2 0x277e21c89da848b 0xcca4f0c09902dd 0x130c31949e38446)) (q (w 0x279e0d882ba93cb 0xaea4f4c54f0afd 0xcd416b494f929e 0x9ac0b749eb8376) (w 0x2da135c34b05ae 0xdc0ad49ed886a 0x27c62a7858093df 0x26c20c49f38716))) (q (q (w 0x27de26f846093eb 0x1d8a4fcc6190c9d 0x1dba4fdc7e7062e 0x20b24fec835062e) (w 0x9240da49ff86da 0x78a01bc185006e 0x166c2e741e3830e 0xe761b1839c8b9f)) (q (w 0xdfa1d0c3630741 0xd841c0437f86c2 0xe0e1b083828703 0x7920f3c18703cd) (w 0xd8c1d141e5830e 0x16de2cc85b68747 0x6ca0dac1850369 0x6140db41b3830a)))) (q (q (q (w 0x6e60c281b8836f 0x73a0e5c17f0395 0x5fc0e641cf82fe 0xa860c082a0839b) (w 0x6720cdc17d0335 0x5f40cf419d82fa 0x218e0ba8862833f 0x100a42dc3cd10b5)) (q (w 0xd8444b44038a06 0x215e0be8856912f 0x1a33ac675000d 0x19cc003466d8cda) (w 0x19ce356821a800f 0x86a356c6af0435 0x1b14150421b8d66 0x1ace36182a08d5f))) (q (q (w 0xef2150c6c70541 0x1ba41de46c38dce 0x1b1e37683bc8d8b 0xef2373c6ef0779) (w 0x1bfc22243bd8de2 0x1bb638084448dd3 0x1112377c7030889 0x1c7c2a844458dfa)) (q (w 0x1bf638d85508de3 0x1a222a8c71d0aa1 0x1ce435146898e72 0x1b6e39c86da8d47) (w 0x19ca37fc7390e55 0x1ce436146738e72 0x111639c84448d87 0x1c8a380c73b0e0d))))))) (q (q (q (q (q (q (w 0x1cec33647038e76 0x1ab639d86ac8cdb 0x1b12359c73b0d65 0x1cec37e46c58e76) (w 0x1a0e39b86828dfb 0x1a9a34ec7370d39 0x1cdc36a46a78e6e 0x1b7e39b86de8dab)) (q (w 0x1ba2357c7370d5d 0x1cc437046e98e6e 0x1e39880068dc3 0x1b1a10dc7310435) (w 0x1c5c34346c78e62 0x1b5e38b86d68d0f 0x1be2371c7170dc5 0x1c5c38546f98e2e))) (q (q (w 0x1c2e38b87148e0f 0x1b9a33ac7170ce9 0x1b4433f46e78e2e 0x1a8636886a08cff) (w 0x1aaa34cc6d10d31 0x1b4436046ab8da2 0x1b463fa801a8d83 0x6a1e3c3c70035)) (q (w 0x1e1400d436186c2 0xd8e1b1801a8e2b 0x6a1e0c3c10035 0x1eb400d43cd879a) (w 0x1c6e3f8801a8e2f 0x6a38ec7eb0035 0x1fec00d471f8ff2 0x1cae3f6801a8e47)))) (q (q (q (w 0x6a398c7d70035 0x1fbc00d47378fe6 0x1cee3e1801a8e73 0x6a3a3c7470035) (w 0x641e8401b8eca 0x1d963c383d08033 0xf42007c00f07a1 0x1e743b24015802a)) (q (w 0x1b463ce86d087a3 0x1bc238ac17b0e29 0x60c2a846f18306 0x1bf60c186fc8aa3) (w 0x1c6a38bc77b0e2d 0x1e2c38e471b8f2a 0x1c7e3d1871e8e3b 0x1caa391c7a70e45))) (q (q (w 0x1e0c398472b8f1e 0x1cde3cc87368e63 0x1cea39cc7910e71 0x1cfc3a3473b8efe) (w 0x6e3ae801a8e7f 0x225a3a3c3c310b5 0x17d4156476582e6 0x1e1e0c889b08f0b)) (q (w 0x1e76319859d0ae1 0xaa23d6c1910ac5 0x23123e1c19110fa 0x63c3ebc29b0532) (w 0x1fda3f5c2af0556 0x20e400780150032 0x1fbe4d782a88fdb 0xaaa3f8c24d0c79))))) (q (q (q (q (w 0xc3c1af47f3852e 0x8d41ee868e8feb 0x1f323fcc55f0ac2 0xe3433747fb8716) (w 0x20e623a84790882 0xaea42dc36d105d 0xc5c3b04897834e 0x10a42a149af8622)) (q (w 0x280627686409363 0x2202501c36508c9 0xc041af4a058c42 0x282601d82b6940f) (w 0x282e2af85ed0c59 0x283621e843b1185 0xafc507c1890ac1 0x115c22880cf0be6))) (q (q (w 0x284e45582aa9423 0x2312498c9310c61 0x19ba50ac1bf038a 0x13e44514a17820a) (w 0x286632385f89147 0x4b250dc0ef0e39 0x36c09440c18182 0x28760e189e8825b)) (q (w 0x287e003868d0225 0x288609382c503ed 0xb1c0c9829d1189 0x192c2984a2383ea) (w 0x5fc0be81f2944b 0x235e28e88d6944f 0x4c4514c1170199 0x37c2294a2b81de)))) (q (q (q (w 0x28be003868c945b 0x19e2518c04b143d 0x49c07180d50212 0x3540914a338252) (w 0x19433c4a35820a 0x28d45198a3780d6 0xa7408282c89467 0x7040de86b70cf2)) (q (w 0x7e40fb8193031a 0x28ee14f82c89473 0x28dc51c4a3d820a 0x15542fc4a37947a) (w 0x28fe25384509473 0x129c520c4f90a59 0x29162ac85f89487 0xaf2523c5f70591))) (q (q (w 0x292e0678a498312 0x1b2e190821b0d95 0x29360948a4b03f1 0x293e0ad80370579) (w 0x1a12528c4ed01f2 0x12ac5204a53800e 0x29561f680929483 0x7dc06880db1461)) (q (w 0x1602518c129024e 0x3e42304a578386 0x118252dc4ed14b3 0x14743f64a5d81f6) (w 0x34433a4a5f8a42 0x298e2f882c694c3 0x299603b836d0769 0x1c8a533c1c10595)))))) (q (q (q (q (q (w 0x29a641e800f002a 0x29ae04b808b0159 0x1e4a536c55f105d 0x29be0be81830abe) (w 0x232250bc109142d 0x12d429948c9819e 0x29ce067846094e3 0x11941f680390701)) (q (w 0x18c253ac0f902b6 0x29e61858a778c3a 0x1dca53dc1bd03ed 0x95c3274a7d862e) (w 0x95c3294a7f84aa 0x12c0fa4a8184aa 0x16a2541c065024e 0xf64542c6c30e42))) (q (q (w 0x10ec47f4a87846a 0x14b41fd8a871513 0xdb44704a8b8a66 0x2a12545ca8b151b) (w 0x298c53f4a8f846a 0x158a531c25504a6 0x1b0c3794a918052 0x17d40f582c69527)) (q (w 0x16a254ac55d0ac6 0xd2c4e74a97846a 0x77e2e381df139f 0xb2a54cc6090fc1) (w 0x4a254dc12703de 0x1a441de4a9d8052 0x1ada348ca830226 0x9e41ac83bd0672)))) (q (q (q (w 0x62411782bd0602 0x33c05d8a6f0d22 0x10840948127150e 0x1a4627c83fb00ee) (w 0xcf454a83711185 0x2a1c05d810914de 0x1dc2108129024e 0x1a4627c83fb0d22)) (q (w 0x2a0c026855b122d 0x16a439086890226 0x49c09480bb046a 0xdc4517468980ee) (w 0x2ec54185630226 0x28be03b81270252 0x2a5617886af0d61 0x287c0268a45122d))) (q (q (w 0xaf41808359152a 0x126c51781890326 0x9e413e899b0932 0x33c05d868914de) (w 0x1dc2108129024e 0x1a2634883fb0546 0x155433481810bf1 0x28741ca891706e2)) (q (w 0x1b6c37f82790b82 0x2a1439084990936 0x2ec1fd82350b52 0x1dc09381090252) (w 0x1ad418280ec8dff 0xd6400386750d0a 0x7d42b182c506e2 0xcdc35a4a2f8176))))) (q (q (q (q (w 0x64c5118675148b 0x9e413e8a2f03d6 0x2ec08486ff14de 0x1dc2108129024e) (w 0x2a2c15186910d12 0x193a344c5330a5a 0x18343f346918b7e 0x288e2fa85808dff)) (q (w 0x28be12a82530599 0x2a2e32785b90bcd 0x188c13b83530cce 0x7d254fc6190c86) (w 0x2a7a550c17f02fa 0x18644bc862d0b3a 0x2a7e299841b0a4e 0x1684551c2310c65))) (q (q (w 0x167c1b988e0954b 0xfec544899a954f 0x2aa61838a769513 0x2a82544ca890a65) (w 0x2a9c5444aa180ee 0x245c50e83949513 0x2aae00083710226 0x167c1ea89390c59)) (q (w 0xc5c55580ec955b 0x1a3c05d861b0c62 0x170403b8129024e 0x1a1c33b86e30e6a) (w 0x2ab41fd86b50d6e 0x2a84343caa90a66 0x1b8e55282a304f2 0x1b8a529ca5301d9)))) (q (q (q (w 0x14b43448a9f1512 0x1b8e02685808d13 0x2a2612b825313d1 0x2a9603580e30251) (w 0x2832555c54f0abd 0x2abe229845706e6 0x2ac61ff84050af9 0x2a72559ca531215)) (q (w 0x2ec33c4a9d80d6 0x7c40c98129024e 0x1b8e02586e2956b 0x157235ec66f0d79) (w 0x64c5484ab78a9e 0x2ae620e86ea9523 0x2aee1ed83df0ac5 0x1c2406a80d10999))) (q (q (w 0x2af637586c70cde 0xeca55fc3df151d 0x4a405d8a1f009a 0x14a40f88193024e) (w 0xce439686909583 0x2aac2f6868f0d8a 0xaea348cabb0abe 0x4a416080cf05ca)) (q (w 0x1a440c481f11582 0x124c27f8abf14de 0x9f413c868903d2 0x2a5c35b87288d23) (w 0x129c25580ec9583 0x2b0c20e868e9587 0xd6419c821b0d0a 0x33c05d82bd0602)))))))) (q (q (q (q (q (q (q (w 0x7c40c981270252 0x9e4151818902fa 0x2b1629883d704fa 0x2b0455f83391145) (w 0x2aac2f6891a958f 0x157a563cac70abe 0x193419c85ed1582 0xf5c56383fd0ca6)) (q (w 0x1a442988ac51542 0x1a4613e82790d12 0x2b1619c86210ca1 0x294a563c3df0ab9) (w 0x2b0c1de84b30976 0x42433c80070d0a 0x1e0938129020a 0x2a62342c54f0dc5))) (q (q (w 0x287c3428a998c1a 0x49c09480bb0326 0x2aac0e74ac383e2 0x19b439486a5152e) (w 0x7d409480bb0cf2 0x2b2e18083589593 0x2aec54180771591 0x73a564c27912ee)) (q (w 0x2a5c2a787210d46 0x2a740fa85630ac2 0x2a0c55d8ac900d6 0x1a8e13c86891586) (w 0xc041ac83370d61 0x424067866f057e 0x64c0938129020a 0x9f413c818903e2)))) (q (q (q (w 0x2acc22781289587 0xd64163830503de 0x157c2fa86b5066e 0x19d43948a970ac6) (w 0x2aec13e82790cf2 0x2b361ca89169593 0x1b6c38384cd0776 0x36c54b87210e4e)) (q (w 0x7d409485630386 0x2b240358aa5153a 0x2a0c55d8977020a 0x1a8c16082e51586) (w 0x1a8e34481e90546 0x29bc32b859d0c71 0x1a4435187a10f4a 0x1932348c689094a))) (q (q (w 0x1a8e27f853107fa 0x1b6e2d082310c5d 0x280a537c33906b1 0x1e243ad856101f2) (w 0xed2561c17d0306 0x155c2fc4ac98ab6 0x24e431746258c4a 0x2b3e20e86c29273)) (q (w 0x294c340804d0766 0x49c09480bb01da 0x12e415181f10326 0x12d425e8ac30952) (w 0x2ec5294681894a 0x2b4e01f836095a3 0x44a56ac62b0ac5 0x73c35486778cee))))) (q (q (q (q (w 0x2a740fa85610a9e 0x242a56bc00300d6 0x2b0c1518ad715a2 0x2a0c25284b5097a) (w 0x4145594ad792ee 0xb1431583589567 0x1ac54e81f50ac6 0x2a0c56b89771566)) (q (w 0x12f456182a304f2 0x1a4434084a5096a 0x10941da46818d12 0x168446786da8d13) (w 0x7d40e181128d23 0x1a3436f8027072a 0x1bac02680bb15a2 0x107409381290d8e))) (q (q (w 0xd9403b83b50762 0x20043b680f908ca 0x12d425c84a9097a 0x129434087930546) (w 0xcb40b98a508d1b 0x287a467c1e90db7 0x1dc09480bb01b6 0x2b3c34d4a518f26)) (q (w 0x134541819f0766 0x25dc528800100ca 0x233c3b684ab0976 0xa8c141827d0e9e) (w 0xcb40b98a74919f 0x19d4522835894a3 0x1dc09480db0282 0x4140848a510eda)))) (q (q (q (w 0x9e413e874f12ee 0x233c25287930506 0x2a0c52581288283 0x35448548cf80ca) (w 0x25dc5528793143e 0x12dc3b6832d119e 0x112c2fc4a45905a 0x7bc0e181290aa2)) (q (w 0xa741ac82c705de 0x9f413c86b5066e 0x292e03289628897 0x28d452586750895) (w 0x5044008a45154a 0x1a04346882d0f26 0x112e01381f48283 0x1ac41381290386))) (q (q (w 0x1e4c08286750c12 0x1ac33a468d9496 0x1a3454d8127053e 0x1a3652587930d6a) (w 0x20b43b684ed14a1 0xcdc1ac8307060a 0x200430687df0d1a 0xa0c3a7827d04f2)) (q (w 0x35406284528d1b 0x1a740cf8a82948b 0x294635a86b10cea 0x4a419680df0ed9) (w 0x20b450f8065119e 0xa8c5228a511552 0x9e44bb8aa50f26 0x10ec28448cf84fa)))))) (q (q (q (q (q (w 0x1bc42df85f90c9e 0xd6416382ef0386 0x1c6439a8337053a 0x233c51a8a3314a2) (w 0x14cc1fd868d154a 0xa8c13c827d0a5a 0x5438d468d8f26 0x18b2467c00f0032)) (q (w 0x8d45514a338b4e 0x29161ea8450946b 0x50634081410d19 0x1a060c9806b03f1) (w 0x1c7a346c0cf1215 0x3e42324a5181f6 0x2a6e0c28ad29507 0x28c254ec4f50901))) (q (q (w 0x1dc1ae8a271442 0x289e0c485629443 0x28c61ea83d911c1 0x16fa54ec3851539) (w 0x13fc3284aa38e5e 0x2b0e310864e9567 0xcac567c5b30c75 0x26c21680b295a7)) (q (w 0x17141cb841895af 0x2b66290809b085a 0x293256dc6570c79 0x5041af830100ee) (w 0xf541ec884a8283 0x1b9c39385a69097 0x2b7639a85be949b 0x114256fc3151189)))) (q (q (q (w 0x13450f8a0d000e 0xdb420e84210762 0x4a405d8aa514ca 0x1ff2003c077024e) (w 0x1dc094800714e6 0x1e341518527091a 0x1a1a570c141101e 0x2b8e296827904fa)) (q (w 0x3e412c88bf0579 0xc0418a87690d0e 0x2b8c1af835d135a 0x22fe1838a6e8d0f) (w 0x2b8e13c827d0d69 0xd7418a833f0d1d 0x2b9e19682bc95cb 0xcfc1ae4ae981f2))) (q (q (w 0x2ab454f8ae495d7 0xfec3c689791552 0x203c29684f90a66 0xa8c3434a9f8282) (w 0x1a1e223852d0f1a 0x3c1c285c913e9 0x118c1b283810762 0x123403b8129019e)) (q (w 0x106c27a88130a4e 0x13a426b84250e96 0x14b42998687102e 0x5044078ae1094a) (w 0x195c56946878c86 0x1e00387fc95a7 0x203c3c682a30d0e 0x1a142df46878282))))) (q (q (q (q (w 0x19bc39983391586 0x1b9c34780bb01b6 0x108409381290dd6 0x1e3413e827900ee) (w 0x14b427c853307f6 0x205c2768769094a 0x205c27687691442 0x1a1c40c8a9f000e)) (q (w 0x1e341518ae1094a 0x1caa003c141101e 0x204c00c800f002a 0x1a1e36783448283) (w 0xd72367c0770769 0xcdc1ac4a218676 0x14a41da4a9f860e 0x167c3164ae180ee))) (q (q (w 0xd7413c827d0d1e 0xcf430c84ff09f2 0x46c2404ae59552 0x2bbe30687e495db) (w 0x1a3a578c30506b1 0x10ec2284af3958a 0x2bde1b883b095eb 0x7d257cc54f0ac1)) (q (w 0x10042c04afb8386 0x2bf60e1854f143a 0x2bfe08183850901 0x118423183e90701) (w 0x2e00580f31603 0x2b3a581c3fb0a59 0xec2567c22b118e 0x21dc2284b0586ca)))) (q (q (q (w 0x2c1e2ff800690ef 0xe02584c0151535 0x13e43734b0b801e 0x2b845724b0d89fe) (w 0x292c55a81f495c3 0x9e45104a37946e 0x13fc27c86ea9443 0x2b9645186ea956b)) (q (w 0x2c3e55a8531083a 0xb341b88369142e 0x10841da4b11867a 0xef2588cb111627) (w 0x13fc27c8b11146e 0x17c445b4a37867a 0xcf451b89589623 0x2c5650b8126946f))) (q (q (w 0x2c3a58bc41d0a61 0xcf41b88369162a 0x2ad436f8acc961f 0x2c3c0e18b1309fe) (w 0x194a36fca370382 0xd7413b85e90b72 0x28fe21d8a3e959b 0x29a2589c29d058d)) (q (w 0x295a534c83d0032 0xacc31e4b158a9e 0x2c6e25a852c9633 0x14b258ec4230a65) (w 0x10942984b1f897a 0x2c8e0c282b69643 0x2502592c4b50fcd 0x6a593ca110602))))))) (q (q (q (q (q (q (w 0x2ca594c0f901f6 0x3cc1b14b2b8516 0x2cbe30d862c965b 0x2182594c0f31651) (w 0x282415c4861867a 0x272618089c89413 0x56a598c6190c99 0x13a431c4b33811a)) (q (w 0x17ec0034b358b62 0xa2c04c80b2966f 0x3e449d82b89673 0x2cf630080069677) (w 0x2c3c30c8ae11101 0x1dc3c68b3d0fb6 0x2c1c59b8819101e 0x14c420d8acc95c3))) (q (q (w 0x203c03b878d0dbe 0x197c30087db067a 0x20640038ae1102e 0x1f6a36fcb07166e) (w 0x2c1c0038acd8c02 0x2b840e18a3695c3 0x1c36f858b1022 0x206440780770f1a)) (q (w 0x2b2003cb07166e 0x1b941ca46df812e 0x1a260398688946f 0x2b861d683ff0a61) (w 0x2c1e3da82d90fbd 0x199a587c6a10335 0x2b8259bc5270c0a 0x19c0934ae1883a)))) (q (q (q (w 0x2cfe18a835e967b 0xd725a0c3a9024d 0x167c2ae4b439512 0x1a9c0e64b4586d2) (w 0x2d261f58380968f 0x2d2e1d680670729 0xed25a6cab10a61 0x2c0c2994b4b9696)) (q (w 0xcec0e382c69607 0x2d460e482ca969f 0x1ad43588675142e 0xff41fc857c96a7) (w 0x27a25a6cb4d16ab 0xeac0944b578b82 0x2d6e39685c096b3 0x2d7605a802d0165))) (q (q (w 0x2d7e2c685c30bc9 0x18ca140c28106bd 0x8ec0cd4b618b3a 0xdd4071845696c7) (w 0x13cc1e184f096cb 0x2d4016809289e3 0xcf41ac402d8166 0x2d9e08182d689e7)) (q (w 0xd41f881530125 0xd605780b50486 0x119a0a9c6630c71 0xdb4593424389be) (w 0x2c9e1b683b087e3 0x15725b4c00f0e2d 0x545b44b6b8b3a 0x22c05b4b698032))))) (q (q (q (q (w 0x2dbe2da863e96db 0x15b25b8c9c71089 0x1c5a5b9c5af035e 0x8ec5424b7581de) (w 0x41c085867896ef 0x2de637583bd1072 0x117a201c4030811 0xdb42b0440986ca)) (q (w 0x11825bec54f16f7 0x137c3204b7f8906 0x24ae194892a9703 0x11525c1c0f513cd) (w 0x3d45ba4b858cf6 0x12a427b852c96eb 0xc5451a835e970f 0x124c24c84529713))) (q (q (w 0x2e3608684769717 0x11825c7c0e508a9 0x270a5c8c45f007a 0x37409149c3862e) (w 0x37c25b84569727 0x2e5e09a8330972b 0x19525ccc4fd12b9 0x9cc0b74b9b8b96)) (q (w 0x6a415e4b9d8caa 0x2e860bb8544973f 0x198c5d1c4350a91 0x2e9e050816e974b) (w 0xec24d3c511134d 0x145c32a4ba980c2 0xdf42324bab8b92 0x2e9e28c8ba6975b)))) (q (q (q (w 0x19525d7c51b0ca9 0x18fa5d8c5c90a46 0x16c431c4bb389da 0x2ede24489f6976b) (w 0x2ee623083e908c5 0xd725ddc31106b1 0xcf43274bbd8506 0x106c2528544977f)) (q (w 0x2f0e0bb854a9783 0x46c5e2c3990901 0x2f260ba8546978f 0xa5c5e5c33d0591) (w 0x2f3e28c8542979b 0xe025e8c10d0595 0x5ba5e9c5ab0b62 0x144c2a14bd5813e))) (q (q (w 0x2f5e28584a28a27 0x128a5ecc33d06ad 0x103c32a4bdb8a1a 0xf8c22f4bdd881a) (w 0x13940ba854497bf 0x2f8e0868bcc97c3 0x18ca5e1c51b1785 0xc441544be58622)) (q (w 0x10cc04680b697cf 0x2fae196888a97d3 0x15ca5f6c32d13b1 0x7a42cb4bef8312) (w 0x2fce2e485e897e3 0x222a5facbdd0bcd 0x195c31c4bf78cc6 0x9742e04bf98b56)))))) (q (q (q (q (q (w 0x2ff6252852c97f7 0x7e202ec05d0741 0x196431c4bff8506 0x1a9c0e74c0189be) (w 0x301637c86a89807 0x199a603c2d90571 0x6a415d4c098c46 0x11742b74c0b85b2)) (q (w 0x303e0728858981b 0x5400780190e39 0xd244a94c11900a 0xa2c115893b1827) (w 0x25c4414c158522 0x2340ab48838736 0x2ec4624c1789ca 0xb1c5a782cb066e))) (q (q (w 0x306e0d482b69833 0xc9c2e382890bc5 0xa241084c1d8c82 0x10e423b4c1f83aa) (w 0xf7c24983bc9843 0xd041a1868e9847 0x309e01f81b2984b 0x15b4614c56b048e)) (q (w 0x30b632f88709857 0x15f42c0825d0395 0x30c6193863e985f 0x30ce06c80eb0cf1) (w 0x33261ac4b51281 0x134c5eb4c3781e6 0x30e643282c897af 0xbec1154c3b821a)))) (q (q (q (w 0x30f631e8639049a 0x30fe01d802f0411 0x18c23ebc7d70555 0x8ec3194c418636) (w 0x11da621c31b0552 0x311608882cb009e 0x22c619e84fd1161 0x311e0be818117cd)) (q (w 0x1602624c1190e29 0x312e0c1817f0716 0x1e32626c0fb112d 0x16343cb8c4b0c1a) (w 0x1e92627caa10ef2 0xbc1074c518c0e 0x48a629cc49034e 0xb546294c558206))) (q (q (w 0x32616c8c4f0192 0x4a413b80610425 0xc040678c4f06be 0xb5a16ac2d9056e) (w 0x314e0e88c4f8696 0xbfc0eb80cb0e29 0x314c115834705ae 0xb5401d82b50342)) (q (w 0xb643cd817b0192 0xb564eb84648193 0x25e425284c30f12 0x231c49d87a10eb6) (w 0x60c0be879b02f6 0x454624417b8602 0x5ec0e8834b05ae 0xb6415c82bb034e))))) (q (q (q (q (w 0x31440648c0b0f26 0x5ee43d84748193 0x3260648aa10ef1 0x1e9238ac0710251) (w 0x6040bf88b70c0a 0xb2c086878c8ef3 0x1e040c0817f0ef2 0x17fc3c640c98192)) (q (w 0x1e6e0f482e48ef3 0xeb23d2c0791105 0x1b1c376487b87ba 0x275e00483809107) (w 0x16e4550c4f50ca9 0x31461f5837e9893 0x5fe0c0817f17a1 0x2f4630c84fd0c99))) (q (q (w 0x14ca62bc4b510d1 0x22ec2e04c59884a 0x324623877c98b7 0x3244af877c988f) (w 0x317e180889e98bb 0x318631e84ed0eb5 0x13f4631c38b11ed 0x269606789a498cb)) (q (w 0x1532633c2871379 0x13f42964c69881a 0x31b630f85f898d7 0x1e5a637c3d70999) (w 0x5fc3c08c4b0c16 0x1e061a5816e82ff 0x1a8c1fc85ef11a5 0x312e20d85308f2f)))) (q (q (q (w 0x5fc3bc4c7189ea 0x33c449875a8ef3 0xfc1bf4c73861e 0x13b44af878898eb) (w 0x17aa63bc0c90efa 0x27da63cc5b1085e 0x31843c44c7b8906 0xaa44af80dd0602)) (q (w 0x1df40be8181055a 0x178a630c7a10192 0x311c6304c7d84ee 0x311c32b87a098c3) (w 0x32062d5863e98ff 0x257c3c484830ccd 0x1e34064877d18c2 0x2eca0bfc77902fe))) (q (q (w 0xd942b087930b56 0x60c0bf8c7708ca 0x1d6c06782a90602 0x5f40c082ad01ba) (w 0x3243be895f0f12 0x1e820bfcc6118fe 0x31cc1564183988e 0x5fc0be81810552)) (q (w 0x31743c480c90efa 0xb6444b40c98306 0x5fe1f28bde82fb 0x1e920c0c65717d9) (w 0x163460f41838236 0x1de60bc8c168eb7 0x2a9a3a3c4d70e8d 0x8bc348477d897e))))))))) (q (q (q (q (q (q (q (q (w 0x1e262c68c1c8d23 0x1fe03f80090101 0x2ab2040c3d71461 0x12fc425478d87ae) (w 0x129c25983bc8f27 0x1e962a788de8f43 0x212e06480db14c1 0x18f246fc4e717d5)) (q (w 0x28c6196895f89da 0x2312530c0191611 0x95417580bb0dc6 0xb2c0f982ad0552) (w 0x3240e1829711ba 0x7cc11882a8918b 0x23160e18297118a 0xa5c462801f0559))) (q (q (w 0x2a9e0cc82ac918b 0x7d2556c43911fd 0x2e8a584c1c500ca 0x12942294ba38cba) (w 0x223a5f5c63917bf 0xfac3204bed89b6 0x24362dc890c982f 0x31d260ec10d1355)) (q (w 0x15ac2b68c1f87d2 0x11da623c5ab185a 0xe2c62ec441020e 0x31ce245854698c3) (w 0x1af606486bd0509 0x31de17582ed058d 0x95c12a88db0afd 0xfc2b3838091b7)))) (q (q (q (w 0x320e1c5857c98ff 0x280c1d64c858a9e 0x32260868124990f 0x1902467c829119d) (w 0x72a645c5b30656 0x41c23a4c8d808e 0x41c1c888c2991f 0x230e064884908e6)) (q (w 0x3246362870f0a0d 0xb2a596c0fb1659 0x1142649c10f053e 0x2b7a64ac4bf123e) (w 0x114c22886310052 0xfec1d94adf8192 0x3266117819e992f 0x119264dc69b033d))) (q (q (w 0xe7402f4c9d8702 0xed264fc2730b9a 0x8ec2d44ca18052 0x328e2f985610aba) (w 0x18fa634cc690a8d 0x13942a44ca589ce 0x120c4dd4ca7885e 0x32a624c86ec9377)) (q (w 0x1202655c3150c61 0x1932656c05100aa 0x193a657c61f0a02 0x140c3474cb190be) (w 0x213a659c0c90a02 0xf5c2964cb58532 0x32448d4cb78a62 0x271606489c49237))))) (q (q (q (q (w 0x28523f5c0c90fd5 0x3243fc4a158192 0x19a606486688ff3 0x2832336c0c90cd9) (w 0x32433c4a0d8192 0x19be064866e8cf3 0x1ad233ac0c90ce9 0x32435b46b58192)) (q (w 0x1ac606486b08d6f 0x1ab2339c0c90ce5 0x32410d46ad8192 0x20e606488388437) (w 0x287a557c0c9155d 0x3245794a1f8192 0x1a3e064868e95e7 0x2b8a54ac0c91529))) (q (q (w 0x3243654ae38192 0x2af60648abc8d97 0x2b42529c0c914a5 0x3245604ad18192) (w 0x285e0648a169583 0x2de25a9c0c916a5 0x32460c4b798192 0x30960648c249833)) (q (w 0x30ca3ebc0c90fad 0x106c2f540c98192 0x10743474c3384ee 0x32ee07887169973) (w 0x32f630085fd0fc1 0x32fe33a86a90399 0x31bc660c6c70e11 0x331633a86b49987)))) (q (q (q (w 0x1b8c33a86a90395 0x19bc3974cc78176 0x234c200838d0b7e 0x9dc4914cc9908a) (w 0x203c0c887b09247 0x67433a869e9997 0x333e30087e6999b 0x1804668c5fb0fd1)) (q (w 0x1ac435381ca99a7 0x17ec2fe883699ab 0x3c00a873899af 0xef266cc81f0032) (w 0xcdc5714cdb8cf2 0x15fa66ec35906be 0x305a66fc2cb0bea 0xc410543e987d2))) (q (q (w 0x3743b340318422 0x9340ad4c1781ca 0x61c4934ce1849e 0x131a671c585124f) (w 0x1202672c6c30e0a 0x3332673c6090742 0x33a615482ab004e 0x33ae281838708e5)) (q (w 0x42c010822f0fad 0x33b60918129055e 0xada343c21b0d0d 0x13dc3754cef85b2) (w 0x95c2df4cf189f6 0x265e187899699e7 0x313267ac36719b5 0x3ec2324cf785b2)))))) (q (q (q (q (q (w 0xa5c08682c899f3 0x33f62cc863a99f7 0xf142b58c750ad9 0x1541cf4c758b32) (w 0x34060c881f899ff 0x2372681ccfd1075 0x27143274d058386 0x1f8c30681409a0f)) (q (w 0x7dc1d881c30716 0x34261e783cb078a 0x1612685c1c303ed 0x23044094d0d870a) (w 0x166c2c281bb0c12 0x343e5d987709183 0x166431c4d119076 0x15b4613856a9a27))) (q (q (w 0x345605f85f8984f 0x20ea68bc10f08e9 0x4346104d198c7e 0x182c46a87e29a37) (w 0xf406583629a3b 0x347e304881286c7 0xd7c18083171a05 0xdb448b4d2184ee)) (q (w 0x349624188051a47 0x340e18083111a05 0x1522693c3fb19b5 0x21fc2b64d2989c2) (w 0x166411482251052 0x9dc68e883c8453 0x291c5c64d1d8c06 0x2e42696c10d1a57)))) (q (q (q (w 0x224416b4d2f89be 0x34ce13b88d49a63 0x18fc40f84a518d5 0xc443b8883b194a) (w 0x34d61808599061e 0xb5c69bc0cf18a9 0x34d43e782d90572 0x248419a88b50602)) (q (w 0x34cc3f1860d1026 0xae410082bc9243 0xc040868123019e 0x181c3f1827706be) (w 0x248441e86051026 0xc3c1888d108403 0x19ba688c5990602 0x21a4228802901b2))) (q (q (w 0x18fc21c84a5188a 0x3444358883b100a 0xc0418683110606 0xa5c5a78599116a) (w 0x8043e78d1d1062 0x181430388130fc6 0x115a100c921107a 0x2d541d648b5854e)) (q (w 0x153c54289218712 0x10ec1ef8d1d1062 0x1574153845508ae 0x3474418854f0ac2) (w 0x34444028311061a 0x34d619d868e988b 0x66a69cc4710599 0x8f42af4d3b804e))))) (q (q (q (q (w 0xc3435b4d3d846e 0x21344224d3f8606 0x350e332881e9a83 0x14c26a2c5ff1025) (w 0x19bc55a4d4789fa 0x109c2a78b549a93 0x19bc2b986f71052 0x624015836507aa)) (q (w 0x7dc0fc83b1038a 0x166403b8c6111f2 0x3474418838b04ee 0x352e30687e28def) (w 0x20c413b80771a16 0xc441574d4d9a3a 0x353437b88129a9f 0x89411082950146))) (q (q (w 0x22da37bc2010f72 0x1a3a511c1c31446 0x9c50f4d4d862a 0x49c09481c50176) (w 0x1dc68581f703f2 0x20c43dc84691aa3 0x354e13b82011a3a 0x2de26aac18f03f1)) (q (w 0x32dc09481f9004e 0x10fc32685bb00ee 0x204c27e88450bde 0x20c413b86f71aa6) (w 0x1bde10087b91a3a 0x1bde37b86071079 0x26d25b8c38b16e1 0x9dc37b87e30386)))) (q (q (q (w 0x80468e88310f72 0xe4c08889d08403 0x27460e18b708def 0x13d44098c630fc5) (w 0x166c32a86050c0e 0x9dc4488d1d1062 0x1ac2448c2010bba 0x18b2631c19b0d3a)) (q (w 0xd7a6abc61b095a 0x181c3f14d598622 0x357619a8bae9ab7 0x2c543f14d5f8b36) (w 0x20a43dc8b158c02 0x20c4100838b0b1e 0x8042ca8d451a3a 0x358603b81f89a8b))) (q (q (w 0x9dc6984d638312 0x1b445038a089a63 0x34c413b8119022a 0x1774245854a9a63) (w 0x354c0bb82010bbe 0x35141128221052a 0x359627a88449a8b 0x204c68e88311a8a)) (q (w 0x35946944d459aa6 0x177c68e88311a8a 0x8042ee8d210ee2 0xa546a9881302ee) (w 0x34222efc2250442 0x3e4232836500ee 0x177c21c880509c2 0x1ee468e883104ee))))))) (q (q (q (q (q (q (w 0x34843b88d531026 0x1b422efc2010bba 0x25c055830111da 0x5bc1af84a50262) (w 0x207c2928c6b02d6 0x34843b885df02e6 0xa542ee82d105a6 0x8941108d31040e)) (q (w 0x80413b83cf0796 0x354c4098891107a 0x9dc681835e8157 0x2ac10085dd0f9e) (w 0x80619a8b668157 0x20c4103c38b1a59 0xcf468e8d531026 0x224441e80ab0fc6))) (q (q (w 0x288c69c89588157 0x15b2168c1c3067a 0x78c169c1ff03f6 0x8944f988290c0e) (w 0x20c405581bb0b32 0x166416943cf9a3a 0xf3c40942d38156 0xadc3e743cf8c0a)) (q (w 0x34440c482cf0a4b 0x7cc02b816f0602 0x7940f1817706ae 0x192c40f87b9052a) (w 0x234c169810309ea 0x20a42f989db08e6 0xe2c4f985810b06 0x6ec13b82250442)))) (q (q (q (w 0x20c41e7883d0156 0x34cc3f140579a3a 0x204c1e7883d0c1a 0x26d43dc405780ae) (w 0x88635b873483c7 0xc443b88ca51075 0x16641af87f50602 0xe2c409429584ee)) (q (w 0xa541808524859f 0x7ec0fe827706be 0x6ec0f142958156 0x207c14a82770156) (w 0x6241bf857083c7 0x1ee40f281f30012 0x16641e2822503fe 0x347405581bb04ee))) (q (q (w 0x79602b8c7500ae 0xd7c0f28c451051 0x15c402827706da 0x34620ffc1e51052) (w 0x33c47e84a5096a 0x15c4028599057e 0x1f3c0f181e51052 0x2ac0fd81fd03fe)) (q (w 0x14b20fdc277140e 0x1cd43d085c10c96 0xd7413082eb0d6e 0x1ee40f9818d06be) (w 0x15c402827703f6 0x78c4f889e90802 0x347441881e51052 0x277a02bc0ab0376))))) (q (q (q (q (w 0xa9c1af40ab821a 0x796072845283c7 0x16642cd80570bc5 0x7f630c862e83f7) (w 0x7ea0ffc65f03f5 0x19d435442258cb6 0x1942169cc2f052b 0x204c6a1833d09fa)) (q (w 0x186430085ff0fc6 0x20ec0fd8225107a 0x12a44e241fb83fe 0x21142f98c8283ff) (w 0xf3e21c8450844b 0x1ee2292c0e51425 0x2c522eec1fb0b2a 0x20c42ee88130716))) (q (q (w 0x7ec2c788290b16 0x64415441fb8bfe 0x177602c83a08b17 0xeca2efc36d08a9) (w 0x1d4c0398605059e 0x120c24042cf8836 0x40c08688130a2a 0x224619a8cfa8da3)) (q (w 0x23da476c4811025 0x12a429548f789fa 0x345247ecab50dd6 0x285c3378125053e) (w 0x48a503c3b506e2 0xe141d94b15820a 0xfc625a83f096cf 0xa6c09280c50bf1)))) (q (q (q (w 0xed41b8866f01a6 0x15845b1855c988b 0x281c03683a716c7 0xe3c1c488fd0d3a) (w 0x23f62a78b450c32 0xaa2503c0d319b5 0x16ec3264ca58532 0x33b2684c4ff1a07)) (q (w 0x1814409848d14e6 0xc441af835904aa 0x2cdc4094ced83f6 0x296259bc62303f6) (w 0x2cdc2348d15891a 0x33b43e784bd0ee2 0x149c3118667094a 0x7ec29984b5100a))) (q (q (w 0x34760148ad09a33 0x166c2f2841b1a31 0x33b268cc0570b32 0x20142938533094a) (w 0x2e1c3624ced926a 0x321412e85c10e5a 0x2d145a68b3713e6 0x190c2c888290a9e)) (q (w 0x7ec31185270cce 0x204c0868d5a966f 0x1ee403b81270c0a 0x149c3338d19166e) (w 0x20c259bc1fb0c46 0x149c3338b370c06 0x23b259bc1fb0c46 0x23b61d983850716)))))) (q (q (q (q (q (w 0x182c3f1810d1a3d 0x49c08188ed1062 0x150421a875300e6 0x166c2f2841b0a6a) (w 0x311229ac0570b32 0xa1403981270d0a 0x29fc35886ad0d76 0x16842a788bf06be)) (q (w 0x150630c83110c5e 0x23b6072836d1425 0x311628a84830a89 0x49c4be86850ce9) (w 0x17e4213829b00e6 0x1a3c35a84950df2 0x153c45f835f14fe 0x1864188862f0b42))) (q (q (w 0xc444bc854116aa 0x352a37cc54f168a 0xdb41c288050da2 0x1b4609383b50766) (w 0x28f42de86911989 0x22fc19e89f906ba 0x1b40338d4b1a33 0x1a9461746d18da2)) (q (w 0x1b4033866d1a32 0x204c1c58c610766 0x1b462a781e90da2 0x346268fc4e11889) (w 0x118c3f18381003a 0x1a141e284830c1a 0x4a40678829024e 0x34c634f819a9a43)))) (q (q (q (w 0x15742b086750b42 0x3484402836d01c6 0x49c09480bb0d0a 0x30ba690c8290a9e) (w 0xea468c8427180a 0x2d14036807300ce 0x331a602c54f16aa 0x4341d885bd06e2)) (q (w 0x204c1c589f3190a 0x301409381291a42 0x3016414854f103e 0xdb468cc4ad15e9) (w 0x10fc28084729a43 0x30143684d398716 0x164441888290df2 0x20f40f485350b1a))) (q (q (w 0x331229ac81f0cba 0x13c19f80270176 0x22fc0938129062a 0xd7c4da835d03f2) (w 0x10d447c87530506 0x1c8237cc0770836 0x169c53f8c058ce6 0x18bc1af83df046a)) (q (w 0x350e45f861912f2 0xa44fc857b0761 0x7d40fc8a1506a6 0xc543e782bd0312) (w 0x33c6a183010622 0x22fc09381290176 0xd4e2a987b900ee 0x165a6a1c29b143d))))) (q (q (q (q (w 0x17940fd857506a6 0x207c41e87b90df2 0xd4e2cc859b00ae 0xd7c025867515c5) (w 0x2ec188897f12fa 0x351603b8129024e 0x19d418b8ae306bd 0x1341b88d5394a6)) (q (w 0x1dc47c83b514ca 0x18244184d5b8176 0x63413e81f89acb 0x246c23888129acf) (w 0x118a6b2c3f91aca 0x42c6a94d259a4a 0xdc44028d251026 0x359448b836506da))) (q (q (w 0x2ec0678d451ab6 0x186445f81270252 0x20c42c388291ace 0x166c02b86f90bca) (w 0x109a692c0770b32 0xd4c6924a939526 0x197441e85350f72 0x30ba1a9cb37103e)) (q (w 0x153c3428471021a 0x2cde08a89908a6b 0x1582692c0d50249 0x27c26a2c19306ea) (w 0xef26a9c1c50726 0x357c1ae4d5b8a06 0x1be43a9883d0506 0x16642cd85e7086a)))) (q (q (q (w 0xffc37546f980ae 0x14cc29884a90972 0xa433786f9103e 0x49c094804d0176) (w 0x106c47c8077076a 0x15c2cc859b0bce 0xb3c368883c8df3 0x1634418841b086a)) (q (w 0x1be43dc85911052 0x166c02b85e30bce 0x23f41d642cf8b32 0x183454187e306ca) (w 0x150427e87cf1026 0x12d440284a50a62 0x150629984bd0ee2 0x33b43028d150f9d))) (q (q (w 0x20143b88541107a 0x14cc25284b5097a 0x20c441482cf103e 0x1be43dc858d0b22) (w 0xd4c2f185e70836 0x7ec02b85990b36 0x1294501880483f7 0xe2c63589150762)) (q (w 0x2c242108d48859f 0x12940c485330a5a 0x1dc4196863f057a 0x2a9407280df0f9e) (w 0x33c32b883d0b32 0x1dc09381290176 0x20ec331881f0f72 0xc14687435383f6)))))))) (q (q (q (q (q (q (q (w 0x166419c83590602 0xed41ed85328a83 0x2b8c6a846d18842 0xe3c33b46f9961a) (w 0xd641d88ae3067a 0x1194180836506be 0x1be429684a50c7e 0xb3c1a988050a82)) (q (w 0x33c32b883d0b32 0x1b4409381290176 0x198c40f87b900ee 0x25fa167c1fb1076) (w 0x2a443e7866f0096 0x13f455a8a85000e 0x2ec03b84f909fe 0x2b8c57543539052))) (q (q (w 0x246c30f86e715e6 0xd4c5628531083a 0x20c42c388291ace 0x49c32b883d059e) (w 0x1ee403b86d10252 0x7ec41d8663103e 0x1340148d48859f 0x106c47c83b50a62)) (q (w 0x2ec36882cf0bca 0x207c03b81270252 0x166c32b8663107a 0x7ec41d80570b32) (w 0x4fc36542cf8f72 0xbac11b833f054e 0xd7409481f90152 0x33f2054c28306be)))) (q (q (q (w 0x2a441e8d5f11b2 0x10d43a980770506 0x106c3dc81fb1076 0x16642cd82cf0bce) (w 0x129468940a980ae 0x106c054881f0a66 0x16642cd82cf0bce 0x2a60fd883b00ae)) (q (w 0x19bc1b880270ac1 0x49c09486850176 0x35422a413f8a9e 0x352a167ca0d06da) (w 0xcb45d94353942e 0x34c06887cf0ee2 0xb3c40283530246 0x4fc03680670cde))) (q (q (w 0x13f44098599156a 0xda45638532859f 0x183440943538842 0x125444088450fc6) (w 0x48a2a0c52d092e 0xea455e8c2f142e 0x1aa409f806d00ce 0x14b42a086e70dd6)) (q (w 0x2d341a982cf0a62 0x352a09fc83b0a9e 0x13f41ac8813067a 0x106c3e785311a22) (w 0x16442f2822918ea 0x15c2cc859b1052 0x19c33686ba8453 0xecc167c28500da))))) (q (q (q (q (w 0x28f41c28a630462 0x2304051835d06b2 0x1f8c20d8437067a 0x20c42c6860b0bca) (w 0xf142cd8229027e 0x7a402b85990796 0x198c40f8657107a 0x26ec40940a39076)) (q (w 0xd941b6838b100a 0x1d4c03983b50766 0x18e209fc41b086a 0x4fc40f8533094a) (w 0x164420d88311052 0x28c2f185e70b1a 0x166c0fd883b0152 0x2b0a02bc0570b32))) (q (q (w 0x1ac33a40a38672 0x19ba09fc1290153 0x18b20fdc6b10382 0x19e2114c61b0926) (w 0x18ba1e2c1070216 0x19021e5c61d0612 0x7c33744378602 0x16661b483ac8a83)) (q (w 0x25ca2cdc4b30a65 0x19de0868049008e 0xd6237cc6ad0d49 0x1be40e64753866a) (w 0xcfc19c86b48ee3 0x1f3e21c8c948f73 0xb323f1c0f7130d 0x8bc15448058376)))) (q (q (q (w 0x207e2f6857e9027 0x14ca414c4a91971 0x2c72418c4b90842 0xcd4550483b8972) (w 0x2306088866e907b 0x23f61ab81eb11b9 0x15fa37bc1c90ded 0x7d248ac25904c2)) (q (w 0x23160c8854f118a 0x5a24bfc3a708a1 0x3ac337405980b2 0x1940858124930f) (w 0x2a8602781f69523 0x2c761af83130f71 0x8ac098834705fd 0x25c04c87171276))) (q (q (w 0x11da63ac0570ef6 0x8dc35a4cb987fe 0x7e433a825905d6 0x42c1ae835f03ee) (w 0xe4c23b4ced8242 0x343e1e2867919fb 0xe4c0fb80451841 0xbb41ab4d11838a)) (q (w 0x1572689c2a105e2 0x1bac1b984511846 0x212423b83ff0936 0x354071843919da) (w 0x19d43378d130bf2 0x35407184391a1e 0x22ba688c54f1a22 0x22bc41a4d138cc6)))))) (q (q (q (q (q (w 0x127268ac81d0ede 0x2b1c22842f785ee 0x10042e04d4986e6 0x2aac0f589e913e2) (w 0x2a243948735152e 0xef42808ac49a97 0x27a42dd86b51aa3 0x352c54b8aab03d6)) (q (w 0x9f468786750e52 0x3540718d5304f2 0x352e21c854f1a92 0x230c0f5840513d1) (w 0x113c25685610dd6 0x9f421c86b51552 0x19bc33a854f04f2 0x352c6afc0d501c6))) (q (q (w 0x10e42a78d531a92 0x359617883589a97 0x1ad430e83070bf2 0x35407184390cea) (w 0x35ae24b85f89ad3 0x2da26b6c4011661 0x2fb463988950a32 0x15c0ba8663065a)) (q (w 0x1b1c38484ca96d3 0x2e2c38684ca8e13 0xf6c23b8473078a 0x35be21c845308aa) (w 0x177a6b8c1770eb1 0x146c5d14d738872 0xa8c6888d729aeb 0x2a82688cd731a96)))) (q (q (q (w 0xf1433c847700ca 0x96419083549543 0x359c0fb81cf0432 0x12b424988490242) (w 0x19b41de86c90d4a 0x245c1c683870cde 0x29941b688ff0102 0x37c15184391542)) (q (w 0x2b0a190c0d501c6 0x1ee428186c999e6 0x1cbc36486b09a97 0x155c183862e8d93) (w 0x35a435881f50bda 0x19bc33686a5039e 0x35407181210216 0x18c22abc27904fa))) (q (q (w 0x109a6b4c4ad0c36 0xe341c386790df6 0x29941b68081122e 0xc8414180d501c6) (w 0x2042498abc8643 0x10e453288ff071a 0x11dc37dc3ff01c6 0x35cc68883209aef)) (q (w 0x38c2ab8cec8643 0x194093455781aa 0xfe425386ea9a23 0x14c42398cb70a5a) (w 0x2042994d798872 0x13ec67887a11af7 0x42c1e2866f1af2 0x38c19089771afb))))) (q (q (q (q (w 0x293a190cd7301aa 0xef26bfc32d09ce 0x11cc1c38d819a42 0x325c6c04d838872) (w 0x1ef43be8d8308e2 0x4841e281751afe 0x37c3af80cf0aa6 0x325e1908d7301c6)) (q (w 0x36026bfc1751afd 0x16843174d818cf2 0x1df41c68d809b07 0x11dc1ff8d7f0f7a) (w 0x10e43d98c971092 0x35407180cf0aa6 0xc846b980df0ebe 0xef41b984508643))) (q (q (w 0x13ec27b86790f42 0x49c42484770092 0x38c06a83211afa 0x3602190c4391ae6) (w 0xffc53286fb0102 0x35cc52580d501c6 0x4344248439171a 0x1df46bf87bc8df7)) (q (w 0x124c3d083bd0f66 0xffc2a9867911fe 0x4344248439171a 0x1d7c06a80e3019e) (w 0xc8437d8d7301be 0x10e41908b8d071a 0x17c417b82a08643 0xbc617882a085ef)))) (q (q (q (w 0x73a64bc60b106d 0x35f60fa81f904a6 0x35bc38283ff0d85 0x11541ed8b8b0996) (w 0x1e82265c43908a6 0x114c27d8123078a 0x1940924d6f8872 0x11dc02781f49b03)) (q (w 0xa826c2c10b00ca 0x35f42fc819f042e 0x2de4352869f092e 0x19d43788077070e) (w 0x41c08683c50cda 0x361e1ed84730216 0x209446fc66311bd 0xdbc6c34d89905e))) (q (q (w 0x18743174d8b8716 0x114c6c584549b1b 0x212421c84730546 0x7dc10a81ce9b17) (w 0x363e6be8c99033e 0x19d45628ae319d9 0xd526c8c1070216 0x85c10a8237068a)) (q (w 0x363a1aacc99033e 0x19d4352869f0716 0x362c07181210cda 0x41c08683210546) (w 0x10e423988490216 0x11cc1c58d869b17 0x23e41fd83bc9b0f 0x17e26c9c471078a))))))) (q (q (q (q (q (q (w 0x36561768ac30aee 0x114c1ed8aa51b25 0x10e422a8d8b1716 0x113c1d849ab9356) (w 0xd626cbc4710242 0x7d419c86211b2a 0x141c6768c9915c6 0x26ac6cb8d8a9b2b)) (q (w 0x7e414184269b2f 0xeec28088f906aa 0x19bc2388d9319e2 0x19d434f86f50d9a) (w 0xa8c086810b0cda 0x363c3878d9486ab 0x19b435286750d3e 0xa8c086810b0242))) (q (q (w 0xedc1dc83d50a66 0x10e46cb845106aa 0x3540718d8b0642 0x36121aac9ab0242) (w 0x1a8455086791932 0x362e1eb86ce9357 0x19d4352869f1b1d 0x1dc1c5838d0cda)) (q (w 0x364e1b383bc9b1f 0x38c06a8d8f08ed 0x14046c94d8f8872 0x365621c847707fe) (w 0x7da1aac35512ed 0x1e0264cc1f51932 0x6bc099822b18ea 0x4a23c0c2bd02b2)))) (q (q (q (w 0x11542398c75874e 0x181c3df4d978872 0xf141de85031b33 0x15c3bd87809b37) (w 0x11dc1d381248f03 0x367e01181289b3b 0x35be21c84551ade 0x1eac09480231b35)) (q (w 0x365c5c58d9d021a 0x10e4229845507b6 0x367422a4d9b86aa 0x36626d0c4391b3b) (w 0xef417b85f90c3e 0xe2c1b383870de2 0x19d43d582a3089e 0x17e217bc43908e6))) (q (q (w 0x125c3df865105e2 0xf5c2a283bd0a36 0xed424586f10836 0x1144252838b070e) (w 0x111c307847305ee 0x19d4151843908d2 0xbc63af87b302ea 0x6c40d787810121)) (q (w 0x139c19682bd02b6 0xf7428388e90f7a 0x5d41db83b907a6 0x8a2048c4f50f66) (w 0x1ef417bccab0b4e 0x15141de84e70936 0xecc245841b07f6 0x111c307844f0122))))) (q (q (q (q (w 0x1c6406787b508d2 0x1d7c3d981750e52 0xbc423883b109ea 0x14ca048c7ab0206) (w 0x33c4178c7a1148a 0x19bc0488d7909f6 0x4340858121078a 0x35407183210872)) (q (w 0x2461aa8d9b01be 0x19e41de85011b31 0x1e061ff87ab071a 0x24ec3de825115bd) (w 0x17e414e82b9065a 0x19e42a883bd0936 0xb941c5838d0cea 0x10e430787810582))) (q (q (w 0x154602b83ff0ef6 0x15423c0c57b0599 0x10e423b884906ce 0x38c0678321089e) (w 0x366c06f875f01aa 0x19e2190c3550122 0xffc2a8c3bd071a 0x1ef2522c49308ee)) (q (w 0x129452284bf16d2 0x183c3d9832108a2 0x3540718469088e 0x21246cd80df0ebe) (w 0xc861aa84390122 0xef21aac3d50a65 0x12433c82f185e2 0x38c19084f7024e)))) (q (q (q (w 0x11dc1ff8d9b01aa 0x24604888490872 0x31ca190c6070fa9 0x20da522c65d0a36) (w 0x2da63058adf8c0e 0x2c765718b1d06b9 0xc826cdc3210f81 0x39407187c11b22)) (q (w 0x244424810d1b2e 0xf146ad8d9a9b23 0x9e42a786c89ab7 0x1ee46ad8ced1a92) (w 0x366c6b385010a06 0x42c09086750cde 0x1bec07280d50872 0x33b2364c4391aee))) (q (q (w 0x35408585571abe 0xa822abc77d0df6 0x17e46c28d498cea 0x114455485550ab6) (w 0x10e4249849b0452 0x2b8c6a585068aab 0x2a84389872d04fa 0x1b1c36286e71a1e)) (q (w 0x11dc1ff8555077a 0x1bec364877d0aae 0x155607280d50872 0x33b41418ba50e85) (w 0x1f243e984e702ea 0x1b266c584508aaf 0x24042ab85551b1d 0x155e07280d509ea)))))) (q (q (q (q (q (w 0x14046ca86c90779 0x10e45c683ff021a 0x1bee0ba8c728d93 0x19643e484f5088e) (w 0x139c2ab86c90faa 0x2404234860f0fa6 0x3942aa89ab0f92 0xef22abc43901aa)) (q (w 0x140428186190f9e 0x2a8665585a68d93 0xee4249849b05ed 0x35407289ab0e52) (w 0xfec47c42f78872 0x1c6417b850707fe 0x15544d585570d92 0x2446c8843901aa))) (q (q (w 0xbde552890b01ca 0x11544248d731b0d 0x1556552843908a6 0x35e22abc37312b5) (w 0x42c2aa80e30cde 0x11522aac849020e 0x1554676c0e518ea 0x34422aac43908e6)) (q (w 0x33c41de866f078a 0x38c6a5c4f709f6 0x155c2aa8d6f01aa 0x26ac17845578872) (w 0x35bc07180d50aae 0x155427b84fb0872 0x3946b742f185ee 0xbdc2aa82f10aaf)))) (q (q (q (w 0xc340ca82ae85e3 0x11cc67687a885ef 0x155617880910872 0xef41e2802312f9) (w 0x1eac30387bf0a06 0x11541ed8da1021a 0x15545c5843908a6 0x24417887a901ca)) (q (w 0x155607285de8123 0xc546c149ab8872 0x356e32e8c7299db 0x27a2522c1751489) (w 0x67c0f941eb83d6 0x35de1838d8c9abf 0x35e61b7838719b5 0x17e2601cc030d61))) (q (q (w 0x16745134d8385de 0x336a513c641057a 0x361e07384af0982 0x7e2225c01f0895) (w 0x22ba6c5c01f004e 0x363e3ee87630cb2 0x289a6c8ca930769 0x1ddc6c4832d0cc6)) (q (w 0x1a946be4a27904a 0xa5c0c588569b13 0x25c02f48578322 0x188417586509b2b) (w 0x368e303882e9b2f 0x12b43754da58fbe 0x139c3b64da7897e 0xc246524da99036))))) (q (q (q (q (w 0x364e6c98450994b 0xeca6d5c5ab02a5 0xe346bc4dad808a 0x181c3ee4d7986ce) (w 0xaba6d8c8251b5f 0x160a18cc18b0632 0x36ce0e18d050c96 0x1f226dac1c30b05)) (q (w 0x8ec0fc4db78cc6 0x36ee04281429b73 0x361a6dec6630fb9 0x161c2b54dbf81ae) (w 0x28ee0878a3a9b83 0x370e3ea86030f99 0x8aa6e2c3fb0759 0x15c484422b80ae))) (q (q (w 0xc9e02b83269213 0x218a49dc0571275 0x15c463486380ae 0x3e02b800e918f) (w 0x6200ac0570029 0x15c567401980ae 0x2c2e02b8b0a959f 0x30f259dc0571675)) (q (w 0x15c3c44c3d80ae 0x305602b8c148f13 0x2982618c0571861 0x15c6714a6180ae) (w 0x15e02b892699c7 0x360a493c29d0bf1 0x180c3cc4d83853a 0x18744934dc78f4e)))) (q (q (q (w 0x3726007873a924f 0x32426e5c11905ad 0xcec35a4dcd87fe 0xbc60f482f09b9f) (w 0x1cc26e8cdbf08a9 0x1d8a6e9c00f0032 0x2e943a24dd59a26 0x376600c871e9baf)) (q (w 0x3c00c80150e6d 0x37760f287d49bb7 0x37226e2c3ff1b89 0x377e00c8dc9802a) (w 0xaea6f0c5af0ad9 0xc043ce4de3830a 0x3c00c87168f3b 0x379e1a78b9a9bcb))) (q (q (w 0xd3c1154de9918e 0x19bc0888a2e9bd7 0x37b619d8a3b06ba 0x37be5548b890d69) (w 0x1b8c6174ded9bda 0x37ce04380409be3 0x37bc1af825506b1 0x1f045f287e69bdf)) (q (w 0x19e402484769beb 0x10e406a83c5024e 0x37e62f882a89bef 0xef26fdc2d90121) (w 0x14cc6fb8dfd87aa 0x21a421c84510052 0x11da6ffc4fb09ee 0x37b24bfc43912fe)))))))))) (q (q (q (w 0xa428387110e16 0x10e422883b9076e 0x11dc09083b29bdb 0x10e464883ff07f6) (w 0x1f7a700c8691bfe 0x35a41808aad173e 0x24443480cf1c02 0x4344bf8126973f)) (q (w 0x11441b38b9f12ff 0x16242b74b9f8872 0x6a41c588351c07 0x11441b28aad105a) (w 0x1f9c17887bd171a 0x37625cfc439173e 0x1f826ecc00f002a 0x10142b9857d0b12))) (q (q (w 0x156c64887df07fe 0x17c42f682a90312 0xc442ce86311ad2 0xbc43d587c11bea) (w 0x2e7c22883651bfe 0x37d24bfc97f0872 0x37fc4bf83dd1bda 0x10e45cf845108a6)) (q (w 0x33a4117835692ff 0xc3435a4ded8552 0x3943e94df58606 0x10e45cf845312fe) (w 0x12ff 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1026920227353051177),(5,1026939476591943827),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(22,515044718053547161499015979150),(24,8560118009301034123397),(26,66800826099900788803485832),(27,125355601207437),(43,1040433780048076967),(44,8191250673024153862279),(46,126457663250599),(63,11275468937),(64,55531042119757),(72,92367097618517),(81,8523726907),(84,1823980390281453574),(85,56630687998007),(96,1270064574820999191),(100,1842018980395655174),(150,1946222597),(159,1823980390415745030),(160,981902380337037398),(169,139104060448988),(189,572017632124526614),(190,824258248953725061),(191,118761551700173),(192,1148557008569802909),(193,1040449722765156487),(205,10773132750418941878276),(206,10773348923201055662084),(207,10773348927599370608644),(214,828761848849604741),(217,810742502202318980),(218,1026915284316102788),(219,1026919682362613892),(220,1026919682631049348),(229,10846928735012546469894),(230,10847144907794660253702),(231,10847144912193109417990),(239,1040432131049119889),(241,29140279664661),(242,50583239802933),(243,1035927981531652230),(245,4058747622506346389541),(253,143617668984422448746939432964),(254,69827377856572),(255,2576175538225075449395465706487852),(256,828762947890700311),(259,56630687809591),(269,220455974060076),(272,201764276387884),(274,60480052510807),(276,68726725271643),(277,102266259734690),(289,9335065929974743072916),(290,1031432078687051940),(301,30239925592079),(303,30240126828564),(309,8191183131675536392342),(320,4026900497),(330,162179173105668),(336,14905230450026009223186),(359,14811038588914363713847305),(360,572013783363805225),(361,255045269358156281734655688708),(362,8117526740523471880228),(376,66526292647977),(379,55528894341140),(396,238715522013962260),(400,100617394569268),(403,1139514621251829917),(425,55531914666061),(426,53332488593477),(432,887298196832829572),(433,7342691439533838475398),(447,116561924366468),(448,125358017388676),(449,125358554259588),(462,126458200178887),(463,117661570228358),(464,126457663250566),(465,126458200121478),(478,224306412503116),(480,923326993851793540),(482,224855966539780),(483,932334193106534532),(485,68726724976693),(486,986377388634980484),(487,50583374045252),(488,119860593524899),(500,1153060606586691772),(504,6789217039383924580437),(513,38387453479846891496267846),(515,140754468700221),(516,120960776314949),(539,1153060608667254845),(546,14351972260597132320786),(549,22542538678277),(592,9371954918370892693659),(613,307038147467718293178695188484),(632,1135030266232471708),(633,8523317303),(649,77380661308244735987212496),(658,46733808074805),(666,88859848225870223514075159),(672,1787940598146211846),(680,27204041026120539034501124),(682,55531042127925),(683,436901396496425013),(709,454896551270432809),(716,55530706542662),(717,53332018856013),(731,1135037413527748780),(743,1144045712428351662),(750,126457663250575),(751,55531042127892),(786,37782953708079925550268453),(820,213856219611140),(821,436895898602283028),(822,216055242866692),(823,218254266122244),(824,68725651447861),(825,213858904293420),(826,222652312633348),(827,47832446869511),(828,224851335888900),(829,59380406575172),(831,3350799),(832,55528558764037),(833,3252501),(834,56631627014151),(835,4648863265240792809516),(836,6510116881),(837,3252503),(838,1220649),(839,3320765255823988736044),(840,68726255132717),(841,3186971),(844,3350811),(846,3252517),(848,3350821),(849,69827176439887),(851,3252519),(853,3350823),(854,216057927548972),(855,14646976032994075500562),(856,217707194990636),(857,14499402080404399087634),(858,222105241501740),(859,224854020571180),(862,121332028120386467543837097988),(864,3350833),(865,213861052039244),(866,216060075294796),(867,220458121805900),(868,15053115190025522962517),(869,37478951172067865758367772),(871,5369266217),(872,6510190600),(874,3252549),(875,3318085),(877,76472970765289144563507345),(879,6493974569610130817159),(880,3285319),(881,56631425687559),(883,222657145061452),(884,14647120165776485146642),(885,217709342736460),(886,14757800630218742456338),(887,15052948535398095282194),(888,224307217989731),(891,56630687752199),(892,162181857787948),(893,633900261816965561004399952029),(894,216060880781411),(895,138552894521398),(896,3219805),(897,3219821),(899,3318109),(900,37480242601799905253621788),(901,3318111),(906,2751627281),(907,756685010740740136),(909,1026900988382969956),(910,954843394345042004),(911,1134987379439861884),(913,1143994578694602878),(917,963850593599782998),(920,819735405523927094),(923,1035908187637710950),(924,1008886589873487968),(925,810728206269186100),(927,657604719426961424),(931,1153060607526371541),(937,1564732),(941,1040432680737775752),(946,537330359618613449152261136518),(952,30829748429675369062522886),(956,8301958157414907936913),(958,68726255427661),(960,4095641094161963606038),(962,54429382639636),(963,486444288650321940),(964,633901773380108981306104496285),(966,68726255394893),(969,68725181653069),(971,572010484829134927),(973,136351858475049),(974,8449491595200794959964),(976,1837521980522930254),(978,463926291520200745),(982,486444289657053225),(988,222109872152620),(993,454900949786730537),(999,563017029469773901),(1003,18135842856281024290144260),(1009,8449599696438547423365),(1013,18135842856281025699545094),(1014,1117012568181407864),(1015,486444289120182308),(1016,1153060608734363821),(1017,32989040254996),(1018,3557163037),(1019,1116972980930379896),(1020,250093509938992619872183500836),(1021,1035926876180766772),(1026,91813382119446),(1033,270245118056210477),(1039,67627347927078),(1044,309514329703929954547395837996),(1048,8389402701),(1052,1787980734951243780),(1053,68725986926609),(1054,1153061708312076351),(1058,56631157776466),(1059,69827377741886),(1060,51682885672982),(1061,222653050953734),(1062,69825297276990),(1063,46733271146546),(1064,46733271162933),(1065,463909248217432086),(1066,5704687638),(1067,2576009637333004807194080471728132),(1068,5838921748),(1069,1144039658134085701),(1070,180241),(1071,67624126308374),(1072,69825297047574),(1073,8301953676907440742550),(1074,51682885394454),(1075,34088551882774),(1076,50583374045204),(1077,5570469917),(1078,1067452076055625780),(1079,60480052568134),(1080,140754468774108),(1081,192970331111500),(1082,1148519072331514006),(1083,454914145604108324),(1084,139103792046276),(1085,59928753053766),(1086,55529901023268),(1087,6863004042621361627236),(1088,69827176415287),(1089,27204004159657838140555282),(1090,1148557008301686972),(1091,139654687866966),(1092,16711139414),(1093,1153060608197492924),(1094,959370087072440467),(1095,1153060607593193629),(1096,105009199374389),(1097,1139529467276009620),(1098,1153060606586618013),(1099,828761848581095557),(1100,1139511872942481556),(1101,1139527816062607517),(1102,7010591510958125162646),(1103,1153060607593250925),(1104,47834460618772),(1105,69825498669118),(1106,9445872507302470000848),(1107,77380587521269540660576461),(1108,9445872479804813099076),(1109,46733808001044),(1110,1148557008301629628),(1111,1153060607928737949),(1112,572010484828921878),(1113,14429741110),(1114,3394583752918373408805),(1115,69822679760934),(1116,45633759518740),(1117,201766424133708),(1118,4095636601008770613294),(1119,8523849787),(1120,14647106637931078631428),(1121,2089320949107548762807283214237700),(1122,3800484172986658922534),(1123,1139514621721690274),(1124,117111142457365),(1125,32989040255012),(1126,68723168157732),(1127,1026940575633997924),(1128,103912238432364),(1129,572010484829143110),(1130,8523276336),(1131,139102919516317),(1132,12684083248),(1133,463901001477644326),(1134,34088551882790),(1135,1139536614907093149),(1136,486444291267928132),(1137,846777897163399315),(1138,1139511872942481541),(1139,51682885673030),(1140,69827377856604),(1141,69822679785510),(1142,55531041947701),(1143,54431530385428),(1144,68723033915412),(1145,47832917008422),(1146,7674638254518985408648),(1147,572010484829044791),(1148,5369282601),(1149,1237000),(1150,2287666511357753499685),(1151,55531511914578),(1152,98966516178965),(1153,14026547292),(1154,8560320664684242878556),(1155,8412535003326976540692),(1156,77380550686333686760472748),(1157,335892),(1158,1153049059767738449),(1159,8191210155471317213334),(1160,4021845109566949605384),(1161,6789217052029919117404),(1162,56631426015279),(1163,4698177577),(1164,1026919676791791668),(1165,4686022489958167199788),(1166,1026920776303419446),(1167,563017029805252677),(1168,56631426146372),(1169,1071986469256175665),(1170,819754093932625941),(1171,563003834994483255),(1172,46732935602212),(1173,1031425481885720733),(1174,1121496924677243028),(1175,127558718095429),(1176,563000534983155732),(1177,6641584539998488272936),(1178,68725986992181),(1179,563009333223923732),(1180,563009333827764284),(1181,851279847053607069),(1182,1143993478645817425),(1183,68725651431484),(1184,563000536661000252),(1185,141303955308668),(1186,122060556427421),(1187,140202498285725),(1188,1122324),(1189,139103792046244),(1190,382843355278901268),(1191,101167217877140),(1192,46732801359908),(1193,104466222637213),(1194,11275468809),(1195,69825297104947),(1196,572008833883758630),(1197,436895898602676292),(1198,53332622876701),(1199,1153060607123488925),(1200,8389115933),(1201,3691053063),(1202,53332622745609),(1203,67625669918740),(1204,1220630),(1205,6715317457704702353462),(1206,1067457027616506011),(1207,163845),(1208,30240126844950),(1209,391851654179504150),(1210,1044961021926867077),(1211,335894),(1212,69827377725500),(1213,68727664902197),(1214,3556835333),(1215,623976790573748618539303624789),(1216,8117414157133615890579),(1217,62870636653085369849487502),(1218,68725651243059),(1219,14647097629632178044934),(1220,1144002826575265808),(1221,55528894308390),(1222,9371909852130196578344),(1223,86321730322579),(1224,117108525678739),(1225,9335174028461703037104),(1226,8117553784115428565140),(1227,46732801359901),(1228,4026867729),(1229,4649007398023202455628),(1230,572011585011900486),(1231,69827377741879),(1232,572025878663061559),(1233,127558718431396),(1234,990910679572062229),(1235,68010194893611054185111712),(1236,47834460512285),(1237,55531176370229),(1238,8389001245),(1239,98966516506685),(1240,9445746397716005191887),(1241,562997787881611284),(1242,3221561382),(1243,495452589698629654),(1244,819740899793092629),(1245,1139534415213011140),(1246,7674638264415596716168),(1247,562996688168656916),(1248,55531041751060),(1249,69827377668125),(1250,38387490413869084560539692),(1251,56630419439654),(1252,140754467790909),(1253,9445746397715736682656),(1254,9445746394417134690464),(1255,8781474434586324025489),(1256,463922444504588329),(1257,56631157776406),(1258,109408319979558),(1259,125358017388679),(1260,140754468774076),(1261,56630687973398),(1262,13221101576),(1263,56630687997974),(1264,8191210148874247389329),(1265,1135011021691650204),(1266,563009332753956893),(1267,1031425481885515909),(1268,60480052568102),(1269,828762946816958503),(1270,8301827554674377588872),(1271,66497856797758229383905413),(1272,56631627399206),(1273,56631627538470),(1274,8781650092566125265041),(1275,1139534415280119956),(1276,69827377872958),(1277,1135007172124975158),(1278,1135033560404377661),(1279,1135032458745126981),(1280,9445872506201682968733),(1281,120960574455877),(1282,69825297080375),(1283,27203708975707365268570116),(1284,103366442524805),(1285,563009333827960868),(1286,3136320334185749331972),(1287,90716488089668),(1288,56826302738913760392159300),(1289,382843355748802580),(1290,31131979875570177766735876),(1291,218256749289476),(1292,4685972948162437439538),(1293,64079746868077093224218708),(1294,495452590638030889),(1295,3173083187703512612868),(1296,3691372585),(1297,572013782222954537),(1298,572018182081609791),(1299,5152358503485001156863008776421404),(1300,118207835963539),(1301,118209647976595),(1302,50583239802909),(1303,30239858483222),(1304,1153060607123431581),(1305,110016861820443818581393452),(1306,68725651152941),(1307,15053002578593220976646),(1308,4501496501875354673202),(1309,47832917008403),(1310,4161200147),(1311,53332421550148),(1312,69825498669085),(1313,69825498669141),(1314,77078171598924046625570973),(1315,45633893752854),(1316,103366240927781),(1317,3691323399),(1318,4021840617514677665836),(1319,564567155771003225575670390932),(1320,76170185763930494244798588),(1321,25389360799403214108672004),(1322,887303695062114436),(1323,463924642386993193),(1324,990910679572979869),(1325,1139529467276206237),(1326,990910679572979845),(1327,1117015317564457080),(1328,981897982156251301),(1329,69822679752751),(1330,55531042111529),(1331,247725470047715335),(1332,1144034165945630846),(1333,53199119357155448965890183),(1334,9371972879435973804068),(1335,8523317307),(1336,68725986992208),(1337,120960776314901),(1338,68916889244796382031904925),(1339,68725651243067),(1340,68725651234845),(1341,247724370938896392),(1342,1116978477884440637),(1343,69827176046639),(1344,69825296998447),(1345,990909029164687517),(1346,4575283472122610548780),(1347,4575283472122811891761),(1348,56631627227183),(1349,77379960255384546129690686),(1350,59380406648917),(1351,4575283472122610548785),(1352,47831507435527),(1353,3542180230654153293840),(1354,19042574141505591390339090),(1355,1639378441399271473),(1356,14429241398),(1357,108312969494662),(1358,972895727079120967),(1359,8389091383),(1360,110016861820448766920720460),(1361,1783486482179801134),(1362,5704589317),(1363,454892702778163205),(1364,8389361723),(1365,59380540940324),(1366,55531511930965),(1367,30528771529027799841030148),(1368,56631426277455),(1369,572024229395554366),(1370,1783495277937418316),(1371,59380540940356),(1372,1783478784793124940),(1373,55531578957860),(1374,307037240588845604124800106500),(1375,4575283473772683313201),(1376,37480722140567033904218156),(1377,69826370846779),(1378,8523595835),(1379,454917444675936324),(1380,490947890089598984),(1381,1548350),(1382,136903559659574),(1383,9445872478711744676002),(1384,25389360799404313821626372),(1385,140204712566957),(1386,4612140933121606918180),(1387,932341890627543180),(1388,127008023109777),(1389,140204712886460),(1390,1837529677708247086),(1391,126456119148646),(1392,6510207044),(1393,222105241526313),(1394,14610393316862189994046),(1395,1139510222534189204),(1396,1139527815861141661),(1397,8523218991),(1398,999917878962077831),(1399,136353871233078),(1400,4161232925),(1401,38386863166017186210103340),(1402,50583642480708),(1403,55530034888709),(1404,56631627382820),(1405,463901000940683272),(1406,463926292258414633),(1407,999917878961037335),(1408,1026939476591673476),(1409,6510313551),(1410,13221019656),(1411,8412548563055132721192),(1412,56627600588807),(1413,1026940575633998021),(1414,1824027674583752780),(1415,15089670863666976956420),(1416,69827243204646),(1417,34088820334630),(1418,3691151379),(1419,6510329935),(1420,9445872497403710840981),(1421,68725987065941),(1422,1819524072338694173),(1423,68725987065885),(1424,6510329873),(1425,103366442524835),(1426,9297978721614351212598),(1427,55531042029576),(1428,959366236432547868),(1429,7674633752568625479820),(1430,7859209291242790887558),(1431,68726725247067),(1432,69827377872990),(1433,66498484090639526938181777),(1434,140754468643021),(1435,117110270566547),(1436,936844940499099788),(1437,7859141737249185743005),(1438,180231),(1439,8389001261),(1440,5436399638),(1441,56631627333679),(1442,68726255534157),(1443,14647174186978827886598),(1444,130307430326404),(1445,12027736550504988786756),(1446,56631426293839),(1447,56628540227631),(1448,463901001544548359),(1449,255033179546539802133392408580),(1450,56631426162767),(1451,110621361538171436483854374),(1452,5436383252),(1453,1765480330611507246),(1454,7674638256168252850309),(1455,9408902454111483855017),(1456,130300517253180),(1457,88255311515560969450618884),(1458,55531511914501),(1459,13355319304),(1460,12281954406),(1461,130298906689604),(1462,62870636653085369849487496),(1463,1139536614571606189),(1464,56631157776422),(1465,127558718234797),(1466,6678478045741919027240),(1467,4575283472122610548773),(1468,3468393257657849970692),(1469,55531914567716),(1470,56631627522084),(1471,1013430876867567764),(1472,9445872506202488479932),(1473,1031425481885589637),(1474,486444290798026772),(1475,68725987041367),(1476,8389361709),(1477,52232909922324),(1478,47834259308599),(1479,46734747664437),(1480,120960776315013),(1481,3557007382),(1482,53332018757661),(1483,8080525186881019019419),(1484,572010484829167645),(1485,1153061707239112879),(1486,77380661294717441678770326),(1488,8302034753247350751377),(1489,9408852909568585629841),(1490,9335065933273747423377),(1491,8301967182757513920662),(1492,9194487876),(1493,1153061707440578750),(1494,1031445275242299525),(1495,1153061708313141438),(1496,140754602811582),(1497,1139540462392541341),(1498,140754468700365),(1499,1139547610023633044),(1500,118761551667348),(1501,8389115957),(1502,4161085457),(1503,69827176546359),(1504,8302034751044568457297),(1505,9445881507353825247377),(1506,8191327264457945694343),(1507,999917878962151559),(1508,9445746397716005191837),(1509,69822679760918),(1510,69822679785494),(1511,9445746396616225063119),(1512,572025879535558743),(1513,139104127328388),(1514,8191286718314249896071),(1515,1139534415481462938),(1516,69823015346224),(1517,1148541614803345562),(1518,1153061706366836926),(1519,121501739794452),(1520,8302034751047790600349),(1521,69824827285557),(1522,68726725247029),(1523,68723033915428),(1524,7563957791726800871560),(1525,9445872506193092165652),(1526,1153060607526084765),(1527,1062977070777794597),(1528,1117020816129425449),(1529,9445881511201579065520),(1530,77380661366800326631866544),(1531,1139536614907412668),(1532,140204712960220),(1533,1648386740299874343),(1534,14831853662),(1535,22542404427784),(1536,1148557009039925461),(1537,30829748465705265861550086),(1538,200664764760108),(1539,846777347407683732),(1540,1157564758855778429),(1541,1031424932129874068),(1542,8560320693827206938773),(1543,47834460512309),(1544,981901280825409620),(1545,140200350539933),(1546,9408654726442077364369),(1547,116558701961237),(1548,255032272667680624427061526532),(1549,1031427681110368425),(1550,47832447131668),(1551,121510263562405),(1552,47834460635158),(1553,1837528577726980174),(1554,38386715538020300621275180),(1555,8707908163810620702888),(1556,71335183677941553137254565),(1557,8707908163811224748200),(1558,139104932896988),(1559,88859848212345678522023942),(1560,9335115471767049879709),(1561,1153051262548844593),(1562,563003285440069692),(1563,959366236768223379),(1564,423386197889835030),(1565,51682885484599),(1566,9445872497404113436834),(1567,6789194545579406041221),(1568,563017029805056045),(1569,563000534513369133),(1570,8302025743299115614368),(1571,1139547610493526228),(1572,1153061705090981983),(1573,14026547294),(1574,959367887847760005),(1575,828762948495523990),(1576,130306356584580),(1577,828762948495548566),(1578,1237012),(1579,563003285574426644),(1580,6510313489),(1581,4649079455616703496238),(1582,5839044627),(1583,1153060607592603709),(1584,6912925715),(1585,17531343052985563626119172),(1586,572013784035156023),(1587,7674633757517434462344),(1588,9445746396616225054880),(1589,69825498677335),(1590,572011034853392434),(1591,105181121517887267174752284),(1592,14966988897),(1593,633900261816965561004399952032),(1594,4765294612),(1595,33539064520742),(1596,9445872504003465158832),(1597,1139534415213011092),(1598,1153052362330144817),(1599,128106796458149),(1600,139103590645948),(1601,60480052543575),(1602,60480052568151),(1603,990909025942634566),(1604,47832446959624),(1605,1153060607593193645),(1606,10846928735012546469897),(1607,51682885648403),(1608,4649011904371877331020),(1609,47832447107091),(1610,563017029335531597),(1611,139650258681958),(1612,88255274414892394825711620),(1613,14315123789751604518916),(1614,8412706206641256824964),(1615,591804859909034297331337461895),(1616,43981874462725),(1617,13429788187545255379012),(1618,68723436593188),(1619,9445746397714998100125),(1620,14757823148216879308818),(1621,68727664771117),(1622,999917878961578119),(1623,69826371084375),(1624,572017629976780822),(1625,38386900045993434027507756),(1626,46733271195701),(1627,6510329933),(1628,427889798859579414),(1629,64381498707634834069553192),(1630,16710942774),(1631,30829305680793252013326340),(1632,191870819483724),(1633,307037240588872628475169177628),(1634,2140029502323630850052),(1635,2089330841746017833618149363326980),(1636,2576140871672403003661194046357508),(1637,8412679160296561352741),(1638,30224768984008543076139012),(1639,138555176222774),(1640,136901412503606),(1641,16711139382),(1642,17531416839961858464342022),(1643,16711139430),(1644,1008926177124515936),(1645,3320765255821304053764),(1646,222105375793193),(1647,495452587550883862),(1648,8744747577974843482260),(1649,71939646596761015184359593),(1650,29017651170518961356374044),(1651,8191327264457878585478),(1652,247606143699950350403966746630),(1653,69824827506767),(1654,68727664844845),(1655,846777347407683748),(1656,1783478785128718412),(1657,1648378493358686257),(1658,27203967239140392348729348),(1659,959367338091946117),(1660,990909029164687493),(1661,47832917008437),(1662,463918595878076423),(1663,117661570228361),(1664,454892702644117512),(1665,572024229798330447),(1666,463904850171043881),(1667,314473646016419480950440149036),(1668,572024229798355023),(1669,463901001410486280),(1670,1071984270166507591),(1671,15089900570890291265540),(1672,2751643655),(1673,139103321890973),(1674,77379738772829882695811100),(1675,423386199232012307),(1676,68725584339012),(1677,47834460635191),(1678,25389988096791959916683270),(1679,8302003224201131196573),(1680,68726255476821),(1681,55531042029609),(1682,46730720731144),(1683,28715308994614063085436932),(1684,77379554490085665703985309),(1685,391851654649405462),(1686,47833453936695),(1687,1139534415280119941),(1688,14905203422929881440260),(1689,11879309367),(1690,27203708975712865310138412),(1691,1237141),(1692,69825901322327),(1693,10773132750418941878293),(1694,55531914371117),(1695,224854221955118),(1696,572013783833829438),(1697,25993897608793307228454916),(1698,454917444138770437),(1699,69825498636368),(1700,17531416866987303042596868),(1701,29319956398883714076131332),(1702,37782252628212985899728942),(1703,68723033800724),(1704,15053115169133661093947),(1705,463926292795170823),(1706,238717171281231877),(1707,68726725238869),(1708,8389042224),(1709,631424381738394800454601703584),(1710,1153061708313141311),(1711,722987208006830026910370938884),(1712,3221561380),(1713,11073355817),(1714,4027015219),(1715,55528357437448),(1716,68725584339004),(1717,441403896880578610),(1718,572025878461669447),(1719,436901396496424980),(1720,1144038011215790096),(1721,55531176370196),(1722,1148541614802862225),(1723,8389492795),(1724,3320805793169309999122),(1725,454916894853079117),(1726,88859811120683203371794438),(1727,76472970819332340091953300),(1728,22541464928263),(1729,441397847553171511),(1730,391858250309730311),(1731,28110661603829374198628358),(1732,118478493701241618152095750),(1733,26391030702085),(1734,68726724984891),(1735,77078355872688551347273756),(1736,29017540436006924852527112),(1737,15052957544796440379470),(1738,7305658333200229924999),(1739,69825297096763),(1740,100616589262888),(1741,98964502659124),(1742,391859902328520724),(1743,4630675461),(1744,47834460241940),(1745,125356607520868),(1746,125352782102582),(1747,1783494178157273166),(1748,9335079443514820132892),(1749,139103590686940),(1750,43985162919943),(1751,140202765713462),(1752,123153758814262),(1753,38387195229924111663145001),(1754,495452588557656105),(1755,1157564204535513140),(1756,490918750682685448),(1757,5435873958800129789736256259883012),(1758,1157564204669730870),(1759,3431477246561202905094),(1760,129757876101316),(1761,98964503052340),(1762,6375989316),(1763,10939777126),(1764,8043708269822869651508),(1765,855785096552431751),(1766,4649011904371877314631),(1767,1819488887966720044),(1768,28110661621870713897197574),(1769,8043708269823003770934),(1770,9335065911280896753692),(1771,626465670147101002701392494608),(1772,1135026966690889852),(1773,1035947774888738918),(1774,9371756706652786171986),(1775,981897982156111924),(1776,127558718169252),(1777,101167217795220),(1778,8043708269822064246824),(1779,140754602934447),(1780,77380661434346623252996258),(1781,1148522920823586978),(1782,247606748421128088847904817158),(1783,222109738172476),(1784,88859848212345678522023959),(1785,59243416400319521383055493),(1786,222105442885678),(1787,1842020082054766596),(1788,67623992074276),(1789,6826119565518266097749),(1790,1837518131426869317),(1791,436901396831985749),(1792,38084668613615473398554700),(1793,1040457421158686884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753263,get4 s2753263 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753263 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x302c70083731b45 0x114443480cf0122 0x1d7a5cfc97f0872 0x45438d4da3862e) (w 0x2e7c24d89129c03 0x21a4067897f1bf6 0x2e7e07287c89227 0x10e448986071bb9)) (q (w 0x1ca42d3491392fe 0x381e6fc86309c0b 0x20b460580cf10d1 0x244c3de897f155a) (w 0x7943e9497f85e2 0x244e21c891312fe 0x15ca4bfc251118d 0x6a45734e098b56))) (q (q (w 0x383640d876b1c17 0x6a41c58e030edd 0x383432c88af0eda 0x244c6c78439171a) (w 0x114c06f80cf1bfe 0x22be21c845106ca 0x22bc4178e0b0eed 0x2ab422980cf01be)) (q (w 0x22be04889130872 0x37c44c86070eed 0x22bc6fd8453019e 0x11da457c9130872) (w 0x2e72701c111071a 0x37a44ec4b9d869e 0x38360ba85489c17 0x111c27386590df5)))) (q (q (q (w 0x240427a860f08d2 0x114c6ee8dff173e 0x22be4898439115e 0x18f2489c5b90ca9) (w 0x19dc55e4ddd864e 0x37da6ffc0e3024e 0x13ec3d08df781c6 0x37a456d4e0f915e)) (q (w 0x383c6b74de98cae 0x38465c687629c1f 0x23e398808f1ba5 0x1f746adc1751ab5) (w 0x38445c684f50c1e 0x11a42238c9107fe 0x12fc24984a50872 0x11a46ad4e11915e))) (q (q (w 0x208c25284f50c1e 0x22bc2238e110eea 0x37366e68d1a9c23 0x384426184c10fce) (w 0x37a2708c8af0926 0x129470884f50f06 0x380c3374e13915e 0x1c4422a80e301aa)) (q (w 0xffc384850707b6 0x22bc24984391a36 0x13046e64e158c46 0x22bc2498e131c2a) (w 0xd626e6ce0f1c22 0x181c6e64e0f860e 0x12d425f8c909b9b 0x346c1ff88af0926))))) (q (q (q (q (w 0x12cc6ff8d6e9c23 0x346c1ff810d0926 0x21640ba89009bff 0x22bc7088dff0f92) (w 0x37fc3e4865918e6 0x11a42238e110fa6 0x22bc25284f50c1e 0x19646ee4e139b9a)) (q (w 0x385e2498c909c2b 0x13ec3d08df71add 0x18e03181269adf 0x1fea70bce17115d) (w 0x384c6cd4e198c16 0xa3c1154dcd9b9a 0x155c6e64e138512 0x386e0868da08aaf))) (q (q (w 0x1154265cd9f0995 0x2e7c70d8db09c3b 0x155e6e682a30aae 0x22c6d8c1330455) (w 0x387e193815b02b2 0x156c11d869b0339 0x17c4015862f0cd2 0x41c29282ab055e)) (q (w 0x388617880e50216 0x32441ff83111842 0x155c2938dcd0926 0x3872711c8af097e) (w 0x373421c8e2301ca 0x1fd270ec5570a4e 0x8e43eb808504f6 0x19f434a812f0286)))) (q (q (q (w 0x32d4157802b0cde 0x11dc0858107061e 0x10e422a8c9107fe 0x3a42ab85270926) (w 0x22bc70e84c11b9a 0x9ee0d48cee810b 0x155e1a583470455 0x6ec41782d71256)) (q (w 0x182c41b858310de 0xffc20284770206 0x153c617492b8f4e 0x37ec4958c90996b) (w 0x12fc24984390faa 0x22bc2618777096a 0x32e26e6c0850fd2 0x12d421c8e171c42))) (q (q (w 0x373418888af097e 0xf6c22a4cb99c22 0x24ac06787091b9b 0x124c21c813d1132) (w 0x21465c8843115e 0x25fc13d492b9bf6 0x14d42c1882f0396 0x182c33688370d4a)) (q (w 0x101408581070046 0x1154091812907fe 0x1ddc26080df1c2e 0xbc43df84391256) (w 0x1fa465c88430f4e 0x24ae45780851ade 0x22bc6b78cb90995 0x132e21c80e508aa)))))) (q (q (q (q (q (w 0x265c2fa857d192d 0x385c1ff84050996 0x1f54072845507b6 0x22bc21c8d6f1256) (w 0x1f52265c0850fd2 0x113c06f80e5144e 0x12946ff8e1b019e 0x21465c8843115e)) (q (w 0x181c3f340858996 0xf146cf84548997 0x1e82457c4391bee 0x11cc457853107f2) (w 0x21421c852d1092 0x25fe08688489257 0x179a513c6a51969 0xc944638e130b96))) (q (q (w 0x16c431c863b07ca 0x35be0d08cee9973 0x367e0e9809d00bd 0x3c00c80150035) (w 0x37a428f85231bef 0x32e63ae86571972 0x37fe3e48c0b1035 0x37c26586071b1d)) (q (w 0x181c3c14e1190d2 0x37bc18082b89c2f 0x11cc0268675019e 0x2ec21c84510052) (w 0xd6a6f7c84910d2 0x2146f7435b9512 0x1bea6f7c92b1c22 0x197423487630a36)))) (q (q (q (w 0x111c26186071c23 0x1f8270ec4a50c1e 0x4a401186031186 0x130425780df08aa) (w 0x11cc02687e71b1e 0x387430384c18872 0x2146f78daf1092 0x7643fd48c39256)) (q (w 0x2124081847310ea 0x21421c88c30f82 0x186c24e48758122 0x19bc34a812b1af2) (w 0x114455480df01c6 0x10e4239804d08a6 0x3842461c849020e 0x111c46184a50986))) (q (q (w 0x28b46c748c38c1e 0x230c21c87e70982 0x13064248dfb0fba 0x21d4260860705c5) (w 0x25fc49580850c1e 0x35e46e844c1810a 0x12be2578439070e 0x207243ac3111c41)) (q (w 0x363e1c588c38c16 0x10e44bf87dd08e6 0xaa2495c92b010a 0x13026e8c30d032a) (w 0x1bec3b14def81ca 0x146c32c860f08d2 0x13422387e7095e 0x114c252847310ea))))) (q (q (q (q (w 0x181c42481070872 0x214260892b1bde 0x139c5ce8e14895f 0x2144bf84ae8983) (w 0x1bee6d38450895f 0x130632c851b0981 0x374a43ac0151bc9 0x12dc3bb492b802a)) (q (w 0x14b445787a0973b 0x182c1c58836915f 0x11cc4bf87e91ba7 0x21625780850872) (w 0x732257c1890add 0x324c51d897f84b2 0x37be1b783b09bcb 0x32dc1e283f90779))) (q (q (w 0x13f407185311486 0x38561e286c89c23 0x8aa70ec1d71b95 0x155c44e42ff85fe) (w 0xcac711c8c71c43 0x389e03082089c4b 0x35c6df86791b25 0x16442f140d781ce)) (q (w 0x732073c7cb10da 0x32c4166857b04ba 0x1aac56e4d93867a 0x9740278dbf839a) (w 0x11dc65882cd0af6 0xdbc67a4e298872 0x15ec12e8dbe99eb 0xcf432989590802)))) (q (q (q (w 0x10e4239804d05e2 0x1ce26dfc0851092 0x363a715c1150232 0x388a6c7c08509fa) (w 0x5f4603894f1c56 0x14d44614e2d8f22 0x1b246c786ab08ee 0x37ec6ff8e2d1046)) (q (w 0x13f404882f10872 0x1a946c948c3810a 0xb34071804f0cda 0x43470d8d1b147a) (w 0xbc446187dd067a 0x19e2461c08509fa 0x36746c7c0d501c6 0x10e423b86c9071a))) (q (q (w 0x198c4544d93810a 0x5404748a9865a 0xed403987450856 0xf4c1eb81350262) (w 0x11442a2815902b6 0x5d4273832d077a 0x26e406a8d8f1af2 0x140c28084f50872)) (q (w 0x11a4245838d010a 0x1f9c6d084470c1e 0x1dba047c43908ee 0x182c6cec8351132) (w 0x20b444c876c9bff 0x38b6117835e9c37 0x2aec0cd8e2f846e 0x19a422883bd0d36))))))) (q (q (q (q (q (q (w 0xe346bc8e1b1b1e 0x10e406a80e301be 0x302c281850105e2 0x368404880851bf6) (w 0x10e423b8d93011e 0x33d422a408f9186 0x10e43648d8f1b27 0x41c04285030a02)) (q (w 0x37543f34e318216 0x42c7188d9301be 0x140c2808439020e 0x375604788c3010a) (w 0x23c04280e31c29 0xafc099887e9c63 0x5d4135893b02b2 0xdd46058de30eda))) (q (q (w 0x11544d984a51c2a 0x13d421c8e3110d2 0x23c08188c3010a 0x21fe0488dd51bf6) (w 0x17e41ac82ed0d65 0x153c352864b0c8a 0x386c6ce853510de 0x11c4178843901be)) (q (w 0x42c6c981071bf6 0x302c305887f020e 0x24421c808f1baa 0x23e04285030a02) (w 0xcf428182f11c51 0x23c048c10d010a 0xbb61eb83ac811f 0x3684083810b19e9)))) (q (q (q (w 0x33c22a85030a02 0x23e04780850872 0xe3423b80450761 0x33bc0d085568a6b) (w 0xf5c1da4645918e 0xef407183c487af 0x114430c87cf095a 0x214424843908aa)) (q (w 0x1d8c45487e690ff 0x11540678dff0fba 0x106c6de854c9153 0x1f9c0908175076a) (w 0x22a46fd87dd0ec6 0x111c30784690916 0x10e422884a508aa 0x114405d8d8710fe))) (q (q (w 0xe2c457804d08aa 0x10e467584731092 0x1bc4636487f810a 0xdb46bc83c51a92) (w 0xe2c43f810706de 0x10e4239804d158a 0x36fc042808f1092 0x36dc3e9408f811e)) (q (w 0x122c6c785470d92 0x14d406b876102ea 0x13d43078469088e 0x13f43e485030a02) (w 0x11442528455011e 0x11da06bc439010a 0xd9c1de8e19078a 0x140c06b843906de))))) (q (q (q (q (w 0x23c04287c10a02 0x1f0470c847281af 0x23e06b8439011e 0x23e04780911b7d) (w 0x2460478439171d 0xd5a06bc5d30b09 0x152229ac64f19e6 0x1bc633186c98852)) (q (w 0x21fe2ab890f0455 0x67409782390285 0x265c157829b0532 0x113c04782f1061e) (w 0xef435086c70d2e 0x214281850107b6 0x50e384836d06de 0x50a11cca7f06ad))) (q (q (w 0x13f4281850107b6 0x8ec2d34143810a 0xc4431782af0ab6 0x1b9c393808f089e) (w 0x140428186190f9e 0x23c0f28091010a 0x50c04840858872 0x23c21c81e5010a)) (q (w 0x50e3058798810b 0x10e4239844f18e9 0x194a042c091010a 0xc041554091938a) (w 0x21421c81e485e3 0x8dc0ce4085811e 0x79615682ab011f 0x6143bf892d0f3d)))) (q (q (q (w 0x46408a87f69153 0x230e30087d0915f 0x37c3b9490f810a 0x26ce3008820925b) (w 0x1dda5c7c6071081 0x388449d4c6d81be 0x225c45782b9129e 0x21406788979152)) (q (w 0x230c3008085125a 0x384423948a9810a 0x225a461c4391092 0x24ec6b74897810a) (w 0x22bc16b834b0aae 0x3bc07a87f703ae 0x225e042879f112e 0x20fc15c894f1c45))) (q (q (w 0x5f43cf88af137e 0x5f604287730872 0xc940e88e13187d 0x1e7c4578a09118e) (w 0x30fe04289c3107e 0x32c2ab889d05fd 0x282467780ff0342 0x1e7c2238c3f1c4a)) (q (w 0x2143b989c3107e 0x2e3c454889702fa 0x3fe4878601010a 0x5f62ca82890061) (w 0x3fc16e82d90fa1 0x276c41940ff810a 0x21421c858d05ff 0x22a60398754912f)))))) (q (q (q (q (q (w 0xada487c4fd1091 0x13543f64c3f941e 0x151c653842918eb 0x283c1054ceb8a96) (w 0x24ec144836d112e 0x6ec61f80850f3e 0x43416482cd0bea 0x2143f2833d06da)) (q (w 0x283e086890e912f 0x1dca44bc0ff112d 0x21444b89c39386 0x30fe32e8cea912f) (w 0x111c0ba851b0916 0x2144208d4988d2 0x304e609822a9adf 0x1fb244bc8971add))) (q (q (w 0x153428b850d09ca 0x5e432e8435187e 0x2e345a085329adf 0xfc44104b41821a) (w 0x26fa44bc897010a 0x35e63b98439125a 0x1dcc6c3c4c31559 0x153244bc897010a)) (q (w 0x1fb26c9c663086a 0x344c41f4d9d8a32 0x1bc26dfc8211b43 0x26a43b94dd58a32) (w 0x36fe0428dbf1353 0x179a6fdc0850fca 0x231c31b82890b9a 0x384649684529bff)))) (q (q (q (w 0x1dca70ac51f0fd9 0x386625284b7111e 0xcb460984f51bcd 0x2b4c70c8e110a5a) (w 0x38463cf84390cae 0x37ec086890f1082 0x225c042883f0fca 0x15c17f489781fe)) (q (w 0xc8c19482890416 0x164460d879f1276 0x20ac21c8d790352 0xf641d64c1b810a) (w 0x1f940868c1a9bf7 0x306e44b80ff010a 0xada535c07914d5 0x16442b64e19865a))) (q (q (w 0x38644d44e1b8b56 0x20fc41581a90fca 0x3fc44b8c1b010a 0x26a63018832912f) (w 0x306e2ca86650c2d 0xeb2609c93b1825 0x4344ed4e198716 0x388e3ef88271c43)) (q (w 0xaec0678d730872 0x389644b80ff0bfa 0x32fa714cd8f0779 0x24ec1288e319c06) (w 0x43421c82cd0572 0x2df65be87e09c67 0x38c3b7833d1c65 0x115406780df01aa))))) (q (q (q (q (w 0x2df408689df19ae 0x17f40c481850872 0x389407f81e906da 0x10e42fe8e23112e) (w 0x185a5bec89701fe 0x2282711c5950cbe 0xf462848a181be 0xaec628c56f0ada)) (q (w 0x38ce2c981a91c4b 0x225e44b844716fa 0x341a5bec33f108d 0x10c33a4d07984a) (w 0xa345354e358e72 0x38de33b812694d7 0xb3271cc4b508a5 0x6e271dc10d067a))) (q (q (w 0x276c3e64e3d8012 0x135427280189c7f 0x390e2fe87cc9c83 0x17f408684391c7d) (w 0x2143e880ff0f82 0x386244bc8971c7f 0x122c1b68aad1782 0x35e40ba8469088e)) (q (w 0x214086884909ea 0x22846d087729783 0x1f945e08da186da 0x225c16f808501fe) (w 0xe7c02d80589783 0x10bc3f68585026a 0x1660ba84290baa 0x15142eac4a511fd)))) (q (q (q (w 0x33ac71d81bb00b2 0xdb4450877302ea 0x10e423484470916 0x214086884909ea) (w 0x1f945e088330b1a 0x225c16f808501fe 0x225c16f88211056 0x35244104849810a)) (q (w 0xb7c0428d791082 0xb7c410882b1b42 0x212644b8849010a 0x20ac42484b51559) (w 0x2286042889705be 0x21044508e11107d 0x1f940868849121e 0x3fc042889705be))) (q (q (w 0x33f402c88329093 0x5d43378c730a8a 0x140c71d8da70376 0x12946bc810d0872) (w 0x21407180d509ea 0x16622384690916 0x111c02c8d5b1081 0x12940428d7908d2)) (q (w 0x208416f859109ea 0x1f9442c808505be 0x1d5202cc08505be 0x11a42458d6f10ba) (w 0x21042348a449143 0x111c2528059133e 0xb7c41087e51af2 0x18644824059810a)))))))) (q (q (q (q (q (q (q (w 0x5d461f8841148b 0x122c6bc81a90b22 0x208427a844708d2 0x16602c82df010a) (w 0x1644cf88a11081 0x1f946bc810d088e 0x16604282df1042 0x13ec2288e0319e9)) (q (w 0x228606a84390a5a 0x16425a8b871c72 0x21416f87e50872 0x14b427b88a080b3) (w 0x2f0606788589143 0x12dc3b9832d057a 0x22840914c3f8352 0x36fc042810d187e))) (q (q (w 0x1f944248059107e 0x21444b80ff05be 0x3fe0bc8ba480b3 0x2f2202cc0591c7d) (w 0x10a46ff484989ce 0x20cc2c48c50912f 0x139463a48a18716 0x143428b87ec987f)) (q (w 0x33ae2918e1498eb 0x372267ec2df1c65 0xeca6a4c4d51c82 0x1cc3a14d5b80e6) (w 0x134c2718dde9adf 0x3686281899e9af3 0x8e26dfc31111d9 0x19c0924239867e)))) (q (q (q (w 0x39402c4dc98216 0x38462dc85849bff 0x149270ac3c50779 0x11cc085850319ea) (w 0x10e41c589db18c2 0x386430588329c33 0x19c425683111082 0x1974042883f00b2)) (q (w 0x38ce18888509c33 0x43c6f64e3b80b2 0xc4419e8bcd0222 0x38ec3f24ded852e) (w 0x21441f8e19010a 0x15bc1b284549c33 0x38663328e189c77 0x21441f89351041))) (q (q (w 0x34d271fce1900b2 0x180471f4d35866e 0x391660787e69c7f 0x2e7c1554e479c7e) (w 0x386415187dd052e 0x24d471f80590622 0x46438f4b9f80b2 0x2e7c7234e19822a)) (q (w 0x12b43474b9f80b2 0x156422a4e3f897e 0x301660285a68ab3 0x31a4287842f0fd9) (w 0x5d4245854d0a8e 0x19c425284c30ee6 0x2e7c23484471042 0x24d402c8085107e))))) (q (q (q (q (w 0x19c6042883f00b2 0x19c25cfc42f0a99 0x6241574e478c02 0x23b46f687df1c76) (w 0x16540f484390622 0x391c02c867101ca 0x37b471987e89bdb 0x19c26f6c0591c8e)) (q (w 0x39126f6cded0bf6 0x19c402c8ded0c02 0x37b628d8bc88ce3 0x33c271dc13502ad) (w 0xe147084e458d4e 0xa34143822a9c23 0x391e33a87b8850f 0x15aa724c9ab00b1))) (q (q (w 0x16442d5845506ca 0x392441580e50872 0x3926042867100b2 0x392e26984e30fd9) (w 0x373a207c40f0fd9 0xc040ad4dcf866e 0x393e01082ae9c9b 0x19c2728c4fd171d)) (q (w 0xeca729ce490cbe 0x4bc0a24e55884a 0x5162d58bea825f 0x10e430089ab0fbe) (w 0x39246ff8e5300b2 0x19c602c8c0f0ce2 0x24aa5f5c1070245 0x386a6ffc51f0a46)))) (q (q (q (w 0x63c42b4e53830a 0x36ce6d9847290af 0x395e2a781910abd 0x39663e68e210f81) (w 0x1e1a18cc3190fd5 0x6ca3c3c2af18be 0x2741154c5f848e 0x39760d48e1a9cb7)) (q (w 0x397e2e185c514d1 0x178a730c3490455 0x26f2731c5b30482 0x254c11549bd8516) (w 0x13f45fe863c9ccb 0x39a62e685e09ccf 0x16ac615cc2b13b1 0x18fa735c58f0cbe))) (q (q (w 0x6ec7084e6d89b6 0x193419c89c49c23 0xd246f54e6f8ca2 0x39c627388849bd7) (w 0x18044d58c0f0fbd 0x18042fe8e589ce7 0x276272cc4391ce6 0x39ac72c4e738cbe)) (q (w 0x16ac2c38c2a9cb3 0x26ac4ec882a9857 0x10e472884729cd7 0x30ac419838b1042) (w 0x39643e889ab1056 0x30ac42887e49857 0x39643e88e6b0602 0xdfc277863e9857)))))) (q (q (q (q (q (w 0x15ac2b6832f007e 0x16ac2238587184e 0x39ae4228832984f 0x13f45cc8773184e) (w 0x208461586571082 0x1f444d5882b0872 0x139c4384b999cb2 0x2e6433189ab1056)) (q (w 0x15b2613ce590fa2 0x10e45ef4c2b8b0e 0x198c4d5882b10e2 0x309c3e8877301d2) (w 0x15324d5ce591732 0x107c2984b9982ea 0x309e33a8df497bf 0x399272cc2510d1d))) (q (q (w 0x16d631f85b50aae 0x376a732c6e70f71 0xa643474e758a3e 0x39e630387e09cef) (w 0xaa273dc2fb0661 0xe452a4e7d8316 0x34be2418d2e94ab 0x35d263cc66318f1)) (q (w 0x5d468f4d7582ee 0x2b0611a8ac09a3f 0x311a260c1750981 0x171c64f4c478b1e) (w 0x236e0e388da993f 0x225a002c0051bc9 0xcb447148978cc6 0x15945c8838091c7)))) (q (q (q (w 0x122422f83eb0c2e 0x379633084df0c72 0x327a535c17314d5 0xc9c2da426d84da) (w 0x327e1a48ace8b6b 0x1f7273fc795069e 0x61c4634e818c02 0x311c48e83b09d07)) (q (w 0x18042fe87e10716 0x3a1660e8077088e 0x3a14743c6010f55 0x1cc0944e8590b2) (w 0x3a163388e849d13 0x37726cec50f1b39 0x39244d54e8b9bce 0x22844694e499d0a))) (q (q (w 0x35cc41581a91816 0x3a144208439088e 0x208448587bb1c92 0x1eea450ce850fca) (w 0x392a746ce851216 0x1e7c13d8dab112e 0x39246b9882b1d1a 0x225e4508e850fca)) (q (w 0x22862ab89e110fd 0x231a44bc859112d 0x10bc1f485e10b8e 0x30ac2b581b106fe) (w 0xfa62d586630b0e 0x39aa4f0c51b1bd1 0x3a1444b84390c06 0x35cc705882a9c97))))) (q (q (q (q (w 0x195c3cf8e4b09ea 0x225e7428e49112e 0x1fa20c7c18f0559 0x1dda6b9c10d1cce) (w 0x382e06f8763141e 0x49a724c1c30599 0x276c41b407180e2 0x197c2fe8d73121e)) (q (w 0x1804705832d0872 0x17f44ed881c921f 0x243c3ee810d0872 0x243e44b89ab0c02) (w 0x1b2a556c4a51559 0xd6413c827d1b2e 0x230c44b4d7386ba 0x243c410884109fa))) (q (q (w 0x243e06f875c9187 0x2822705c5fb1185 0x2b4c30381b505ca 0x26ac496832d057a) (w 0x382c4618897019e 0x26ac44b892d0302 0x26e2461ce0b1186 0x26ac6bf8e0b8c02)) (q (w 0x392e44b80cf1186 0x1dba733c0df0ebd 0x17f406f810d1c92 0x392c636833d1cce) (w 0x230c44b80cf1afe 0x237c7054e499356 0x392e21585489c17 0x4344ed83e90edd)))) (q (q (q (w 0x243c21c844701be 0x230c44b8e0b11be 0x17a21f4ce491356 0xfa246fcc3d04ca) (w 0x36742a443e98bf6 0x223c3e849ab82ea 0x225c49680e509ce 0x230c33183e91186)) (q (w 0x231c15c43e98ce2 0x225e04283e8911f 0x1e22461cc291855 0x198c72985ab09ce) (w 0x382e08c87229853 0x18f25a0c4391681 0x180c3d34e49918e 0x1d6c67f8ce29ca7))) (q (q (w 0x33a23adc2230b8e 0x246a671c2170606 0x6443c34ce99ace 0x39ae14d82ac8f0f) (w 0xbdc15781990fad 0x3a3608584749d0b 0x2fda747c7b906b1 0x3a462c385ab1186)) (q (w 0x3a4e26b84e910e9 0x17a274ac0f11125 0x180c4054e978b8e 0x2b8c3dc835c9d33) (w 0x1fc63f886389d37 0x2de474ec43f11a5 0x3a7e036841d0752 0x4c3ae84ed0e39))))))) (q (q (q (q (q (q (w 0x2b8a3aec017001a 0x242c3d54ea18606 0x195c4124ea38c16 0x1ea2753c6631d4b) (w 0x3dc0ad4ea99216 0x26c0b74eab810e 0x5bc20680b49d5b 0x92c0dc4eaf8136)) (q (w 0x8aa018c20b0062 0x1b435e424b84ca 0x135c2748df684cb 0x1dda6fbc4ed0d7b) (w 0x1294276876b18d6 0x137c27387669d63 0xa4c21a8e969d67 0x1ad275ac6631bba))) (q (q (w 0x21f275bc3050626 0x21f60cc8aa706e2 0x24aa75cc3e30701 0x3754149850f18f2) (w 0x3a243a281771bae 0x375e44b87d909be 0x375a75dc0230ac1 0x32dc74f4dd78b1a)) (q (w 0x3af609484fd0a62 0x3af475fc6030fd1 0x3a8c3058dd70fba 0x3a8e03c8d949baf) (w 0x34b275ec2990555 0x43465885b91a1a 0x375a402c10d100a 0xbac3b84d0d90b2)))) (q (q (q (w 0x1fcc12c8677046e 0x97c67d82cb1912 0x1cea6ebc10d052e 0x3c44c04ec181e2) (w 0x3b0e2158c109303 0xaba762c6031081 0x3772716c30d1c5a 0x37743b14ec789da)) (q (w 0x3b260c381d903aa 0x174c1068cff0b09 0x16342a486f10bb6 0x3b3630587629d97) (w 0x1bc47658e3d073d 0x35e2c6854901ae 0x1f7271ec60b0fbd 0x182c4954ecb8c16))) (q (q (w 0x5d46ea80d70a1e 0x18e42d8863d065e 0x3b34614846909be 0x343406e84df1d92) (w 0x5dc5d240d79d96 0x30a630587aa865f 0x38f461481910fdd 0x18f431c83010b3a)) (q (w 0x1fbe26f8e9109be 0x7e2614c60b0fc9 0x641b041e383c6 0xdf41bc83d1002a) (w 0x2c2e585846483f3 0x1fbc7654bb5976a 0x182c3ec40d781ae 0x35e44b80d70fdf))))) (q (q (q (q (w 0x3b242d582890061 0xb8c27687891bba 0x182c2c687830ec6 0x1db2018cd0d01ba) (w 0xd942ce85ab0f5a 0x3ac424684670c72 0x149c32184690ebe 0x16ac3d687de8f13)) (q (w 0x119c31c83650b3a 0x13b430587ab091a 0x1e2629384690f12 0x1e223d6c48d08c1) (w 0x343406e80cf0062 0xc644b87ef01ae 0xed41d983690aa1 0x20e42008aa281af))) (q (q (w 0x10622a8c47902f6 0x6446be4789870a 0x2a8e24688928fdf 0x1dac44b87ff08d2) (w 0x343406e80cf0cc6 0x149c55140318062 0x228c19f8cc89c7b 0x10745bc843f195e)) (q (w 0x13f42988cb71d23 0x3a42764c0d301c2 0x3b240184e9189fa 0x19b46c440319a1a) (w 0x27ae08189ea9b13 0x1f02764c3d50761 0x3442018c0310c16 0x42c59e4d118216)))) (q (q (q (w 0x11d4130884c9d9b 0x25120bdc55102f6 0x434458455189da 0xcf42c688049163) (w 0x1cb46b386ac9d9f 0x6f43e585bf00ee 0x32c42818587053a 0x218440282c9059a)) (q (w 0x2f8c19e8ecf0f52 0xc6018810d0aea 0x30ec2358e310599 0x14c2718c10d1a5a) (w 0x34c27e86d11d22 0x17f40184ed181c2 0x3aac4c08e348063 0x26060b983011bea))) (q (q (w 0xd6471ac33915c5 0x181c3d34eab86be 0x3b5650183b09da7 0x3ad276bc6030eed) (w 0x1cc3df87590b1a 0x49a75ac7a700ee 0x182c3f48ed9821a 0x37476b84ed1d6a)) (q (w 0x3ad630180311a1a 0xc475a86031049 0x3ad601888971d32 0x149c06e8aa30eed) (w 0x11a468680cf1d6a 0x2af2551c0310c06 0x2a8c74c4d0d87f2 0x2a8e2fe8031112e)))))) (q (q (q (q (q (w 0x377a75ac5fb1015 0x180c3ea4ed789d2 0xc655180311db7 0x2ba551c4d71dad) (w 0x3b5e1c080390066 0x140476ec43f08e9 0x345e2208d169dbf 0x2ae270fc1731c3d)) (q (w 0x2ae665b85311482 0x3b861a181bd11b9 0x3a12771c097015d 0x4445334ee5861e) (w 0x1f0c0678a0294cf 0x26941574ee78f0e 0x1adc56e49a58f86 0x3ba626b845e95bb))) (q (q (w 0x3bae14b81c30595 0x230e2d585871185 0x48c06e810b0631 0x434775431981ba) (w 0x3bbe2f982d49ddb 0x3abc0b384a102dd 0x70c4f944a18132 0xd261a48bb09d5f)) (q (w 0x18e45c88b4908bd 0x395c4e4858a9de3 0x37409449c9852e 0x1f7c632882e9caf) (w 0x30b422c856a98cb 0x18547784ef38b56 0x3bd630187e09de3 0x101c7734ef78c0e)))) (q (q (q (w 0x37266e487d69df3 0x137c20384df1dcd 0x321448688f89dcf 0x1ea42cb87cd0ff6) (w 0x3b9c3ca490d8f96 0xbf42a883309df7 0x137c3df850d17b6 0x1f7c77688269dfb)) (q (w 0x20bc30386031ddb 0x3bf62d98efd1dce 0x3bfe4678ee710e9 0x180c32a859711bd) (w 0x10a426f85170b92 0x20bc77387be91bf 0x16c477e8eff11be 0x3bf626f863891bf))) (q (q (w 0x3bf446f8efb0ef5 0x3bee301881c91bf 0x206c30387dd1d5e 0x148c6f34efd8f66) (w 0x179c216874c9dff 0x1efa780c2770506 0x3c0e26f877b13c2 0x3c0a782c4df13c1)) (q (w 0x2782781c10d12ee 0x3c0c26f86070f06 0x374e6e989169e0f 0x1a3426f846506ca) (w 0x3c0c78387bf0fd2 0x3c2658c82d69e0f 0x1582785c10d12ed 0x3c22786c19306e2))))) (q (q (q (q (w 0x3c263cf8557115e 0x1eb2787c43f1089 0x4342348123019e 0x1f723d6c6070fba) (w 0x1f2430380dd10b2 0x6245558efa9e23 0x231c31d859d057a 0x43409180cf1dfe)) (q (w 0x3bee3c886070fba 0x3c4e26b84e919b1 0x372278ac0dd0fe5 0x3726157819510fa) (w 0x8aa5dac7471769 0x14345ed82fd1bce 0x172c44886549e2f 0x14345ed82fd0456))) (q (q (w 0x38433b86749123 0x3c5c4424f1981a6 0x24aa78bc4df0fe2 0x3c5e59a8f170c0e) (w 0x143c25182fd172d 0x137c0a9863d0b66 0x16e46428836972f 0x3c6e63c85e70b1a)) (q (w 0x29a478ec5b102a5 0x2e5e26f8f17172e 0x17d42a78cbf0595 0x19dc23283650aba) (w 0x49c06780db01a2 0x4a278bc10d0246 0x119406782b51c4e 0x33dc16c81d10702)))) (q (q (q (w 0x18f42ce8f170fd2 0x137c0f483c302a6 0x28c43bb828904a2 0x10bc78d42b5905e) (w 0x20bc15a8a690b62 0x137c72482891e0a 0xe8c4eb8464856b 0x9bc73d841902a2)) (q (w 0x180c32a86f1187a 0x22142e487f10a2e 0x9be21483bf09be 0xcec19b8f190d69) (w 0x33ec6e88123024e 0x3a224ebc297021a 0x1ddc3ac8c3d81ba 0x1464378817502ee))) (q (q (w 0x137c234826f0faa 0xcc40ba86f084df 0x89c3d388850a2e 0x9be26f826f043e) (w 0xf1468784991071 0x1cb439a872f0d8a 0x21bc1b883690b82 0x153c1c5855d18c2)) (q (w 0x16344f0882f106e 0x17342f385e90b3a 0xfdc72482510512 0xe8c20c4e278852) (w 0x195430186f102c6 0x4c3d385c90a2e 0x137c234826f1c4e 0x16cc19841638852))))))))) (q (q (q (q (q (q (q (q (w 0x128c0a9863d05fa 0x4344b9426f89be 0xcc21d1c1c30663 0x244a4b9c1c30716) (w 0x43469689b7066a 0x379426f8ef09c4f 0x2f3e2148bce9e0b 0x2c625dac4df176a)) (q (w 0x137c4384b1989be 0x3c6e26f863c9e33 0x2aac1b48d3d1509 0x153c0c887a50b16) (w 0x3c86070887c9e3f 0x36ca791c2930421 0x271e0e1838b138e 0x43471384f508f1))) (q (q (w 0x23160e188c49b67 0x167431b8a030ab9 0x3a4c73d8bdc8c6f 0x18dc31c85e109da) (w 0xc0473187f3019e 0x3bfc73046378546 0x16cc7498bdd9762 0x16e431b863b0c7a)) (q (w 0x153c4e4877b190a 0x2dc419a8c488b67 0xe2c0e18d051b6a 0x183c2cb85b30f6a) (w 0x2ac42e045b38aea 0x3214422872d037e 0x2f4014866d13e6 0xc042c582af0bee)))) (q (q (q (w 0x1e94555859d0c76 0x153c32181911aa6 0x272630387aa8c6f 0x147c46746378c6e) (w 0x389e30387de9893 0x1dba2d9c5b30c6e 0xc04187863d09da 0x18de30187b70b16)) (q (w 0x18dc730c603104d 0x361433a4637852e 0xa6414d802915c6 0x162c3e182af0bee) (w 0x18dc77b4e638322 0x13dc78745b38b66 0xd4c2e0872d0d8a 0x27cc64281c7169a))) (q (q (w 0x379c64f46378a9e 0x190c31b4e7b8caa 0x39d62918e748c6f 0x135c56783491bb5) (w 0x1f3473a8de91bce 0xd263018b350f32 0x147c6f446378c6e 0x39fc5d888cf09ae)) (q (w 0x2cd431b87950f96 0x2b3e30387c08c6f 0x37fe3038dff1cf5 0x37fc73ac5b91909) (w 0x2cd45678e171bff 0xd242d98efd0c6e 0x3bf431b8e270b66 0xb1442643498b66))))) (q (q (q (q (w 0x26345b889d3108a 0x1ecc23485b38f7e 0x16ec78f4637918a 0x211464285f7087e) (w 0xc3c4af87769c4f 0xa5c3df858b0602 0x100412e8adc92bf 0x2b14426865311a6)) (q (w 0x257c27e833d11d6 0x18de14b86371ba2 0x16742f0841b11f1 0xe2c6428aab0b72) (w 0x335273dc7bf0322 0x1a142fb8e7f9ba2 0x274c42285bd1def 0x3bf656289f3190a))) (q (q (w 0x1fd61878e630fe9 0x39ec27e8e271df9 0x183c31185750b2e 0xa8c01888369cf7) (w 0xc43db4f0f9cf6 0x1dc7684f1f8546 0x1fd43b784ed0f0e 0x1fd612e868e8f0f)) (q (w 0x3c7c15180310f0d 0xd2431b8e7b1e1e 0x192c73183568c6f 0x1dac7138c85061e) (w 0x209401884ed103a 0x188c31b87b31df2 0xb5a31bc2a30692 0x40c426833505ce)))) (q (q (q (w 0x274c42287df0376 0xa8c30789c716e2 0x209a3c3c7b509fa 0x206c41787870062) (w 0x18de1a482a30c6e 0xb610e828b0059 0x17b412e8f0d1991 0x345c426865312b2)) (q (w 0x1e1e27e833d1102 0x2d1a4e3c7a90faa 0x256455c884504ba 0xcf4088884d0ca6) (w 0x1efc4c6875f10c2 0x94475b411188d2 0x12ac3738e4919ba 0x14b465b841d094a))) (q (q (w 0x3adc66e484d8a62 0x108425d853290c3 0x2d1e13c835c8977 0x1b9c430ca2110c1) (w 0x213427d84f70976 0x4443c387a70eee 0x2c72088c9c71462 0x246a3c3ca410dce)) (q (w 0x10fc30f884d908a 0x1846b38af3138f 0x9441458099016a 0x1e1c3b081731bba) (w 0x107421284a50e86 0x14c42968cb70836 0x1f5427e8ac50efe 0xe944ce4a218f52)))))) (q (q (q (q (q (w 0x2b0411785630abe 0x9443478eb706be 0x107425286e71c92 0x290425d85310a5a) (w 0x1efc4c6875f158a 0x267623486230ef6 0x170464281df106d 0x1cb472482510516)) (q (w 0x129425586c50eb2 0x14c4296841d084a 0xf120efc4bb0f4e 0x1dc485812701b6) (w 0x77c27d84f7077a 0x26743bb87e90976 0x745a441df9462 0x33c52984670c72))) (q (q (w 0x242c093810b020e 0x12943c3848d00ee 0x32dc298852d083a 0x13f4307889708d2) (w 0x26740ef84fd158a 0x18dc0888a211462 0x1bc6b341118692 0x77e03a8bfe80df)) (q (w 0x42c6b3884b1d35 0x1ecc03b890b024e 0x267619c8af08f0f 0x28c43b587878f0e) (w 0xd2408887c9104a 0x3adc1af41118c6e 0x392457182511443 0x290420e84a50dce)))) (q (q (q (w 0x2b1465b85310a5a 0x20bc51884fd0eda 0x206c3ca87b50f96 0x4461a486370222) (w 0xd265d88eff193d 0x1cb450e8afd0b81 0x2b041528aaa8c6f 0x37a2152c35f1d0a)) (q (w 0x2bf63ca83491892 0x4fe4258beb027d 0x4fa510cae31441 0x4fe5628a211a22) (w 0xce432581eb0ff1 0x7ae2a7835f06b2 0x2aac23881ed13e1 0x212c2ce81230252))) (q (q (w 0x7ac1808eb70c82 0x4fc28085031aa6 0x288619f8b4683d7 0x179a58ec38b122d) (w 0x2d1e1af82771896 0x1efc74987531761 0x181c6da892a9693 0x24ae5348ddb0716)) (q (w 0x24ac2e483190eed 0x9e420d85e70b72 0xc041af853304ee 0x16ac18088c31692) (w 0xa8c27484d709da 0x16ac31d8871094a 0x24ae43884a518d6 0xd6413b833517e9))))) (q (q (q (q (w 0x1f546ef85c906be 0x2d1a5a4c3010b56 0x231c2e58359107a 0xc042d58a6907a2) (w 0x17243d388c68b97 0x240c2f3483d8b9a 0x172c41e835f04ee 0x135c25285ab1692)) (q (w 0x21c4495830109d2 0x21c42528c6b13b2 0x1e441a445cb8222 0x207419a8d048693) (w 0xd243e488c31762 0x18ec78986070fba 0x1ecc08885ab17f2 0xa2c11543498b96))) (q (q (w 0x1734780835e907b 0x2d1e43881109257 0x1dac1808a210631 0x231a18cc7b30f92) (w 0x13b478983191256 0x4442d58301168e 0xd2441287b30f22 0x44608889d90b96)) (q (w 0x1b9a18ccb230efd 0x32dc3dc8797138e 0xd7c13e83590a62 0x1e5c373434989fa) (w 0x1ee42988cb71482 0x13f41af835904fa 0x3a7c0968b788b97 0x290465b85310f2e)))) (q (q (q (w 0x195c3df898d1257 0x149c08889c788d2 0x187c186884c9647 0xe942b1484d887e) (w 0x1b2c11b823d074b 0x14c43cb8ac5109a 0x10fc46988a3067e 0x3846644b478f6a)) (q (w 0xe925a4c1071d0a 0xcb407c82bd0312 0xd7c5608b490f52 0x32bc562875f168e) (w 0x234c02688a3067e 0x1e5c661843f08ea 0x31ac5918cb70a62 0x263431188970f7e))) (q (q (w 0x11a429381110cae 0x330426643a58f6a 0xf12560cabb099b 0x19455e4b2380d6) (w 0x2d1e1e28123024e 0x25f2096c06b0259 0x2a3c2b14b4980d6 0x2a3e1b881930d02)) (q (w 0x1e5c2984bf596f2 0x21141d48ce88f2f 0x10745a383bc97ff 0x14b429884ab025a) (w 0xf144bb4b47996e 0x2640164c49877a 0x4b425d8c48805b 0x2d1c27d84f71897))))))) (q (q (q (q (q (q (w 0x2fd25a3c3a50c46 0x1fa25fac3a50c46 0x330641b8c9f8c16 0x434239884517fe) (w 0x10fc296849708ea 0x44432b8bf50a62 0x2fd658b83a50a4e 0x13b407c832d149d)) (q (w 0x2fd665b8bf4949f 0x1f52547ca8f1891 0x2ffe0c4819115d2 0x14cc1ec83d50ac5) (w 0x1ddc5478bff1582 0x2fd427e84fb09ee 0x44444b86230cae 0x2a3e5a383a50a4e))) (q (q (w 0xc4c5108a4115e5 0x172e27e85cb0f2e 0x246a3cbc4fd0f2d 0x3a444228d8b04fa) (w 0x41c29887971216 0xd22560c4fd08ea 0xd2627e8797109a 0x5cc0c481df0e9d)) (q (w 0x3e41968a4f057a 0x14b426683490f96 0x1e5c27e88970c46 0x195c41785cb0eda) (w 0x2a3c1d285270222 0xc4c13e835e8693 0x172e0438380874b 0x20bc27e8cb70691)))) (q (q (q (w 0x2a3c29381110cae 0x21361ef85328693 0x2a3e32682610b7d 0xec25a3c6690da5) (w 0x11e2204c38b0812 0x21141c585f31be2 0x13dc255852c97eb 0x10740968b7897ff)) (q (w 0x32dc2988bff138e 0x271a5bcc5270222 0x2de427d8bff1896 0x16124e3c5270222) (w 0x1c5c3db858703c2 0x11a424687e3108a 0x40c1c289910a4e 0x32bc23a84730b72))) (q (q (w 0x22c466187ab087e 0x1d7c32b87bf0f2e 0x44430788970c46 0x78625283490a4e) (w 0x225c311841d0999 0x33021a4ccb70a62 0x43465b88451582 0xd2421f849708ea)) (q (w 0x4440f086570a5a 0x14b465b89c70a4e 0x195c4c641e18a62 0x784293811108d2) (w 0x11c458284668693 0x1dc4858127019e 0x149c3078469091a 0x13f432b877709da))))) (q (q (q (q (w 0x4444e381e10692 0x10841de41e18a4e 0x1a943808c6e8693 0x1c064228bf5087e) (w 0x10fc3538d090dd5 0x271e4228bf50bde 0x2302540ca811d6d 0x9745ad410f821e)) (q (w 0x230664289f30d8a 0xc042998c3306bd 0x195c560c9d9094a 0xdda582c5ab17f2) (w 0x2d6e1d983ad0046 0x33c25bcc5911609 0xeb41ed8b5b0daa 0x16644604c338a66))) (q (q (w 0xc3c1ac45998716 0x312e1c58db29893 0x19e2660c10d1725 0x11e2664c0e101a6) (w 0x33c4674c5310752 0x7c068866f0976 0x39ee32b8e8a9c4f 0x14b423a843f18dd)) (q (w 0x17044db4c6f8a62 0x1c1463784fb0716 0x32fc33686690e5a 0x384069833b0cee) (w 0x48c67d81270596 0x7a444b8623021a 0x330414b864303c2 0x31be71381268e0b)))) (q (q (q (w 0x33063bf8ec70ec1 0x330451886bd1971 0xcd432b8de71762 0x7c6378a53147a) (w 0x49c33b8ce909ea 0x784382810d0246 0x10fc68646bd912e 0x11d4298852d196e)) (q (w 0x204c1af470588f2 0x19d465f8b531bea 0x34c1658ce30676 0x43414b89d719f6) (w 0x1b141e98e5e9027 0x142c686a50b0a 0x6ec1c28c61106e 0x294c2208c93171a))) (q (q (w 0x13ec27b85511026 0x389c382877709ea 0x22c40938677003e 0x188c35e810d0246) (w 0x1af60f081e9112e 0x1c162f9846b0af9 0x226a22ec45d1c3d 0x21ac380481385b2)) (q (w 0x7a444b8623108a 0x14b429886bd03c2 0x389c2208a528e03 0x11d423c801f0092) (w 0x2b3a435c1270246 0x3aea4ebc6bd0e02 0x271a567c97d0332 0x1c043ea81e9196e)))))) (q (q (q (q (q (w 0x1c0635e81e113ae 0xc438086bd1cf1 0x3a7c768812893af 0x275c41b8cb70a62) (w 0x1c0601887010f9a 0xf1401087851be1 0x1aac091812908e2 0x3840698d0e8f0b)) (q (w 0x2fec2c047858f0a 0x1e142f9846b0e0a 0x11ae36283bd0e5a 0x13f41c585991865) (w 0x1c0444b84f709f6 0x7840f4846b0842 0x13dc27d84fd0d7a 0x13f435e8d9b0e02))) (q (q (w 0x2b7c3f0446b8e02 0x1c0427e846b0b33 0x3852235c6bd0062 0x2aac2ae8b4d0056) (w 0x195c5ff8afd0a9e 0x28c431c859d1972 0x11ac32b8b3516f2 0xa8c44b886b03c2)) (q (w 0x11ac29684a5196e 0x1af44e387e88057 0x7840f4802b196e 0x227474182d68057) (w 0xb641808359066a 0x75c13d871a8e03 0x175c2ec8aab0422 0x18f431f80610b3a)))) (q (q (q (w 0x33c07981890252 0x33dc3808c07056e 0x40c015878585b2 0x225c296886b094a) (w 0xae23582a303c2 0x2cd45bc8dff0fbd 0x1e0c0f0846b0cae 0x2924555486b8d7a)) (q (w 0x21aa4e3c63f0b3a 0x454705486b8c0e 0x29262ab8e1c93af 0x29a407981a1078e) (w 0x135c2748c07056e 0x33dc4eb87850e02 0x21ac3d387e905b2 0x1af40f0802b09fa))) (q (q (w 0x1af477a402b88d6 0x3e471e47018056 0x183c234892b0ec6 0x1af438087e908d6) (w 0xac75f87e08e03 0x1af635e870109fa 0x182c3b7892b106d 0x1af4409802b0c0e)) (q (w 0x2da20f0c1e108d6 0xac35e81e109fa 0x16ac5608bf88057 0xf9c1f1856a83c3) (w 0x39241448e9687cf 0x227470e8e0088d7 0xb646458e490aae 0x1c0618782ae8d7b))))) (q (q (q (q (w 0x33323c2c7d501ba 0x38b4157829b0216 0xc3c06e82ab0246 0x24ae727812890d7) (w 0x21ae18780dd10d6 0x1f7440d88c50f91 0x20ba560c81d0f66 0x3abc3e5495f92be)) (q (w 0x2b7e3d487c10f9a 0x4346d98bcd12bd 0x257e3db87ab0716 0x2b7c4af8ee71dd9) (w 0x257e0158ac10cc6 0x1f741c58a231d4d 0xac40e81110f66 0xe2c19e8d2c9583))) (q (q (w 0x2bf63db87ab15bf 0x1f843b181eb0fbd 0xc047838afd09e6 0x198c51884df0c7a) (w 0x3924128895f1582 0x257c56084df0cc6 0x1e0c757879883d7 0x7ae0f5877b0f2a)) (q (w 0x54a4afc30109e5 0x7ac2d58ac109be 0xddc1418d5483d7 0x1bac37a86d5084e) (w 0xec41d983d50d8a 0x2b0628185010deb 0xec41b2868d08c5 0x11a41c5848d00ee)))) (q (q (q (w 0x2bf601587b30c1e 0xd641af884b1c69 0x2fac33a4b798252 0xce45718bb19096) (w 0x20725e6c35906be 0xd6257ec02b15fa 0xc0446f8efd0c96 0x32143d486630c1e)) (q (w 0xb043db863d0f6a 0x2bf40f5866309be 0x10fc5aa86f497ff 0x23e456088450be6) (w 0x3b9c46f838b00ee 0x198c015860f112e 0x366c19c8a148deb 0x245c13b837106ae))) (q (q (w 0x1dc63089f11ace 0x1bd43fd87cb121a 0x2ffc33182c10c1e 0x1bd61808afd03d6) (w 0x198c3e68ee7104d 0x237c37a863c91bf 0x2bf433184df17fe 0x1bd657e84df1b56)) (q (w 0x273c20d8d5b0e81 0x33c4e348df8bd2 0xd7c3a083011d12 0x6ec46f82770516) (w 0xe2c64289f30b72 0x1dec3db87b51c92 0x7ac37a866309be 0x7ae307859715fa)))))))) (q (q (q (q (q (q (w 0x2d5450a86791aa1 0x354c4f98d6706e2 0x2d1a2cbc3d50a9e 0x4b409383770216) (w 0x23e41ea85970eda 0xe2c03b8c61163a 0x37f448b4597912e 0x140423883c501ae)) (q (w 0x4fc09380bb0a06 0x1dc09682511216 0x1e64413876f1c92 0x137c0f58f070b2e) (w 0x2bf437a86631462 0x4fe57e84df1b56 0xddc0f5c3c50db1 0x3ada2cbc12d024e))) (q (q (w 0x1fec6d946d99096 0x321432589d28deb 0x1a9414d866c91bf 0x245432481cb0bf2) (w 0x243652389da8c93 0xad633181630569 0x237a4e3ced30f05 0x273e2a7838b1be2)) (q (w 0x9be331855104dd 0x3c4c3b58efb1e21 0x3a9c41287ad09da 0x1eb6015881b0c1e) (w 0x1a94204806d0cd9 0x318446f89cf0d0a 0x10263078469091a 0x19341c985f11cfd)))) (q (q (q (w 0xcfc19c89e910de 0x11e477b8472948f 0x38417b4ac18af6 0x1c141c9864919aa) (w 0x153c32589e910de 0x223a17bc33f0672 0x38ac39c889d01e6 0x1e4416c8cf71c3a)) (q (w 0x7a456f84088c93 0x3ac406e8ee48813 0x2b042c083930812 0x19243e482f7148e) (w 0x7a419a8339067e 0x2b7c3ee86430a9e 0x26043b542f78056 0x372443e874d061e))) (q (q (w 0x16f423080cf1d12 0x11a42468c61190a 0x1912204c02b0c1e 0x19163c886490696) (w 0x1f246248eb10811 0x2b7c3ee82f70c8a 0xac40d87ad0c86 0x31847908b5285ef)) (q (w 0x1f52204c2971ba2 0x312c3d346498dea 0xcdc2048649056a 0x245409f82f70cc6) (w 0xa8c5cb44098a9e 0x2e5a324c66302c6 0x58c20489c7056a 0x81c09f82f70cc6))))) (q (q (q (q (w 0xad43248d9a8813 0x4fc17b8409138e 0x233c44886488813 0x2cd444287f10f96) (w 0x10243ca882f056a 0xbdc33184df02c6 0x37447234163827e 0x102623a88650882)) (q (w 0x158455583dd0549 0x17e43dc8df5032a 0x1024083846f0cea 0x191c56085810726) (w 0xce42a78adf148e 0x192c6424195867e 0xa945678194854b 0x331c09341958a9e))) (q (q (w 0xd62152c0731d12 0x65433184df080e 0x1a1414a41958c46 0xa5663088df139e) (w 0xa54204c06d15ed 0xec214ac1e90716 0x1cc74482a50052 0x13d41978743054b)) (q (w 0x32146a089f30b7a 0x1fe2237c54f0ff6 0xc041828cef0312 0x1cf43a2835d06b2) (w 0x13d4280832f054a 0x35044f985bd0b76 0x11bc518838b190a 0xa542a784df0cc6)))) (q (q (q (w 0x58c56f81e9032a 0xaaa0cac13f05ee 0x1ab4336830d01c2 0x2fd408585f70d4a) (w 0xa5663089d3108a 0x42c66a830d0501 0xcbc4db85830e9e 0xe2c14a84f50c96)) (q (w 0xa5619f833915be 0xa963ca8cf70d79 0x329c1378dd5119d 0x35043b684f502ea) (w 0xa943e582951892 0x58c56f81950fbe 0x7a417b84df0cc6 0xe4c23c4163827e))) (q (q (w 0x110464741958216 0x19d46fa8358852b 0xe2c63082d2854b 0xbde524872285a7) (w 0xe4e0858393136d 0x160a237c4df1b55 0x2092323c9b7058a 0x1dac2768adf17f2)) (q (w 0xac0f4855310d6 0x9b41018e1a8c93 0xd2c04e889d04ea 0x75c23485b50512) (w 0x3a543f187391c56 0x1e443078469091a 0x192401587dd09da 0x154c0f4886b0ed6)))))) (q (q (q (q (q (w 0x39743e445b58056 0x1f722dac02b0b6a 0x192c23c46458c8a 0x19260868d2d136e) (w 0xec235ec29919c5 0x1c3c336836b00da 0x10fc20285071922 0x1bdc5c689b708f2)) (q (w 0x141e630838b021a 0x1aa4336884b12dd 0x11bc2da46f58d4a 0x39ea0b1c13f02c6) (w 0x375c06e876f0a36 0x137c3cc813f03d2 0x39e40158163103a 0x3c5a2dac163106e))) (q (q (w 0x181c46387e104a2 0x16742da87cd1a2a 0x20dc6008659110a 0x1e6409f81e90c46) (w 0x209c015881d09be 0x42c74245b582c6 0x3741878b93067e 0x143c13747059892)) (q (w 0x37540a985b11bb6 0x1dbc0ba82a309be 0x207441385b50e0a 0x319a137c1630056) (w 0x1d44030843502ee 0x198c724885d024e 0x1cda2dac4df0f32 0x33bc07981a11492)))) (q (q (q (w 0xb6462988c7111e 0x40c08687e119ee 0x9bc3e685b50f32 0xac0b1881d027e) (w 0xac0b1881d08de 0x9be2878dda827f 0x1e1c0158ea50221 0x1d32088c02b1036)) (q (w 0x2ba40b9818903be 0xc4088876b149e 0x446015813f0f66 0x38c20efc031027d) (w 0x21641ae80db14c6 0x4fc2ba833d1476 0x4443d6864503d2 0x1eb22dac1df0056))) (q (q (w 0x1dac40987dd1d9e 0xac09f81df0b6a 0xcf440241118222 0x13cc78181108b6b) (w 0x198c26f863d0602 0x442322c1df0222 0x42c09347059e0e 0x18f403b830116f2)) (q (w 0x4fa387c7ab0ec6 0x1914382870f0c16 0x44426f86631462 0x25bc33a464583be) (w 0x88c72447059096 0x394c15a470f844e 0x4440ef813f0c8a 0x33fc158820c856b))))) (q (q (q (q (w 0x171c21485850eb6 0x1634724846b1c26 0x198c645870f00ae 0xac6305878280af) (w 0x16d415880570c79 0x11a42c68663056a 0x77c08884df027e 0x3b6476540578c8a)) (q (w 0xac3d9813f00ee 0xac72e81de8057 0x36ac02b402b80ae 0x20ca015c02b09be) (w 0xac41587bb1d5e 0x1f344b987a880af 0x20744b987b28223 0x15e2fd8056827f))) (q (q (w 0x77e23485b30f6d 0xb040e189f318c9 0xac45f188368563 0x44402b813f03be) (w 0x44630387e480af 0x4fe02b85fb0056 0xa140efc6730d71 0xac74387ba8563)) (q (w 0x16742768638856b 0x64472b8aab0ee6 0x11ae03b802b1056 0x10742108e9d0dd5) (w 0x3840e285310cde 0x242c4f984fd01a6 0x16ce1c587df0fd2 0x2ce40b3814b0c79)))) (q (q (q (w 0x5cc6ee834b0132 0x18042d9464589da 0x1aa43f7446b88d6 0x3840bd810b0cea) (w 0x242c27e807701a6 0xad42358827106e 0x1f7401589b282f7 0x4fe02b813f02f6)) (q (w 0x395c06788930ee5 0x1eec24680771216 0x4fc01584690cbe 0x5ee21f8472827f) (w 0x4a406d83c5077a 0x1d0c3228761056b 0x107421084250206 0x13f429881270836))) (q (q (w 0x1f4432f85fb0faa 0x1ea403b877f0056 0x4fc3e487fb0f82 0x3c143dd405780ae) (w 0x3c1209fc6630056 0x3b9c415446b8cc6 0xac331813f08d6 0x33c094413f80ae)) (w 0x1ea403b8bb70b67 0xac02b813f0fa2 0xaf 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,10847144930335655264275),(3,1026920227353051177),(5,1026939476591943827),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(21,139102516093015),(22,7674764365205163180177),(24,139103724535895),(26,66800826099900788803485832),(27,125355601207437),(43,76473044619837026803712087),(44,92914571714612),(46,126457663250599),(49,1476534279),(55,55528357437445),(56,2751643665),(63,11275468937),(64,55531042119757),(66,8120885333),(71,10773348932546904498180),(72,314467903286734918135088365612),(81,8523726907),(84,1823980390281453574),(85,56630687998007),(96,1270064574820999191),(100,1842018980395655174),(107,250091091976681944363867111428),(115,633897237842002364171157274676),(127,9335065933273747398801),(135,1787976884513071108),(136,140204376522806),(150,2751700997),(151,698225990771489792647269351442),(160,981902380337037398),(161,12282257510),(162,9445872502344801468436),(169,139104060448988),(177,9335088446317437706327),(189,51683154124870),(190,9187307307257403064453),(191,118761551700173),(192,1148557008569802909),(193,1040449722765156487),(199,238718270792957957),(202,56631157776391),(205,10773132750418941878276),(206,10773348923201055662084),(207,10773348927599370608644),(214,828761848849604741),(217,810742502202318980),(218,1026915284316102788),(219,1026919682362613892),(220,1026919682631049348),(229,10846928735012546469894),(230,10847144907794660253702),(231,10847144912193109417990),(239,167679415926828),(240,9445881522748061950049),(241,238717171281338376),(242,88255274419400942389723140),(243,1035927981531652230),(245,178676478173188),(252,1031444175731146949),(253,143617668984422448746939432964),(254,69827377856572),(255,2576175538225075449395465706487852),(256,828762947890700311),(259,56630687809591),(269,220455974060076),(272,201764276387884),(274,60480052510807),(276,68726725271643),(277,102266259734690),(284,69827176136751),(289,9335065929974743072916),(290,1031432078687051940),(293,860289795288826018),(301,30239925592079),(303,30240126828564),(306,121332028120386467543837122566),(309,8191183131675536392342),(310,8818507533770757832839),(311,8486515706431924699238),(317,1031427681043259561),(320,4026900497),(323,837766848812695697),(330,6308945939),(336,14905230450026009223186),(338,2287634981210210484228),(344,2140043014223769698320),(346,232759024400262497420808740872),(359,14811038588914363713847305),(360,572013783363805225),(361,31133455808758005400387588),(362,8117526740523471880228),(374,51132458647620),(376,103907406004244),(379,5152187656576683996151812799365246),(383,9150620954450769625110),(396,103366442377268),(400,100617394569268),(403,1139514621251829917),(407,1139534415682830481),(408,47833453879334),(420,1837521980321570894),(425,55531914666061),(426,53332488593477),(429,463926291117604911),(432,887298196832829572),(433,7342691439533838475398),(447,116561924366468),(448,125358017388676),(449,125358554259588),(457,60480052453383),(462,126458200178887),(463,117661570228358),(464,126457663250566),(465,463918595073040425),(466,3020234781),(478,224306412503116),(480,923326993851793540),(482,224855966539780),(483,932334193106534532),(485,68726724976693),(486,986377388634980484),(487,50583374045252),(488,119860593524899),(491,51132458631176),(499,127558718464205),(500,139096274690133),(504,6789217039383924580437),(513,38387453479846891496267846),(515,140754468700221),(516,6778568709),(519,9150661540731674001528),(539,1153060608667254845),(546,14351972260597132320786),(549,22542538678277),(558,5131994388933243098953438163345553),(565,1139547610225058005),(567,139103590686933),(592,42207532655818064223487422742362464392),(599,127558718357541),(605,6510190621),(608,9408979012003527106710),(613,140204644991030),(614,37480131907821365579317276),(632,1135030266232471708),(633,8523317303),(643,567510184340676663),(649,77380661308244735987212496),(658,46733808074805),(666,110621398517228526578942012),(672,1787940598146211846),(680,1139532766214004893),(682,55531042127925),(683,105015642783906),(684,3726688205987186515988),(709,454896551270432809),(715,247614305093047989055162392584),(716,126452293746742),(717,53332018856013),(729,1220616),(730,1044962115666501687),(731,1135037413527748780),(741,8412634140247971733645),(743,1144045712428351662),(746,121502813560914),(750,126457663250575),(751,55531042127892),(786,37782953708079925550268453),(795,118479379365666524575940649),(803,4058747614811174461495),(804,572013783363928119),(820,213856219611140),(821,436895898602283028),(822,216055242866692),(823,218254266122244),(824,11342110805),(825,213858904293420),(826,222652312633348),(827,47832446869511),(828,224851335888900),(829,59380406575172),(831,3350799),(832,55528558764037),(833,3252501),(834,56631627014151),(835,4648863265240792809516),(836,6510116881),(837,3252503),(838,1220649),(839,3320765255823988736044),(840,68726255132717),(841,3186971),(844,3350811),(846,3252517),(848,3350821),(849,69827176439887),(851,3252519),(853,3350823),(854,216057927548972),(855,14646976032994075500562),(856,217707194990636),(857,14499402080404399087634),(858,222105241501740),(859,224854020571180),(862,3689614556259667820550),(864,3350833),(865,213861052039244),(866,216060075294796),(867,220458121805900),(868,9445746397716005118112),(869,37478951172067865758367772),(871,5369266217),(872,6510190600),(874,3252549),(875,3318085),(876,274744867983368198),(877,76472970765289144563507345),(879,6493974569610130817159),(880,3285319),(881,56631425687559),(883,222657145061452),(884,14647120165776485146642),(885,217709342736460),(886,14757800630218742456338),(887,15052948535398095282194),(888,9335065933273747808416),(890,162179911401478),(891,56630687752199),(892,162181857787948),(893,14610384303066133938244),(894,216060880781411),(895,138552894521398),(896,29139474292756),(897,3219821),(898,222653050929158),(899,3318109),(900,37480242601799905253621788),(901,3318111),(903,1153060607593242805),(906,2751627281),(907,756685010740740136),(909,1026900988382969956),(910,954843394345042004),(911,1134987379439861884),(913,1143994578694602878),(917,963850593599782998),(920,819735405523927094),(923,1035908187637710950),(924,1008886589873487968),(925,810728206269186100),(927,657604719426961424),(931,1153060607526371541),(937,1564732),(942,1139532212699037724),(946,537330359618613449152261136518),(952,30829748429675369062522886),(956,8301958157414907936913),(958,68726255427661),(960,4095641094161963606038),(962,1144013269854617629),(964,8781650092566124806215),(966,68726255394893),(969,68725181653069),(971,69825498636367),(973,136351858475049),(974,8449491595200794959964),(976,1837521980522930254),(978,463926291520200745),(988,222109872152620),(993,454900949786730537),(999,563017029469773901),(1003,18135842856281024290144260),(1009,8449599696438547423365),(1013,18135842856281025699545094),(1014,1117012568181407864),(1017,32989040254996),(1018,33551012259561783586816039),(1019,1116972980930379896),(1020,250093509938992619872183500836),(1021,1035926876180766772),(1026,8560329651539981877303),(1039,67627347927078),(1044,309514329703929954547395837996),(1048,8389402701),(1052,1787980734951243780),(1053,68725986926609),(1054,837766849014022289),(1058,56631157776466),(1059,69827377741886),(1060,9445872500154973225117),(1061,222653050953734),(1062,59929893929037),(1063,46733271146546),(1064,46733271162933),(1065,463909248217432086),(1066,5704687638),(1067,314454301432251563378183651334),(1068,5838921748),(1069,1144039658134085701),(1070,180241),(1071,67624126308374),(1072,222105040134173),(1073,8301953676907440742550),(1075,34088551882774),(1076,50583374045204),(1078,1067452076055625780),(1079,60480052568134),(1080,140754468774108),(1081,192970331111500),(1082,981897982156013608),(1083,454914145604108324),(1084,139103792046276),(1085,59928753053766),(1087,549700692219197857197966205078),(1088,69827176415287),(1089,27204004159657838140555282),(1091,139654687866966),(1092,16711139414),(1093,1153060608197492924),(1094,959370087072440467),(1097,1139529467276009620),(1098,1153060606586618013),(1099,16979255381),(1100,1139511872942481556),(1101,1139527816062607517),(1102,7010591510958125162646),(1103,1153060607593250925),(1104,549700692145365843807141281937),(1105,69825498669118),(1106,9445872507302470000848),(1107,77380587521269540660576461),(1108,136349106503689),(1109,46733808001044),(1110,1148557008301629628),(1111,1116993323036344440),(1112,69825498636343),(1113,14429741110),(1114,3394583752918373408805),(1115,69822679760934),(1116,45633759518740),(1117,201766424133708),(1118,4095636601008770613294),(1119,8523849787),(1120,38084963802053049397657676),(1121,9335092958717722132648),(1122,463926290647785513),(1123,1139514621721690274),(1124,117111142457365),(1125,32989040255012),(1126,68723168157732),(1128,103912238432364),(1129,572010484829143110),(1130,8523276336),(1131,139102919516317),(1132,12684083248),(1133,56628540219439),(1134,34088551882790),(1136,486444291267928132),(1137,1139511872942481555),(1138,1139511872942481541),(1139,51682885673030),(1140,69827377856604),(1141,69822679785510),(1142,55531041947701),(1143,54431530385428),(1144,68723033915412),(1145,47832917008422),(1146,7674638254518985408648),(1147,572010484829044791),(1148,5369282601),(1149,1237000),(1150,2287666511357753499685),(1151,55531511914578),(1152,98966516178965),(1153,14026547292),(1154,8560320664684242878556),(1155,8412535003326976540692),(1156,77380550686333686760472748),(1157,335892),(1158,463918594536169494),(1159,89620667342869),(1160,4021845109566949605384),(1161,1153061707239112815),(1162,56631426015279),(1163,4698177577),(1164,1026919676791791668),(1165,4686022489958167199788),(1166,1026920776303419446),(1167,563017029805252677),(1168,56631426146372),(1169,1071986469256175665),(1170,819754093932625941),(1171,563003834994483255),(1172,46732935602212),(1173,32988905766917),(1174,1116978477548609557),(1175,127558718095429),(1176,563000534983155732),(1177,6641584539998488272936),(1178,68725986992181),(1179,563009333223923732),(1180,563009333827764284),(1181,851279847053607069),(1182,1143993478645817425),(1183,68725651431484),(1184,563000536661000252),(1185,141303955308668),(1186,122060556427421),(1187,140202498285725),(1188,1122324),(1189,139103792046244),(1190,382843355278901268),(1191,101167217877140),(1192,46732801359908),(1193,104466222637213),(1194,11275468809),(1195,69825297104947),(1196,572008833883758630),(1197,436895898602676292),(1198,53332622876701),(1199,12684615735),(1200,8389115933),(1201,3691053063),(1202,53332622745609),(1203,67625669918740),(1204,1220630),(1205,6715317457704702353462),(1206,1067457027616506011),(1208,30240126844950),(1209,56630687752233),(1210,1044961021926867077),(1211,335894),(1212,69827377725500),(1213,68727664902197),(1214,3556835333),(1215,10847144917140509089798),(1217,62870636653085369849487502),(1218,68725651243059),(1219,14647097629632178044934),(1220,1144002826575265808),(1221,55528894308390),(1222,9371909852130196578344),(1223,86321730322579),(1224,117108525678739),(1225,9335174028461703037104),(1226,8117553784115428565140),(1227,46732801359901),(1228,4026867729),(1229,4649007398023202455628),(1230,8523309085),(1231,69827377741879),(1232,572025878663061559),(1233,127558718431396),(1234,544758907138594382882588139556),(1235,68010194893611054185111712),(1236,140204376522854),(1237,633900261816956547207403905144),(1238,8389001245),(1239,98966516506685),(1240,9445746397716005191887),(1241,123157584216160),(1242,3221561382),(1243,495452589698629654),(1244,819740899793092629),(1245,1139534415213011140),(1246,936844940499099784),(1247,562996688168656916),(1248,55531041751060),(1249,9150287691929185353813),(1250,38387490413869084560539692),(1252,140199007273000),(1253,9445746397715736682656),(1254,9445746394417134690464),(1256,463922444504588329),(1257,56631157776406),(1258,109408319979558),(1259,1144014920800567422),(1260,140754468774076),(1261,56630687973398),(1262,13221101576),(1263,56630687997974),(1264,9408979012007419617442),(1265,1135011021691650204),(1266,563009332753956893),(1267,1031425481885515909),(1268,60480052568102),(1269,828762940978290711),(1270,8301827554674377588872),(1271,66497856797758229383905413),(1272,56631627399206),(1274,8781650092566125265041),(1275,1139534415280119956),(1276,69827377872958),(1277,1135007172124975158),(1278,1135033560404377661),(1279,1135032458745126981),(1280,9445872506201682968733),(1281,120960574455877),(1282,69825297080375),(1283,27203708975707365268570116),(1284,103366442524805),(1285,563009333827960868),(1286,3136320334185749331972),(1287,572010484829167671),(1288,56826302738913760392159300),(1289,382843355748802580),(1290,31131979875570177766735876),(1291,218256749289476),(1292,4685972948162437439538),(1293,64079746868077093224218708),(1294,495452590638030889),(1295,3173083187703512612868),(1296,8523210793),(1297,572013782222954537),(1298,572018182081609791),(1299,118478530806414892184436742),(1300,118207835963539),(1301,118209647976595),(1302,50583239802909),(1303,30239858483222),(1304,1153060607123431581),(1305,110016861820443818581393452),(1306,68725651152941),(1307,15053002578593220976646),(1308,4501496501875354673202),(1309,47832917008403),(1310,4161200147),(1311,53332421550148),(1312,69825498669085),(1313,69825498669141),(1314,8560320664684377120860),(1317,3691323399),(1318,4021840617514677665836),(1320,76170185763930494244798588),(1321,25389360799403214108672004),(1322,108313439338637),(1323,463924642386993193),(1324,990910679572979869),(1325,1139529467276206237),(1326,990910679572979845),(1327,1117015317564457080),(1328,981897982156251301),(1329,69822679752751),(1330,55531042111529),(1331,391843407506776071),(1332,1144034165945630846),(1333,779215654804922503),(1334,9371972879435973804068),(1335,8523317307),(1336,68725986992208),(1337,120960776314901),(1338,68916889244796382031904925),(1339,68725651243067),(1340,68725651234845),(1341,247724370938896392),(1342,1116978477884440637),(1343,69827176046639),(1344,14905541220391134306333),(1345,990909029164687517),(1346,4575283472122610548780),(1347,4575283472122811891761),(1348,56631627227183),(1349,77379960255384546129690686),(1350,59380406648917),(1351,110621398517228527652814911),(1352,47831507435527),(1353,3542180230654153293840),(1354,19042574141505591390339090),(1355,1639378441399271473),(1356,14429241398),(1357,108312969494662),(1358,972895727079120967),(1359,8389091383),(1360,110016861820448766920720460),(1361,9335047913926496256052),(1362,5704589317),(1363,454892702778163205),(1364,8389361723),(1365,59380540940324),(1366,121502813577301),(1367,30528771529027799841030148),(1368,56631426277455),(1369,572024229395554366),(1370,1783495277937418316),(1371,59380540940356),(1372,1783495277937410077),(1373,55531578957860),(1374,307037240588845604124800106500),(1375,4575283473772683313201),(1377,69826370846779),(1378,8523595835),(1379,454917444675936324),(1380,490947890089598984),(1381,1548350),(1382,136903559659574),(1384,25389360799404313821626372),(1385,140204712566957),(1386,4612140933121606918180),(1387,932341890627543180),(1388,127008023109777),(1389,140204712886460),(1390,4095636594410358423596),(1391,69825901289527),(1392,6510207044),(1393,222105241526313),(1394,14610393316862189994046),(1395,1139510222534189204),(1397,8523218991),(1398,999917878962077831),(1399,136353871233078),(1400,4161232925),(1401,38386863166017186210103340),(1402,50583642480708),(1404,56631627382820),(1405,463901000940683272),(1407,999917878961037335),(1408,1026939476591673476),(1409,6510313551),(1410,1148557008771522657),(1411,8412548563055132721192),(1412,56627600588807),(1413,68916889267328125742186644),(1414,1824027674583752780),(1415,15089670863666976956420),(1416,69827243204646),(1417,34088820334630),(1418,3691151379),(1419,6510329935),(1420,77380587521264590777655445),(1421,68725987065941),(1422,56630687858729),(1423,68725987065885),(1424,6510329873),(1425,1842020079101992969),(1426,9297978721614351212598),(1427,55531042029576),(1428,959366236432547868),(1429,7674633752568625479820),(1430,7859209291242790887558),(1431,68726725247067),(1432,69827377872990),(1433,66498484090639526938181777),(1434,140754468643021),(1435,117110270566547),(1436,936844940499099788),(1437,7859141737249185743005),(1438,180231),(1439,8389001261),(1440,436899747228983351),(1441,56631627333679),(1442,68726255534157),(1444,3557105669),(1445,12027736550504988786756),(1446,56631426293839),(1447,56628540227631),(1448,463901001544548359),(1449,255033179546539802133392408580),(1450,56631426162767),(1451,110621361538171436483854374),(1452,5436383252),(1453,11953940565911384195142),(1454,7674638256168252850309),(1455,9408902454111483855017),(1456,130300517253180),(1457,88255311515560969450618884),(1458,55531511914501),(1459,13355319304),(1460,12281954406),(1461,130298906689604),(1462,62870636653085369849487496),(1463,1139536614571606189),(1464,56631157776422),(1465,127558718234797),(1466,6678478045741919027240),(1467,4575283472122610548773),(1469,55531914567716),(1470,69827377741871),(1471,1013430876867567764),(1472,9445872506202488479932),(1473,1031425481885589637),(1474,486444290798026772),(1475,68725987041367),(1476,8389361709),(1477,52232909922324),(1478,47834259308599),(1479,136351723798648),(1480,120960776315013),(1481,3557007382),(1482,53332018757661),(1484,9445746396616225063069),(1485,1153061707239112879),(1486,9371648620262064889941),(1487,9445746396616225038496),(1488,8302034753247350751377),(1489,9408852909568585629841),(1490,9335065933273747423377),(1491,8301967182757513920662),(1492,9194487876),(1493,1153061707440578750),(1494,1031445275242299525),(1495,1153061708313141438),(1496,1824005679787065348),(1497,1139540462392541341),(1498,77380587534781988810170516),(1499,1139547610023633044),(1500,118761551667348),(1501,8389115957),(1502,4161085457),(1503,69827176546359),(1504,9999933495),(1505,9445881507353825247377),(1506,8191327264457945694343),(1507,999917878962151559),(1508,9445746397716005191837),(1509,69822679760918),(1510,38386604776471821335707652),(1511,1153045214430691535),(1512,572025879535558743),(1513,139104127328388),(1514,8191286718314249896071),(1515,1139534415481462938),(1516,69823015346224),(1517,1148541614803345562),(1518,1153061706232332450),(1519,53332622827537),(1520,8302034751047790600349),(1521,69824827285557),(1522,68726725247029),(1523,68723033915428),(1524,7563957791726800871560),(1525,5838635027),(1526,1153060607526084765),(1527,1062977070777794597),(1528,1117020816129425449),(1529,9445881511201579065520),(1530,10847149437785720930344),(1531,1139536614907412668),(1532,140204712960220),(1533,1648386740299874343),(1534,14831853662),(1536,1148557009039925461),(1537,30829748465705265861550086),(1538,4021840609816753848364),(1539,846777347407683732),(1540,1157564758855778429),(1541,1031424932129874068),(1542,8560320693827206938773),(1543,47834460512309),(1544,981901280825409620),(1545,9408654724793481052317),(1546,9408654726442077364369),(1547,116558701961237),(1548,255032272667680624427061526532),(1549,1121520016770400425),(1550,47832447131668),(1551,121510263562405),(1552,47834460635158),(1553,1837528577726980174),(1554,38386715538020300621275180),(1555,2250741493062791380996),(1556,136354944974902),(1557,129757876101284),(1558,139104932896988),(1559,88859848212345678522023942),(1560,9335115471767049879709),(1562,563003285440069692),(1563,959366236768223379),(1564,423386197889835030),(1565,51682885484599),(1566,3557007377),(1567,9150598491985956544632),(1568,563017029805056045),(1569,563000534513369133),(1570,8302025743299115614368),(1571,139104932896980),(1573,1153061699252314167),(1574,959367887847760005),(1575,828762948495523990),(1576,1044961021859758229),(1578,1237012),(1579,563003285574426644),(1580,6510313489),(1581,4649079455616703496238),(1582,5839044627),(1583,851279296895164548),(1584,6912925715),(1585,17531343052985563626119172),(1588,9445746396616225054880),(1589,69825498677335),(1590,1144000075715485717),(1592,14966988897),(1593,633900261816965561004399952032),(1594,9408956494009484279928),(1595,33539064520742),(1596,1139538264174731440),(1597,1139534415213011092),(1598,1153052362330144817),(1599,128106796458149),(1600,139103590645948),(1601,60480052543575),(1602,60480052568151),(1603,990909025942634566),(1604,47832446959624),(1605,1153060607593193645),(1606,10846928735012546469897),(1609,47832447107091),(1610,563017029335531597),(1611,139650258681958),(1612,88255274414892394825711620),(1613,14315123789751604518916),(1614,8412706206641256824964),(1615,139653479907382),(1616,43981874462725),(1617,13429788187545255379012),(1618,68723436593188),(1619,9445746397714998100125),(1620,14757823148216879308818),(1621,68727664771117),(1622,999917878961578119),(1623,69826371084375),(1624,572017629976780822),(1625,38386900045993434027507756),(1626,88859848225856477404135430),(1627,6510329933),(1629,64381498707634834069553192),(1630,16710942774),(1631,30829305680793252013326340),(1633,307037240588872628475169177628),(1634,2140029502323630850052),(1636,224853684822022),(1637,8412679160296561352741),(1639,138555176222774),(1640,136901412503606),(1641,16711139382),(1642,17531416839961858464342022),(1643,16711139430),(1644,1008926177124515936),(1645,3320765255821304053764),(1646,222105375793193),(1647,495452587550883862),(1648,8744747577974843482260),(1650,29017651170518961356374044),(1651,8191327264457878585478),(1653,1148554259388268664),(1654,68727664844845),(1656,1783478785128718412),(1657,1648378493358686257),(1658,3320796782121629925382),(1660,990909029164687493),(1661,47832917008437),(1662,1121522215525195945),(1664,454892702644117512),(1665,572024229798330447),(1666,463904850171043881),(1667,2576168108166508396960901537128492),(1668,572024229798355023),(1669,463901001410486280),(1671,15089900570890291265540),(1672,5838807047),(1673,139103321890973),(1675,51682885427219),(1676,68725584339012),(1677,47834460635191),(1678,25389988096791959916683270),(1679,1013428127954239645),(1680,68726255476821),(1681,55531042029609),(1682,46730720731144),(1683,28715308994614063085436932),(1684,77379554490085665703985309),(1685,391851654649405462),(1686,47833453936695),(1687,1139534415213011077),(1688,14905203422929881440260),(1689,11879309367),(1690,3320765255824324354092),(1691,1237141),(1692,69825901322327),(1693,10773132750418941878293),(1694,55531914371117),(1695,224854221955118),(1696,572013783833829438),(1697,25993897608793307228454916),(1698,454917444138770437),(1699,69825498636368),(1700,68010231742057156204273716),(1701,29319956398883714076131332),(1702,37782252628212985899728942),(1703,68723033800724),(1705,463926292795170823),(1707,68726725238869),(1708,8389042224),(1710,1153061708313141311),(1711,722987208006830026910370938884),(1712,3221561380),(1713,11073355817),(1714,4027015219),(1715,55528357437448),(1716,68725584339004),(1717,441403896880578610),(1718,572025878461669447),(1719,98965710602249),(1720,1144038011215790096),(1721,38387969988667209589006364),(1722,140202833838225),(1723,8389492795),(1724,9335065932723052249140),(1725,454916894853079117),(1726,88859811120683203371794438),(1727,76472970819332340091953300),(1728,22541464928263),(1729,441397847553171511),(1730,391858250309730311),(1731,563005484597682205),(1732,252556090025577527100190015492),(1733,26391030702085),(1734,68726724984891),(1735,224855832305670),(1736,29017540436006924852527112),(1737,9335065932173967360145),(1738,7305658333200229924999),(1739,69825297096763),(1740,100616589262888),(1742,1117016417612955768),(1743,7305698876042572267655),(1744,572025877991907383),(1745,756690507694317608),(1746,125352782102582),(1747,1783494178157273166),(1748,9335079443514820132892),(1749,139103590686940),(1750,43985162919943),(1751,140202765713462),(1752,783720904035377307),(1753,9445881440274957778999),(1754,495452588557656105),(1755,1157564204535513140),(1756,490918750682685448),(1757,5435873958800129789736256259883012),(1758,1157564204669730870),(1759,68726255427637),(1760,129757876101316),(1761,98964503052340),(1762,6375989316),(1763,10939777126),(1764,3726634149045816639508),(1765,855785096552431751),(1766,418881500093194260),(1767,222105577119788),(1768,55528894382125),(1769,9371770217451332599849),(1770,1139534415548506272),(1772,1135026966690889852),(1773,1035947774888738918),(1774,9445872497402972487837),(1775,981897982156111924),(1776,127558718169252),(1777,101167217795220),(1778,1139547610023633080),(1779,140754602934447),(1780,9408979010358152175778),(1781,140200551743650),(1782,9445881507354093748381),(1783,46733941866501),(1784,88859848212345678522023959),(1785,59243416400319521383055493),(1786,222105442885678),(1787,1139532216055480348),(1788,67623992074276),(1789,59928551669828),(1793,47834259185671),(1794,1837528578062385196),(1795,563000534983155748),(1796,1139538264443093156),(1798,9445746397716005126301),(1799,8389115963),(1800,1044962114592628775),(1801,102266461036706),(1803,17114095670),(1804,1135007721545826428),(1805,139103590228132),(1806,855785096552456327),(1807,76472675441733133644497041),(1808,56630687973431),(1809,1139547609419415721),(1810,8560320691076481851556),(1812,3320796782122099712006),(1813,1008906931979452512),(1814,3557138452),(1815,368677),(1817,68725181440053),(1819,47832446976007),(1820,563003285440184340),(1821,8117553768722064375948),(1823,37782363340203724858834988),(1824,1013431426018943123),(1825,136901278089268),(1826,1328615222764298316),(1828,9445872497403442348194),(1829,77379554490089513927573649),(1830,8117288054694178029629),(1832,9150409285268954406999),(1833,15503483006),(1834,53331011706888),(1835,3557007368),(1836,6456765792650860642348),(1837,837764099563708551),(1840,140203034198116),(1841,3726634149045816664105),(1842,4685878361574743728172),(1843,756690505009790997),(1844,9445795942808659026095),(1845,29139474219027),(1846,1139540462795194525),(1847,38387896242240906133602348),(1848,1148557008301424797),(1849,139104932896956),(1850,131398552559703),(1851,27203708975707367282163756),(1853,9408979010358152020125),(1854,270245118056177705),(1856,136904230830134),(1858,3726512548007116963846),(1859,136900472389672),(1860,163857),(1862,51682885648391),(1863,222109872128044),(1865,9335047913926496157736),(1866,1139529467276009619),(1868,127007821119572),(1872,1819487788119498793),(1873,7305671852795540676743),(1876,98967321214996),(1877,222109872128041),(1878,8191286718314249896081),(1879,463926292795285545),(1881,1139534415614607388),(1882,136903425769556),(1883,222105442828317),(1884,125358352932996),(1886,32989308690452),(1888,64381941429492603098791988),(1889,68010121088617062100770900),(1890,136354945024120),(1892,44535388880904),(1894,712711),(1895,1040424431178670135),(1897,12282257534),(1898,990909025942552584),(1899,68916446482411162749247630),(1900,5838921736),(1901,127005673635892),(1902,51683154124822),(1903,69825095983126),(1904,571987392802971689),(1905,7674566190327542120583),(1908,1139531116745236676),(1909,463901001746030614),(1911,8117526740523471757348),(1912,77380587629359230520828089),(1913,9335174025162966900949),(1914,140199947190326),(1919,140754602811567),(1922,9445872513349515485397),(1924,348491185592990015188910756802658921644152),(1925,5838921769),(1926,55531914207237),(1929,9335061429123894853728),(1930,32989040255005),(1932,1153060608197533909),(1933,1153060607929000124),(1934,139103322210509),(1937,8560118005452541927560)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753263 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x107421082b5024d 0xe8c3f28e510a62 0x20843dd877300ee 0x15c518838b0056) (w 0x19162fd87be827f 0x1ecc32288f71d0d 0x18043f4473d8716 0xe2c1d18cd28eb7)) (q (w 0xe8c15a87628f0f 0x14c4210841d024e 0x180403b838b09fa 0x3a0402b8a310f0e) (w 0x4fc39e838b0746 0xe8e30087de827f 0x1d5436d82b50ee5 0x14c420e8421084a))) (q (q (w 0x210427e8077024e 0x197c32b88210f76 0xac09f838b00ae 0x1dc76c8cbc827f) (w 0x4fc3db802b1066 0x3cc0ee87f6827f 0xd942328cf91e12 0x1e7c7248c8b163a)) (q (w 0x137c4b987e50056 0x20cc3dd8057027e 0x2c645da42b58056 0x15c15a84891bca) (w 0x15e09f8663027e 0x1d5209fc2a30061 0x3adc1ac42b59642 0x1b9c3dc8a210db7)))) (q (q (q (w 0x351c20e84211482 0xcf43d5473d874a 0x17f402b47878f7e 0x1e5678587e48f23) (w 0x15c01587bb0c16 0x6445bd40578f22 0x1e6607d89e68f23 0x114a3d6c4b50c61)) (q (w 0x6f40fd47ef9172 0x1fc6332882283f7 0x169a409c4d108c1 0x17cc239486587ba) (w 0x8aa435cb5507f6 0x285c165487d8522 0xa5c06980e103f6 0x223e3a38806910b))) (q (q (w 0x22461b6854f16d5 0x182441586391066 0x223c44b88151b56 0xdb455b488f89a6) (w 0x17fc408880f1173 0x18e42ce85fd1b56 0x1d1c3fe48cf89a6 0xeca467c8cf0bfe)) (q (w 0x1cc40188df8716 0x106c3a385fd0e92 0x150c44788cf07d2 0xfa6269854702ee) (w 0x36c1d9838701ad 0x1cc400812901a2 0xac3b387491b56 0x106c2698491112e))))) (q (q (q (q (w 0x5745b3848081af 0x1d243fe807317ae 0xfa406b841b0e8e 0x150c2a3817502ee) (w 0x37c744488f89a6 0x4c11548cf8ed2 0x182402e83a104ea 0x1d2a47bc3c90902)) (q (w 0x174c47b88cf919e 0x5740b0815f0bb6 0x5d41f480d70276 0x150c2a38177111e) (w 0x134c31c863d049a 0x57c5eb88ce82bf 0x223c0ba83e901ae 0x134c2a1854702ee))) (q (q (w 0x5d446b8c7281af 0x57e2a884d30c1e 0x11403682971a85 0x58609181290556) (w 0x18f431c896d0945 0x128a0afc15f09a6 0xb642ab889d02ba 0x35c015848a82bb)) (q (w 0x2774232424d8c1e 0x1d2c0398129019e 0x1524197841b09a6 0xcf43ed43e989a6) (w 0x1ec46f3815d1032 0x1e3c1ac835f0506 0xc041f481770e96 0x18f43c788c70656)))) (q (q (q (w 0x57c12687fd09a6 0x57e06e816082bb 0x202c19e860d0fb1 0x120c20383590c0a) (w 0x57606b84d302ba 0x93648c8b850f95 0x1f1a138c27106a1 0x1d221a8c7c5112e)) (q (w 0x225c38e43e980e6 0x4c3c784078056 0x193a2e9c017001a 0x225c60845db903e) (w 0x142c06b488f8282 0x233e26c8946913b 0x48a47bc31d1e29 0x157a4a3c127003e))) (q (q (w 0x9f459f4197832e 0xc541838cb292db 0x2e2455486b092df 0x4a40228aae9303) (w 0x117a4e3cb650246 0xc6c73e49cf89ba 0x25d60d8897493bb 0xcca4f9c1390665)) (q (w 0x12a41de42fd85fa 0x13f46358cb7148f 0x1b341a286190d46 0x28321a2c6b70d5a) (w 0x115c22980450046 0x1602366c1230252 0x1a1409380470092 0x293e07c8b7e9493)))))) (q (q (q (q (q (w 0x3312560ca2f06b9 0x251c093829d008e 0x28f456082c9059a 0x2ba63028722959f) (w 0x2a0c00d4af7867a 0x129425a84bd0e3a 0x49c568812895fb 0x29242b083710756)) (q (w 0x199c2f54b198a9e 0x2d1e2c68b5f167f 0x2d7e3ed88970fb1 0x306a0aec50f02b9) (w 0xac3ff4487890e 0x180c4214b67912e 0x1e442f985de96f3 0x1f1c01583508f23))) (q (q (w 0x2aac11a81f296ff 0x16ac615418d831a 0x2e5e2188be0970b 0x3392176c3db05d9) (w 0x21cc2824bb587be 0x2f5e19e8cb090e7 0x25625f0c1850ad9 0x70c19e8a23153a)) (q (w 0x30ce32b89d897ff 0x31260c285ab0ae1 0x2b6a629c5bb10e5 0xffc3474c6589de) (w 0x36606c898698cf 0xe824c3c36d0e35 0x24fc22943a18816 0x268e0c289a298df)))) (q (q (q (w 0x6140098b290575 0x1dfc59482bc98e7 0x2b0e1a08ac29917 0x1dfa3c8c0e50f21) (w 0x33c072890f15ce 0x12a4597490f830a 0xaec07c833295cf 0x89c0c2821f0632)) (q (w 0xc5c645421f8efe 0x61400983010622 0xcce2688546844f 0x24fc4df4b2f8a16) (w 0x138452749bf8986 0xb9458e8142949f 0x4c00b800d0e2e 0x10fc2808e8c8287))) (q (q (w 0x37406984c70cea 0x1c1e38380e101ca 0x1cc244fc89f0ab9 0x5c57b8c8b8c1a) (w 0x2282647c013001a 0x38c33a4c91823a 0x120c2314cb981aa 0x331e241845e9983)) (q (w 0x11920aac08b02a9 0x333625284bd1652 0x24c211fc23f0489 0x138400d831d01ba) (w 0x34740944245894a 0x36e4317431d824e 0xd7213fc31f04fe 0x3a44554cd39b9e))))) (q (q (q (q (w 0x34c3364ce3932e 0x153c48a835a99d3 0x7c41178c6286b7 0xd7c1ac82f50ff2) (w 0x7c62a7800306b6 0x1a6c0cd81ed16ad 0x1adc33986190e6a 0xe17780030d96)) (q (w 0x7b62a789151685 0x1b2c00186270abd 0x7c41778d3d03da 0x34c05e85f90936) (w 0xe2a781270246 0x118a0f8c9730fd1 0x162a1adcbb918fe 0x391468b449b930a))) (q (q (w 0x12d4421458b800a 0x180442c87e88c4f 0x69c58080cf1112 0x165479149858352) (w 0x49c03080730eb2 0xb7c08683310376 0x121440c838b0faa 0x19c16944859016)) (q (w 0x12143ad42d380da 0x1f54405898519ae 0x25cc41b44859082 0x2d0e4b98cd6930b) (w 0x221c3ad87bf1082 0x2222242c841090a 0xc44703475b9686 0x395c3bb84ed1086)))) (q (q (q (w 0x318e300884096af 0x11e25abc4a516ad 0x46c3914c7f89f6 0x6244654cef822e) (w 0x210424286010fd2 0x34c0708c2699ef 0xa5c59e82ad169e 0x20640188837021a)) (q (w 0x33dc18888430bfe 0x21040c486010fd2 0x29a2242c4850546 0x144428581f9139e) (w 0x6a448587be939f 0x18343f44cf7819e 0x33c3ea825f19ff 0x1efa67bccf70312))) (q (q (w 0x33ba686c1a900ee 0x202c67b8463007e 0x1dc14987be99df 0xe1420983b10bca) (w 0x14b420d84f50902 0x129426b81f90a66 0x34561b286890eb2 0x120269ec6670bc1)) (q (w 0x14aa209c413082e 0x2c254ec3ad153a 0x9cc6738093195a 0x136424f821d0516) (w 0x34f42098a610b9e 0x1d6468a8a9d0836 0x2ee430785270d12 0xd6c252856906ca))))))) (q (q (q (q (q (q (w 0xfc6778609090a 0x202c67b846308c2 0xec468687d48127 0x18341c287e911ee) (w 0x27dc24087771086 0x24c41289cf09c2 0x118c230836519de 0x2bea049ccf71016)) (q (w 0x2e4337435b80ee 0x2d4a4e7c06700da 0x298643382cb04b2 0x48406983090636) (w 0x1f5414b825f1196 0x1dc03687bf0352 0x2b9a54ec8370312 0x19bc39286eb0b4e))) (q (q (w 0x232c06980e10636 0x2bec3df472584be 0xe3c39287d50352 0xed41d8841d0842) (w 0x210c30687e9153a 0x20dc1b285530312 0x24c24188250c12 0x232c3ea47259016)) (q (w 0xb140fa87bf0352 0x1fa41808359024e 0x15a40c4860d0c7e 0x1c94405809308b2) (w 0xc045d98776953b 0x33fc12f88cb01ba 0x1dc3df81a90faa 0x15a40c48725153a)))) (q (q (q (w 0x35843df45699016 0x2a7613b82930e4b 0x1c6421085090a55 0x94c11886b70d1e) (w 0x142603b81f51ac2 0x1efc0d48be50fa9 0x136453483f70a12 0x186c30e83170eee)) (q (w 0x16ac421862d0c66 0x129423481890b3a 0x20942b48cf708ca 0x24e40580930906) (w 0x1426033804b024d 0x24e2b480930ad5 0x119404983ef0ad5 0x24e405856919ee))) (q (q (w 0x1fa41ad85910f7d 0x624304860d106e 0x136400740938126 0x1dc5ab456989d6) (w 0x2bee01d846295cf 0x25da5abc469000d 0x6da656c7bf0206 0x2be441b4cef800e)) (q (w 0x1efc2348cee99ef 0x2b9c2324cef8126 0xfc01d8b570faa 0x24c3df818919de) (w 0x120c57d4ae79016 0x1c8c2888bc495f7 0x137426880f314d2 0x2bec0db845f08c6))))) (q (q (q (q (w 0x182467b41b78906 0x2bee1b2882f0312 0x32b45738825036e 0x2da0dbc80b0126) (w 0x20ba058c0b102ca 0x24c57d416599ee 0x2bee0678d4e95cf 0xd7c082833b04c9)) (q (w 0x48c4b08e890252 0x18342d087e9062e 0x1c8c3bb8a0b0086 0x117c07980f9094a) (w 0x33c01d8afb0faa 0x6dc57381e90312 0x118c049882f1016 0x2e7a132c80b15ce))) (q (q (w 0x40c5e24afb89ba 0x2c09184f50e46 0x29a438087d50a5a 0x129427684e90eee) (w 0x117c41280cf0076 0x210c4dd8ee908c6 0x24c573818904ca 0x13b4232403b9016)) (q (w 0x1ddc0678be71086 0x1f543c2825f052e 0x13a41f78b4684cb 0x2a742488ad914d2) (w 0x1094210899b0eb2 0x14cc296841b083a 0x2094234860f094a 0x1c8c0c187588e03)))) (q (q (q (w 0x119406780f31d12 0x8d41af41838e02 0x14ca3c2c23d0e03 0x49c2fc83ab092e) (w 0x19d414f81050886 0x383c2d444438dce 0x110c39386b51b9e 0x29241b483710f0a)) (q (w 0x153c0f68aab169a 0x69c0c1883702ca 0x120c412818904ca 0x6dc573882f0076) (w 0x1fa440584850126 0x19c4b1403b8c1a 0x60e35b8c228127 0x6de01d8f0b1031))) (q (q (w 0x28bc142833703bd 0x49c1af835900e6 0x1f540d4882f0b42 0x210c0c4862b1196) (w 0x77e3df810d0056 0x1f542f681a914d9 0x9960c488cb0c5e 0x158c23b83a7024d)) (q (w 0x6a407c882f1dde 0xc4418b87d50eee 0x62425281df04ca 0x1efc086802b1086) (w 0x20bc0d487d483bf 0x9960c48a0b17ca 0x13c1d38a531911 0x4346968a3b059a)))))) (q (q (q (q (q (w 0x1a9463080048887 0x373c35680930cea 0x110e1b884430676 0x380c19d86f912fd) (w 0x17d42f982c90596 0x20bc0b285610aea 0x110e18b844282cb 0x186c42f83871a69)) (q (w 0x110c49f863108ee 0x20bc2d0859f02ca 0x4340c482a30352 0x1efc0ef82651552) (w 0x20640158843036e 0x1f54242880b0076 0x202c0158843119a 0x624242803b1032))) (q (q (w 0x1a9471b897e82cb 0xcec19b82cb0d5a 0xbda0dbc10d0592 0x77e16c87a701e6) (w 0x18c425285f505a9 0x1f540ef8c070602 0x206401585f11086 0x6243ea81a1034e)) (q (w 0x42c031828484cb 0x1ad435686750d76 0xb561af835904aa 0xa6c14c82af01c2) (w 0x6243df82650622 0x99640c802b1086 0xbde1888e631ac1 0x49a221ca9506b1)))) (q (q (q (w 0x9e403b8443020e 0x210c17b81651ac2 0xec40c880b0056 0xc72221c189090a) (w 0xbdc221831700ee 0x168413285611b0a 0x202c01588430312 0x1fa4242803b1032)) (q (w 0x9962fb85f502ca 0x1c8433983071ac9 0x202c01588430b4e 0x994242803b1032) (w 0xf741ec86ce85ef 0xbde6b1827905ee 0xbdc221c27d1ac1 0x95434342f78312))) (q (q (w 0xa643c2835f06b2 0x1efc0d487d50622 0x210c132882f05ee 0xec40c880b0056) (w 0x48a132c165090a 0x1ac43578107017a 0x301c3df8d6304f2 0xc5c3ea877701f2)) (q (w 0x25ec1808315060e 0x210c2f882650c5e 0xec40c880b0056 0x9960b287e9090a) (w 0x1ddc07c8c070e49 0x1f543f48301062e 0xac421818917ce 0xec40c826502ca))))) (q (q (q (q (w 0xbde1af880b090a 0x153c58c82d311bd 0x6a4305882f106e 0x1f540b287e90f7e) (w 0x210c0c4826517ce 0xec40c880b0056 0xc746e94497890a 0x125c03b81f50a12)) (q (w 0x210c0c4826517ce 0xec40c880b0056 0x4f40b287e9090a 0x169c7778d8483eb) (w 0x35f224bc7030cda 0x17e405b854f00c2 0x169c2a98eef006e 0x125c352884b0e4e))) (q (q (w 0x19f46dd8189019e 0x34406340378cde 0x344401b81070882 0x12f44128177086a) (w 0x363417984a507be 0x1d643438aa90c3a 0x1efc141827d025a 0xc5c1ac825504ee)) (q (w 0x30da01bc02b1086 0x275c3918c0705fa 0x6840d38e1d03be 0xd6419a803705b2) (w 0xbdc0fa8777062e 0x1fa41328be70faa 0xac421818902ca 0x1214405803b1032)))) (q (q (q (w 0xee1ea8376806f 0x115418085f3113d 0x136423040c78a4a 0x77e079846082cb) (w 0x204c28580cb0945 0x99628a8ce683eb 0x3f2179c515102d 0x120c2308b9103ea)) (q (w 0x2a8431641f589a2 0x12d43c9853285ef 0x288458686b485fb 0x125e25e8532890b) (w 0x127c20683e51bbd 0x18762688dde87cb 0x10ae218842b1bbd 0x1f5202cc0590f89))) (q (q (w 0x18043e085fb1162 0x1be66c78e888cfb 0x173a381c8711231 0x2407e472595ae) (w 0x217e65185de9027 0x19f444fc5ff0f8d 0x10a42178dde8cfb 0x258e118835891bf)) (q (w 0xd424ebcef11bc9 0x19842a985ff1e0a 0x282e33e87c90fa6 0x1f4c3308f1906a1) (w 0x282c3e5867d0f92 0x35242a343518bfe 0x237a505c9cd194e 0x28be2a3854d0a16)))))))) (q (q (q (q (q (q (q (w 0x28bc4e68afb0c39 0xe3c1d8461d8906 0x29a609a8dde945f 0x3702536c4331bbd) (w 0x1cea54ec1f90b5a 0x23ec2404117822e 0x1dc1b283b1070a 0x104c22c863e91f7)) (q (w 0x32c41ac81030602 0x16e430687c1067a 0x1d0c149842d0bca 0x1f2458287d50d12) (w 0x104e2c8836508de 0x2a8603680670cdd 0x3152481c4a51205 0x139c24087c51202))) (q (q (w 0x240c3e4853909be 0x2b9e5bf840b07ca 0x35e4582c9030f91 0x26bc4bc4ae795ce) (w 0x135430187d5168f 0x2b9c3e984a511be 0x25c0b44ae7960a 0x2e7e1b3845696af)) (q (w 0x10f41c7838919e9 0x1cc22984570766 0x1d0c24887c51202 0x10d446f861d1416) (w 0x1f2429e85390a7e 0xf94252841b1206 0x237a1f2cae70f9a 0x2143e28b0509a2)))) (q (q (q (w 0x21a21f2c3e50f8e 0x134426a87c51202 0x1f4444f84a511be 0x1f42248c7c907ca) (w 0x1f4229cc3e50bf6 0x4a21f2c3e50bfe 0x9603480a7004a 0xf943e384fd0a5d)) (q (w 0x1f5424884a50836 0x129429940a78a72 0x12460e1895887cb 0x2d42297c9010d99) (w 0x14846ef45398dc6 0x9c22a453d8a3a 0x24229fc19f06de 0xd9c4ad4091958a))) (q (q (w 0x188419f86b68c3b 0xeb420086530c9a 0x16a427f841d0e52 0x1942434c623150a) (w 0x10041d648df951e 0x240e27f841d0c9a 0x19c1d8804d024d 0x38c2f68903157a)) (q (w 0x28fc434824d0aba 0x12cc48c86230f96 0xed4294864c92b7 0x2af439680670b7e) (w 0x38c2f689030d8a 0x28fc12688b90aba 0x12cc48c86230f96 0x282e0b98c90849b))))) (q (q (q (q (w 0x2a3e27f841d0a55 0x2b9e3c28e2f0ac5 0x2c162a580a70a8d 0x2d460718a0d08a1) (w 0x220e24c80bf1105 0x2ad43e58409142d 0x8440488acf0b22 0xd643d482770462)) (q (w 0xbb41718bff06ba 0xe141cc805d00aa 0x1763e682c10c1e 0x1d0c0dd8ea30f51) (w 0x13d459089590922 0x1763e6805d0902 0x1e413b8d0b0f51 0x5cc77180b300c2))) (q (q (w 0xfb41f180fd012e 0x2c8422f84610e86 0x46c24084f50a7a 0x18343e080090022) (w 0x84643684128123 0x2ff2209c0f71d81 0x13746ef449189ea 0x127c24887c90a22)) (q (w 0x45e08d81168923 0x158a514c1391451 0x12442304bc5846e 0x1f4c1088aa28923) (w 0x164459f42118aa6 0x167431186430526 0x1ea43a1821111d2 0xd942ff88fb0d12)))) (q (q (q (w 0x8463e480a7094a 0x14b247dc173135d 0x8ac3d482e9090a 0x2dc13382910526) (w 0xcc01c88fb1dae 0x1dfc34483810e86 0x8f42cf897906ca 0x99e3e5897911d2)) (q (w 0x1f3455b8ae71509 0x14cc520842115b2 0x1f4c2768aa30ec2 0x1a24547874304ce) (w 0x129405382110f96 0x11841b284910f92 0xb3414e87f48423 0x13e461289f90592))) (q (q (w 0x8442314267933e 0x27dc5a387d28423 0x118410884a509c2 0x341c3e042119772) (w 0x2904304860d0f9a 0x25e4185831f0d46 0x1f243e987610c32 0x129426e84e909d6)) (q (w 0x153c493430b87a6 0x1bb43e689c50b4e 0x1c9c082860913f2 0x2c3413386c7184a) (w 0x23a44cf823d09f2 0x172242c44708d2 0x1d842098609067a 0x1f4410884bd0952)))))) (q (q (q (q (q (w 0x12144bc405d8bfe 0x365c6a6405d80ba 0x18643288b3104c2 0x5cc02a8ee2890b) (w 0x104c30487cd0122 0x252405840918422 0x242c67387a90526 0x1d0c04880fd0022)) (q (w 0xd941f183ed0d12 0x33c3e4845f1722 0x24618583bf0422 0xf407e801104c9) (w 0x84422f813d077e 0x347a01ec0910616 0x33c74487430856 0xf43b083c30122))) (q (q (w 0xf61088d370422 0x377c048c4d91289 0x46c24083990163 0xf410884130a7a) (w 0x46008881284cb 0x1b4185ca170dd5 0xf0e6ef83f70976 0x13fc47483d900b9)) (q (w 0x2a8c29685330fa6 0x1f041e183c9094a 0x48c09481030c1a 0x1d845208211019e) (w 0x128a02ec03d04ca 0xf0c02e845f06c6 0x1dfc240860d0f82 0x40c0948a41007a)))) (q (q (q (w 0x4406787610246 0xf429e821104ca 0x142c2888dde80bb 0x5dc01a89a684cb) (w 0x102c03080730e86 0x40c2408129082a 0x8446ef80cf12d2 0xf402e87c904ca)) (q (w 0x1743e4813d03ea 0xeb41c28aec806b 0x117c1b28d1f0836 0xd43b084e10826) (w 0xf402e87c904ca 0x36c40b440358422 0x46c04b8a6b1b3e 0x257c3b2403d82e6))) (q (q (w 0x1f0401a877f08ca 0xf402ec4130c1a 0x1d0c1f2803d8efe 0xe141da80610d12) (w 0x1f2436787a9075a 0xc2a0fac0350906 0x290409184bb15c2 0x18343e081f50ec2)) (q (w 0x120c3e483b500da 0x18343e041f5806a 0x1b4132ca170423 0x4a42988ab50617) (w 0x120c3e481230976 0x68c0204363806a 0x22c209873b0083 0x282c08e899114d6))))) (q (q (q (q (w 0x136471d41a38efe 0x29c205803c8787 0xf0c6ef809b015e 0x1cc3a1817300c2) (w 0xf2053c3630ec2 0x4c40a6873b0732 0x5cc030809b02d2 0x1cc3a18087022e)) (q (w 0x377c26c8464822f 0x7d41b280a7022e 0x5a2053c3630ec2 0x46c04b839914d2) (w 0x29c22d8413007a 0x184039874302e6 0x4a41b18761006a 0x4cc138403d9d52))) (q (q (w 0x11ec0b4816f0832 0x26c0b9860d08fe 0x45e59c887c814f 0x2c401a8643014d) (w 0xf421287430836 0x53601a84830f92 0x48c094830b0dd5 0x10840a687611482)) (q (w 0x120c3e4803d083a 0x8c41ae403d806a 0x53619e8acf09e6 0x7d6081860d0f82) (w 0x5bc0b5809b14d1 0x22c72683588617 0x1f040d18a0b08b2 0x1dfc1858335147a)))) (q (q (q (w 0x1d8403089770f52 0x49c033844714a6 0x7d442e8743128e 0x5cc01e8035019e) (w 0x68e42e87430ec2 0x19bc1b1cab51571 0x19c0d180d10976 0x1f2401e8947024e)) (q (w 0x2ad20d1c0350906 0x68c09086d104ca 0xd424187c9007a 0x19bc0268ed484cb) (w 0x1f242968ab9094a 0x9941f2c0350906 0x48405d80cf01b6 0xc72132c03d0346))) (q (q (w 0x109434483b3009a 0x107419a8ae48827 0xecc34181730616 0x484000804d01da) (w 0x2c2185c7610176 0xc741da841b014e 0x1d8420987430616 0x68c09086d104ca)) (q (w 0x190c223803d03ea 0xf601a84830f92 0x1f341bc8b190f95 0x9c1da860908ca) (w 0x33c2238ad1063a 0x48401e876109d6 0xd9467083f4814f 0xec40b98a0b0836))))))) (q (q (q (q (q (q (w 0x42402687c10766 0x33c3bf8121014e 0xf43b0808d09d6 0x8aa058cb3d014f) (w 0x25c04c873b0082 0xa1c05b80ad07c6 0x1dfc0b981570266 0x294c3d480b9011a)) (q (w 0x49c030801f00ee 0x1d8427580a70162 0x106067803d088e 0x29e447482a11471) (w 0x13a423240a78c32 0xd941bb80a70fa6 0x2c341d983b10a52 0x49c1f28a17009a))) (q (q (w 0x1b54374866f00ce 0x34406d8a4106c6 0x111c23480cf0082 0xf4c01a84830f92) (w 0x2a840944041807a 0xd424187c9156a 0x2ae2053c03d07a6 0x4a405380b19542)) (q (w 0x10401a84830f92 0x48c0828210814f 0x2ca020c041014e 0x5a40998433022e) (w 0x2343bf811b012e 0x1d84275805d02e6 0x1a2201ec03d0082 0x33c29984a51406)))) (q (q (q (w 0x1d0c03984250252 0xd424187c9007a 0xeac2d98464807b 0x25c059404186ca) (w 0x330c3738a8080bb 0x228c1ae884706b2 0xc5475b8cc2814f 0x7e42b540b98dce)) (q (w 0x2b9a0d1c591022f 0x16c40d187cb0082 0x2b8c3d481fd0fa6 0x2bcc05c835f046a) (w 0x1294290851d0dce 0x1074053833f158a 0xf427a853d07a6 0x111c01a84830f92))) (q (q (w 0x2ce422e83f48083 0x1f4c0b9808d0b62 0x1dfc52084a90ec2 0x2c843a18041094a) (w 0x106c01e853d09ea 0x14b401a84830f92 0x13d401a84830f92 0xf427a8531007a)) (q (w 0xd601a84830f92 0x2cd201ec231159d 0x18143ea40418cae 0x2ef205cc035014f) (w 0x292466241a3867a 0xdfa0fac54f1512 0x33a201cc03907da 0xfe4435421181c2))))) (q (q (q (q (w 0xbec120824a84cb 0x384010825e8483 0x3743b4424b92fa 0x365c1308220850f) (w 0x1404657884711be 0x17cc6f842a18c32 0x132217dc47908e6 0x1d9a185c4cf0772)) (q (w 0x6145c2431d862e 0xfd604287fe87cb 0x104e40580851081 0x1ec21f2c3e50f45) (w 0x1f1a215c7af112e 0x11663e287d1010a 0x117640388971029 0x95c20284931179))) (q (q (w 0xf7c1ab86510c9e 0xc444bc861912f6 0x134426e887488ff 0x132614189ac8923) (w 0x18cc12a83d90d1d 0x2e24554835f06b2 0x14f61d48532899f 0xcf41ac8313159d)) (q (w 0x375444a8c108ddb 0x1d9c759832d02ea 0x225c01586ed02ba 0x3a64018810d0cc6) (w 0x19ba018c02b112e 0x2e12376c12d1a22 0x1cee2d58dc1183e 0x1d964ce84bb0d1d)))) (q (q (q (w 0x18bc29a83df1175 0x18c4249861912f2 0x27e442384050c32 0x1fd62fb8e028a6b) (w 0x1caa409c22706b1 0x3400b84070c0a 0x2fec437486b8026 0x1e7415e487d93e2)) (q (w 0x33c072844f0efe 0x2e8a3cec365030a 0x20a429848bb82f2 0xb2a414ccb70a5a) (w 0x177a47dc2c912fe 0x1a7c3348cb9087a 0x2516033806d0d36 0x160a4bfcb5108ad))) (q (q (w 0x298c11049918396 0x974479422199e6 0x14d4183831515ba 0x18644408405067a) (w 0x2dfc3e987c70f82 0x23a41b58dfa91e7 0x271435a82ed0cea 0x8d4317436b8b7a)) (q (w 0xb1a1abc31506ae 0x11b414e89270aee 0x28ec486850106d6 0x11b637b838b108e) (w 0x345c422843f06d5 0x1bdc23683410c96 0xdc41d6436b8716 0x11b637383fd0b4e)))))) (q (q (q (q (q (w 0xbb447483d910f5 0xff46d6866e90f7 0x10fc220868f08da 0x1ca4598847908e6) (w 0x1ad435b86b11966 0x24361308b3088db 0x249e26884dd0fd9 0x3c4a4d3c13302d9)) (q (w 0x15d40b149f189be 0x3fe27380fe82c7 0x2282501c6611e35 0x184c77848a182e6) (w 0x28e61c38c7e8c27 0x39aa43bc36d10ed 0xcec5604a3b81a6 0xb4e03b82d294d3))) (q (q (w 0x1f6a063c0e5018d 0x2fba535c81917b2 0x113c5f28e070b3a 0x383253cc31106ca) (w 0x7f2540c4d50a1e 0xc541404a898b3a 0x7f418f8ce48503 0x8744f1431f91d2)) (q (w 0x186c249863093c7 0x203c44b88009547 0x49c0848d8e9573 0xef45508ac18252) (w 0x166a572c4ff156a 0x2af4091459b8842 0x2b040368067142e 0x129c25a86eb077a)))) (q (q (q (w 0x363c58a4aed8966 0x2b0403680670cf2 0x2cd6117855e9633 0x2cf640689731039) (w 0x2caa59fc6631701 0xac4014b2b886a 0x18343f04b47912e 0x2e065c5887296a3)) (q (w 0x204407fc51501fd 0x2a843584ba3912e 0x20cc2448d929773 0x200c07f88110056) (w 0x2e8e27381791746 0x139c634826f0a8d 0x2d1c41986610912 0x9be40888971006))) (q (q (w 0x14dc06b84291bb5 0x1224330817f04de 0x225c4018b471066 0x139c3308b991022) (w 0x200c5a388330912 0x145406bc811112e 0x376a137c6631092 0x14de273842f0de2)) (q (w 0x1f345ccc0e51d11 0x198c2a4853717da 0x9bc06b84831006 0x14542738ba30ea2) (w 0x35b206bc0d702ea 0xfec598426f87fe 0x58c3ba453787fa 0xac3d741638ece))))) (q (q (q (q (w 0x9842c14ba38f7a 0xec1d8426184b2 0x21441f403b8766 0xcce287833297cf) (w 0xbce3e98be305e5 0x1bac5068aa1145d 0x2fbe21d843d1242 0x205c40486710f79)) (q (w 0x2fec2448c1a97f7 0x121e3de84870f7a 0x2f22539ca730245 0xbcc5c9877509c2) (w 0x202424485fb1086 0x205c08682df0fa6 0x121c16e87e70bfe 0x19c43de85270fe2))) (q (q (w 0xb763de85ff102e 0x20d2179c33d1875 0xb744b984878bfa 0x1fc62fd884285bb) (w 0x205a5e4c4dd1bb1 0x13445e442dd85ba 0x333c2ff82dc9793 0x2fee0e1885285bb)) (q (w 0x2fc51e82f50bf1 0x1a6c3398669053a 0x2adc013823b16c6 0x128a05fc54f15f2) (w 0x2b3a17ac13509aa 0x2f9a5fec217066e 0x25cc3de4487890e 0x19c45f38ccf090e)))) (q (q (q (w 0x2dc44f58478890f 0x19c61c584fd1a82 0x114c21d843d19e9 0xe943b249eb88ae) (w 0x1d964ae84ff1442 0x19d45f3c84b1629 0xa125ffc12d10c2 0x1ae40948c0780d2)) (q (w 0x3adc33986751096 0x42408288d514c6 0x13cc0a683050626 0x307e1258c269837) (w 0x5340848bff1835 0x1aac39a8cf2984b 0x31dc0518ab3039a 0x8820e6c6cb05de))) (q (q (w 0x18644fc83071566 0x8c40e68231067a 0x298c0a68109183e 0x13cc19e8a3d11aa) (w 0x13b454141cd984a 0x177c1ef8a0c9877 0x315645c836d08ae 0x2062634ca850ab9)) (q (w 0x12fc5494c7f8bf6 0x1346c74c89895a 0xef45498715024e 0x1df46908a6507f2) (w 0x1c03b836d122e 0x32462a987910f8e 0x33c06f8d7f0ed1 0x7a464888171216))))))))) (q (q (q (q (q (q (q (q (w 0x1e443e38007101a 0x363c51b4c918aa6 0x48c5918128946f 0x93c1f985b69647) (w 0xfce27e8b7c849f 0x2a4c672827f1499 0xecc204897903fa 0x2a84337848505f6)) (q (w 0x274c375810b0d4e 0x21443d86490b76 0x17bc2348b7f0fa6 0xe2c2be8441087e) (w 0x3b241d9427f8be6 0x1cb439786c51542 0x36cc64646498b82 0x8c033866d0d4a))) (q (q (w 0xff449083b311f2 0x9fc3ea865d0c92 0x974220843f0f92 0x17cc1c585810afa) (w 0x167c25f862c84ff 0xda43c683b487fb 0x1f044b98e4286d3 0x2df62ba87fa8f1b)) (q (w 0xd62651c37b08cd 0x2c140ba89af935e 0x1f5419e899f09ea 0x122430085fb0f82) (w 0x16602c866506a2 0x1e321a8c2911079 0x227c02c87a90c02 0x1e3665c86b480b3)))) (q (q (q (w 0xef21e7c4b5079d 0x13dc0bd483d9632 0xbee35282fa82f7 0x1ca41de85a71aad) (w 0x2c164d087c6913f 0x16602c867d0f91 0x121433ec78503f9 0x14b465b83450952)) (q (w 0x22fc1f986a3108e 0xd1616084fd0c32 0x20a23b2ca410ec9 0x32b627e8ac507e6) (w 0xed437283f90729 0xe560908d8f0762 0x1b44a285f316c5 0x14ba4a2c1290bbe))) (q (q (w 0x139c1fb8901173e 0x2ada297c4a51af2 0x19043e5859d1232 0x149c6db852f17ee) (w 0x2f605e85f89203 0x164223860d08b1 0x8d44d68ce4973f 0x21ec659831f1956)) (q (w 0x193c281833f0ff6 0x1f1c0518b31195e 0xd45bf87d30c32 0x149c02c87d10f8a) (w 0x211218fc60b173e 0x9fe02c87d104fe 0x25e4672813d135d 0x9fc280864b12de))))) (q (q (q (q (w 0x1f4c29387fb10f6 0x1f1c02c87d116fe 0x16f45cf87c5006a 0xc7c30587cd0b76) (w 0x1f4c1a287c684ff 0x2e7c3e2803516fe 0x1f2218fc0590fa2 0x14ca13fc31f04fe)) (q (w 0x12f418b831f899e 0x94c12b8582868b 0x2116130835d099f 0x18b213fc27f0641) (w 0xc8625c852b07b2 0x1b3a4d7c6b7113d 0x285c1334b9f86ce 0x13e413f87c10dd6))) (q (q (w 0x10845cf42678a5a 0x29345b28266973f 0x2a3c29684f9173e 0x1864318862d047a) (w 0x99e3d487c5096a 0x19ca22cc05908b1 0x29c22c4bf78676 0x28f4572426784ce)) (q (w 0xcf44518d73173e 0x1f143b2827f0f82 0x116413380a70f52 0x180c3fd42678f92) (w 0x9fc08687c088b3 0x2fec6e147658f8e 0x2e43e384590eca 0x9fc3d487c104ce)))) (q (q (q (w 0xd458244598faa 0x9fc3e487c108b2 0x2e45bf445984ce 0x1f4a05cc0590fa2) (w 0x2e613380b908b2 0x2712133c9a10fa5 0x16443e687cb0efa 0x1d0c14985e30b1a)) (q (w 0x2e45548c590cce 0x188c3e287c90c86 0x16e402c88e90b3a 0x186431888e9047a) (w 0x1f2445189f9006a 0xd942c8856a88b3 0x23fc22887cb10da 0x28323b2c7c50172))) (q (q (w 0xeb41d88421003e 0x1fee30487cc803f 0x33d44f5801f0af6 0xb1c164864f0096) (w 0x1d942fb85ef087a 0xd44518a8f0f8a 0x116413f87c10f92 0x7e13f87c1067a)) (q (w 0x5c431f814902dd 0x194c65884f50206 0x190c2dc827104e6 0x88c13f87c1067a) (w 0x9c62168a6c8293 0x1d0c59084ff15d9 0x5242f288d704e2 0x1d8413f87c10512)))))) (q (q (q (q (q (w 0x1f2425a87d3096e 0x7c25280350f8a 0x12943bf8c310172 0x12dc3b084b50fa6) (w 0x1f2401a87c5003e 0x93410a895a8293 0x12d43e9859d0b56 0x22e45738868849b)) (q (w 0x16443e687cb1232 0x12cc12681490b1a 0x1f1425a87d3094e 0xd43e480b9003e) (w 0x52625488bc803f 0x7c3e38b7f04cd 0x1f443e4827f0f82 0xfe4298401f80b2))) (q (q (w 0x1f0427d810d08f2 0x3172126c7c904fe 0x19dc4a386790a7a 0x9341a4810d024e) (w 0x9fc3e087c9170e 0x1f442348b7f0fa6 0x9363e4853300b2 0x294c2c58b7d18b9)) (q (w 0x49c09189470cee 0x93425a84b9097a 0x7a413f87c1021a 0x11a45bf87d30172) (w 0x2e63e480590fa2 0x19e422089db0b15 0x13dc1a2410f821e 0x99e5b6822a849b)))) (q (q (q (w 0x2e43e3801f014d 0x2efc1b588f2803f 0x2dfc3e9861906ae 0x1f0419e80350f8e) (w 0x29e02c87d104fe 0x1f1a05cc8c31115 0x29c3e280850ff6 0x14fa138c0590fa2)) (q (w 0x1ac434d8a171a8a 0x17d42fb829d0ce6 0x22dc166822f04f2 0x9c40e1835b1a16) (w 0x1f143e0833d00ee 0x29e13f87a9014e 0x70c5118aff0599 0x29c76d4271867a))) (q (q (w 0xd266ae801e84e7 0xdae08686050f8d 0x1f040e18349059a 0xdac66f434984fe) (w 0x1f040e183490b72 0x197413987cd04fe 0x7c3d480a70faa 0x79e02981e6814f)) (q (w 0x1f3400f85270a0d 0x181413f87c70f82 0x35bc1da42738c86 0x179c1a4c41b086a) (w 0x1f2c48c88b90b3a 0x35dc71f436b803e 0xd5c2de85bb11d2 0x178c30c89f90b3a))))) (q (q (q (q (w 0xdac2a9859101ce 0x1f1419e87cd014e 0x9fc13987d50f82 0x9fc69987c081cf) (w 0x22fc049878c86d7 0xcf430c83571d12 0x14f6690889e88b3 0x14fe38c85050772)) (q (w 0x1adc142830717b1 0x16ec22c853f0d82 0x27e442383570b7a 0x39c33187d30c32) (w 0x29c0f4801f0a4e 0xdac234833d0f9a 0x9fc01a87c10f8a 0x34b2073c2730faa))) (q (q (w 0x14fe4fc84598f02 0x1f1c5bf810d0fa6 0x9fc3e080590fa2 0x1f4c56589008b17) (w 0x39c3e285b913f2 0x1f5419e858b006a 0x7c3e087cd04e6 0xe544b340e784fe)) (q (w 0xcf45eb864f0212 0x16e41a485e884e7 0x14bc381836b04e6 0x2dfc33180350f8a) (w 0x9fc00f87c10062 0x29c073858d0aea 0x235200fc0590fa2 0x16620280318442)))) (q (q (q (w 0x2aa425f84ad1179 0x211c20280590432 0xd43e289f906ae 0x1f4c30c88050f8e) (w 0x9fc3e0833d003e 0x29c073858d0aea 0x115200fc0e71db6 0x10542ee4035941a)) (q (w 0x20344ae876880b3 0x39e33188a4814f 0x204210cc5170d91 0x138c0a042218c06) (w 0xf6c48f427389a6 0x70c588864e84ff 0x32443fe4349867a 0xe560798a5086d7))) (q (q (w 0xd8a28bc10516a5 0x112c529452f8da2 0x17762c38b728b17 0xbe2360c483165d) (w 0x1b26310829d0682 0x25da381c7f514cd 0x14bc48580db142e 0x303415f452f80ee)) (q (w 0x5b40a58b388e87 0x20020a5c09902e6 0x229a3b0c02b010a 0x23464e47658cc6) (w 0x1e3626c89948eff 0x209a3d4c8fd1195 0xaf400f47c192e6 0x205c24388088f8b))))))) (q (q (q (q (q (q (w 0x1f265b28aae8f8f 0x202a3e5c4fd1635 0x1f362fd8889112e 0xbd23e8c5b91211) (w 0x236c13142f58a1e 0xd0c12d85bd038e 0x98e1258a1684b7 0x349a1a1c29714c1)) (q (w 0x10ec01183d50212 0x48c2998129087a 0x37c3358b9512ba 0x2c0c4e347d3896e) (w 0xef46788bde8fab 0xfbe1f785b68feb 0x16de40c80851015 0x1fee3b480850ecd))) (q (q (w 0x21a60a080851821 0x21b6029805105ad 0x229640880851005 0xc6c0fe823b055d) (w 0x229e65b84cc8637 0x2032461cb471021 0x1d8440748db96ce 0x7fe25c81fe91e7)) (q (w 0x281a47ec73b10e1 0x37d4755490181c2 0x39462b49099442 0x247e2f8897a9233) (w 0x20324adc2dd1045 0x247422a4967912e 0x1f7c48e867b124a 0x249627386408cf7)))) (q (q (q (w 0x1ada170c2a305c1 0x247c1554995862a 0x1d9c44b8768923f 0x203c3c887fc938f) (w 0x6444d2442b8856 0x2694252849a934b 0x269665286868937 0x24ca003c007003d)) (q (w 0x135400749338546 0x24ec0ad4a0789ca 0x298658f876294a3 0x11b2533c5091b11) (w 0x1a536c91b070e 0x3d450d4ae5926a 0xc443e14a1b8ece 0x2b9e1c68e288f87))) (q (q (w 0xd12478c29711e1 0x13dc76e4aed9546 0x3c2b48ca295ff 0x259e4b387fe960b) (w 0x19d23d4c3110f51 0x284400f4b118896 0x2cbe19e87a89423 0x1da25a3c36d0f5d)) (q (w 0xd3c0b64b7d89da 0x24ec0aa416d8132 0x3bc098816d1826 0x5b66d187bc82ab) (w 0x23fa1a7c3170ed1 0xe1c1c6866f1b4e 0x2dfe07180d50762 0x21ca1b5c36b101d))))) (q (q (q (q (w 0x37c60e4b9f880a 0x292c5528cc497b3 0xcf445f8a21147a 0x1dc5bf8c1c97bf) (w 0x2fee53f88d496ff 0x228c29684ff1079 0x1f52606c4b50efa 0x7bc3b84c57896e)) (q (w 0x2354094830d14c6 0xcf445b83590606 0x1b44be41ef852e 0x330e28e8cd89947) (w 0x2e4425180cb06c1 0x2a8409340cb88be 0x1ac44428c1c8947 0xa5c08682cb037a))) (q (q (w 0x1ac2662c29713ba 0xa5c4ee87f3110a 0x336616f801e910b 0xaea66fc515101d) (w 0x2eea16fc2df01e6 0xcdc5fb4ce1867a 0x339e1a88b5c97ef 0x33a63a089551ca9)) (q (w 0xe2c0868c210f5d 0x33be0fc845e9843 0x43a666cccd003d 0x4344a381270cee) (w 0x2826504801e821f 0x1b3267ac5231d59 0x399c5ca84b706aa 0xf4c43a43558ebe)))) (q (q (q (w 0x15644a84cf78d1e 0x156607285f50be6 0x1eaa4a8c0db142d 0x1b450b8d078c1a) (w 0x190c4c681290246 0x307c00f498d956a 0x53444d8a630212 0x1e1c46a8a3d09e6)) (q (w 0x190c30787ab05ca 0xd742678eb6983f 0x2d7403e44cf86b2 0x1541d04b5d816a) (w 0x1640458983015a 0x1641d08b5c815b 0x1ebc04287b08743 0x177c25a8abc9307))) (q (q (w 0x10742108a0d12fe 0x2c9c51f83ad00ce 0x237a55ec36d0812 0x107429486c50e5a) (w 0x19f633e87b89a1b 0x58268acbe910e9 0x2cb400f8d17861e 0x31c40b74b2d819e)) (q (w 0x25c02a805b016a 0x102c20a8b5c80b7 0xcd413b805b073e 0x7a02dcbbb1ab2) (w 0x5cc02d839f94b2 0x2e8c3d784bd0ebe 0x18243d8848d010a 0x1eec6748527094a)))))) (q (q (q (q (q (w 0x3b2205c3850bfa 0x2a841d881290052 0x105662e8cf10d06 0x2eb41bd83c31615) (w 0x15a40438cf914b3 0xe5c1cd8a2b0e2e 0x1ebc07c84150f62 0x102c29984210a5a)) (q (w 0xe146748173027a 0x18243d84415803e 0x17f43dd8415010a 0x2c2e07286cc882b) (w 0x15a40438a5908c9 0xd44133456982e6 0x1c5c03e8a29137a 0xe6c2b481730ef6))) (q (q (w 0x2e8a133c41b072e 0x32ea02dc7b100b6 0x16c1cd826701ee 0x5cc20a8b0b0f5e) (w 0x108420e838519d2 0x17f43dd840b0a66 0x57e187815e80b7 0x1814133c60b0f0d)) (q (w 0x273c1d8441586b2 0x119455a83651536 0xaf43028e930f7e 0x14b41c2830102da) (w 0x1ebc1cd83970842 0x14cc20e805b06aa 0x7c59684150816 0x1dec234839b02be)))) (q (q (q (w 0x16c1aa87af0ebe 0xe5e2058533083a 0xe5c3d8824d1745 0x14b402d875f06aa) (w 0x1eec2058533083a 0x192c267405b8bfa 0x93625d86e71336 0x387c172821d1141)) (q (w 0x296c07c889b08fa 0x37ac3df435589da 0x874135816f183e 0x5cc4498e1f08fa) (w 0x1dec1aa82e709da 0xe6467b426b8c1e 0x38b40b087170606 0x9ac06780f701e2))) (q (q (w 0x1643bd8355003e 0xe14674805b0c1e 0x2632078c7b111ae 0x166c1de899b1b1e) (w 0x3c627a80f10f5e 0x792173c0851745 0x1a9450b80c3196a 0x1ab435886750d36)) (q (w 0x19c1818df50ce6 0x38b40b0884500da 0x7c06781290246 0x1643bd835504d6) (w 0x33a402d87b70c1e 0xb9c3d887bd070a 0xd9411f80ac8187 0x1efc0b78dc51bd6))))) (q (q (q (q (w 0x2e2c4c6810301e2 0xb9c02c877b0246 0x21142cd8ce902e6 0x2af43da805b0f6e) (w 0xe1427a80c30f5e 0xe6443a40f18f7a 0x1efc0d88c650e2e 0x28ac1968ab5057a)) (q (w 0x39406a801f0cde 0x235c07880cf01c6 0x1ed42cd82e70f62 0x13d406187af157a) (w 0x8fa078c7bd070a 0x1eac1d88a0b06ca 0x10c04980670742 0x1ebc55e87b501e2))) (q (q (w 0x16c3bd81730186 0xb9c3d8838519d2 0x2d6429940c389ea 0x1d7c25b8e67172a) (w 0x129423d845e81e3 0x3c43d783ab0a66 0xd9417387b10186 0x33c23d8462847f)) (q (w 0x1ec41b2823f0252 0x30c07887af05ce 0x1aa44228990847f 0x13e45868c25049a) (w 0x2b8403386050f7e 0x1d7c25d823f0762 0xe1402d87b70186 0x1e1a061c2e70f62)))) (q (q (q (w 0x1814267823f8c1a 0x1edc1c284ab0dce 0x32dc17387b100b6 0x30c298841d0a5a) (w 0xcd420889a684d7 0xd44046835d10ea 0x235c05a80af04ee 0x184135875f02e6)) (q (w 0x33a402d80590ef6 0xb9c3d887bd070a 0x2be06185310836 0x33c22784650f5d) (w 0x2bc1d8812906ca 0xe14061852d094a 0x1b4c3428376815f 0x12a41de86c30cf2))) (q (q (w 0x2192061c52d1636 0x19bc11487290d0a 0x2e244c0868f0d6e 0x2ec06185291552) (w 0x49c368841d0052 0x21141d883b30252 0x1ca400185a68187 0x2a8442584990452)) (q (w 0x108435a868f0d6e 0x2aa45c48981083a 0xe09080670a66 0x2a0c19a8bbb003d) (w 0x5cc246847d02de 0x1ebc3af836508ce 0x14a425a84bd075a 0x149c0678003094a)))))))) (q (q (q (q (q (q (w 0x2114674860f00b2 0x16c3db80af0186 0x2b2001c4f5070a 0xcd46f5835d04ee) (w 0x5cc4c6816f0f7e 0x1dec17684bd0ebe 0xe14674805b00b2 0x48c08184f5015e)) (q (w 0x32d42d340ad8006 0x1a9c50b82290e52 0x1074210868f0d6e 0x14cc5548b891302) (w 0x21140018123015a 0x2bc061806700da 0xe1c2805b0f6e 0xc542428dcf0d0d))) (q (q (w 0xd441af835d05d2 0x1b9c0b980b504ee 0x12a420d841d0ebe 0x14b42988cb7163e) (w 0x211406180610006 0xe143bd8ce9015e 0xe02d80590f6e 0x1661888df912f5)) (q (w 0x7a02dc16d12f1 0x3e400f40ad949e 0x188c0b68311015f 0x17f471087b68187) (w 0x9ae3d887af0872 0x2c5a15ec42f0ec9 0xc4449842e989f6 0xd5630287be85db)))) (q (q (q (w 0x127c1cbc52110e9 0x38b473b82aa8733 0xe861ac835f04aa 0x1912205c4a90a59) (w 0x17fc74387b11162 0x3e607c8a508823 0x13845038e410201 0x105606e8e2c8203)) (q (w 0xd7c4bd822f1bf1 0xc9a227c30d0f0a 0x304444a808d1672 0x10d43318dd51502) (w 0x4f475981770f16 0x10c62188ec288f7 0x7a194c329003d 0xadc00f41a18342))) (q (q (w 0xaee15d801e856f 0x7a0d6c1ad003d 0xb6c00f42b98572 0xafe15f801e85b7) (w 0x7a07ec2a301f9 0x3bc00f40f581ea 0x3ce079801e81df 0x7a159c2b3003d)) (q (w 0x69c00f40fb81f6 0xb6616c801e834f 0x7a191c323003d 0x6a400f4325864a) (w 0x6be0d7801e8353 0xb8a0d8c1b1003d 0xa8c0d942e38546 0x6e615181b88367))))) (q (q (q (q (w 0x7a196c32d003d 0x226400f432b8656 0x1216472801e88fb 0x7a24fc93b003d) (w 0x231c00f44ab929e 0x133e4f3801e896f 0x7a369ca5b003d 0x2b4c00f47659456)) (q (w 0x2266541801e9127 0x7a463ca75003d 0x2cec00f400b8016 0x24c6594801e91cb) (w 0x7a49dcb07003d 0x297400f494f96ea 0x269e5c1801e931b 0x7a0c0c181003d))) (q (q (w 0x30dc00f49cf989a 0x281e605801e93cf 0x7a505cc15003d 0x28c400f4a2997da) (w 0xfc61f8801e9457 0x7a518cd13003d 0x304c00f4a4f9bd2 0x9ee13d801e94a3)) (q (w 0x7a52ccde3003d 0x33f400f4a5b9c4a 0x226e44d801e94bb 0x7a53acd7f003d) (w 0x238c00f49e193c2 0x1c3e387801e91c7 0x7a541ce49003d 0x2bf400f497592ea)))) (q (q (q (w 0x2b4e639801e957b 0x317a0efc1df003d 0x223400f4afd8546 0x2c1e5b9801e911b) (w 0x7a008c2a30021 0xa8c05c47998f32 0x2ca661d801e8173 0x7a3a1c743003d)) (q (w 0x286c00f4395872a 0x17762ee801e9437 0x7a33dc2a30cf5 0xb7c00f415582aa) (w 0x7e07c801e85bf 0x1b6a07cc2a30201 0x40619e88d514c6 0xa8e1ba88ab154d))) (q (q (w 0x8e01180211299 0x1b6e40385fd1005 0x211a455c1091b01 0x2a9e30c864f173e) (w 0x2cb629b826f0765 0x2cee08c81150e55 0x15ca42bc34110ad 0x2d662d685eb07c6)) (q (w 0xd0415680e116a5 0xa5c46e8ee110ae 0xab608481050386 0x18ea0c7c0e1031d) (w 0x41433a43419122 0x184e30986168c77 0x215e36d88971021 0x33ba448c3230f89)))))) (q (q (q (q (q (w 0xc1c4ca4b5d8906 0x143426a88ba932b 0x19bc4258bea8a1b 0xce43dc86b11a22) (w 0x2faa45dca21025a 0x2dd63768b7381a2 0x2e0e33a84090b4d 0x19cc35a82290e42)) (q (w 0x72414e887b138a 0x16f416682c90af6 0x2e2e4238a3d13f2 0x265435a87291705) (w 0x21cc5518229060e 0x3a242134b8390f6 0x169c1b883b5017e 0x2a8428283b90452))) (q (q (w 0x1bcc39087130cea 0x19cc10d86b50d62 0x2e0c2bd88b7053a 0x16ec56f8b8b0212) (w 0x18641ab89f90b7a 0xd6210dc847147a 0x149c10d431d863a 0x314a213c33d03d2)) (q (w 0x25e44fc88470962 0x1bcc26289788de7 0x2a8c5da46f3862e 0x285a5c1c97903fa) (w 0x153c10d8b8b1e1a 0x14141dc82290b4e 0x265435887190e52 0x1bcc5c18311060e)))) (q (q (q (w 0x211c2dd85bd06ae 0x11a4293861913f2 0x5d4653421b867a 0x2e5678587fc8e33) (w 0x1ebc56f8ecf1005 0x295a5cac7fd172a 0x49a52bc2c70bea 0x8d459a4b9f87d2)) (q (w 0x16e463e835c966b 0xcf42138bbf0cce 0x188c32185910c1e 0x7fc3ff4ba38c32) (w 0x109c5df8d77062a 0x7fe47486190c5e 0x9c2213cba30b3a 0x86c42384f5091e))) (q (q (w 0x2e8e19e8b950c1e 0x2b7403b8a6314f5 0x14d42028315060e 0x2e8c53dc84713f2) (w 0xd725f6c33d0f5e 0xd5c56e8c0b94c6 0x4f45c183070c32 0x7344fc8405063a)) (q (w 0x2fb419e884703d2 0x1ebc5dd8426863b 0x109e18e833d1746 0xc444e2859f03fd) (w 0xd6470784f9062a 0x1ffc40089f9108e 0xc7410d842717da 0x14120ffcb95067a))))) (q (q (q (q (w 0x194424c86e90e22 0x2f4c4dd421b8bf2 0x205a18ecb3f1a5e 0x225c24344278dfe) (w 0x1ba60e18a56890f 0x1ba419a89131b69 0x49406782ba8dd3 0x1c4624081031dd6)) (q (w 0x21da489c7fb0ee5 0x9252bc36d15aa 0x9614280950846 0xc441878b7d102d) (w 0x24245848674812b 0x1dc09480e101a6 0x2cfe1ef85a695ab 0x2df6188863112f6))) (q (q (w 0x2df25d1cb0d1051 0x22fc35b8b7d8e52 0x186456a818b1442 0x2f4e351868e95ab) (w 0x130640c81030981 0xc443b48925102d 0x30d2492c301061e 0x12d4176831114f2)) (q (w 0xf2c0c88b3e94f3 0x155259fc217194a 0x13ec5764555941a 0x1ecc0b6875f0a5a) (w 0x17c43174aed8f62 0x2d865b0857297db 0x18d631a8e69096d 0x2c8e5918d111991)))) (q (q (q (w 0x1ef425e8aed0f79 0x2642576c527027a 0x1d024c8c3930dea 0x1c047374c139aea) (w 0x186431881fd07be 0x25bc35682fa8e03 0x564099822b04a2 0x32b43d984e102ea)) (q (w 0x1dec56f838b10f6 0xc54183862302da 0xc0406187c5035e 0x30e3da82e70622) (w 0x182c2c385b50f55 0xcf422c8bbe85f7 0x30c5c14459821a 0x2cc4281813d190a))) (q (q (w 0xb9c5e880850f5e 0x7f43c281828187 0x1864311816d0c62 0x30c0c1c339067e) (w 0x30e1738b310a06 0x1c0418a8cd50b01 0x65423985f3087e 0xce4061864b0716)) (q (w 0xb9c30c8459067e 0x2e0c43d896e8187 0x140c2de808512c2 0x211c4fc838b09fa) (w 0x61c2e70186 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,896308692944429096),(2,10847144930335655264275),(3,1026874047126208553),(5,1026939476591665204),(7,119860593524869),(8,85771907293237),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,544757999005658408721193205812),(17,382835106726879237),(18,413828221588305785956144592261692193292293),(21,139102516093015),(22,7674764365205163180177),(24,38387490409358886655418412),(26,25692551701197325070286852),(27,139649050722388),(28,14228693133),(29,11953940565910712549380),(30,279256715693006870),(32,140204712829133),(43,1139536064345866327),(44,68726724927524),(45,76168525444361773663354920),(46,7674638256168252833927),(49,1476534279),(55,55528357437445),(56,2751643665),(63,11275468937),(64,55531042119757),(66,8120885333),(71,10773348932546904498180),(72,122060489269405),(73,450567),(74,8154424768003639320629),(81,8523726907),(83,8265105201110352314453),(84,1823980390281453574),(85,56630687998007),(86,1013428127953821748),(87,117108525670452),(88,4685909895565073858569),(92,77380587548294986983604277),(94,549493036112060435),(95,2089338273617826009991372601466886),(96,1270064574820999191),(97,6198678032446451802152),(99,77380587498685013277835317),(100,1842018980395655174),(101,549711876443434445572976844934),(107,1139537164662710374),(108,1787975784867209222),(115,9335124485567065891024),(119,86321663205428),(120,756690505815466024),(121,117107988783156),(122,86321663090740),(124,8302030241947182080053),(125,117107988668468),(126,702643465285042229),(127,1139534415212552337),(128,222109872087069),(135,123627312207287356209160232),(136,140204376522806),(139,8707908163813171175630),(150,2751700997),(151,698225990771489792647269351442),(159,139103723774005),(160,981902380337037398),(161,9150418318860917334084),(162,9445872502344801468436),(164,309518561276412066017508425774),(165,67103057689934427164221585),(166,8523276310),(169,139104060448988),(170,631416521395998294261552521268),(174,9445872500154771120212),(175,5771796509),(176,47283026960404),(177,47152682302493003382161436),(178,986407079945412756),(182,1134999475543580712),(189,53332421566534),(190,9187307307257403064453),(191,118761551700173),(192,1148557008569606196),(193,415995005992888739811604029480),(198,463926289976598566),(199,29140413915141),(203,486444291670253573),(205,10773132750418941878276),(206,10773348923201055662084),(207,10773348927599370608644),(208,95119098552372),(209,69822679687185),(211,92919806599220),(212,125905424130100),(214,828757449729155124),(215,125905692565556),(216,125905155432500),(217,774711505958502453),(218,1026915284316102788),(219,3763527634444255330344),(220,1026915284114505781),(229,10846928735012546469894),(230,572013234279079976),(231,10847144912193109417990),(239,990910679572701236),(240,9445881522748061950049),(241,238717171281338376),(242,88255274419400942389723140),(243,1035927981531652233),(245,178676478173188),(246,6913040431),(247,4685932392124344598534),(248,9371765713852779126825),(250,31133566358615309953417220),(252,1031444175731146949),(253,17531453724441157293981700),(254,69827377856572),(255,7821991513133123534903),(256,828762947890700311),(259,56630687809591),(264,216057591799814),(268,9445881507354093674656),(269,21103969129722450078963269558885302290),(271,1135024216435089460),(272,140202094674006),(274,60480052510807),(275,117108928127037),(276,68726725271643),(277,102266259734690),(284,69827176136751),(287,1144032514126897192),(288,105016045478050),(289,9335065929974743072916),(290,557139818688925406588511952949),(293,3691421701),(294,2251602510973384617794787112173597),(295,138554371768461),(301,572013781216280623),(303,30240126828564),(304,56629546967087),(305,218256749535255),(306,56630687965263),(307,1144041310219919400),(309,9187442435587121274920),(310,8818507533770757832839),(311,69827377619015),(312,67103352950395507508174889),(313,9335065932723589333078),(317,1031427681043161140),(319,68727664648261),(320,8388976657),(323,963856087936049173),(330,6308945939),(336,314474552673895213422917165100),(337,454910295165534213),(338,2287634981210210484228),(342,38387195049770779981193239),(344,2140043014223769698320),(345,103916265185332),(346,1116971880478941278),(347,103366442385460),(348,103366442254388),(349,101166076821556),(350,1139534415682797773),(351,846777896022474804),(359,14811038588914363713847305),(360,572013783363805225),(361,463924643527835657),(362,26296350447140000023855108),(364,101717107875892),(365,136901614297140),(366,138555177050236),(367,9187437908347726225460),(368,101717040758837),(369,136351858475061),(371,756672915240050728),(372,6510272591),(374,68725651185684),(376,103907406004244),(377,69825297309751),(378,15101288605),(379,13429792702690895822924),(381,8523427178735980961832),(382,68725986992205),(383,9150620954450769625110),(389,12839492374438441811996),(396,103366442377268),(397,572025875709927444),(398,1139534415213011132),(399,4612122918174818156604),(400,563017030140936269),(401,103916399468596),(402,139100906020916),(403,1139514621251829917),(404,103915459944500),(405,139100905906228),(406,139100905775156),(407,1139534415682830481),(408,47833453879334),(409,9445746396066469290144),(416,9445872479806021214293),(417,255033179546553311831286497284),(418,563003285775695901),(420,572017632728244265),(423,963856090553565245),(424,102266460979345),(425,55531914666061),(426,118208775307304),(427,68727664525357),(429,56628540153892),(432,887298196832829572),(433,1783495277937262621),(436,68726255362056),(437,1026938377012428841),(447,116561924366468),(448,125358017388676),(449,125358554259588),(457,60480052453383),(458,9298118361792853803060),(459,8228229759804418359336),(460,8228243270603300470824),(462,126458200178887),(463,990910679572783156),(464,3320765255824123011092),(465,136904499298358),(466,3020234781),(478,224306412503116),(480,923326993851793540),(481,8080633258976881049740),(482,224855966539780),(483,932334193106534532),(485,68726724976693),(486,986377388634980484),(487,563003285574426692),(488,119860593524899),(491,51132458631176),(498,127008962273404),(499,127558718464205),(500,116557896908809),(503,1135037413527888044),(504,6788964824610383765556),(505,572025878663061551),(506,1008922872884494423),(510,563017030409297997),(513,38387453479846891496267846),(515,9334710100518767632471),(516,6778568709),(517,68725987065947),(519,9150661540731674001528),(520,136900472741928),(521,1144050659022061655),(522,3557138461),(531,138546787303478),(533,76472970769809786620526645),(536,8302016734450324480084),(539,1153060608667254845),(545,3020234788),(546,14351972260597132320786),(549,22542538678277),(551,8389042221),(558,1139547059529613432),(565,1139547610225058005),(566,2576175537620022149189554646925356),(567,139103590686933),(573,9335065927771961303124),(574,1139511871331794996),(575,572025878998401077),(578,1139511871331672116),(579,8322211925),(584,8302030245798761267240),(587,68725986951197),(589,65289853135170858488602665),(591,851275997957562420),(592,42207532655818064223487422742362464392),(593,26642399250),(597,101166680801332),(599,127558718357541),(603,1139514621251829812),(605,6510190621),(608,626465669851691874997475393559),(612,68722228437009),(613,140204644991030),(614,37480131907821365579317276),(615,1031425479670800436),(632,1135030266232471708),(633,8523317303),(643,567510184340676663),(644,319495),(646,1148541614735728785),(649,77380661308244735987212496),(651,255033179546539802133392449540),(658,46733808074805),(663,572010482681323549),(666,572025878998401084),(667,69827377635407),(668,463924641380319239),(670,123315045696584903777943596),(671,38388006922701498220994582),(672,1787940598146211846),(680,1139532766214004893),(682,30528513243084473218678788),(683,105015642783906),(684,55531981676597),(692,7859240803245103390853),(709,207989644148403042586919583750),(715,247614305093047989055162392584),(716,126452293746742),(717,6510256205),(729,1220616),(730,1044962115666501687),(731,1144031967324389497),(741,8412634140247971733645),(743,1144045712428351662),(745,139102583545977),(746,121502813560914),(749,572017632728301606),(750,127008962355252),(751,55531042127892),(777,633901773859728835223649714389),(782,53332018872397),(786,37782953708079925550268453),(787,9372080965826292457557),(794,5132034007548267252140013348208692),(795,118479379365666524575940649),(797,1823988087198367748),(802,136900472979496),(803,4058747614811174461495),(804,38085258900412034638528530),(820,213856219611140),(821,436895898602283028),(822,216055242866692),(823,218254266122244),(824,6789226047682825166935),(825,213858904293420),(826,222652312633348),(827,47832446869511),(828,224851335888900),(829,8412535012123069562933),(830,1819524076835168316),(831,3350799),(832,55528558764037),(833,3252501),(834,56631627014151),(835,4648863265240792809516),(836,6510116881),(837,3252503),(838,1220649),(839,3320765255823988736044),(840,68726255132717),(841,3186971),(844,3350811),(846,3252517),(848,3350821),(849,69827176439887),(851,3252519),(853,3350823),(854,216057927548972),(855,14646976032994075500562),(856,217707194990636),(857,14499402080404399087634),(858,222105241501740),(859,224854020571180),(862,3689614556259667820550),(864,9445746396066402181280),(865,213861052039244),(866,216060075294796),(867,220458121805900),(868,571990141984759834),(869,37478951172067865758367772),(870,414377900197380116),(871,5369266217),(872,6510190600),(873,1139529467276009524),(874,3252549),(875,3318085),(876,274744867983368198),(877,116556286443604),(879,6493974569610130817159),(880,3285319),(881,56631425687559),(883,222657145061452),(884,77380661294669605875671081),(885,217709342736460),(886,1787976883573596178),(887,15052948535398095282194),(888,9335065933273747808416),(889,38388006922706447633989661),(890,162179911401478),(891,56630687752199),(892,224855832272902),(893,14610384303066133938244),(894,216060880781411),(895,138552894521398),(897,47832447131655),(898,222653050929158),(899,1002769818758124531896023425045),(900,37480242601799905253621788),(901,3318111),(903,1153060607593242676),(904,36890458415879869743817126972372623368),(906,2751627281),(907,756685010740740136),(908,1153045214564819101),(909,1026900988382969956),(910,954843394345042004),(911,1134987379439861884),(913,1143994578694602878),(914,628945781760990156851004973196),(917,963850593599782998),(920,819735405523927094),(923,1035908187637710950),(924,1008886589873487968),(925,1139537714687484116),(926,572010484828807197),(927,657604719426961424),(929,574473397238435683150463270964),(931,1153060607526371541),(937,1564732),(941,136897653825577),(942,1139532212699037724),(944,1139536058171293783),(946,118208037281844),(952,30829748429675369062522886),(956,8301958157414907936913),(958,68726255427661),(959,564567156693232331873968038020),(960,4095641094161963606038),(962,892973),(963,1144014372185038888),(964,8781650092566124806215),(966,8080633274370245238932),(968,55531041890345),(969,68725181653069),(970,1116992771199787049),(971,69825498636367),(972,1031441425005322292),(973,136351858475049),(974,8449342941223417585685),(976,1837521980522930254),(978,463926291520200745),(980,562984041973194793),(982,563017030140862524),(988,222109872152620),(992,8486529149602854527017),(993,563005483322351657),(994,103365100077108),(995,138552828133500),(996,3726656680789526347782),(997,572025878663061589),(998,139104932757630),(999,563017029469773901),(1000,77380550659309886483300463),(1001,53332018651165),(1002,454916894853079060),(1003,18135842856281024290144260),(1009,8449599696438547423365),(1013,18135842856281025699545094),(1014,1117012568181407864),(1015,414377898989232148),(1016,138555176239228),(1017,32989040254996),(1018,123325043858897201502191633),(1019,1116972980930379896),(1020,250093509938992619872183500836),(1021,963886878959804444),(1026,8560329651539981877303),(1033,117108928127038),(1039,67627347927078),(1044,4612122919272182038572),(1048,8389402701),(1052,1787980734951243780),(1053,68725986926609),(1054,405370700942639159),(1058,6912786479),(1059,69827377741886),(1060,9445872500154973225117),(1061,222653050953734),(1062,59929893929037),(1063,46733271146546),(1064,46733271162933),(1065,463909248217432086),(1066,5704687638),(1067,9335088446873300566118),(1068,5838921748),(1069,1144039658134085701),(1070,180241),(1071,110016824832371831576494100),(1072,222105040134173),(1073,8301953676907440742550),(1074,1639370194458026028),(1075,34088551882774),(1076,8043744303019680432249),(1077,140204712419449),(1078,855785096552194183),(1079,60480052568134),(1080,140754468774108),(1081,3542202753600629358668),(1082,981897982156013608),(1083,55531511914532),(1084,139103792046276),(1085,69827377602630),(1086,13503584172140067930182),(1087,549700692219197857197966205078),(1088,69827176415287),(1089,28715161434176124608938005),(1090,37781145733485025370161193),(1091,139654687866966),(1092,16711139414),(1093,1153060608197492924),(1094,959370087072161844),(1095,9335034403677772824780),(1096,842263300809064500),(1097,140204712501300),(1098,1153060606586618013),(1099,16979255381),(1100,990909029164490804),(1101,1139527816062410804),(1102,9445872500154771898583),(1103,123315045737117300424278060),(1104,67102135271651103778979985),(1105,69825498669118),(1106,1035945576267456614),(1107,307038449662306733038871625756),(1108,136349106503689),(1109,30239321391111),(1110,1148557008301629628),(1111,1116993323036344440),(1112,69825498636343),(1113,14429741110),(1114,3394583752918373408805),(1115,69822679760934),(1116,59380540940373),(1117,4685864842527376744477),(1118,4095636601008770613294),(1119,8523849787),(1120,38084963802053049397657676),(1121,1139537163924217958),(1122,463926290647785513),(1123,68916889244796380622594100),(1124,117111142457365),(1125,32989040255012),(1126,68723168157732),(1127,140202431127709),(1128,103912238432364),(1129,572010484829143110),(1130,8523276336),(1131,139102919516317),(1132,12684083248),(1133,1139533865389334624),(1134,34088551882790),(1135,13503588686185123004494),(1136,486444291267928132),(1137,1139511871331786804),(1138,7859141733400089698356),(1139,51682885673030),(1140,69827377856604),(1141,69822679785510),(1142,55531041947701),(1143,54431530385428),(1144,68723168157716),(1145,1139536064412590180),(1146,7674638254518985408648),(1147,68723168157725),(1148,5369282601),(1149,88859811125191751070040070),(1150,1153060608331784404),(1151,55531511914578),(1152,3320765255823652986886),(1153,572024229395554372),(1154,8560320664684242878556),(1155,8412535003326976540692),(1156,222109872070697),(1157,335892),(1158,572025878461538351),(1159,139099160354837),(1160,4021845109566949605384),(1161,1117010369560412188),(1162,56631426015279),(1163,4698177577),(1164,563003285574426677),(1165,4686022489958167199788),(1166,1026920776303419446),(1167,563009331076177940),(1168,56631426146372),(1169,1071986469256175665),(1170,77379960331966627763953717),(1171,9150598491986426708088),(1172,46732935602212),(1173,32988905766917),(1174,1116978477548609557),(1175,127558718095429),(1176,959348643239198748),(1177,6198669009303070220328),(1178,68725986992181),(1179,563009333223923732),(1180,563009333827764284),(1181,8412548518521824772136),(1182,1143993478645817425),(1183,68725651431484),(1184,563000536661000252),(1185,141303955308668),(1186,3726625146244541251604),(1187,180229),(1188,1122324),(1189,139103792046244),(1190,382843355278901268),(1191,6198813155830515793960),(1192,1787959290582196245),(1193,104466222637213),(1194,11275468809),(1195,69825297104947),(1196,572008833883758630),(1197,138555176222816),(1198,53332622876701),(1199,12684615735),(1200,8389115933),(1201,4161151021),(1202,53332622745609),(1203,1139533865390080096),(1204,1220630),(1205,6715317457704702353462),(1206,8388976681),(1207,38388006886672702141603886),(1208,30240126844950),(1209,56630687752233),(1210,1044961021926613044),(1211,335894),(1212,69827377725500),(1213,68727664902197),(1214,3556835333),(1215,3394583758416938303494),(1216,217711691661358),(1217,963886879765110824),(1218,9371981886633818906665),(1219,8412372896833289756741),(1220,1144002826575265808),(1221,55528894308390),(1222,990910679572586548),(1223,86321730322579),(1224,2231320098346495898979002078175250),(1225,9335174028461703037104),(1226,224858516987950),(1227,46732801359901),(1228,4026867729),(1229,4649007398023202455628),(1230,8523309085),(1231,69827377741879),(1232,572025878663061559),(1233,127558718431395),(1234,311998671156311763243715887140),(1235,1031425480274780212),(1236,140204376522854),(1237,633900261816956547207403905144),(1238,8389001245),(1239,309515236103133249541041930284),(1240,9445746397716005191887),(1241,123157584216160),(1242,3221561382),(1243,495452589698629654),(1244,819740899793092629),(1245,1139534415213011140),(1246,936844940499099784),(1247,562996686692261908),(1248,55531041751060),(1249,9150287691929185353813),(1250,38387490413869084560539692),(1251,1139528367697264668),(1252,140199007273000),(1253,9445746397715736682656),(1254,9445746394417134690464),(1255,959367887042158644),(1256,463922444504588329),(1257,56631157776406),(1258,109408319979558),(1259,77380587629359230856429781),(1260,140754468774076),(1261,56630687973398),(1262,562979093835259945),(1263,56630687997974),(1264,9408979012007419461684),(1265,138551150108828),(1266,563009332753956893),(1267,959351393092788276),(1268,60480052568102),(1269,414377900196921350),(1270,8301827554674377588872),(1271,66497856797758229383905413),(1272,1139532216055480416),(1273,9298010288047657279635),(1274,8781650092566125265041),(1275,1139534415280119956),(1276,69827377872958),(1277,1135007172124975158),(1278,1135033560404377661),(1279,1135032458745126981),(1280,9445872506201682968733),(1281,1139547610023633084),(1282,69825297080375),(1283,1031424931324395572),(1284,103366442131508),(1285,9408636703796895031348),(1286,3136320334185749331972),(1287,572010484829167671),(1288,56826302378620841930293300),(1289,382843355748802580),(1290,31131979875570177766735876),(1291,218256749289476),(1292,4685972948162437439538),(1293,7822090597270244720668),(1294,495452590638030889),(1295,3173083187703512612868),(1296,8523210793),(1297,572013782222954537),(1298,572018182081609791),(1299,118478530806414892184436742),(1300,1153060607525888052),(1301,1153060607123234868),(1302,50583239802909),(1303,56629412298759),(1304,139103321694260),(1305,110016861820443818581393452),(1306,68725651152941),(1307,30830781623002576042762246),(1308,53332153065494),(1309,3557064723),(1310,4161200147),(1311,53332421550148),(1312,69825498669085),(1313,69825498669141),(1314,8560320664684377120860),(1315,15053106167432971141196),(1316,56631627628551),(1317,3691323399),(1318,4021840617514677665836),(1319,9408979010358152020020),(1320,9408623198495906701364),(1321,25389360799403214108672004),(1322,108313439338637),(1323,563005484463267876),(1324,101166009712692),(1325,8560320691076481712180),(1326,1121522215525097524),(1327,1117015317564457080),(1328,6715317473098133651510),(1329,69822679752751),(1330,55531042111529),(1331,252556090025591047795347881988),(1332,3691372566),(1333,9371909859826039488560),(1334,172884214057994752155053207096002064269356),(1335,8523317307),(1336,68725986992208),(1337,120960776314902),(1338,76472970819325192528101428),(1339,68725651243067),(1340,8560320643241886785589),(1341,4686036000754901639209),(1342,1116978477884440637),(1343,69827176046639),(1344,1153045214363517085),(1345,9445872497402972487732),(1346,4575283472122610548780),(1347,4575283472122811891761),(1348,130300651741244),(1349,77379960255384546129690686),(1350,59380406648917),(1351,69825498677327),(1352,47831507435527),(1353,3542180230654153293840),(1354,19042574141505591390339090),(1355,1639378441399271473),(1356,14429241398),(1357,108312969494662),(1358,8523427206229543993549),(1359,8389091383),(1360,26642366473),(1361,68725852823612),(1362,5704589317),(1363,38388006891177951707627582),(1364,8389361723),(1365,59380540940324),(1366,121502813577301),(1367,30528771529027799841030148),(1368,56631426277455),(1369,572024229395554366),(1370,1783495277937418316),(1371,59380540940356),(1372,1139536064413335652),(1373,55531578957860),(1374,485316626136606957356293267508),(1375,4575283473772683313201),(1376,224855832584200),(1377,69826370822199),(1378,8523595835),(1379,454917444675936324),(1380,490947890089598984),(1381,1548350),(1382,136903559659574),(1383,34088551809046),(1384,25389360799404313821626372),(1385,959367886638841884),(1386,4686036001307207573545),(1387,932341890627543180),(1388,127008023109777),(1389,140204712886460),(1390,4095636594410358423596),(1391,69825901289527),(1392,6510207044),(1393,222105241526313),(1394,8412278300897062854697),(1395,27204041057646836273700885),(1396,968354193227153534),(1397,8523218991),(1398,9298122875835357921309),(1399,136353871233078),(1400,4161232925),(1401,38386863166017186210103340),(1402,50583642480708),(1403,7932757550916841234487),(1404,56631627382820),(1405,9445746394417000456352),(1406,851272699623800885),(1407,53332421566486),(1408,1026939476591673476),(1409,6510313551),(1410,65894427121817113412665477),(1411,127558718169140),(1412,56627600588807),(1413,414377900197380149),(1414,1824027674583752780),(1415,15089670863666976956420),(1416,14942047368181589360646),(1417,34088820334630),(1418,3691151379),(1419,6510329935),(1420,27448221751),(1421,68725987065941),(1422,56630687858729),(1423,68725987065885),(1424,6510329873),(1425,224855966785577),(1426,9297978721614351212598),(1427,55531042029576),(1428,1139527816867717172),(1429,8301823051074750234764),(1430,69827377618952),(1431,572025875844210729),(1432,69827377872990),(1433,66498484090639526938181777),(1434,55531914272813),(1435,117110270566547),(1436,936844940499099788),(1437,963870935705747542),(1438,8486511197877111808041),(1439,13429792686745225437225),(1440,436899747228983351),(1441,1121465582286725161),(1442,68726255534157),(1443,954855486757838888),(1444,3557105669),(1445,12027736550504988786756),(1446,56631426293839),(1447,56628540227631),(1448,126458266435638),(1449,255033179546539802133392408580),(1450,56631426162767),(1451,8191075029339883053191),(1452,9445777926760680521892),(1453,11953940565911384195142),(1454,69219305198682468769243342),(1455,1139528367697477686),(1456,70126147029229946415054908),(1457,88255311515560969450618884),(1458,55531511914501),(1459,1139533859148005463),(1460,12281954406),(1461,130298906689604),(1462,62870636653085369849487496),(1463,1139536614571606189),(1464,56631157776422),(1465,5838708755),(1466,218258896920605),(1467,4575283472122610548773),(1468,138553968279676),(1469,55531914567716),(1470,15053106181177336045612),(1471,309515538408406657989771452457),(1472,29017724939481407440912404),(1473,314474552452552297287644577820),(1474,139103724937380),(1475,68725987041367),(1476,8389361709),(1477,38388006922687753855795222),(1478,47834259308599),(1479,136351723798648),(1480,120960776315013),(1481,3557007382),(1482,963886877013344311),(1483,8302034751047588880529),(1484,5704687633),(1485,1153061707239112879),(1486,9371648620262064889941),(1487,116557896908822),(1488,8302034753247350751377),(1489,1002769819828053696521164931116),(1490,9335065933273747423377),(1491,8301967182757513920662),(1492,9194487876),(1493,1153061707440578750),(1494,1031445275242299525),(1495,1153061708313141438),(1496,1824005679787065348),(1497,1139540462392541341),(1498,32946770778245046251143196),(1499,1139547610023633044),(1500,261234070107865097),(1501,8389115957),(1502,4161085457),(1503,69827176546359),(1504,9999933495),(1505,9445881507353825247377),(1506,486444289657118765),(1507,999917878962151559),(1508,9298172444576103121020),(1509,69822679760918),(1510,38386604776471821335707652),(1511,1153045214430691535),(1512,572025879535558743),(1513,314473645795058552065656995884),(1514,8191286718314249896071),(1515,69826370789398),(1516,391859900516737053),(1517,1148541614803345562),(1518,1153061706232332450),(1519,4686035991408582950953),(1520,129757943210147),(1521,69824827285557),(1522,68726725247029),(1523,1823988087601127430),(1524,7563957791726800871560),(1525,5838635027),(1526,68726724984883),(1527,31133455799766751480676356),(1528,1117020816129425449),(1529,9445881511201579065520),(1530,10847149437785720930344),(1531,213859239911468),(1532,140204712960220),(1533,69827176095791),(1534,3959873558),(1535,30239321464838),(1536,1148557009039925461),(1537,30829748465705265861550086),(1538,4021840609816753848364),(1539,91880170278820815613009925),(1540,1157564758855778429),(1541,69823149563951),(1542,38388006913699798067953719),(1543,47834460512309),(1544,981901280825409620),(1545,9408852908465583357968),(1547,116558701961237),(1548,255032272667680624427061526532),(1549,69822679679005),(1550,47832447131668),(1551,626462041893668431990371590184),(1552,7822176148620935880744),(1553,1837528577726980174),(1554,8523276317),(1555,2250741493062791380996),(1556,136354944974902),(1557,129757876101284),(1558,139104932896988),(1559,88859848212345678522023942),(1560,9335115471767049879709),(1561,140204712960188),(1562,563003285440069692),(1564,423386197889835030),(1566,3557007377),(1567,9150598491985956544632),(1568,563017029805056045),(1569,563000534513369133),(1570,8302025743299115614368),(1571,139104932896980),(1572,139103590449315),(1573,1153061699252314167),(1575,828762948495523990),(1576,1044961021859758229),(1578,31133566480228441200312324),(1579,454916894382858260),(1580,6510313489),(1581,4649079455616703496238),(1582,5839044627),(1584,6912925715),(1585,139650258681976),(1587,28715308972093318854197292),(1588,307039658735686782861233913900),(1589,69825498677335),(1590,1144000075715485717),(1591,563000536660934676),(1594,9408956494009484279928),(1595,33539064520742),(1596,1139538264174731440),(1597,1139534415213011092),(1599,136903559987286),(1600,139103590645948),(1601,60480052543575),(1603,990909025942634566),(1604,37782474056700813969571856),(1605,968354193227153462),(1606,10846928735012546469897),(1607,14429741119),(1608,963825851366547497),(1609,47832447107091),(1610,563017029335531597),(1611,139650258681958),(1612,88255274414892394825711620),(1613,14315123789751604518916),(1614,8412706206641256824964),(1615,139653479907382),(1616,43981874462725),(1617,434181),(1618,68723436593188),(1620,14757823148216879308818),(1621,68727664771117),(1623,69826371084375),(1624,572017629976780822),(1625,38386900045993434027507756),(1626,88859848225856477404135430),(1627,6510329933),(1628,222656809050118),(1630,16710942774),(1631,30829305680793252013326340),(1632,1013428127954141332),(1633,8265145765950108827744),(1634,4612077863484497764393),(1635,1013430876867567812),(1636,224853684822022),(1637,8412679160296561352741),(1638,64382531621706973752041524),(1639,138555176222774),(1640,136901412503606),(1641,222105040191532),(1642,17531416839961858464342022),(1643,16711139430),(1644,136901614182452),(1645,3320765255821304053764),(1646,222105375793193),(1647,1026944425064693846),(1648,69827377422389),(1649,46733808017437),(1650,29017651170518961356374044),(1651,62871005538427247334113413),(1653,1148554259388268664),(1654,68727664844845),(1656,1783478785128718412),(1657,1648378493358686257),(1658,9408771827179080302737),(1661,47832917008437),(1663,139652406165558),(1664,454892702644117512),(1665,572024229798330447),(1666,463904850171043881),(1667,118208774717480),(1668,572024229798355023),(1669,463901001410486280),(1670,314473645979557527348140712012),(1671,15089900570890291265540),(1672,5838807047),(1674,4422075378091184618808471089905704),(1675,47282557001748),(1676,68725584339012),(1677,47834460635191),(1678,25389988096791959916683270),(1679,1013428127954239645),(1680,68726255476821),(1681,55531042029609),(1682,46730720731144),(1684,77379554490085665703985309),(1685,391851654649405462),(1686,47833453936695),(1687,1139534415213011077),(1688,14905203422929881440260),(1692,69825901322327),(1693,10773132750418941878293),(1695,224854221955118),(1696,572013783833829438),(1698,454917444138770437),(1701,29319956398883714076131332),(1705,463926292795170823),(1707,68726725238869),(1708,8389042224),(1710,1153061708313141311),(1711,722987208006830026910370938884),(1712,3221561380),(1715,55528357437448),(1716,68725584339004),(1717,441403896880578610),(1720,1144038011215790096),(1722,140202833838225),(1723,8389492795),(1725,454916894853079117),(1729,441397847553171511),(1731,563005484597682205),(1733,26391030702085),(1734,68726724984891),(1735,224855832305670),(1736,29017540436006924852527112),(1738,7305658333200229924999),(1740,100616589262888),(1742,1117016417612955768),(1744,572025877991907383),(1746,125352782102582),(1748,9335079443514820132892),(1749,139103590686940),(1751,140202765713462),(1753,9445881440274957778999),(1758,1157564204669730870),(1759,68726255427637),(1760,129757876101316),(1763,10939777126),(1764,3726634149045816639508),(1765,855785096552431751),(1766,418881500093194260),(1767,222105577119788),(1768,55528894382125),(1770,1139534415548506272),(1773,1035947774888738918),(1774,9445872497402972487837),(1776,127558718169252),(1778,1139547610023633080),(1779,140754602934447),(1781,140200551743650),(1782,9445881507354093748381),(1783,46733941866501),(1784,88859848212345678522023959),(1785,59243416400319521383055493),(1786,222105442885678),(1787,1139532216055480348),(1794,1837528578062385196),(1795,563000534983155748),(1796,1139538264443093156),(1799,8389115963),(1800,1044962114592628775),(1801,102266461036706),(1803,17114095670),(1804,1135007721545826428),(1805,139103590228132),(1807,76472675441733133644497041),(1809,1139547609419415721),(1813,1008906931979452512),(1814,3557138452),(1817,68725181440053),(1820,563003285440184340),(1823,37782363340203724858834988),(1829,77379554490089513927573649),(1833,15503483006),(1835,3557007368),(1836,6456765792650860642348),(1837,837764099563708551),(1840,140203034198116),(1842,4685878361574743728172),(1843,756690505009790997),(1846,1139540462795194525),(1847,38387896242240906133602348),(1848,1148557008301424797),(1849,139104932896956),(1850,131398552559703),(1853,9408979010358152020125),(1856,136904230830134),(1858,3726512548007116963846),(1859,136900472389672),(1860,163857),(1863,222109872128044),(1865,9335047913926496157736),(1866,1139529467276009619),(1872,1819487788119498793),(1879,463926292795285545),(1881,1139534415614607388),(1882,136903425769556),(1883,222105442828317),(1884,125358352932996),(1886,32989308690452),(1890,136354945024120),(1894,712711),(1897,12282257534),(1903,69825095983126),(1908,1139531116745236676),(1909,463901001746030614),(1913,9335174025162966900949),(1914,140199947190326),(1919,140754602811567),(1925,5838921769),(1926,55531914207237),(1932,1153060608197533909),(1933,1153060607929000124),(1934,139103322210509)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753263 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc0418882fb118d 0x65606187b705ce 0x4f40ba84e11706 0x1ecc281844705ce) (w 0x60c1ac42fb89fa 0x188c28182fb02da 0x19f41ac418385ce 0x11661408c1285f7)) (q (w 0x124422c8dcf1391 0xbec3df865d1756 0xd6476683350e0a 0x2c7c3d98295062e) (w 0x29ca22cc75f05ce 0x2ee233ec1030906 0x26b45c4812704aa 0x11842528aa912c2))) (q (q (w 0x33c4fb87bd01a2 0x347c3af47018906 0x40c09184290e02 0x1c04248867c8e03) (w 0x255420d8ba08923 0x117c1b283b1075a 0x138402d87bc8cfb 0xe1433e84a509be)) (q (w 0x18143df84830902 0x2eaa02dc5150922 0x31844c844918cba 0x170c3db838b0c8e) (w 0x1efc32e86550b72 0x95422c84f50306 0x5b44d68359066a 0x1ec4173802b0ebe)))) (q (q (q (w 0x5e468a445980b6 0x143603089550a1a 0x49c32ac10d1391 0x29b2248c4910a1a) (w 0xce40c183df0f0a 0x1864061897903fa 0x9dc12a84910f7e 0x116402d87b105ce)) (q (w 0x18645364183866a 0xd640c1835e8923 0x1edc28389c88307 0x1ec429386430c06) (w 0x6543df450d80b6 0x5d427081830a1a 0x16e02d87b108b2 0x9bc63580c30291))) (q (q (w 0x13f419083f317a2 0xb9c30c805b0f66 0x30c3cb88bc8293 0x13f419083f317a2) (w 0x234c21f82e70c32 0x52602d87b30292 0x60e02d82e90f65 0x127c3e281af14a1)) (q (w 0x49c0248678832b 0xef432a8479128e 0xa542968cb70952 0x1ecc0a487bf05ce) (w 0x36620d7c18300b6 0x1dc222cc7ab0292 0x25c422780d316a6 0x14365348bfd052e))))) (q (q (q (q (w 0xef20dbc38b036d 0x2e2425c8cf1021e 0x294c14f8c5d036e 0x49c03384590a1a) (w 0xb9c2238123128e 0x60c015846915da 0x16c3d981af09ee 0x43e0a487bf0caa)) (q (w 0x526505808715ad 0x60e08783550f61 0x12a411a88bf17a5 0x25ec11c835f0972) (w 0x6be30c831112f2 0x228a0dbc4f90815 0x29343398b0d121a 0x169c54787210e4e))) (q (q (w 0x14741cb429f8c56 0x16c0d787b285cf 0x13ac59941838306 0x8ac1288994872f) (w 0x1b9c099824905f6 0x12e40ac815b077a 0xd7222cc1b7094a 0x18ae19f850d94fe)) (q (w 0x14cc65583d90d1e 0x22fc0db845911d2 0x1d0222cc77b0c32 0x106c21284190136) (w 0x1ecc2e480030a66 0x43c3d882e700b6 0x46c5ea45c990ea 0x22641248a9b1bd6)))) (q (q (q (w 0x1efc2e484a502b6 0x1ecc3bd87c508b2 0x60c3b280af00b6 0xfdc08787b105ce) (w 0x18143d842e790ea 0x1b9a2e4c10f08b3 0x25e417d84b90952 0xb9c18085c90f7e)) (q (w 0x16c3d9887507ee 0x1956344874085cf 0xd7c04e82770166 0x231c38b801f0602) (w 0xde41bd83ed07c6 0xb9c275889906ca 0x1d9402d87b30ef6 0x7e08787b10306))) (q (q (w 0x1ecc44c83650d11 0x129462c42e780b6 0x7c0b9874105ce 0x7e02d87b30306) (w 0xb9e02d86550f65 0x15a438b811b16ad 0x11941b282e702e6 0xf2426c851d026a)) (q (w 0x43c3d88765003e 0x2c7a00fc183015e 0x186c299834507f6 0x5b40c1c4bd0c62) (w 0x16c3d9801f0ebe 0x183460f401f8c46 0x43c3d8801f0f7a 0x341a00fc5c90f7e)))))) (q (q (q (q (q (w 0x1ec400f875f184a 0x7e2e487bf021e 0x1eea02dc3851751 0x1eea087c01f0bfe) (w 0xeba173c01f0c8a 0x25541c5845f06ca 0x151c2a181770836 0x43c3d885fd0f6e)) (q (w 0x7c3dd86650912 0xdec252897886f7 0x5b4270837a875f 0x5b61738623075e) (w 0x5b416e84df06f5 0x1eca0b6c01f0f76 0x7c3dd816d0822 0x103420b85e082db))) (q (q (w 0x163c2d588711d26 0x7c3dd865f02da 0x43e08787b100ae 0x5b427a899f0f7d) (w 0x146c08787bd0f56 0x1eec20887b302da 0x7c3dd8601003e 0x1eec3008786803f)) (q (w 0x1ec40618487108e 0x30e321801f0f5e 0x211c087c643047d 0x30a0b6c0c30f7a) (w 0x213c19640c3821e 0x193431f85f10602 0xb9e4b1835c821f 0x1d7c08789c50186)))) (q (q (q (w 0x16ac4ae8a43196e 0x7c3d7816d158a 0x30c0a987b28187 0xa7a061c16d0b56) (w 0x23a419082eb047a 0x186442387ad096a 0x54e0618354821f 0x1eec303826b0f55)) (q (w 0x1efc0a987b1010a 0x30e00f87af0186 0x54e04380f502b5 0x3c40b6cb391861) (w 0x1dec3d98b210e82 0x2a0a135c01f0f5e 0x31e407380b904d2 0x2e62c383e70cc6))) (q (q (w 0x1d04078817304d5 0xf9c05c87b31642 0x370401c803f06fe 0x1ebc3bd85ab170a) (w 0x30c3db8587003e 0x190c13388468073 0xe43de86030f7e 0x227a01cc0c30f6e)) (q (w 0x2e2458c80b987f6 0xd940c4894c8187 0x39e072856b0ada 0x2d2a078c7050201) (w 0x94c46c41018dba 0x1ef440f85ab0c7e 0x16f419f89f90c9e 0x18fa133c6090f6e))))) (q (q (q (q (w 0x9a6321823f1596 0x9ae1b384210759 0x512134c5ab04d1 0x51607489970bee) (w 0x10f41da838f0a81 0x115c228879310f6 0xbae47488650b4e 0x2efc2c18c8d0765)) (q (w 0x38fc4e283ff07f6 0x1a9417584bf0926 0x265435686b10e52 0xbae30c8307062a) (w 0x1864321823f06ad 0x301420280a2847f 0x12fc11f80a3949a 0xbac0fe8aa312f2))) (q (q (w 0x1ebc13382690f7a 0x1edc01c8553003e 0x94c40f40398c12 0xe41aa423f94fe) (w 0x99e00f89830073 0x17f43db801f1841 0xe43d882670f76 0xe613387bb1d0e)) (q (w 0x1ebc3af831718dd 0x399c01c84a5003e 0x27aa133c01f0f5e 0x399c0918129008a) (w 0xfdc00f87af094a 0x1ef427184d310ea 0xae2133c03904ce 0x27ac0b480cf029e)))) (q (q (q (w 0x1294021811b013e 0x27e29d851107ee 0x253c134c4cf0e2d 0x21d41728765013e) (w 0x1ef449984e509aa 0x1ec401c84a509ce 0x7c3d787bb010a 0x253c02189ea813f)) (q (w 0xbae00f87af019e 0x2143d8860d013d 0x99c00f87af0f76 0xb943b28268813f) (w 0xe425289330c1a 0x27c5e3801f0f5e 0x2143d8851105d6 0x135443a83f70f76))) (q (q (w 0x139c3de893309ca 0x1ebc01c84a504ce 0x2ac3d5409f803e 0x17f43db87b10c02) (w 0x17fc00f87af013e 0x12c433409f813e 0x1a84702426791ba 0x381c30e8be5033a)) (q (w 0xc442a987ad0bde 0x310a134c2ed01d6 0xc443d682690be2 0xc1c17e829e84d3) (w 0x154c4bc88e9047a 0x7c01c87af094a 0x65214fc09f0f66 0x2aa444f86b704a2))))))) (q (q (q (q (q (q (w 0x10742108b8905d6 0xa7c3df89330a66 0x154c3bd862309e2 0x27c3d98039094a) (w 0x11620cac01f0f5e 0x7c3d78195090e 0x1ec42478480853f 0x14ac27a8195090e)) (q (w 0x7c3d78039094a 0x1eec001809f0f66 0x27aa1aac09f0f66 0x4741aa40d981b2) (w 0x2ad406c82670f56 0x136c277887507ee 0x65424387b10f7a 0x1ebc01c84a50a56))) (q (q (w 0x1efc04f87b3003e 0x23743d54355853e 0xd54135857b0c1a 0x1ecc252852b0c96) (w 0x1edc14f87bf013e 0x121c3d880390c12 0xd5600f87af032a 0xfdc00f8b0b0f5d)) (q (w 0xc20c437b8842 0x10943a085210136 0x1ec42dc83550836 0x136c2778875090e) (w 0x1eec0ca87bd0072 0x7c3d7809f0f66 0xe3c07289ea8007 0x136c277887507ee)))) (q (q (q (w 0xd5600f87af094a 0x160c55a804701b1 0x14ac1aa826b0766 0x1ecc252800306f6) (w 0x18243db83f7013e 0xe426d84ef10ea 0x65424387b10f7a 0xa7c3df801f0f5e)) (q (w 0x1ebc24387b10bfe 0x1fba001c195003e 0x1ebc3af80e9061e 0xe42528003003e) (w 0x1ee42868eb68007 0xd9c37385ef0626 0x2a3c335843b08ae 0x27c3d98039094a))) (q (q (w 0xa7c3df801f0f5e 0x3a3c10b812e808f 0x1b1c3738697008e 0x115c21e843b06ce) (w 0xe42528a8f0cd6 0xa7c3df809f0f66 0x1d7c733801f0f5e 0x1f12023c01f0f5e)) (q (w 0xe645e387170362 0x121c3d8848f0eca 0x2a3c00182eb065a 0x7c3d7809f0f66) (w 0x21d4252829f0f7e 0xe402384db09de 0x1ef462381950f7a 0x1b32001c01f032a))))) (q (q (q (q (w 0x381a01cc45707aa 0xc445f28c350ab6 0x33c3e24047896a 0xd7c12a8e84813f) (w 0x39453a40d986b2 0xc00f87af019e 0x406362810081d3 0x2be2075c0eb0545)) (q (w 0xa9c587412f8312 0x28fc22b83bd004e 0x2a3c2cf85a110ee 0x1ef425a88e912f2) (w 0x1ebc00187b5168e 0x1243344195803e 0x204135869b076a 0x9c21e8a850336))) (q (q (w 0x21dc47f823d04d7 0xa7e51f88e1151e 0x2a143508d3b0ac5 0x18fa151c4b30f42) (w 0x2f12175c5ed16d6 0x1c8442f423d847a 0xbac48186c30546 0x28fc31184a50966)) (q (w 0x115a151c23d0602 0xa7e31182a3053e 0x240a151c8b510ed 0x158c2b08a850bda) (w 0x17cc4818c688627 0xc4c15384550bde 0x8f414f82a30966 0x2d2a11eca3f0c46)))) (q (q (q (w 0x157436e85ed1a1a 0x12cc54286c51172 0x7c29287ae853f 0x115c13588fe854f) (w 0x9ae51f88e1151e 0x129414f82eb1205 0x9ae51f862304d6 0x4064818d0d0201)) (q (w 0x157454685ed0966 0x9aa14fca3f1172 0x17b4080426b8476 0x158457c88771576) (w 0xa9c196829f04d6 0x2d1c2348a3f047a 0x7c3d780030f6a 0x40630287bf032a))) (q (q (w 0x1ebc1ef82a30a49 0xc3da801f168e 0x1b9406485de832b 0x15740248b4b0be6) (w 0x2041d683b51172 0x2d1c23487af032a 0xedc00187b5003e 0x167c51887bc8193)) (q (w 0x1ed400f8b47156e 0x1edc08087b30006 0x34c2064c0c90c12 0x1a144a280e31972) (w 0x845f7419595f2 0x1bea11ec455024a 0x66c5f787bd0d3a 0x65411e80e301d2)))))) (q (q (q (q (q (w 0x248406481010f66 0x1ebc57c823b0a9e 0x1ed400f8b47156e 0x2fbc22a40e98006) (w 0x1ebc07480e501d6 0x153c064801f168e 0x2c9a064c0030f6a 0x1eda074c3b507f2)) (q (w 0x37c2064c0c90c12 0x140c1fe83bd0d56 0x181c3df86190a02 0x2e3423989db0f56) (w 0x153c21c84870716 0x2143dd85fd0f6e 0x3243d8801f0f5e 0x28b2064c0030f6a))) (q (q (w 0x3ae24384c30872 0x338c080c0df1289 0xc3da8b47032b 0x3243af801f0f5e) (w 0x7e28c8e4a8007 0x6641518ac70aa9 0x3ad2064c36d0ab2 0x225c1c58d2d067a)) (q (w 0x183c1a08856847b 0x215c11e87fd0bfa 0x17f43078cd91bca 0x9ae66c8de51572) (w 0x16dc44084f51091 0x1fec2738e7105d6 0x4063fe836d0202 0x3440788bc31015)))) (q (q (q (w 0x3acc21888590126 0x21743a4863d09a6 0x122c0808897021a 0x9ac78d8ab908ba) (w 0x26f2080c66303d2 0x57403081770862 0x43425b8127173e 0x9ae44b802b0f16)) (q (w 0x379214fceb508b9 0x278442042a399b2 0xa7c26f82a30f3e 0x225c1808359067a) (w 0x9ae080866304d6 0x206432c851b1735 0x12dc1ac8335067a 0x404180826b0f1e))) (q (q (w 0x9ae33089d68203 0x198c0208c751bcd 0xa7c5f18840853f 0x2e4c3b986631bba) (w 0x137c235879f021a 0xa7c1358814853f 0x31a135c10109be 0x129422b40c786da)) (q (w 0x1ff41b680e5018e 0x17f43308857047a 0x4041358ab908ba 0x24a449080c8818f) (w 0x153c29c836d11da 0x18845a940c9852e 0x206419e8a3d0436 0x24842ce81991802))))) (q (q (q (q (w 0x37442938ab715f2 0x1ff414b8b4f0a9e 0x28f4152423d8192 0x22b406982f084d7) (w 0xcf419b881916a6 0x1ff411e837104d6 0x14e45a78dd10192 0x23cc08082970a9e)) (q (w 0x13044b8423d818e 0x18f214fc78f11d6 0xc3c3b484e70cc6 0x99c13542a38602) (w 0x2064535833d04a6 0x384143829f0c06 0x8f446182a30556 0x40406382970582))) (q (q (w 0x230c19b8342847b 0x4fc0868cfb01a6 0x37443f988cb0332 0x5746084199852e) (w 0x5d43318dd5112a 0xc0418789c71d66 0x8f444b802b0332 0x31e08080c711e6)) (q (w 0x18e41f58bcf0281 0xb8415987470486 0x19846f284891e36 0x40626f8057102a) (w 0xdac2fe897310ad 0xc160810108ba 0x2ffc3b44101818e 0x26d468081c11136)))) (q (q (q (w 0x16c42f3419980ee 0x194c0a085b90383 0x20646ea84f5067a 0x5dc21a8ba502ba) (w 0xa0c3a586631aea 0xdac26f819904ee 0xb9400188f31922 0xb0406381010c1e)) (q (w 0x57606380031e16 0x2eba0ccc5b51015 0x191c2db85b90cb2 0x23f211ec335067a) (w 0x19640cc42438056 0x225c01585890486 0x34b4015823c8333 0xc0cc88c30716))) (q (q (w 0x24220ccc15d1e16 0x90e5a4823d8cea 0xc03d80790fed 0x9ae07b856884cf) (w 0x100a14fccb30921 0xa8e29b85bb0a06 0x24da13dc27b0005 0xcf423f42a5896a)) (q (w 0xbc60dd88b6854f 0xc4e08281090cd1 0x1f621a0cb250fb1 0x225c40c434392d6) (w 0x39422b43559016 0x1f6404287da86f7 0xebe042880c8733 0xed6307858f0201)))))))) (q (q (q (q (q (q (q (w 0x27621dbc60f0201 0x9cc68284290c6a 0xcf41db85ab185a 0x20441da865f0f1e) (w 0x21421dac8890bfa 0x11bc3fe8a5d124a 0xed400180c70b56 0x287a063cacd0cbe)) (q (w 0x17f440882c11612 0x1dc09480d301c2 0x163c00381e91996 0x287a1dac0c7101a) (w 0xed43ed43b7809a 0x1c0f48ccb1196 0x25dc2c780c7101a 0xf262ce855e876b))) (q (q (w 0x13b41da83010c82 0x332c03b8e570ed2 0x203c003854f0856 0x197c2fe88110b1e) (w 0xed60f480c7101a 0x197c1b583c91401 0x17f4408854f0aa6 0xc0418787690322)) (q (w 0xdae1808e73101e 0x20641e4cb090485 0x332c46587db0c0e 0xa1c3fe84ed185a) (w 0x17f440880e501a6 0xdae485836b03d2 0x31c406894b000d 0xd6a1b5c3b506d6)))) (q (q (q (w 0x1f6c1b583b58312 0xdae2fe88110c02 0xf8e067895f0571 0x12ec0368a1706c5) (w 0xf8c1b1c1290246 0x336451588890ed2 0x1f6c063880d0cbe 0xf8e1b580030c02)) (q (w 0x197c18080950c79 0x232c3ed43e787c6 0x6241f183e70c02 0x25414382aa87c7) (w 0x388c66c83e7852e 0xc27686010fb6 0xf9c3ed43eb86d6 0xaea1f3c4ed0c02))) (q (q (w 0xfac22d83e719b2 0xf9e1f1836b0006 0x273c10581d30e55 0xb7c3878a831c26) (w 0x165432f878f19b2 0x32740be832685bf 0x22dc06782870376 0x18f42d883010fe6)) (q (w 0x1e3c61688890c72 0xf9c16f82970cbe 0xc30087db07c6 0x21c4309417d86d6) (w 0x165432f8615050f 0x5f41b5800307ce 0xb7e32f863c82fb 0xfdc42a81090f91))))) (q (q (q (q (w 0x1da427784db0282 0x18043ed80e5061e 0xb7c252817d0ffa 0x13fc55743e38602) (w 0x14b45b289690212 0x336415c87cd019e 0xc30087db07c6 0x20340be87fd06d6)) (q (w 0xc0416f84a5018e 0x31c739880e818f 0x13cc44440c78602 0x31e06386010fb6) (w 0x5720bec4f318fd 0x1f6a16fc4df17f2 0x2b2c445436b82ba 0xb7c40c833d06d6))) (q (q (w 0xb7e33184df0fb6 0x179c0a285cd096d 0x1da4214835f04ee 0x16ac3c784e704e6) (w 0x1ff46d583010cc6 0x27620a2c6631e32 0x26520a2c1450cc6 0x1b9c1de82fb0c56)) (q (w 0x9ce30c883b036e 0x26ba109c2130005 0x62415b42fb992a 0x6a60d4800286d7) (w 0xf8e2cd899b0a59 0x29421e7c3cf090d 0xf9e4de8a0b16da 0xa1f5c537190d)))) (q (q (q (w 0x1484661420f841e 0xce413e86b687db 0x288469f835906be 0x10362028adc8807) (w 0x17c44ab8411977e 0x105412a87d6882f 0x48c1af804506b2 0x105606e830f0252)) (q (w 0x2042215c0df137d 0x2143a444318bfa 0x1caa21ec74b0eaa 0x32444074459810a) (w 0x11ae1dc850488b7 0x16f42dd896f1705 0x130630c864f108e 0x264595808d1b39))) (q (q (w 0xe1c1f5414b8296 0x1f6c0158b5e870f 0x133e2c8887887d7 0xf46285851107a1) (w 0xde41e882e50e21 0xb0454d80030906 0x167411381fc87a3 0xd841bf8be109a7)) (q (w 0x1c7c1b087231346 0x13663028a9b1296 0xe1430683d10e61 0x1dc39b8365122e) (w 0x13642c385910006 0xef21e8c5ff06c2 0x25fc68c8c890df2 0x115421d8a9289b7)))))) (q (q (q (q (q (w 0x136c3d1890f1d12 0x1b3c1d883f9071e 0xf4438e837f07a6 0x161c001873700ee) (w 0xd841b284d90b22 0x197428943d18a4e 0x1834279873087f3 0xfe43918361044e)) (q (w 0xe0c241838109ba 0xd621fcc3d11d72 0x198c78d8301191e 0xf441c183f90f46) (w 0x18043c143d186c2 0xac080879f07f3 0x11b41c584908877 0x22fc659446d958a))) (q (q (w 0x33b40fe823908da 0x1c6c1e98619044e 0x1cac1bc843b0e3e 0x3b4c21dc36107a2) (w 0x312c39b449186c2 0x1cac24887310c06 0x10ec3d3865d07a2 0x2c7439b443b86c2)) (q (w 0x16442c380030923 0x10ec1c044d986ca 0x2f84269871e8877 0xd8454d858f1296) (w 0x2a245f044d38876 0x101c38f822709b2 0x134c3cf440786c2 0xd841e8872b080e)))) (q (q (q (w 0x36cc70b44078876 0x1e9c6e3865d0716 0xf443958361080e 0x163c4d1837e880f) (w 0x101c38e80850f3e 0xe0c1b083d10e56 0x1e9400343d1880e 0x13e45628672880f)) (q (w 0x10ee2d48a850e42 0x2d3421d83d91099 0x2adc57c823b03da 0x1c6c1b287370a9e) (w 0x1ce439586050e46 0x134e395860907a2 0x102a26cc6090e55 0x1aec36284db9546))) (q (q (w 0x7b4113835f050a 0xe0c1b089210d12 0x167c57c823b0a9e 0xd941e88739156e) (w 0x1cdc203871b0e6e 0x1ce41b284d309b2 0x1e7a203c71b07a2 0x6dc57944d38bfe)) (q (w 0x186427e81b78d46 0xd942fe849089b3 0x50c10f4491880e 0x1c7c24881e90f86) (w 0xd841b281e900ae 0x50e20383830e36 0x230210fc10d1c2d 0x163439b854f1242))))) (q (q (q (q (w 0x2bfc0938061041a 0x167c26c87a7043e 0x24e413b823504aa 0x1c7c113881306be) (w 0x61c54d83650056 0x1ce41c1871b06c2 0x50c001840707a2 0xa4c039873e843f)) (q (w 0x61c54d8061041a 0x1e7c0a180030b2a 0x1e9a0a1c361043e 0xe2c1d843838bf6) (w 0x1e7c2fe873706ca 0x101c0a18361043e 0x89c27983828287 0x163c4a5871f06c2))) (q (q (w 0xd841fc8a9b0286 0xe0e2ff872a843f 0x163c4d1821f06fd 0x27a10fc14306c2) (w 0x12d461a84570602 0x242a04fc4b506f6 0x386c001837b921e 0xd840a18a9b0f46)) (q (w 0xd9438e809f0e3a 0xfe61e887391536 0x182439889a10e55 0x1ce41b08e530c16) (w 0x28bc33c440787a2 0x1f1406980e11542 0x12a418083bd0dd6 0x342447481fd0972)))) (q (q (q (w 0xd82248c0cf0c32 0x49a113c3f9044e 0x1bac33c8aa10dc6 0x248425c84a9077a) (w 0x89c31785ed0c66 0x1cdc2ce80d301c2 0xd941e88739080e 0x1841628126844f)) (q (w 0x15fc503820d0e62 0x9dc57185c10006 0x1ccc409835f122a 0x12a42f689210dce) (w 0x18cc6c6862f0972 0x124411387c50602 0x33c0c3859d0aca 0x50c1fc84070e6e))) (q (q (w 0x2a6c1b083d10e72 0x1834172422786ca 0x2a6c15d821f05cb 0x186c6208a3287f3) (w 0x19e439483bd0952 0x10841fc80d301c2 0x1b3c3958389071e 0x16440018b1d122e)) (q (w 0x101c39b822717c2 0xf4439c8365019e 0x89e1b081430aa6 0x164414989490419) (w 0x1cfc0c3890b0006 0xd8454d83650d12 0x89c1e887390286 0x90c17282ba844f))))))) (q (q (q (q (q (q (w 0x242c4bb80cf0176 0x18143918917071e 0x386c2e987370006 0xd9411387a307ca) (w 0x1fdc0a183611536 0x1a342324143843e 0x111c03b8e570eba 0x11a44dd8739000e)) (q (w 0x1caa10fc1431892 0x87c0a18c4900ae 0xdec38e40578006 0x15e38f800300ae) (w 0x10d4149859d1515 0x17bc2f9873f0aba 0x243c1b685df1d12 0x26ec3318c8f0e3a))) (q (q (w 0x312438d886b0e46 0x1e1421d421f8286 0x13e412684cc844f 0xe9c29985310afa) (w 0x3154113855d0756 0x153c0f68b4d06a6 0xa4c106858d0e6e 0x1cfc022806100da)) (q (w 0x61474481230252 0x87c39c8469030e 0x1c6c02b886b0e46 0x61e38f81431892) (w 0x3743c182d90575 0x1e2c232875d184a 0x1c8c0c380cf121e 0x15c0a1818510d6)))) (q (q (q (w 0x1ce202bc4d30e3e 0x17ec39188b10202 0x174c3cf86010e62 0x50c62480570e56) (w 0x62412f40578e3e 0x4060a185ab0ae2 0x17ec39888b10e45 0x12240c3c7390c02)) (q (w 0xf1c1e6802b0fda 0x87e38f80570782 0x31ac126c5fb0e45 0x87c22f84a513e2) (w 0x1c7c01587ed0286 0x15c1e383cd0782 0x936458824c843f 0x1c8c3068c250e61))) (q (q (w 0x50c594801b0c0a 0xb9610f872b0e3e 0x30cc06983c90e45 0x62457e890b0e6e) (w 0x16ac2b880031b82 0x11921b0c143099e 0xdee06780dd1bee 0x37d455b8b0d12c9)) (q (w 0x7b45a68353044e 0x182c39842278a9e 0x89c6ed81ef0793 0xc3c6fb8adb0e46) (w 0x48c02280d90602 0xf341b0871b0252 0x1cac4dd87390782 0xf1c172837b043e))))) (q (q (q (q (w 0x3660a1871f00ae 0x1cdc08080c90e35 0x223c30686090e62 0xf1c1e0871f079a) (w 0x36438e80e500ae 0x15e00b80568193 0x2cea080c9311435 0x230c42b411d823a)) (q (w 0x87e28a83ec83df 0x8620b1c48702c5 0x4544c742198cba 0xb9648c8486844f) (w 0x2c121b0c7cb090d 0xefc54e40f781ee 0x7e0bb801e86f7 0x339a1e8c7cf090d))) (q (q (w 0x50c55e43e5801a 0xfe66d0848687db 0x8fa0aac01702a9 0xc4448f423f84ae) (w 0x10ee25a8c88880f 0x52211cc6190471 0xe441514149801a 0x8e07180228547)) (q (w 0xa821c8c54f1491 0x165400142a18776 0xa3614680028777 0xa147c28f0005) (w 0x164c00141a18342 0x133e2c880028923 0xa269c5890005 0xa4c00144d98b1a)))) (q (q (q (w 0xa2614480028527 0xa03dc07b0005 0x69c001407980f2 0xb6616c8002834f) (w 0xa102c2050005 0x74c00141d183a2 0x7560ea800283a7 0xa0edc1db0005)) (q (w 0x69400141d983b2 0x6ae0d58002834b 0xa101c2030005 0x336400141d783ae) (w 0x82e105800289bb 0xa104c2090005 0x7a40da4003841a 0x6ce0f481b2836b))) (q (q (w 0x1f203fc1e900fd 0x7a4170407d83d2 0x83606f8c5683d3 0x2fc55b8abf08ad) (w 0x11241b986cc817f 0x153c6c180bf089a 0x188455986090e6e 0x298c56786cb0212)) (q (w 0x23541ac8a4305ce 0xf1c1e6888f067a 0x1c38d80570782 0x1f4c064871f112e) (w 0x223c57480d90e3a 0xf0406c83c7079a 0x6a05fc71f00ae 0x28f40848a3101e2)))))) (q (q (q (q (q (w 0x3243028723067a 0xf3444780bf0e72 0x15c1e080d9078e 0xf41ac40bf8e3e) (w 0xcf405f803d86ba 0xf3444786050e46 0x1c7c02b83c1078e 0x183444740bf81b2)) (q (w 0xf0406c83c7079a 0x1c7c02b80bf0e62 0x133c1da8570817f 0x16ac2b58dc10e6e) (w 0x322c05f871f0286 0x3641e383cd111e 0x15e38f80570782 0x9c427a810f043d))) (q (q (w 0x15c1e086050e46 0x1c8a05fcc8b0e6e 0x1814064c4a511d2 0x5dc2ce85d70a92) (w 0x62439f8571086a 0x26d41ad85150506 0x154c05f8143091e 0x70c2c7871d00ae)) (q (w 0x1cc426785870e6e 0x3e422f40bf8c1a 0x3c6660848301fa 0x277430282ad0e45) (w 0xa5c0e1805712e2 0x161c39b860d0e62 0x120c39c40f9899e 0x23a425283ed08be)))) (q (q (q (w 0x15c42ce86050e46 0x1cc407c835b0312 0x161c39b80bf0c1a 0x2fe02b8143099e) (w 0x322c0a184af06b5 0x3e63048737017e 0x29e407ec1a90add 0x162087c0570286)) (q (w 0x45c2b7859d0312 0xf1c1e6810f0e3a 0x50c05f80fd00ae 0x43e719871c80b3) (w 0x1ce430680f10e62 0x50c07c80fd00b2 0x16605f83c700ae 0x118a05fc4cf0add))) (q (q (w 0x13dc1a28101091a 0x3334223852d09f6 0x1ce4234814300ae 0x1814604805681e3) (w 0x2692078c0f10e56 0x8b41ac835f04aa 0x15c46683110372 0x129470340f98312)) (q (w 0x3e402c848d08be 0x15c18881890286 0x15a07cc643030a 0x232415741178622) (w 0x232420341b99c0e 0x6242b8859d17ca 0xfc438d41b98372 0xab626780fc843f))))) (q (q (q (q (w 0x45c15582971165 0x3943c8871b00b2 0x1640c2856e822f 0x45e08b8143099e) (w 0x45c38d8dbf00ad 0xb861888978822f 0xd1602b81af15d1 0x119c06787f31915)) (q (w 0x18143918979094a 0xd1439c84830286 0x15c18881170e3a 0x8e46e48c04822f) (w 0x1cfc14c8d750e46 0xaac157823b07be 0xc4417684071d12 0xbb608b872b00ae))) (q (q (w 0x15c18881430371 0x33b41ef846c868b 0x18644bc823903fa 0xd1438d851b0e46) (w 0x15c188854909ea 0x32921a2c1170e56 0x1c6c16a83cb1592 0x6e403982811332)) (q (w 0x50c20d84350e7e 0xc4417680d301c2 0x6e608b872b00ae 0x11fa1b9c2811d1d) (w 0x7f41ef87b90982 0x15aa1dac31112f2 0x8d438d8d61099e 0x1c1c1da8ced0476)))) (q (q (q (w 0x25e40fe859d07be 0xd1432e87230c32 0x6c18881750372 0x15c0a182ed01ba) (w 0x45c3958527088e 0x1cc20dcc057048a 0x6e40c342358c02 0x18ca0c3c1170e56)) (q (w 0xef46e784b90b4a 0x24c51c86790cea 0x2602122c0e101a6 0x19d43378ae3167e) (w 0x2d2439487eb01a6 0xbb61888b231a22 0x260414284b90fe9 0x84433786790d76))) (q (q (w 0x136c74280e101a6 0xd165dd82550622 0xd141c886030e6d 0x95417680bf0e36) (w 0x1c8c07c8bbb089e 0x15c0c381af1ab2 0x1cac0dc87390286 0x15c08780bf822e)) (q (w 0x45c22c40f9846a 0x1fda05fc0bf0e3a 0x1cc205fc0bf01f2 0x17f439b86010156) (w 0xeec26e861681f3 0x1ce4244866512e6 0x17f439b80bf049a 0x1fdc11a80f90e3a))))))))) (q (q (q (q (q (q (q (q (w 0x1c6a07cc7f70706 0x2b8c1568d3b16f6 0x2b438e8cb90d3e 0xc5c18a85f50036) (w 0xd641638129060e 0x15c05f814306ba 0x43e57b82cd0212 0xab41d889870435)) (q (w 0x1cdc0e1857b0aee 0xb0c32884050c12 0x18644fc8127020a 0x11a402b80bf0286) (w 0x2ba40878af70a4e 0x29fc158410f9916 0x61e3038722822f 0x235445f8ced022d))) (q (q (w 0x1cc430287230c32 0x1c6c03980570c1a 0x2fc0878077055a 0x97420b410f8286) (w 0x6e616482cd053a 0x1c3cd8ad300b1 0x11a407c860f017e 0x17aa10dc10f0e72)) (q (w 0xae40d0820507de 0x14cc20d86230f8a 0xfb462c873f0526 0x2fc0878739055a) (w 0xc7a102c0570286 0x8d629983fb1546 0x40410d82051131 0x8d418083170036)))) (q (q (q (w 0xfb40a182c10a5a 0x1ce438e8057017e 0x183439880f1021e 0x2fc07c810f0c1e) (w 0xab410f401b8e3a 0x1ce402b80bf0286 0x31ba078c01b021e 0x296418c80cf0602)) (q (w 0x11a4078800700b2 0x1ce402b80bf07da 0xa92078c01b021e 0x27c2b8859d0f3a) (w 0xb640038059030a 0x11a405f814301e2 0x6c087873900ae 0x27c307879a813f))) (q (q (w 0x19bc4c0409f81f2 0x4061c881ed01e3 0x35408086090e6d 0xab438d8b650faa) (w 0x2fc1f68143013e 0x15c08787390036 0x6c05f821e813f 0x27c02b810f0e72)) (q (w 0xc0411a852c8037 0x27c00d80590632 0x2fc087873907da 0x180c391401b80ae) (w 0x1cac04280f880b3 0x16d4395409f8036 0x16426c83c90036 0x10fc55888c080b3))))) (q (q (q (q (w 0x34ac5c684790c96 0x153c641838b021a 0x10fc6878734821f 0x31841c588c110fa) (w 0xef41e2885c830b 0x6143388d391526 0xb4c16c83b316aa 0x2d14204810f0e62)) (q (w 0x1cdc2a780bf0716 0x6c395805700b2 0x43e0c3873080b3 0x33b46018b110d69) (w 0x49c0838a21117e 0x6c3958d111216 0x16403b80570c32 0x3c3466d41878aea))) (q (q (w 0x354c63082a31a72 0xda40c387370a9e 0x1cac02b810f00ee 0x43e38d80590036) (w 0x1cac086897700b1 0x33b40dc40598036 0x61e30c833d177e 0x16638d8059021d)) (q (w 0x34444858d1d024d 0xecc1ea80770b2e 0x182c39b838b163a 0xab404f80770aa6) (w 0x1cac0a180bf00b2 0x180c064410f8036 0x33c6e0859d08ca 0x1cc44b98c1d0e6e)))) (q (q (q (w 0x1c7402c82ad021e 0x2fc00d872b013e 0x27b200dc0570286 0x21c02bc29302f2) (w 0x76426c800280b3 0x1ec05b40c98526 0xaea044c089051a 0x395c1ca82d90342)) (q (w 0x25c06c8b370eea 0x1f1c0bb80b30112 0x4e42d980cc8113 0x386438f80890456) (w 0x25c04c87a300f6 0x5dc05b80610166 0xcc01784648113 0x22403e80b70f8e))) (q (q (w 0x5dc0598097016e 0x5dc059809b1792 0x24ac20a402f8f8e 0x1792044c0dd061e) (w 0xa2411540b3899e 0x12d45f240cd851e 0x43e302884081b3 0x4e62d683790ae5)) (q (w 0x4345c6857912e1 0xac0f741438be6 0x4920dcc469027e 0xafa026c049009a) (w 0xde423341258602 0x9743b841d989d6 0x9c427a895883df 0x4cc72d80f8840b)))))) (q (q (q (q (q (w 0x3e60b5816f0262 0x3af20b5c1a90575 0xffc23a416f8612 0x373c589421b88ee) (w 0x1b7a10fc27d15c6 0x16f44fc423580f2 0x2454633424d867e 0x2714327886f1662)) (q (w 0x236a138c6190a9e 0x2dda147c8230c0a 0x153c45c8af91242 0x8ac0d08212854b) (w 0x2742029c1d300a6 0xac61c586e909ea 0x23b2176c5111361 0x19ec3ef859d086e))) (q (q (w 0x6a44a5431990e2 0x6a42b94345899e 0x9940c24379899e 0xb4c5a284090766) (w 0x1f9a1c1c54f0716 0x82a1d9c83512e6 0x3c00d405380a6 0x10a4007c019002a)) (q (w 0x6657d800e802b 0xed624189cd0d82 0xf061998519001d 0xada1e3cc6d1215) (w 0xcae16c832b0342 0x12d40238269101d 0xa92134c7fd010a 0x133c0f043c9947e)))) (q (q (q (w 0xdb41e441e18cae 0x16741b28378879b 0x166c1e688f286f3 0x188c302881103c2) (w 0x38b428b43cd810a 0x181413487c687db 0x1f7a134c3cd010a 0x348468c8d5706f2)) (q (w 0xfec17e80851336 0x181c25a85330a5a 0x3f21bcc4cb0c86 0x25fa1f7cae106ca) (w 0x6a41f787a1125e 0x166c0498b19099e 0x20b44ff83c887df 0xf2641a859b07de))) (q (q (w 0x21458c853d07c5 0x14b41fd8b8905fa 0xde41e484b50a66 0x9a61e682690c86) (w 0x373a1bcc4951ad5 0x5ec46043c9966a 0x1d842a78353079b 0xe2c32181e105d2)) (q (w 0xf8e30387d883c3 0x89418f852916b5 0x1bac32489950daa 0x20c40bd88c1077a) (w 0x7841748809108a 0x18143fe838b18c2 0x78632182691006 0x214112c6051019))))) (q (q (q (q (w 0xe620f0c1e10ffe 0x35c3b742698c0e 0x6743508b7c863f 0xfbe04d800e833b) (w 0x2d64007842917e5 0x105632e84cf0352 0x21a220bc14502b9 0x37b42a584d50852)) (q (w 0x146c32e81750e32 0x244c1a7842a886f 0x9a420b87c7086e 0x183c04286050916) (w 0xf8a21bc1e10857 0x18143fe838b1b66 0x78432e84371006 0x98e131812283c3))) (q (q (w 0xe445b280d501e1 0x16742b640f183da 0x244c1a789e487c7 0x4c04f44378c1e) (w 0x38e204fc017001a 0x2d82224c4b5127e 0x130c18b894106ca 0x27e04f878a889b)) (q (w 0x782131c2630d61 0x2941ae41e18c06 0xef43738ac11b9e 0xa3405b40a5883e) (w 0x292146c1730116 0x46c6ca40a58846 0x76e1cd81db00f2 0x1635380050cdd)))) (q (q (q (w 0xe6e1ae8ea106b1 0x1f1220fc6e3143d 0x242a211c0f513de 0x32e448544579372) (w 0x48434d8c9888b3 0x242a189c44b0626 0x118e0f0845f81ca 0xd7c1808c330995)) (q (w 0x8940f08487000e 0x3564231c48708c6 0x9643508d5e88cf 0xbf41fd8687113e) (w 0x29c458d8553062a 0x2aa4572835f154a 0x7843218085096a 0x9666d7846708c6))) (q (q (w 0x30d44ee83dd1809 0xc4414b804701b2 0x3665fb8c9a808f 0xbf429680b90a65) (w 0xcec19b80b98d6e 0x62c28b43dd896a 0xcec19b82971dd6 0x342c0e181f30042)) (q (w 0x1ab431b80d888c7 0xd7a233c33b066e 0x842318467046e 0x88468581c303e6) (w 0x9640f08643090e 0x154c00342218c0a 0xcdc19d804707ba 0x88425a8b89010a))))))) (q (q (q (q (q (q (w 0x21411281e104b2 0x88630387da808f 0x1f1a12cc0850c0a 0x30640a280d911e2) (w 0x1242fa880f0042 0x1ba42bf8a1d03e6 0x170c4528d0b0386 0x181428d8baf0b72)) (q (w 0x9640f0865d066a 0x10da010c047010a 0x62c11d87c714a2 0x70c40781f3028a) (w 0x180c2dc88a5143a 0xe6428d8baf1bce 0x8411686050c0e 0xcd402380850cba))) (q (q (w 0x861ae81e1013e 0x11e25a8aa90171 0x2b92024c30914ed 0x181413440b98aa6) (w 0x19d465c8b1481b3 0x966180885083e7 0xd6427a83351735 0x9640c084b7014e)) (q (w 0x21404f8c330602 0x2314003409f8cae 0x20443e3809f101e 0x78406c828f0c0a) (w 0x2e4023409f810a 0x12d451a808504f2 0x27c11281e10042 0x862158603010a)))) (q (q (q (w 0xcec19b83111109 0x200c32b82b0808f 0x18143fe81e101b2 0x112c42c409f8042) (w 0x87c66940a78386 0x2e405386748173 0x1bdc0e18c9312da 0x200c04f880903c2)) (q (w 0x8430287fd01b2 0xfb409140218c06 0xb3a04fc297169e 0x135c00740a780e6) (w 0x55c09880be8173 0x13ac046807900f6 0x60a05fc29317d2 0x23411a40d9862e))) (q (q (w 0x55e135800f0036 0x92c3f98303013d 0x6061178dce813f 0x60e0d484cf0005) (w 0x5c00680130035 0x4e0448762801b 0x5e13b80610411 0x1c120f0ca1712e1)) (q (w 0x11c3d4420997ce 0x1dc0f1890a808f 0x19d46e7839a83c7 0x25dc525827d020a) (w 0x63e14b818f03c6 0x21840f1c0930411 0x9a60fc846484b3 0x28ea135cb9d1015))))) (q (q (q (q (w 0x155434e8aa1011e 0x19c01184ff156a 0x10741d580348047 0x9cc08b40358a62) (w 0xfbc05a408f917e 0x29c446b8842816b 0xac61fb841d001e 0x129c22a899b12c9)) (q (w 0x2fa415886cd141a 0x11a43ac829302e6 0x1842cd80e50c0a 0xac6033807300da) (w 0x166c234802302c1 0x8e01a80e50252 0x4a403680670562 0x23d201ac0e50b36))) (q (q (w 0xfa404d842d0526 0xf4c368800f00c2 0x4f440484cd11ae 0x18140d7880a8137) (w 0x2fa405a42b1806a 0x89c3ec40b582e6 0x25f400d80cf142e 0x1e403d8129024e)) (q (w 0x2ad414980b500c2 0x106c21284210e92 0x202404d88d70a66 0x202c27f84f90562) (w 0x89a04dc605006a 0x1f64094801b019e 0x2204030807900f6 0x133446b861f016a)))) (q (q (q (w 0x202c09e81af1012 0x106c2968cb70c0a 0x10743a482930a62 0xd404d85311642) (w 0x9ac58189ea806b 0x1b4033859b0046 0xd43028c170252 0x1d9c60b8d168047)) (q (w 0x8e01a84690046 0x2fa405a842d001d 0x117c01140358526 0x108420183bc8137) (w 0x17b42be422789f2 0x9ae68485bb0712 0x21c0458deb01f1 0x5cc01a40f9801a))) (q (q (w 0x1d14158c061006b 0x1d62167ce890252 0x1d52184c1290562 0xac674481290562) (w 0xd940c484cf1c11 0x23b450982af1056 0x235c158439b81ca 0xf762ff83ab81ca)) (q (w 0xfa627f85bb0ca5 0x341938c811055 0xfbe19e88a287db 0x2cc21686890ea9) (w 0xa2446b87ed0b9a 0x2adc41585ab07da 0x13341e983db07be 0x188c41983e907de)))))) (q (q (q (q (q (w 0x1814420833d027a 0x2ce30484a507ba 0x20ca1eec25715b9 0x2cc57743ef8c12) (w 0x75c6ca40b38bfe 0x13cc577440380f2 0x1dcc3028841061e 0x2ce2ff80b3083b)) (q (w 0x2bba212c5090b01 0x10ae41f810f19c2 0x134c2b640b38166 0x2ce2ff80b2886f) (w 0x17fc30680470fc9 0x10cc0b6444b8166 0x297c0b9808d0b62 0x20fc25284f5056a))) (q (q (w 0x5b600687730896 0x2d420c805500f9 0xa2c050842d0b9a 0x235c70f8269175a) (w 0x1e944154055801a 0x1a34232805506ca 0x1dcc41f84a5056a 0x2cc22583ef02da)) (q (w 0x13341ed86ce80ab 0x15427c852909fe 0x112c05986051082 0x3744854055888e) (w 0x156059805500fb 0x39e2c385ab01cd 0x2cc02a845f100d 0x142412140558bfe)))) (q (q (q (w 0x35e06b881c8167 0x672001c1ab0005 0x1814412416d86de 0x198c0a883b4833b) (w 0x1fb20a8cc7b063a 0x347c21784290122 0x15441088070a2a 0x1bc400741ab8bfe)) (q (w 0x198c28a81750e32 0x2e6407f87548487 0x15441081ab04d3 0x1e400d43b58bfe) (w 0x106619e8aa687b7 0x20fc3068e330fc9 0x6ae2ff81ab076a 0x86432e8719001d))) (q (q (w 0x23dc577421982ea 0xed62ff81ab0ee6 0x6ac216c07d0ee5 0xbb400744338bfe) (w 0xaf633182bd113a 0x145415e83b5107d 0x12942ff80551042 0x130c1cd883e85db)) (q (w 0x10cc1768483100e 0x20840d58773061e 0x202a02ac5ff00aa 0xe3c48041ab8c4e) (w 0x285c09342ed8712 0x14445ae430f9542 0x396470f439b8a16 0x2a3c3aa84f90842))))) (q (q (q (q (w 0x3462c852d0a66 0x33c279830d0606 0x20fc27688d70562 0x2084087805505c2) (w 0x24d41d5883e8563 0x2bbc41082b1100e 0x2a3c11342b1883a 0x1814420852d0a66)) (q (w 0x156158882100aa 0xc9a113c00d0455 0x3424f422b801a 0xc9e00684b68563) (w 0x282a1d5c00d11c9 0x3461843b5801a 0x112e0068a4e8867 0x294222ac00d0aad))) (q (q (w 0x3443f445f801a 0x119e0068ddc88c7 0x2a0a236c00d1141 0x346f54475801a) (w 0x906006824088ef 0x32a1a8c00d06a1 0x3473d40cb801a 0xf9e00683e688f3)) (q (w 0x33224ac00d17b9 0x3402940cd801a 0x137c1cd82bc801b 0x139c6d540538906) (w 0x54413488068737 0x145415e405580aa 0x1072134c48309be 0x7da02ac42b00aa)))) (q (q (q (w 0x84a20ec1bf047e 0x1a3a0f3c20b03ce 0x17fc02a421389f2 0x35c72b876e80ab) (w 0x1f8459788348857 0x129e6ce8ba0893f 0x48a251c4a319e1 0x3b3451c83bd1992)) (q (w 0xefc21489aa895f 0x12de03d801a877f 0x178c2f5817f081d 0x2c4094417f8e8e) (w 0x2e4c08380dd09fa 0x4343f28b8f0163 0x103e02a88151726 0xb5c13682031295))) (q (q (w 0xd2c0e8809d04ea 0x1f8c1f688af0036 0x13b474a8553099e 0x172c774420388ba) (w 0x99c05a80b717d2 0xad429881730836 0x1f9422e8e950406 0x8ac1a38952816b)) (q (w 0x1f9405a8289019a 0x2d640a88b109fa 0x21040208ceb08f1 0x20fc22e84ed016a) (w 0x12bc65183c4816b 0x31ac68484b9077a 0x9145dd42038c32 0x5ec18888f1021a)))))))) (q (q (q (q (q (q (w 0x15440a822b8716 0x99c01a42459066 0x9145c787e484db 0x1dcc05a817b0406) (w 0xe2c410848d081e 0x2d602a88151066 0x4fc41f89a11851 0x12ba122c055102a)) (q (w 0x1f94086852d0972 0x9d602a840b102a 0x208405a82451d89 0xef4664890a816b) (w 0x3b342988d390842 0x2e3c122c2e909fa 0x4fc41989730fca 0x208402a8815107e))) (q (q (w 0x25cc08842b5816a 0x201c24d8ad51082 0x12344108311126a 0x2d415a8055102a) (w 0x13f476240b59066 0x1544108815016a 0x44430582748223 0x2d641082b5016a)) (q (w 0x26f42e781c11b39 0x10d400f8293065e 0x4a43aa806102ee 0x4343f28607187a) (w 0x137c3b980dd1726 0x4fc05a866308ba 0x44602a8815107e 0x3c746ce85510fd9)))) (q (q (q (w 0x137c088813f877e 0x20fc05a866308ba 0x395c3b9411180aa 0x198c26f813e8383) (w 0x117408880770382 0x44605a8055107e 0x140c37584c5028d 0x20c5c783110a02)) (q (w 0x10d41498aa1016e 0x1d54083806102ee 0x2d461e81230252 0x1dcc06e88590fca) (w 0x20e0888055102a 0x2de27088cf0431 0x215467088071082 0x15440a87e5021a))) (q (q (w 0x2e9a09fc111016a 0x8b474741478696 0x2443f6814708c6 0x201c33a83bd07a6) (w 0x34c081810b078a 0x4a4093897d01ca 0x4fc05a81750622 0x140c280811109ea)) (q (w 0x118a10cc055102a 0x10d414689bd115e 0x86403088a900b2 0x13d409f86071082) (w 0x20e05a808302ea 0x201c59b809104d9 0x34a4245409181ca 0x5d432e8bc304db))))) (q (q (q (q (w 0x9b42a54275886a 0xad6216808284db 0x18644bc8bb50c5d 0x1dc10c82b4865f) (w 0x181c09f40838106 0x20c42082b5027f 0x2fc6ce408389ea 0x19d41b987550122)) (q (w 0x39407080d3100e 0xc447668129019e 0x1f9405a81c102ea 0x20540888083133e) (w 0x99c02c409180aa 0x5b208ac115115e 0x284c47682af0476 0x2cc20b6c311080e))) (q (q (w 0x146c09f4219917a 0x2d40488841027f 0x34c11e40918382 0x2054766812901c2) (w 0x2d2048c09100aa 0x7040488841027e 0x19d471687b88123 0x1dcc06e8b7306b2)) (q (w 0x24403680670622 0x4fe0888055102a 0xa3408a850f08d9 0x267c3f2813f006a) (w 0x1dc03080830222 0x2d404888a9086a 0x33d4493848a8107 0x5dc6ba8bc3069a)))) (q (q (q (w 0x216409187e50206 0x15440a877301ba 0x197404888a9086a 0x44605a80831082) (w 0x5e45f48c7504d9 0x20c420865d0222 0x22a403b84350526 0x15405a809100c2)) (q (w 0x1a603486748107 0x89a001c4cf0005 0x4c400d40918276 0x4460eb82d6816b) (w 0x205a08ac4df08b9 0x229c296413b818e 0x70608c801a827f 0x1ec04383c30069))) (q (q (w 0x4ec6708acc8477 0x20c444808300aa 0x39430c816c847b 0x9b603d83da82db) (w 0x8f211dc23b0035 0x335c041428d97c6 0xd1e42c823c856b 0x373c4388dd1105d)) (q (w 0x13b4049867519f6 0x2e4c14b88430eee 0x34c070823d021a 0x1cc01a8756869b) (w 0xd341a3437380c2 0x20c1468eb50bf6 0x20dc1158824868f 0x17f411e85fb0457)))))) (q (q (q (w 0xa3614683470106 0x2d21a3c4fd1a81 0x12840b3807b00f2 0x5cc04c8347066a) (w 0x48c74481030e8a 0x2c43b1864300aa 0x1f7404185fd0fc2 0x2dc205ac289047a)) (q (w 0x2d410886a50396 0x1d8c276846704a2 0x17f43f08ecd0162 0x8f43ee84fd0106) (w 0x20c3ec87e719a2 0x102c10140b1851a 0x1f8411e80b589fa 0x20c66880830bfa))) (q (q (w 0x2c614687dd0162 0x5744388b931d65 0x15611e810d00aa 0x1ddc2708bc108c1) (w 0x12242fd8be31726 0x59e11e810d0106 0x256c0b38ce11d69 0x2c4293808300aa)) (w 0x122426f828680ab 0xb3c0830776 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,8449401510561984847912),(2,119989651124386389173518340),(3,1026874047126208553),(5,1026939476591665204),(6,574460400068223070638363279400),(7,14631420108),(8,85771907293237),(9,100066027552821),(10,123709689569484),(11,6789149506826500636681),(12,77379554472072916797866144),(13,9798992004),(15,1153045214430617745),(16,17114497145),(17,968390474627194920),(18,413828221588305785956144592261692193292293),(21,139102516093015),(22,7674764365205163180177),(23,5111724357823105387131234514206844),(24,38387490409358886655418412),(26,981871040161447976),(27,139649050722388),(28,414377900398723092),(29,11953940565910712549380),(30,4161200150),(32,140204712829133),(35,68723168157737),(36,68725651234869),(38,4764893191),(41,1139536614907371733),(42,77377967610657235922231336),(43,8301741978034784763944),(44,8301741978034516303912),(45,13355786308),(46,7674638256168252833927),(49,1476534279),(52,1823967745830625286),(55,55528357437445),(56,2751643665),(60,79723788034088),(61,79723788017704),(62,3557105693),(63,9664798761),(64,55531042119757),(65,16643981365),(66,8120885333),(68,434205),(71,314474553411791993019314831400),(72,120408201592987),(73,450567),(74,8154424768003639320629),(77,968390474627457077),(79,56628540252180),(81,314469716896847794659022716972),(82,29319771922438527444680721),(83,1807988108998335414281),(84,1823980390281453574),(85,56630687998007),(86,1013428127953821748),(87,117108525670452),(88,77379517416402397576994856),(89,571986292485971986),(90,4686036001307006525493),(91,1148541614937514141),(92,1139532216055480524),(94,549493036112060435),(95,527424420087492496954375970856),(96,1270064574820999191),(97,309515236472131186359362224183),(99,139104932773974),(100,8523220010955307024424),(101,67103500542411431344251014),(102,12483698728),(107,1139537160098857056),(108,8389402653),(115,1139537714686369845),(116,454910296910757896),(117,5839167517),(119,86321663205428),(120,4612149944720518979605),(121,117107988783156),(122,86321663090740),(123,8043753310768690602117),(124,631416521322197803319407255672),(125,117107988668468),(126,1044961020785098792),(127,1139534415212552337),(128,4612149944720518430724),(135,136353871282296),(136,7010591510956447162408),(138,9335169517714511937656),(139,38387896039554180803002384),(142,100615448461398),(146,828752501322260532),(150,2751700997),(151,90716622331972),(156,1044961021927202980),(157,136903559970902),(159,37480279499791652702765084),(160,981902380337037398),(161,463925193283657781),(162,1139536614907363414),(163,8301967178909223223446),(164,77076658673141387415822388),(165,41210631926533700978670774012532105336),(166,8523276310),(168,1139534415213011101),(169,66497856775238581174181940),(170,77077212075463598836686900),(171,4422092718318973409147217907949608),(174,1139536065151549495),(175,5771796509),(176,47283026960404),(177,5755942663878540451868),(178,986407079945412756),(179,77380587521264586414530600),(181,1031425479670136872),(182,572025877857476648),(183,68723436593172),(189,53332421566534),(190,1121513960731279415),(191,5192923331156814755213270127607928),(192,1819488887765344293),(193,8449401510561984184360),(194,38084963802051399526219780),(195,4686036000757518884886),(198,463926289976598566),(199,3691421737),(202,454910296172331037),(203,486444291670253573),(204,9335065928869056536631),(205,10773132750418941878276),(206,123159731748960),(207,10773348927599370608644),(208,95118829191208),(209,69822679687185),(210,125905692565544),(211,90718635196456),(212,125905154768936),(213,9372081013107238641757),(214,828757449729155124),(215,69827377766453),(216,125905155432500),(217,774709854475821097),(218,1026915284114505769),(219,314474553411792001817219809324),(220,1139477233024032821),(224,100615448576132),(229,10846928735012546469894),(230,572013234279079976),(231,10847144912193109417990),(232,100617059360808),(233,96218475716648),(234,127005338427432),(235,100616522227752),(236,8449581680390233628820),(237,1040449721154461736),(239,990910679572701236),(240,1787959292192931844),(241,27179540509),(242,88255274419400942389723140),(243,574473698252265859756737200168),(244,101717039816745),(245,178676478173188),(246,6913040431),(247,33551454891329966674599942),(248,9371765713852779126825),(249,1824004582020268036),(250,31133566358615309953417220),(252,1031444175731146949),(253,17531453724441157293981700),(254,69827377856572),(255,7821991513133123534903),(256,828762947890700311),(258,534855081420025464646959177766),(259,56630687809591),(260,222654795849734),(261,8560118009300832780328),(262,55531847458845),(263,8560118003803140194344),(264,216057591799814),(265,314466089934844941142948429868),(268,314474552673908725871066841134),(269,47834259382294),(271,1819484489316114470),(272,140202094542902),(274,140202765713494),(275,12483674284),(276,68726725271643),(277,628943061456309888126544175157),(282,6493974569610130808872),(284,69827377463343),(285,527410819561300834437745917992),(286,8053768245),(287,69825900978223),(288,12819341489),(289,9335065932174102028445),(290,4685936918815998124073),(293,3691421701),(294,69827377815599),(295,138554371768461),(300,3691323421),(301,572013781216280623),(303,30240126828564),(304,56629546967087),(305,2140070039669958869012),(306,56630687965263),(307,9150242665829321605160),(308,139103322169557),(309,69825901371471),(310,80274080735272),(311,69827377619015),(312,314474552710833739215743172652),(313,572025878662987793),(314,77078171598925146136748177),(317,1031427681042202664),(319,68727664648261),(320,8388976657),(324,11879702568),(327,1148541058604277856),(329,11879456808),(330,6308945939),(335,2576175537620575601054660369432620),(336,38388006918200099294650412),(337,572025879065714767),(338,37480500892245734676070468),(339,572025878998343733),(342,125907235143720),(344,103915527053364),(345,103916265185332),(346,69277286449205),(347,103366442385460),(348,103366442254388),(349,101166076821556),(350,9335065933273747882199),(351,846777896022474804),(359,8043600157584832921620),(360,572013783363805225),(361,463924643527835657),(362,26296350447140000023855108),(364,101717106917416),(365,136901614297140),(366,138555177050236),(367,9335065928875231330390),(368,69827377725493),(369,136351858475061),(370,53332153114677),(371,507949),(372,6510272591),(373,9335043396577402855492),(374,3800434644936837996565),(376,91817744195634),(377,69825297309751),(378,15101288605),(379,13429792702690895822924),(381,2535603288052326241976796079046700),(382,68725986992205),(383,9150620954450769625110),(388,76774833033079503372582928),(389,12839492374438441811996),(391,218256749248516),(393,30225174866423560580292629),(396,77380587498729543498645557),(397,572025875709927444),(398,1139534415213011132),(399,1139537164662259740),(400,563017030140936269),(401,103916399468596),(402,139100906020916),(403,139100905914420),(404,103915459944500),(405,1139511322648936488),(406,139100905775156),(407,314474552452529779289507725340),(408,47833453879334),(409,9445746396066469290144),(416,9298113876332685008950),(417,7822239228153448603702),(418,139103589269544),(420,572017632728244265),(423,963856090553565245),(424,12483698833),(425,55531914666061),(426,1144053407936053374),(427,68727664525357),(429,56628540153892),(432,69825498636373),(433,572010482681225236),(436,68726255362056),(437,103366441467941),(441,9298140884188365389833),(444,53882311630898),(445,1040457422635442381),(447,116561924366468),(448,125358017388676),(449,4649142513159855857718),(451,66498779058382577106346063),(456,6913040391),(457,60480052453383),(458,9298118361792853803060),(459,64382863906313925882445969),(460,963886880704634934),(461,139103590686877),(462,126458200178887),(463,990910679572783156),(464,3320765255824123011092),(465,136904499298358),(466,3020234781),(469,959367887377899572),(471,1008923972396122197),(473,9298194941127789568041),(474,1148515222295814196),(475,3173159765939943784452),(477,16712015912),(478,224306412503116),(480,77379554494590914934702240),(482,224855966539780),(483,1144000075715485737),(484,14905424128999980195889),(485,68726724976693),(486,311992023466450105863003275334),(487,53332153114692),(488,67076048461901),(491,51132458631176),(493,657605269384101928),(494,4095636594410358448172),(497,127558718095469),(498,7674683292164526555269),(499,77076695566629534834950196),(500,572013784035090494),(501,1139528365683712054),(503,136353871233126),(504,6788964824610383765556),(505,572025878663061551),(506,1008922872884494423),(508,572004987136761911),(510,563017030409297997),(513,7305734894393895215144),(516,6778568709),(518,4095636603756207259692),(520,314473645979548500905083387948),(521,1144050659022061655),(522,77077470622648143599534120),(523,1139534415144861751),(524,38388006891177951707627575),(526,572013780679335944),(527,31133455804254404632264708),(529,8117414157133615767604),(530,56631426072583),(531,138546787303478),(533,9335088385292864233480),(536,136903559790678),(537,1139540462862188701),(539,1062976521021718568),(541,4612104899927413997584),(542,1117010369560313872),(545,3020234788),(546,14351972260597132320786),(548,563003285440004116),(549,1148557008100360244),(550,8560320664684242575389),(551,8389042221),(554,12819292332),(555,819740899793092649),(556,222656809213958),(557,1026938368556703785),(558,1139547059529613432),(559,1148513574035103796),(565,12913153249393488019533),(567,139103590686933),(570,1153060607593136180),(571,17114325164),(573,9335065927771961303124),(574,1139511871331794996),(575,572025878998401077),(578,1139511871331672116),(579,8322211925),(584,136904835899432),(586,140754602811564),(587,68725986951197),(591,76170812957720502415564841),(593,3579096240098109472786),(595,614086269680442223555658260600),(597,101166680801332),(603,657605269384118312),(605,6510190621),(612,68722228437009),(615,15638241320),(620,15638257704),(622,136901613223976),(633,8523317303),(643,567510184340676663),(644,319495),(663,572010482681323549),(666,572025878998401084),(667,69827377635407),(671,38388006922701498220994582),(709,207989644148403042586919583750),(715,247614305093047989055162392584),(716,126452293746742),(717,6510256205),(730,1044962115666501687),(731,1144031967324389497),(746,121502813560914),(749,572017632728301606),(750,127008962355252),(786,37782953708079925550268453),(797,1823988087198367748),(803,4058747614811174461495),(804,38085258900412034638528530),(820,213856219611140),(822,216055242866692),(823,218254266122244),(824,6789226047682825166935),(826,222652312633348),(827,47832446869511),(828,224851335888900),(831,3350799),(832,55528558764037),(833,3252501),(836,6510116881),(837,3252503),(839,3320765255823988736044),(840,68726255132717),(841,3186971),(844,3350811),(846,3252517),(848,3350821),(849,69827176439887),(851,3252519),(853,3350823),(854,216057927548972),(855,14646976032994075500562),(856,217707194990636),(857,14499402080404399087634),(858,222105241501740),(859,224854020571180),(862,3689614556259667820550),(867,220458121805900),(868,571990141984759834),(869,37478951172067865758367772),(871,5369266217),(872,6510190600),(873,1139529467276009524),(875,3318085),(876,274744867983368198),(877,116556286443604),(880,3285319),(883,222657145061452),(885,217709342736460),(886,1787976883573596178),(887,15052948535398095282194),(889,38388006922706447633989661),(890,162179911401478),(894,216060880781411),(895,138552894521398),(897,47832447131655),(899,1002769818758124531896023425045),(900,37480242601799905253621788),(901,3318111),(906,2751627281),(914,628945781760990156851004973196),(925,1139537714687484116),(926,572010484828807197),(929,574473397238435683150463270964),(937,1564732),(941,136897653825577),(946,118208037281844),(952,30829748429675369062522886),(956,8301958157414907936913),(958,68726255427661),(959,564567156693232331873968038020),(960,4095641094161963606038),(962,892973),(964,8781650092566124806215),(966,8080633274370245238932),(970,1116992771199787049),(971,69825498636367),(972,1031441425005322292),(973,136351858475049),(976,1837521980522930254),(988,222109872152620),(992,8486529149602854527017),(994,103365100077108),(995,138552828133500),(1000,77380550659309886483300463),(1001,53332018651165),(1002,454916894853079060),(1003,18135842856281024290144260),(1016,138555176239228),(1017,32989040254996),(1019,1116972980930379896),(1020,250093509938992619872183500836),(1021,963886878959804444),(1026,8560329651539981877303),(1039,67627347927078),(1044,4612122919272182038572),(1048,8389402701),(1052,1787980734951243780),(1053,68725986926609),(1054,405370700942639159),(1058,6912786479),(1059,69827377741886),(1061,222653050953734),(1065,463909248217432086),(1068,5838921748),(1069,1144039658134085701),(1070,180241),(1072,222105040134173),(1073,8301953676907440742550),(1078,855785096552194183),(1081,3542202753600629358668),(1085,69827377602630),(1088,69827176415287),(1089,28715161434176124608938005),(1091,139654687866966),(1092,16711139414),(1094,959370087072161844),(1096,842263300809064500),(1097,140204712501300),(1098,1153060606586618013),(1099,16979255381),(1101,1139527816062410804),(1103,123315045737117300424278060),(1105,69825498669118),(1106,1035945576267456614),(1107,307038449662306733038871625756),(1108,136349106503689),(1109,30239321391111),(1111,1116993323036344440),(1112,69825498636343),(1115,69822679760934),(1117,4685864842527376744477),(1118,4095636601008770613294),(1119,8523849787),(1120,38084963802053049397657676),(1121,1139537163924217958),(1123,68916889244796380622594100),(1125,32989040255012),(1126,68723168157732),(1127,140202431127709),(1128,103912238432364),(1130,8523276336),(1131,139102919516317),(1134,34088551882790),(1135,13503588686185123004494),(1137,1139511871331786804),(1139,51682885673030),(1140,69827377856604),(1143,54431530385428),(1144,68723168157716),(1145,1139536064412590180),(1148,5369282601),(1149,88859811125191751070040070),(1154,8560320664684242878556),(1155,8412535003326976540692),(1156,222109872070697),(1157,335892),(1160,4021845109566949605384),(1161,1117010369560412188),(1165,4686022489958167199788),(1166,1026920776303419446),(1168,56631426146372),(1169,1071986469256175665),(1174,1116978477548609557),(1175,127558718095429),(1181,8412548518521824772136),(1182,1143993478645817425),(1185,141303955308668),(1187,180229),(1189,139103792046244),(1192,1787959290582196245),(1196,572008833883758630),(1197,138555176222816),(1199,12684615735),(1200,8389115933),(1203,1139533865390080096),(1206,8388976681),(1207,38388006886672702141603886),(1208,30240126844950),(1209,56630687752233),(1210,1044961021926613044),(1211,335894),(1212,69827377725500),(1213,68727664902197),(1214,3556835333),(1218,9371981886633818906665),(1220,1144002826575265808),(1221,55528894308390),(1222,990910679572586548),(1225,9335174028461703037104),(1226,224858516987950),(1228,4026867729),(1230,8523309085),(1231,69827377741879),(1232,572025878663061559),(1235,1031425480274780212),(1236,140204376522854),(1238,8389001245),(1241,123157584216160),(1242,3221561382),(1243,495452589698629654),(1244,819740899793092629),(1245,1139534415213011140),(1246,936844940499099784),(1248,55531041751060),(1249,9150287691929185353813),(1250,38387490413869084560539692),(1253,9445746397715736682656),(1257,56631157776406),(1258,109408319979558),(1260,140754468774076),(1261,56630687973398),(1263,56630687997974),(1265,138551150108828),(1267,959351393092788276),(1268,60480052568102),(1273,9298010288047657279635),(1274,8781650092566125265041),(1276,69827377872958),(1277,1135007172124975158),(1278,1135033560404377661),(1281,1139547610023633084),(1282,69825297080375),(1284,103366442131508),(1287,572010484829167671),(1288,56826302378620841930293300),(1290,31131979875570177766735876),(1292,4685972948162437439538),(1295,3173083187703512612868),(1296,8523210793),(1297,572013782222954537),(1298,572018182081609791),(1299,118478530806414892184436742),(1300,1153060607525888052),(1301,1153060607123234868),(1304,139103321694260),(1307,30830781623002576042762246),(1308,53332153065494),(1309,3557064723),(1310,4161200147),(1311,53332421550148),(1312,69825498669085),(1313,69825498669141),(1314,8560320664684377120860),(1315,15053106167432971141196),(1317,3691323399),(1318,4021840617514677665836),(1321,25389360799403214108672004),(1322,108313439338637),(1323,563005484463267876),(1325,8560320691076481712180),(1328,6715317473098133651510),(1329,69822679752751),(1330,55531042111529),(1331,252556090025591047795347881988),(1332,3691372566),(1335,8523317307),(1336,68725986992208),(1341,4686036000754901639209),(1342,1116978477884440637),(1343,69827176046639),(1344,1153045214363517085),(1347,4575283472122811891761),(1351,69825498677327),(1352,47831507435527),(1353,3542180230654153293840),(1354,19042574141505591390339090),(1355,1639378441399271473),(1356,14429241398),(1359,8389091383),(1360,26642366473),(1361,68725852823612),(1362,5704589317),(1363,38388006891177951707627582),(1364,8389361723),(1365,59380540940324),(1366,121502813577301),(1368,56631426277455),(1369,572024229395554366),(1370,1783495277937418316),(1371,59380540940356),(1372,1139536064413335652),(1375,4575283473772683313201),(1376,224855832584200),(1377,69826370822199),(1378,8523595835),(1381,1548350),(1382,136903559659574),(1384,25389360799404313821626372),(1388,127008023109777),(1389,140204712886460),(1390,4095636594410358423596),(1391,69825901289527),(1393,222105241526313),(1395,27204041057646836273700885),(1397,8523218991),(1399,136353871233078),(1400,4161232925),(1402,50583642480708),(1404,56631627382820),(1405,9445746394417000456352),(1407,53332421566486),(1408,1026939476591673476),(1411,127558718169140),(1412,56627600588807),(1414,1824027674583752780),(1419,6510329935),(1421,68725987065941),(1422,56630687858729),(1423,68725987065885),(1424,6510329873),(1425,224855966785577),(1427,55531042029576),(1428,1139527816867717172),(1430,69827377618952),(1432,69827377872990),(1434,55531914272813),(1435,117110270566547),(1436,936844940499099788),(1438,8486511197877111808041),(1439,13429792686745225437225),(1440,436899747228983351),(1441,1121465582286725161),(1442,68726255534157),(1444,3557105669),(1445,12027736550504988786756),(1446,56631426293839),(1447,56628540227631),(1448,126458266435638),(1455,1139528367697477686),(1457,88255311515560969450618884),(1459,1139533859148005463),(1460,12281954406),(1463,1139536614571606189),(1466,218258896920605),(1468,138553968279676),(1471,309515538408406657989771452457),(1472,29017724939481407440912404),(1474,139103724937380),(1475,68725987041367),(1476,8389361709),(1477,38388006922687753855795222),(1478,47834259308599),(1479,136351723798648),(1480,120960776315013),(1482,963886877013344311),(1483,8302034751047588880529),(1485,1153061707239112879),(1489,1002769819828053696521164931116),(1496,1824005679787065348),(1497,1139540462392541341),(1499,1139547610023633044),(1501,8389115957),(1502,4161085457),(1503,69827176546359),(1509,69822679760918),(1510,38386604776471821335707652),(1511,1153045214430691535),(1512,572025879535558743),(1515,69826370789398),(1516,391859900516737053),(1517,1148541614803345562),(1519,4686035991408582950953),(1521,69824827285557),(1524,7563957791726800871560),(1525,5838635027),(1526,68726724984883),(1528,1117020816129425449),(1530,10847149437785720930344),(1531,213859239911468),(1532,140204712960220),(1533,69827176095791),(1537,30829748465705265861550086),(1538,4021840609816753848364),(1539,91880170278820815613009925),(1541,69823149563951),(1542,38388006913699798067953719),(1543,47834460512309),(1549,69822679679005),(1550,47832447131668),(1553,1837528577726980174),(1554,8523276317),(1555,2250741493062791380996),(1557,129757876101284),(1559,88859848212345678522023942),(1561,140204712960188),(1564,423386197889835030),(1567,9150598491985956544632),(1570,8302025743299115614368),(1571,139104932896980),(1573,1153061699252314167),(1575,828762948495523990),(1576,1044961021859758229),(1580,6510313489),(1581,4649079455616703496238),(1584,6912925715),(1585,139650258681976),(1589,69825498677335),(1590,1144000075715485717),(1595,33539064520742),(1596,1139538264174731440),(1597,1139534415213011092),(1600,139103590645948),(1606,10846928735012546469897),(1608,963825851366547497),(1611,139650258681958),(1612,88255274414892394825711620),(1615,139653479907382),(1616,43981874462725),(1618,68723436593188),(1620,14757823148216879308818),(1621,68727664771117),(1623,69826371084375),(1624,572017629976780822),(1625,38386900045993434027507756),(1626,88859848225856477404135430),(1627,6510329933),(1628,222656809050118),(1630,16710942774),(1631,30829305680793252013326340),(1634,4612077863484497764393),(1635,1013430876867567812),(1636,224853684822022),(1639,138555176222774),(1640,136901412503606),(1642,17531416839961858464342022),(1646,222105375793193),(1647,1026944425064693846),(1648,69827377422389),(1650,29017651170518961356374044),(1654,68727664844845),(1657,1648378493358686257),(1661,47832917008437),(1663,139652406165558),(1665,572024229798330447),(1668,572024229798355023),(1672,5838807047),(1677,47834460635191),(1678,25389988096791959916683270),(1680,68726255476821),(1681,55531042029609),(1682,46730720731144),(1685,391851654649405462),(1686,47833453936695),(1687,1139534415213011077),(1692,69825901322327),(1698,454917444138770437),(1701,29319956398883714076131332),(1710,1153061708313141311),(1712,3221561380),(1715,55528357437448),(1716,68725584339004),(1720,1144038011215790096),(1722,140202833838225),(1723,8389492795),(1725,454916894853079117),(1729,441397847553171511),(1731,563005484597682205),(1733,26391030702085),(1735,224855832305670),(1736,29017540436006924852527112),(1746,125352782102582),(1748,9335079443514820132892),(1758,1157564204669730870),(1760,129757876101316),(1765,855785096552431751),(1766,418881500093194260),(1767,222105577119788),(1768,55528894382125),(1770,1139534415548506272),(1776,127558718169252),(1778,1139547610023633080),(1779,140754602934447),(1783,46733941866501),(1785,59243416400319521383055493),(1786,222105442885678),(1799,8389115963),(1800,1044962114592628775),(1804,1135007721545826428),(1813,1008906931979452512),(1814,3557138452),(1823,37782363340203724858834988),(1840,140203034198116),(1842,4685878361574743728172),(1846,1139540462795194525),(1847,38387896242240906133602348),(1850,131398552559703),(1856,136904230830134),(1858,3726512548007116963846),(1860,163857),(1863,222109872128044),(1879,463926292795285545),(1883,222105442828317),(1884,125358352932996),(1894,712711),(1903,69825095983126),(1913,9335174025162966900949),(1914,140199947190326),(1919,140754602811567),(1925,5838921769),(1926,55531914207237),(1933,1153060607929000124)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753263 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5d417a8bcf0031 0x3a243a2401989c2 0x80e06e854d02ee 0x10bc007850f0195) (w 0x11845e782030022 0x643b182e1094a 0x149c0b3895b0023 0x20c24485fb0fd2)) (q (w 0x180405880550fb2 0x5b424340198106 0x334202ac019047a 0x15411e8019181e) (w 0x6604186010106 0x1f8202acbe30fcd 0x197c02a85fd19c2 0x2c6041823d0032))) (q (q (w 0x15467080b50fb9 0x8f400c865f0cca 0x1fa2058c0b10106 0x17f405889430456) (w 0x20c00c86650cb6 0x660418601047a 0xccc1e089cb001d 0x1f82058c48915f6)) (q (w 0x127a05acbe3048a 0x6405a80770856 0x32e04185fd047a 0x121c4ad8de50fb1) (w 0x122400841678fba 0x25cc0b387dd0cca 0x7a42fe80b50196 0x46041823d0032)))) (q (q (q (w 0x443ec80e50251 0x64065897300ee 0x2d615a8011847a 0x20c05a897319a1) (w 0x4600c823d0022 0x4200cc1750161 0x178a008c0830c02 0xa442d7808b0e4a)) (q (w 0x5dc0584083843a 0x32e2818d02816b 0x620f4c25d0b01 0x3bcc30b40198cca) (w 0x6960d28de08407 0x24c358877103c1 0x876461883483c3 0x8ae3ba802b0ed1))) (q (q (w 0x8f63b3847b0e91 0x1f5a122c60d0ec5 0xa1e094806700da 0x33c0728c7b1015) (w 0x16dc0158842851b 0x7ac01d429188d2 0x1f8421b87de83d7 0x48609081ea856b)) (q (w 0x1c34312843f098d 0xa6465283cb0092 0x217416a8369078a 0x7ae188808900e6) (w 0x33240248729167d 0x12660e8703198a 0x2714347826113f1 0xa8c69c887b0636))))) (q (q (q (q (w 0x207214cc16f0716 0x7343a642e1839a 0xa4c178820a8667 0x97c0c48e890666) (w 0x32fa178c4d9052e 0x22dc04988d514c6 0x2fc0074333852e 0x34c19940bf91ae)) (q (w 0xb8417182f101c2 0xb3a170c0110c1e 0x2fa167c01311ae 0x1a243a2817315b2) (w 0x1d8c276846506ca 0x8c16780cf01ba 0x1f743ed87e70fc2 0x57c18f402385c2))) (q (q (w 0x105c40b40bf906a 0x57c30480be82bf 0xa4c10542cf8046 0x90e46b824285c3) (w 0x241a009c1510025 0x39418c84a50e76 0x1f846de80130fb2 0x149c16787db0fce)) (q (w 0x181440840138046 0x3a241844023906e 0xd741298df482a3 0x19d46e7835911ba) (w 0x374446b815101a6 0x20bc3bb80930496 0xdc4218b850112 0x20620a8c2970c0a)))) (q (q (q (w 0x111c0a882cf8c06 0x26c40c41518046 0x44010880b104a 0x1f6c30287e885e3) (w 0x54617881510613 0x3fe3ac80ff0eed 0x210c1468e890112 0xc24146c15f0c0a)) (q (w 0x2a62009c01302a2 0xedc1d841518582 0x5440094319824e 0xc7e305821c82a3) (w 0x4e008801302a2 0x4a43ac80610191 0x183440c41519d12 0xd1e1bd800e8667))) (q (q (w 0xd364218605102d 0x8740dc860b00a9 0x44009805588d2 0x11a45bc821c86d3) (w 0x6e41b4801106f7 0x1f82009c0110026 0xc621b4c013031e 0x1b4436b80d306ee)) (q (w 0x111c484890b1692 0x200a1dbc55300ee 0x28ec059409b8136 0xedc413898b0322) (w 0x4c1b482c10136 0x2fc40e409b9022 0x2d24533409b8136 0x64451d898b00ee)))))) (q (q (q (q (q (w 0x2fe304809a8167 0x6cc276824716dd 0x39c6e0803f0ffa 0x2ca01fc5ab170a) (w 0x1da401f880f031e 0x26c00980bf00fa 0x205c3048834807f 0x1824011403f807e)) (q (w 0x88204dc03f00fb 0x4c04d8819031e 0x2a041a34013807e 0x7e21a84e1003e) (w 0xfe00880550025 0xdea02ac6030439 0x4400981b9007e 0xfe12581e08027))) (q (q (w 0x237a04dc2a70025 0x2032059c72f156a 0x2a643ed40bf8c1a 0x1341d8409b8136) (w 0xa6c2ad8aa11d0a 0xaac15786b1180a 0x25ec1ef82390636 0x13618889790c32)) (q (w 0x26c306860b1021 0x1c1c22787b88137 0xf7c23f8339009a 0x18644bd831112f2) (w 0x26e009809b035e 0x2eec19b833b007d 0xc44466835f045e 0xfc3058308807f)))) (q (q (q (w 0x67440640e78046 0x6463048818831f 0x39c023860d0611 0x26c0098023059e) (w 0xf142518838808f 0xef437580e101a6 0xba441883a101cf 0x676188881d170e)) (q (w 0x20c43f480e702a1 0xfc5c3803705d2 0x180c0ce882505ca 0x11c04d8013033a) (w 0x146c05b876e807f 0x4441b88a50112 0x6ec170875881cf 0x25c4171815190ba))) (q (q (w 0x26c30782c1021a 0x3220d7c011008e 0x7ac35e40c984da 0x25f4069810b05aa) (w 0x1cc744885d0502 0x1fa459b80c90eb2 0xdc0448777035e 0x21429383110b6e)) (q (w 0x4c01f80e709b2 0x4404d804708d2 0x26c01f80e70c06 0x67201fc04708d2) (w 0x327a064c46901ce 0xfc02480c90c06 0x4e009809b008e 0xfe24184df0579))))) (q (q (q (q (w 0x98a00ac42f0029 0x97c3f982370606 0xd72023c29704b6 0xa142a789e91432) (w 0x335434e86bb03ca 0x2baa024c6b10d5a 0x314024409b847e 0xa1c50f83030536)) (q (w 0x38b409180471d12 0x26c094806d00ce 0x24c61340478026 0x26c06980e109e6) (w 0x7d436b83768093 0xce43dc86d10632 0x3941af8359014e 0x12404d80d301c2))) (q (q (w 0xe3c1c8803a818b 0x1ac436b86751542 0x3141818df50193 0x26c06980e101ca) (w 0x15fc1d48a24818b 0x84435281cb185e 0x107c09340e780ce 0x8bc15485f501ce)) (q (w 0x31418682e706be 0x26c06980e10092 0x19d41c7803a818b 0x29c0fa80e78dae) (w 0xd7c19f83390f72 0x384072819d86b2 0x32435a41af81a6 0x26e181809b0193)))) (q (q (q (w 0x34c07080e5035e 0xf8424e82ec835f 0x15fc1d383a90c96 0xc2c6468c2f0256) (w 0x1c343528695024e 0x3324108866f143e 0x34c06e80e101ca 0x3741c7842481bb)) (q (w 0xaa42f885f50bee 0xd7c3c2822f0466 0x85410b804905ce 0x37540074049861a) (w 0x31402481ae81bb 0x132023c013008e 0x22fc064404982de 0x3840b6804d849a))) (q (q (w 0x11c227804901a6 0x25456d40478026 0x584180860d1032 0x149c04f82f10612) (w 0x4414788248093 0x181c07f8818812b 0x12404a828d0612 0x4c044834d1d12)) (q (w 0x181c40c4049808e 0xc2404fc60d012b 0x11c02488f1018b 0xd7c0c083588093) (w 0x24c33a8df51196 0x34c0628297169e 0x11c02480c581c2 0x2d9c41140478026))))))) (q (q (q (q (q (q (w 0x31ac17488a68093 0xfac3f340ff89fa 0x586015823c8257 0x386400d88630805) (w 0x22c043808d08aa 0x2cdc1498435005e 0x4ac0b088090eae 0x3a240b180ff0092)) (q (w 0x34e404284690532 0x226008808915be 0x276a046c09b0339 0xaa455585f70242) (w 0xc343c2835f045e 0x2140708c61011a 0x22604480110716 0x17d42a7869f03c9))) (q (q (w 0x42c03682d30cea 0x318442c81230252 0x1b5c033803a80db 0xee34d869f0cd2) (w 0x98421f8ab10c91 0x50c5c689d3136e 0x31841c5810d19f6 0x10140f48648811b)) (q (w 0x276c4db85f3087e 0x26e630838b13a6 0x42c0908211144d 0x1b4070808d0136) (w 0x44042838b0112 0x242c023c013008e 0x1ad44c580e680db 0x3840728077142a)))) (q (q (q (w 0xc0c537408981a6 0x2240c58442811b 0x31403b841d011a 0x1b6023801300da) (w 0xf5469c8b230779 0xe2c47c8265163a 0x3840c281208113 0xf54044809b1216)) (q (w 0x2c7404288f904ca 0x4c023806d0716 0x2c5c37340118022 0x4e25d8a41161a) (w 0xa7a023c4e90171 0x25e411c833907be 0x1dba036c53503fa 0x4a2044c83501ae))) (q (q (w 0x203a022c123008a 0xd52046c82f0c0a 0xcfc2ed409b8042 0x1a205cc5bd037e) (w 0x48c0948045020e 0x1ddc302876880d3 0x34e010880a818b 0x204206bc4b9148d)) (q (w 0x167c55b40e196a2 0x180c3b740e584fe 0x146c05b40e78eee 0x9bc29b83ac816f) (w 0x12fc2568aa68287 0x1e341cb800e82c3 0x20bc615883682db 0xcf40e1820482df))))) (q (q (q (q (w 0xc9c77f80468303 0x206432b8c3317f2 0x441968bb2830b 0x67618087c48317) (w 0xd3419e81af86b2 0x1dd20d9c0110352 0xd3461281b3015e 0xc0415c41b38022)) (q (w 0x242c3cd80cf06b2 0x183c160833d0366 0x205c37f8011069a 0x536086814c8367) (w 0x32dc07f80770b2d 0x19c469c82d9163a 0x8740a6812b09fa 0x4ac305801108d2))) (q (q (w 0x11a42238553029a 0x2bfc32440ff8366 0x34b419d864718c2 0x6e60868a390716) (w 0x210c0d9846900aa 0x181c095405581fe 0x210c0d9846900aa 0x201410e405581fe)) (q (w 0xcf423484cf15be 0x312c10e40ff8366 0x154411865d0c06 0x3fc42181b308d2) (w 0x1560d9810d12ee 0xd6409181d70401 0x5ac18080cf072a 0x15409582d904f6)))) (q (q (q (w 0x3fe00881b308d2 0xe2c09380290241 0x48603b8b1d1216 0x4ac305821d01fe) (w 0x154c0d9846900aa 0x441a24055888e 0x60a0d9c05501ff 0x4414481d300f2)) (q (w 0x74e00886d2837f 0x226c18981c30edd 0x1e6c48589770a5e 0x154c00882c10c1e) (w 0x242c189897683c3 0x20dc0f2c1c30022 0x3a3a0f0c55303c2 0x288400983a51d6e))) (q (q (w 0x1e6c44d876283d3 0x183c0f4860d0022 0x6cc302860903c2 0x18240f08cff00aa) (w 0x7860d9860500aa 0x30943cd889b0ed5 0x7ae00882c10c1e 0x159c36789231ac1)) (q (w 0xd940fc85cd0312 0x2ca473684330f8a 0x442d584ed065a 0xe944ce80c883f3) (w 0x2ec0fc876b025a 0x111c4858127019e 0x2074302882500ee 0x207405c80530c12)))))) (q (q (q (q (q (w 0x7840298609104a 0x14e02a86050366 0xac0f4818b0ed1 0x14c02a85ab0366) (w 0x1540158053030a 0x51440640b98022 0x15401580530172 0x14c2ff883e80a7)) (q (w 0x4415c405581fe 0x441b5835a8173 0x2104160879b12be 0x14c30488330c0a) (w 0x17fc0298aef00aa 0xa2400687f680ab 0x1e64193832501e6 0xb6413d816b099e))) (q (q (w 0x440d488b10fca 0x6ce2378820830b 0x20fc02a8815030a 0xc94066418580a6) (w 0x133c32b8c3302fe 0x149c24680110b56 0x614420883f00aa 0x137c5fc417f80a6)) (q (w 0x614420817f1042 0x26a20bfc053107e 0x181c3f2818592e6 0x62c3b9873d1082) (w 0x20fc02a88150b56 0x20fc0d9817f00a6 0x22c43f8405380a6 0x4ec30087e712b6)))) (q (q (q (w 0x80a0bfc05300aa 0x4424884dd0cbe 0x37941598a028317 0x14a0d9c011176e) (w 0x27620f0c17f0316 0x17aa0f4c011064a 0x14c43a2841b06a2 0x1f820fcc9731642)) (q (w 0x7e627e81f905e6 0x7e440e89730fb9 0x197c2c7860103d2 0x7840d985fd0b56) (w 0x5fc02980550276 0x18040f8883683c3 0x7842fe818b0bf6 0x154029813b02fe))) (q (q (w 0x156448822680a7 0xd5c1398e0f022d 0x5fe30c833d06ba 0x37ca0c5c92f0d11) (w 0x6fc00d837d00f6 0x22440b98083044e 0x133c0d480af0eca 0x5fc02940838022)) (q (w 0x78607982ba837f 0x14c30c8d09037d 0x13420d8ca0837f 0x1d342f480731d12) (w 0x2bc4488083019a 0x309451e85b90ed6 0x199c19e8bbf06ae 0x190c0d48623088e))))) (q (q (q (q (w 0x133c2ba80530c32 0x5fa026c1bf0022 0x1864026880d1a12 0x5fe0e6804d80a6) (w 0x5fc0dfc6091039 0x734406417f809a 0xd72026c04d02fe 0xcf41ab8ab3011e)) (q (w 0x20c062408f8c32 0x14c311866701b2 0x1343048605031e 0x63c302818b0eb2) (w 0x440d4804d099e 0x217468e8e8882ff 0xf6a0c5c0110d12 0x5cc01a814902aa))) (q (q (w 0x504291818b0e96 0x36404980c5119e 0x14c223817f1032 0x1342678139031e) (w 0x2072026c0110352 0x26842678adf0b6a 0x14375413980a6 0xba4093894700ce)) (q (w 0x43457f81b91062 0x1340298139000b 0x180c283881c80cf 0x13409c8067104a) (w 0xcf40d481ae809b 0x2a9a033c011015e 0x15b443d859d0452 0x1da42418481070a)))) (q (q (q (w 0x13d45c5810300ce 0x186419e899f06ae 0x133c02985270352 0x2dc40c40678022) (w 0x4e600880c5015a 0x19c29a83070061 0x2efc202833d06ae 0x14c09c899f0c32)) (q (w 0x5dc11a801a8063 0x1d640ef898d14aa 0x443028483198e 0x20646ba874a80cf) (w 0xa045c484a500ce 0x25447444067845a 0x1ac435c828510ba 0xcf419b806717ee))) (q (q (w 0x26b41ac827704aa 0x14c018813d062e 0xe340f74031809a 0x34ac1ab82cd053a) (w 0x2b7c19e8bbf1796 0x1612033c10d0c32 0x7544de836500b6 0x16bc2e8822701fa)) (q (w 0x5bc41b8435003e 0x22440ba80b70eb2 0x133c0d48553015e 0x2fb447d401f8022) (w 0x24c05386f50f0a 0x26b4068812714d2 0x7c0738859062e 0x149c283810d10ba)))))))) (q (q (q (q (q (q (q (w 0x134018805300ce 0xc618b84f2803f 0xd62026c01103c1 0x2cb456e405b94fa) (w 0xb1401189f91c1e 0x49c18981c3037a 0x444b680771216 0x22fc208899e80cf)) (q (w 0x492073c6191442 0xb143018359006e 0x242c09380cf0626 0x15d44b680e700ee) (w 0x14c223855300ce 0x7c160879b0022 0x293200fc01f1e16 0x29044748cab07b2))) (q (q (w 0x186435184bd092e 0x339413f83d680cf 0xf6413f86ce81cf 0x18644748cab149a) (w 0x496008858a81fb 0x70c16683130251 0x506008833d00ee 0x22f20a4c69f1931)) (q (w 0x35c25486ab17ea 0xc8429682e907e6 0x35e30c84fd17a2 0x34e443d88bf0d1d) (w 0x5be1c588450546 0x9cc3a286090105 0x1f7431186670d46 0xc243ed86190c86)))) (q (q (q (w 0x1d8a041c053003e 0x154c184808300ce 0x19e00f87dd00a6 0x72a041c0d90ec5) (w 0x192435485830726 0x3184422817b0dce 0x20c430187e10716 0x14c3ee80d70fd2)) (q (w 0x7640b2800f07ee 0x12340418011015e 0x1f74029806708d2 0x84c4144067803e) (w 0x20c44b68a21117e 0x19c1848077165a 0x20e00f80530fba 0x14b43b184a5073d))) (q (q (w 0x4402984fd163e 0x180c09087e082ff 0x1fa42238553035f 0x19c234848d02fe) (w 0x19e00f87dd0106 0x7f426287851809 0x5fe45f808392f2 0x18243f0824d13f6)) (q (w 0x2b43b186230aa6 0x4418480530fb6 0xcba0dec01f00ce 0x72e69c816f062a) (w 0xad42ce819d03f9 0x6a405780530aa6 0x14c22381cb0022 0x14c2938387027a))))) (q (q (q (q (w 0x67600884e1015e 0x6760ce80b70fd1 0x26b44fd8a7f02fd 0x154c30c87630c46) (w 0x2445ed417f80a6 0x146c20a8b9b09a2 0x26b44b08277066a 0x133c0d2876300a6)) (q (w 0x6740bf87e90cba 0x19c00f81bd0022 0x1dc07380fc8123 0x1acc1bc40e78c32) (w 0x246c3968cab0dfa 0x140414a8ac511be 0x18641c380e71a72 0x111c2a980b70fd2))) (q (q (w 0x2bc09e80530a4e 0x19c00f801109c2 0x1fa2033c1bd0122 0x111c2a9817f035e) (w 0x6f4048801f00ce 0x83c120886c80cf 0x440eb82d90416 0x26b400b81288123)) (q (w 0x24200bc01105b2 0x1e64026801b099e 0x440d4827b05b2 0x3b400081128123) (w 0x1ac405d86830d16 0x25b451088bf024e 0x600880771216 0x24409e8053088e)))) (q (q (q (w 0x27e00f8067013e 0x3262076c0010189 0x287c284838f0076 0x2ec076812d01c2) (w 0x4403b890b024e 0x14c2238553013e 0x7c03380910c16 0x5b403f805e8077)) (q (w 0x51c0ee809d073a 0x2bc0ac8133044e 0x4408c817509c2 0x22fc601405f8036) (w 0x49441b8d8b04a6 0x4409e860714a6 0x9e40e7814880ff 0xd7c37a812d1096))) (q (q (w 0x41c03f89fd0ede 0x34444b681270242 0x4403b86231216 0x14c22385530076) (w 0x7c03380910c16 0x79a01dc5ff003f 0x15b405789e30bb2 0x124415b86170576)) (q (w 0x14c31181a909ba 0x19e008801f0bfa 0x154c2fd81411031 0x19c00f85fd1022) (w 0x7a03fc03b0fb6 0x12443a1830102fa 0x1fc3ed81a909ba 0x1fe008803b003e)))))) (q (q (q (q (q (w 0x204403f81411111 0x17f42a9803b0fb6 0xa24006403b803e 0x3600882b10646) (w 0x79c149893d092d 0x2094006877713c6 0x17f402986230bf6 0x6c03384890e86)) (q (w 0x12444ba81a9009a 0x1fe008801f09ba 0x6a43a1830109e6 0x7c26e849100ce) (w 0x343b140918022 0x1f7403f84fd163e 0x25d4244801b0122 0x1244033804d0e86))) (q (q (w 0xec02981a909ba 0x2072006c011003e 0x26842fe89730032 0xec029801f001a) (w 0x101413e83dc809b 0x2efc1af899f153e 0x188c026897313fa 0x186400685fd0076)) (q (w 0x7a026c01f00a6 0xec026800d1686 0xd644b687b8809b 0x16f437383bd132a) (w 0x2f44684817b1062 0x1d12033c6190716 0x2c43b181770992 0x1f7433280198032)))) (q (q (q (w 0x33442fe87e100ce 0x134006803b00a6 0x180400f400d803e 0xa04347400d801a) (w 0x1d414181f6803f 0x1360088b068077 0x202c0ff894b1011 0x133c0d4800d0042)) (q (w 0x2b043d040538022 0x60c20d80610a66 0x1a8c2dc81bb0bd2 0x1b2c1778ac318ee) (w 0x8c43e9808f0cce 0xd644a5827714c6 0x84293833d11aa 0x3402984cf0352))) (q (q (w 0xbf406140758022 0x210c0d58a711636 0x154c029807501fe 0xd02029c00d0042) (w 0x1f9a03ac00d01fe 0xc2403a8a4501fe 0x4426781a900a6 0x840a6880a80a7)) (q (w 0x2d0450781aa80eb 0x1d60108075112e 0x1d43ec83610fd1 0x79440140758042) (w 0x14c3fe85530c12 0x33ca03fc00d00ea 0xbbc56181c30d46 0x23541ac8ae3043e))))) (q (q (q (q (w 0x6aa048c733067a 0x3401084a51902 0xe406782b8813b 0x274296853307f6) (w 0x7cc0488cdd0602 0x1e6c03f8a4b154a 0x44006807500a6 0x2461968c8080ff)) (q (w 0x3425283430682 0x3f43f3409d8022 0x11f429684ff1486 0x13fc01c80cf1372) (w 0xc2404e852d0a66 0x14c3cd807f0fb2 0x4400680750aa6 0x1afc6038ac080a7))) (q (q (w 0x2ad458687a10cde 0x1b2c1778a050d46 0x4411884b50966 0x32e435f828480eb) (w 0x14cc27f8039014a 0x8c408480750a5a 0xd6451e87d314c6 0xcf446a8a43007a)) (q (w 0x1d6521883c8073 0x12d403fc94b107d 0x133c0d4800d100e 0x6a4482409d8022) (w 0x27426780110c32 0x440b983e6813f 0x5cc0aa8266814b 0x13d462c8755014a)))) (q (q (q (w 0x201c538852d0836 0x27c420809d001a 0x24bc228409d8022 0x1fa04fc9050bde) (w 0x440d484cf013a 0x12d4048883e80ff 0x440068807094a 0x25e418a8bde8123)) (q (w 0x14407c805c813b 0x269c00d405182e6 0x2940b9815500a2 0x13d462c8755076a) (w 0x2104538852d0836 0x2440068807013a 0x14c3f2807f0f36 0x166c03a40518022))) (q (q (w 0x20543028841151e 0x201c0488051090e 0x14602987e5001a 0x121c02ec6051029) (w 0x112203ac00d100e 0xd8c4208075062e 0x1dcc496800d100e 0x1f94006880700a2)) (q (w 0x311c404405180a6 0x17fc09d4053801a 0x14e0288053090e 0x296a03fc4b50139) (w 0x2462c781a909ba 0x1d6a04ec011001a 0x154c36d809d0282 0x1d6a052c00d0c1e))))))) (q (q (q (q (q (q (w 0x14c052809d00fe 0x244028407f80a2 0x25da048c011001a 0x3540718067143e) (w 0x6c402a40a59216 0x1d140b980871672 0x6c299803b0836 0x1340528043038a)) (q (w 0x1f6c06789b90eca 0xd042c780671216 0x1442fe87e10c46 0x3344008800d0fb2) (w 0x144029807f0122 0x146243813a8087 0xada029c0110651 0x4415d40558022))) (q (q (w 0x1fe00881ac80cf 0xafa043c0110f89 0x4405740918022 0x2be00880f2814b) (w 0x66a061c01101f5 0x440cf40e18022 0x3ce008832c81db 0xac207cc0110909)) (q (w 0x4425540fb8022 0x46600883268227 0x2842099c0110ec9 0x4435741418022) (w 0x5260088892828f 0x2a0aac011118d 0x4454a400b8022 0x5ee00886ca82db)))) (q (q (q (w 0x2b420bec01114a5 0x44003417f8022 0x66e00883aa800f 0x28220cec0111275) (w 0x444f3419f8022 0x6ae0088a28834b 0xfc20d6c0111455 0x4464c41af8022)) (q (w 0x6f60088a308363 0x117a0e5c0110895 0x4447141cf8022 0x776008847483b3) (w 0x2232056c0110159 0x445b141df8022 0x7960088b2883c3 0x3ba0f3c0110bb9))) (q (q (w 0x4416d40ef8022 0x3d600880f483d3 0x22420a9c01102a5 0x4426e41ef8022) (w 0x6a600881a883e3 0xb620d3c011034d 0x440d041f38022 0x5ae008816a8343)) (q (w 0xab20fbc0110655 0x4421141f98022 0x80e00883128403 0xbea008c0110305) (w 0x9bc1ab85f7053a 0x288c19e88b7049a 0x28a0c1c6190386 0x227c4ca81fd1ad2))))) (q (q (q (q (w 0xc1c18a840c8147 0x81629a884713f2 0x82e5c08dcd08a5 0xb341ff85f70406) (w 0x70c51188b712b2 0x20942a9833d01fe 0x3402187ff0042 0x12fc2568872841f)) (q (w 0x6a42678405148a 0x154c0c1899f177e 0x83c41186190ffe 0x34010882508d2) (w 0x10c3ff83af0086 0x10c0df820f801a 0x6fc2da880c837f 0x2094107881d0b0e))) (q (q (w 0x6fe021800d0042 0x83e25f84ad0831 0x10c0df85ff1041 0x3405587fe8423) (w 0x203402185fd103a 0x10c0df88210422 0x3407f8808837f 0x173405087888423)) (q (w 0x3c1d882270852 0xd942d681ef06e6 0x1342b68c5105ea 0x133c0d4800d0ade) (w 0x124c32842138736 0x145410942158c3e 0x30943ba4213837e 0x11a41a68213042f)))) (q (q (q (w 0x584522421381fe 0xcf4021800d03fe 0x16744688086843f 0x886006856d18a2) (w 0x169c06086930e41 0x201c021820e8453 0x133c109821f001a 0x83e2ff84690352)) (q (w 0x1ad4602870b08d5 0x2912116c3570c5a 0x6a42678213041e 0x461368010841f) (w 0x37ba117c62906b1 0x1ac41c486751542 0xbe2119ce3f0d6a 0xc1c6bb82c90452))) (q (q (w 0x7241194229853a 0x95c1ae41c7838e 0x4242fa82330afe 0x8a40e382cd058e) (w 0x12fc256822f06ae 0x3451e80d30aa6 0x34c26781a9013e 0xa4c00841c7801a)) (q (w 0x6ec162885d0eb2 0x16042008c5a8023 0x8ca0ddc5ed103e 0xe244298093020a) (w 0x72619b833b1c7e 0x72418a83e30c5d 0x6a425f84ad0376 0xcec00680d3099e)))))) (q (q (q (q (q (w 0x4cc0e38011013e 0x34c26781a9027a 0x312008c00d0042 0x340698011089a) (w 0x43c26781a908d2 0x4610985ff041e 0x441f7821f00f9 0x11a40d484cf0426)) (q (w 0x309411e40118bfe 0x17dc5de820b1012 0x256416688b70406 0x342a983490b76) (w 0x70c19e84690086 0x27e07a801a80fb 0x22207ac6090111 0x1f40218609184a))) (q (q (w 0x34c1cd83c680fb 0x2260068021069a 0x1f404480751081 0x29ea03ac5ff08d2) (w 0x342a981ff0306 0x6fc0088075067a 0xd7413e8bde80fb 0x344038089867a)) (q (w 0x17fc008807500fa 0xc1c66e407d837e 0x35465c820303f6 0x4a40938093154a) (w 0x34c0c1c07712da 0x4403a800d0aa6 0x1f4087807d037e 0x6640a240118bfe)))) (q (q (q (w 0x6a4267821e80eb 0x1f1c5ca80850306 0x154c01085b700ea 0x1d600881bf001a) (w 0x225c10889730db5 0x1f600687c7028a 0x89c01981d50005 0x16b40f7837f019a)) (q (w 0x79c61581f918a2 0x20544e180ab1066 0x6a4267809d100e 0x4403a807d001a) (w 0x17144fa4003837e 0x10d45cb84a7187e 0xe14419875509ea 0x4344b98071133e))) (q (q (w 0x205424589c31a36 0x25cc3fe4033900e 0x2260068089019b 0x30746c783d10779) (w 0xfe41c6899f0a02 0x22440886db1a36 0x186400180330bfa 0x4403a807d001a)) (q (w 0x379c0e74003837e 0x10e430182fe80fb 0x201c40a8841021a 0x2102044c00d013a) (w 0x1f2087c815030a 0x2f643b7851b009a 0x22244c289730db6 0x43c2fe858f0cca))))) (q (q (q (q (w 0x4403a80030112 0x8b2001c1bf001a 0x862008c4bf1552 0x13625f84ad10e6) (w 0x1cc1408b2d0d1d 0x16603d805880e7 0x3fc3f386190441 0x1d600181a9099e)) (q (w 0x343ec839b08ad 0x1ee02180030fba 0x1f61dc84bf01f9 0x18641ab80a3108d) (w 0x26d42bd88f88113 0x1cc13e8b310876 0x2cb42568e3f10e6 0x32ac60240a380ee))) (q (q (w 0x22419c80a30c5a 0x93403b8b2d00fa 0x1f9c30c84690aa6 0x1f64021807500f6) (w 0xc54c8003001a 0x19e40e281b08087 0x12b417b40758d42 0x1d203dc729077a)) (q (w 0x19e203ac0e301aa 0xdbc1b3807b18c2 0x18640658a91163a 0x1d41e8807a80fb) (w 0x32c03dc07700fa 0x2742fe87e10c32 0x1f6c1cc87e70fca 0x1f642a9804316be)))) (q (q (q (w 0x1f92021c003001a 0x1fa4010807d8bf6 0xe00680030086 0x1b2434c80c11795) (w 0x1a3c1de829d060e 0x2764ad883e8087 0x1172051c1051a49 0x2052060c7c700a2)) (q (w 0x34c40340fd8862 0x2054010881881ff 0x43e3068002820b 0x6a400684cf18a1) (w 0x5ae00181f302d6 0x9ac2cd80750779 0x5ac2a980771216 0x11640b540759486))) (q (q (w 0x61600684128307 0x26e3e3809b0181 0x1f1c0a2807512cd 0x1ff4001860b1022) (w 0x1d6006810f020a 0x1a740768b090305 0x25b445f86b10d6a 0x4145108aa500ea)) (q (w 0x204400687fd0aa6 0x5ac001810f0c16 0x200a03ac0030c02 0x182c00685530242) (w 0x360b580750006 0x32c0b5855300f5 0x182c41984870c32 0x3403a80850006))))))))) (q (q (q (q (q (q (q (q (w 0x343038184801b 0xc30080750006 0x5a409a80348007 0x5cc08d809700f2) (w 0x28144418d82801b 0x4a4368854f169a 0x309405381cd02f6 0x298c118808f105a)) (q (w 0x1c1ae8359147a 0x1d3a03ac003067a 0x14ca03cc0030d12 0x1e42ae8abf150e) (w 0x2b0c55981cd0aee 0x8c40bd862118ee 0x23541ac8a631146 0xc1b2833d000e))) (q (q (w 0x3cc0f2815502e6 0xc311813d09da 0x360c3638ca880f3 0x153c1a983e9140a) (w 0x734612876d02f6 0xb9c51e8a631146 0xcf400384f311aa 0x1d431180790006)) (q (w 0xcfc5d187b880eb 0x1a8c139811706ba 0x186441888bf19da 0x5cc344874480f3) (w 0x3cc0f2815506ca 0x38203dc00309da 0x17b42ae855f06e2 0xb9c54b8eb714fe)))) (q (q (q (w 0x1a7c25d835d06b2 0x153c54c40978e4e 0x1ee475b835f166a 0x1d8c0098097067e) (w 0x1f7c03c87e700f6 0x4e001800700ea 0x19fc33c80250d8d 0x11143778ca90d72)) (q (w 0x732012c003000e 0x1a8c0128d830a9e 0x8c40bd8621140a 0x28f453188a30212) (w 0xd7460d803d06b2 0x1f6419e81ff004b 0x1c0098801100e 0x23c01240138006))) (q (q (w 0x4c3ed880f067a 0x552009c003000e 0x2be407a402589da 0x4a40bf80270052) (w 0x208c0f58c1b014e 0xd641188a63147a 0xcf401e810906ba 0xa600187ff1036)) (q (w 0xdc4094802715f1 0x2b742a78f0d014e 0x27e435a84050cea 0x42401488bf133e) (w 0xd6401e8a630462 0x206c19e8a3d06ba 0x3cc01240278006 0x3411d40258006))))) (q (q (q (q (w 0x2032014c133014a 0x4c3ee8821004e 0x77c0cf801a8027 0x2bc061801a804f) (w 0x1d60d38066807b 0x1834009407b8186 0x75c08c8026811f 0x7dc22a82d703a2)) (q (w 0x1e440b402783e6 0x7cc03d811d004e 0x23c3fe880f000e 0x246a047c0030026) (w 0x23c05f40979846 0x9b401a40138026 0x34843be8aa6811f 0x2043708b4a815f))) (q (q (w 0x101428287090e26 0x8541758881177e 0x2fe1b6833d094a 0xd2065c4b31af5) (w 0x1f8446b81db096e 0x1e43a282a50fce 0x4cc48e86890b36 0x290c3ef820d0ec6)) (q (w 0x1e600180070072 0x31dc561857b146d 0x5ec593812901d2 0xb9c0498a63014e) (w 0xcf451e88d506b2 0x502049c36d184a 0x24c3cd8181017e 0x2bc3b5882301e6)))) (q (q (q (w 0xcf42478c2506da 0x111c03c881b0fba 0x6a03cc0030026 0x1e205fc1d901f2) (w 0x6bc3e340798c1a 0x2034003803881db 0xe600180790026 0x2fc22a811d0221)) (q (w 0x3b40f981f701f2 0x1c10681f30ed2 0x203c40680390fb6 0xc009844700f2) (w 0x30c0d380908027 0x27a01cc1df0036 0x23bc6a2407981de 0x17fc009409186ea))) (q (q (w 0xd6418080b8813f 0x2fe052833d03e2 0xcf405f8c0d0ff9 0xc009880f0276) (w 0x2fe009809f159a 0x1da41a784bd12f1 0x4c05f809f0276 0xc3c0718e88817f)) (q (w 0x4c2ff880c8187 0x2945804013817e 0x27c003880c817f 0x22c4009c0030026) (w 0x7cc0e88c4e813f 0x3be0f9867081db 0x3d60f981d71b95 0x11a409580ef063d)))))) (q (q (q (q (q (w 0x11a4013845c81df 0x7cc03d88af0026 0x1f94009846908ba 0x4c04f80ef107e) (w 0x27c06b801281df 0x39d44c940d781de 0x2c8420d87450526 0x180465e87df0a62)) (q (w 0x4c27e83bb199e 0x3be06b809f0006 0x2fa07cc6010fb1 0x4a05fc00300f6) (w 0x2f42087c0ef1342 0x44c30882890fa2 0x188c0f880bf0336 0x2fe00180a50776))) (q (q (w 0x13f405f860114c1 0x43c07780d70026 0x18041b087d8817f 0x43c05f801301df) (w 0x6340b640bf81ae 0x32bc1bc84730af6 0x153c27e843f1146 0x4fc37686ea81af)) (q (w 0x19ba087ccb7090e 0x35c0598add00de 0x43c037c61f195e 0x2b143cb8c6b196e) (w 0x20b45108d11052a 0x1ac2059c00309fa 0x1ac206bc33f0672 0x35c1d28af11442)))) (q (q (q (w 0x74a06bcb75074a 0xac06b8773091a 0x22c400984690166 0x4fa059c0bf0026) (w 0x28843cb8cb700de 0x534688829518d6 0x1f1c55c8ac50e7a 0x13f423484870166)) (q (w 0x1be0018013017e 0xc841f9896d036d 0x2fc00984fd0c32 0x6d2037c06f0167) (w 0x35c3b1410f8226 0x333c32f81ad0c02 0x1bc05f8013013e 0x25cc3ec409f8166))) (q (q (w 0x11a402886db0c02 0x268407740b38c1e 0x2fc00980b30026 0x1f92037c09f00de) (w 0x23cc416409f8256 0x2072059c0031056 0x12441085fd15be 0x2084740806f0026)) (q (w 0x12603780130092 0x2f5c6958781030d 0x206c05fc10d067a 0x35e001801300de) (w 0x1a3c30582a31039 0x25e411c84c50962 0x3b40cd876b062e 0x33b40f9807b1c56))))) (q (q (q (q (w 0x12445f881b0c32 0x3be001801300de 0x1a042fc843f0ff1 0x44633a81470326) (w 0x41c22080bd0245 0x34442a782a30222 0x33b451086b10d6a 0x1bc45f881b0c32)) (q (w 0x25da05ec0030026 0x1ac0944111820e 0x1bb433a806b824a 0x1ac405e8c030222) (w 0x3bc5108d110d6a 0x33b406b87dd117e 0x12430c84471036 0x126001801300de))) (q (q (w 0x1243ff80d7090d 0xfd205ec06f0026 0x26cc03780130092 0x4e03780bd0fba) (w 0x149c6d482430ed9 0x2a443040498006 0x37c02281291836 0x337c01f88010092)) (q (w 0x203c009833d147a 0x30943b6403f8006 0x1f7c306880e808b 0xc416803f0093) (w 0x7c44b987de807f 0x17f46f2882703d2 0xfc23480b31572 0xfe0018013105a)))) (q (q (q (w 0xc00980ad0089 0x10140088088808b 0xcf44cf8bbf049a 0xfc00986190a4e) (w 0xc40780451002 0x11619e8c0a8023 0x1140268aa915b9 0xcf41ab80110a4e)) (q (w 0x4c5df899f080a 0x1db2008c03f0c32 0x4440080ad12c2 0xfc009880f067a) (w 0xc02440118006 0xa7456e40118022 0x2f2c281825d0af6 0x34b45df8357059a))) (q (q (w 0x186419e810d133e 0x20a024c03f0022 0x13601f88bf062e 0x66c59b81c101d9) (w 0x8e4026406f80f6 0x1ba026c03f062e 0x20e00187df033a 0x1b41c382a101cd)) (q (w 0x294041896d02de 0x124026876d09c2 0x4c04288010a4e 0x46001803f0022) (w 0xfe0f883bb0c2d 0x4441580490745 0x2b2c18e40118006 0x139c121404985be))))))) (q (q (q (q (q (q (w 0x12460d8774809b 0xb0419e8013015a 0x202402687668093 0x164006801a8107) (w 0x306c0498082801b 0x12600980110092 0x20e0098c250105 0x4c0568269042d)) (q (w 0x2a4c10a8af48113 0x29941b680e90102 0x22404181a300ee 0x4400985270092) (w 0x38c0804049867a 0x10c1028b81042a 0x149c4b080450efa 0x27e442384050026))) (q (q (w 0x4451e861906ae 0xb0c4ea4045867a 0x126408185f90902 0x93407280431716) (w 0x13d4293854f0de6 0xd5c4fc8847080a 0x120c008833d0c32 0x10e009804503fe)) (q (w 0x10c29a860913f9 0x4c02281ff015a 0x10e0248623067a 0x1d8a041c2690fb1) (w 0x20c026836d032a 0x10c00984270c1a 0x35418c40898022 0x109c30680828127)))) (q (q (q (w 0x242c1b680928107 0x20c049caa500ee 0x10c00880130112 0x131425880728107) (w 0x25e411c88bf022e 0x2b412289fb135a 0x33b431180130fb2 0x1ce30680110c32)) (q (w 0x2bc69081431cc9 0x33b40098527123a 0x1834001877d0c32 0x20c00880730113) (w 0x32404b40738086 0x4b4068897903fa 0x44858b2d062e 0x22fc51086b700ee))) (q (q (w 0x224008861919da 0x20c021801100e6 0x139c0d580dc8087 0x57c00940738cc6) (w 0xdc409740838086 0xc0435a8675010e 0x85455181091552 0x93407284191716)) (q (w 0x29442380130a4e 0x1143fe8c250ed2 0x186419e8357147a 0x2fec10240458022) (w 0x1160228619067a 0x4a041c0430106 0x3c6c3fe4089837a 0x2e40c480cf1382))))) (q (q (q (q (w 0x29a04bc1f300aa 0x48c0938b3501a2 0x3b440881030a9e 0xd7c12887690c16) (w 0x25c180811901e6 0x4c40b86630fb6 0x25e00880430106 0x287c30583911021)) (q (w 0x49c3b480db01a2 0x25c03b80891216 0x20c3ed8011102e 0x12c44bc40898086) (w 0x1ff40378769069e 0x204407282711a42 0x33b445f81f30c16 0x24440fe40978c32))) (q (q (w 0xc5c425804b0632 0x49c35a80db01a2 0x1dc510890b0002 0x22fc67680971922) (w 0x1f6c00880890c32 0x2bba000c0430106 0x402480438bfe 0x12406388148093)) (q (w 0x40098527013a 0x3c09b81588093 0x171c2e280fb044e 0x2fa4127808b0bca) (w 0xa4c21a84d900ae 0x582025c00302f2 0x15e19e80130a4e 0x25e418a80e114ad)))) (q (q (q (w 0x38c65c869f00ae 0x42440388a90252 0x4cc28a800c80af 0x1d5402b885c801b) (w 0x16c00980ad001a 0xcf402480110002 0x18646768bde801b 0xc43b94057900e)) (q (w 0x3402b80ad0063 0x400880490026 0x3600080430bfe 0x18043ed80450091) (w 0x60068001102a 0x15ec10e84d90b69 0xcf465882cd1a5a 0x36234812b021a))) (q (q (w 0x10e00880bf0001 0x34e4737896f065d 0x21429380e5049a 0x186467680010026) (w 0xc040aa40458022 0x13841c3804500da 0x4c09e80a502ea 0x4430c8ced0002)) (q (w 0x42c03140458006 0x1ee408b80691096 0x1d8c4b089ad0672 0x44000861919da) (w 0x1141cc40498086 0x11a400680430092 0xa1202bc1f30002 0x1ad435d884b00d2)))))) (q (q (q (q (q (w 0xd7c19c8b350d5a 0x16e008800106b2 0x16c36c82d30251 0x7b41c8854f0582) (w 0x1ca02dc0110002 0x1f1c33180f3112a 0x16c0b1817500de 0x11a4006860b043a)) (q (w 0x17e2006c0010026 0x1ac421f8295028e 0x12202dc68f1966 0xa8c02d4045808a) (w 0x1262a780e5049a 0x1864676805b8086 0x18e0088001117e 0x1bc03189fd00d9))) (q (q (w 0x33b431180450c16 0x3400880010c32 0x22fc02488a4808b 0x33b402283990c16) (w 0x11a400686190086 0x3602b80110002 0xc0f9815d0fc9 0xcf41038000808b)) (q (w 0xb3470889f88093 0x12441984d91a56 0x20fc024c33d021a 0x4c0008469008a) (w 0x11600681f30fca 0x15e19e810d0a7d 0x1f9403d88af004d 0x149c04e845d02ba)))) (q (q (q (w 0x9e00184690026 0x400680450092 0x2e405287728093 0x692031c301062e) (w 0xf400d811313e6 0x3d200dc07b0072 0x1bc457801b0ea6 0x1243f2807b00c6)) (q (w 0x3402280270c46 0x1e405c401b8002 0x1d4457403981ea 0xe403c80fb01da) (w 0x14c02a403981ea 0x1f9401c84550342 0x6c40389c30092 0x40068045004e))) (q (q (w 0x54c045805e801b 0x6e0bb84e1166e 0xc1436c8beb03e9 0xbc00d822b025a) (w 0x9dc1418757086a 0xd64173835d0602 0x15d40158d1108d2 0x3184786817c8037)) (q (w 0x153c042813d1216 0x4b45d887b8804f 0x6c013822b074a 0x288468884690026) (w 0x2b1200dc0010022 0x4942048c0308e2 0x49c6b3810702fe 0x21409e890b00ee))))) (q (q (q (q (w 0x445108d110582 0x44433a40278002 0xbe0968bcd1d6e 0x11a400d80270456) (w 0x6e0008a211a22 0x1f1c0de802f0ff5 0x4c6888a210036 0x19b200dc00108d2)) (q (w 0x2b7439685a3032e 0x17d414e88bd0b7e 0xb341ff804f04ba 0x2f5c61c8bcb1dbe) (w 0xb4419e8a3d1a5a 0x11a400d812b021a 0x16a00dc0010022 0x9e00880010c32))) (q (q (w 0x344418b812d1799 0x444035866e805f 0x9c68886b11806 0x10c51088bf005e) (w 0x21400d861919da 0x6e0008011001a 0x80404382490369 0x9e00180a502b6)) (q (w 0x1dfa017c00302b9 0x88c04c8b3907ca 0x1c43aa84350336 0xc0ba84e1014a) (w 0xbc41f80310066 0x3423480130f36 0x400d87e5021a 0xc0878066805f)))) (q (q (q (w 0x31e43058bf08063 0x10d40bb828b005a 0x1c52016c003037a 0x476687b91096) (w 0xb43aa8bbd1ace 0x4540ee81bd0ee6 0x4c00084690cc6 0x6c03b8011005e)) (q (w 0x10d40a5402d801a 0x3ec1a589990eaa 0x5d427080270602 0x22ec4b040278ee6) (w 0x20fc30c8ced004e 0x340008011005a 0x9e017801b0026 0x19d2016c847090d))) (q (q (w 0xbe0858107154a 0x49c09180651971 0x186467687b9005e 0xbe0088001090e) (w 0x122c21a8aad0a89 0x2ef4016875509ea 0x121c4e18175005e 0x3400d8027100e)) (q (w 0x423480110026 0x59c0ae82dc801b 0x18040f884690a4e 0x277c3ec401b8006) (w 0x239a013c601197a 0x267c65e87d90716 0x1b6a016c6010002 0xbe00087d900ae)))))))) (q (q (q (q (q (w 0xbd400a85d50a91 0x3ac4ef876f02ea 0x19942fe8011021a 0x5600084390026) (w 0x1bac08586a71969 0x5465e80270716 0x140c280802f07fa 0x1224307802d09ea)) (q (w 0x18643328601007e 0x4c000800d0036 0x5745af40158022 0x3abc36d401b8006) (w 0x1d42013c0110002 0x4344b98071016a 0x6400986650bfa 0x199400081b305ba))) (q (q (w 0x6600a8013001a 0x2b9a00dc01b05b9 0x30742808d1b07fa 0x4401383f9133e) (w 0x6c30c80150c1e 0x4234800d0032 0x247458e40118026 0x6400887d90fc2)) (q (w 0x5400685fd0002 0x180400640018006 0xdb40ca40018002 0x86c41d801e801b) (w 0x233c01a84410e9e 0x1db4030867702fa 0x29a40938a9f128e 0x111c06c8b870246)))) (q (q (q (w 0x234086882f0042 0x23428380010006 0x181405980010006 0xc41587df105e) (w 0x62c4c440118002 0x4223813d004a 0xd7c1e483588027 0x4c06282091d6e)) (q (w 0x18142a781ed0722 0x35c462240138002 0x26ec0678eb91d12 0x63c26f8c7b1a5e) (w 0xc00086050026 0x3c28f81ca8027 0x195c0a48495008e 0x4c40c800f8082))) (q (q (w 0x41a680010612 0x560dc85068027 0x440098469013e 0x28fc41e40138002) (w 0x1340c740198196 0x3449080c50032 0x121c3f4884310b6 0x4c07f809b0042)) (q (w 0xc00080110a9e 0x3402e8840801b 0x3c22e40138002 0x210441f801308d2) (w 0x1f52006c001001a 0x55a009c4b501e2 0x5cc014851d0a42 0x181409987590526))))) (q (q (q (q (w 0x2c04740198002 0x2064246874b119e 0x4c07f818b0032 0x149c1c880d9018a) (w 0xc0008011001a 0x409e81388027 0x78c1e489608033 0x248441e401b935a)) (q (w 0x6407f836d1a42 0x63c5a2801b018a 0x442a783090026 0x52009c001001a) (w 0x4400683830002 0x2c7a006c0010026 0x2d14460401189f6 0x153c58f801109ee))) (q (q (w 0x404a40118002 0x430388428027 0x3430680130056 0x1ddc0eb80168027) (w 0x19c06780a5007a 0x422381f3006e 0x4e00680130c0e 0x3fc01080850665)) (q (w 0x4e000800d0026 0x40098b8f0019 0x340c88836801b 0x400240138002) (w 0x11943bc8380800b 0x1384025826d0262 0x3441b8777014a 0xc41280ff0056)))) (q (q (q (w 0x1a4416a40158002 0x26b454f894701a2 0x5e086831710b2 0x5c3bb80590029) (w 0x21743ac8005104a 0x3fc015810d1086 0x1fa44178013010a 0x8a009c0030002)) (q (w 0x4009800d0c06 0x1405b881c802b 0x84302821d0ede 0x54009800d0c06) (w 0xe9c0f08e60800b 0xb2c2fa85f7171a 0x19dc4258cbf0d3e 0x49c534894701a2))) (q (q (w 0x3408680050246 0x160018013002a 0x14009800d1de9 0x210400689a8800b) (w 0x2da2002c001000a 0x160008005001a 0x4341c581510661 0x7c41dd85ff1032)) (w 0x1fa400285fd106e 0x142fd8001006e 0x1b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,127),(1,229),(2,2031656),(3,125350835830825),(5,125358822826131),(6,12214501416),(7,17114833109),(8,4612149944720854540317),(16,17114497145),(21,139102516093015),(24,101165002948649),(27,139649050722388),(29,2751774737),(40,136903559970901),(51,12349374612),(56,2751643665),(62,140199947337782),(63,101166680875141),(64,55531042119757),(66,8120885333),(72,454910294360227845),(73,454910847069110313),(81,46732935323656),(82,14295474325),(85,56630687998007),(88,1153058408905744544),(91,140202833780893),(92,12617973908),(96,963886876812312661),(97,1787975785001402385),(98,85770363387932),(102,7896161283299177062441),(105,116556689252436),(116,454910296910757896),(123,8043753310768690602117),(124,136903425425462),(126,117655798071382),(127,136353669955668),(130,1117010369560166486),(149,963870384137904182),(156,1013427022603141148),(178,986407079945412756),(199,123153758814294),(214,140754468642973),(222,16980385949),(231,140199410892957),(274,140202765713494),(300,3691323421),(314,77078171598925146136748177),(328,1143983582907146327),(372,6510272591),(388,100064014549046),(449,4649142513159855857718),(473,9298194941127789568041),(486,311992023466450105863003275334),(487,53332153114692),(542,1117010369560313872),(557,1026938368556703785),(571,17114325164),(716,126452293746742),(797,1823988087198367748),(872,6510190600),(877,116556286443604),(885,217709342736460),(970,1116992771199787049),(973,136351858475049),(992,8486529149602854527017),(1072,222105040134173),(1091,139654687866966),(1109,30239321391111),(1161,1117010369560412188),(1200,8389115933),(1209,56630687752233),(1218,9371981886633818906665),(1236,140204376522854),(1330,55531042111529),(1438,8486511197877111808041),(1442,68726255534157),(1471,309515538408406657989771452457),(1480,120960776315013),(1585,139650258681976),(1590,1144000075715485717),(1611,139650258681958),(1640,136901412503606),(1680,68726255476821),(1681,55531042029609),(1701,29319956398883714076131332),(1710,1153061708313141311),(1731,563005484597682205),(1736,29017540436006924852527112),(1746,125352782102582),(1925,5838921769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2753263 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x20dc2ff80ab1031 0x33442fd80010bfa 0x1804002800d0002 0x3c2c0034005800a) (w 0x43f48825001b 0x325a009c003000a 0xac42180158706 0x400382c1105e)) (q (w 0x46318003000a 0x4e00088250026 0x1200bc6570359 0x53c0b840198062) (w 0x11dc0e780b90142 0x3dc03f811f0a46 0x59400c80091722 0x26001800b014a))) (q (q (w 0x1c3688d4b0a59 0x1dc09381290176 0x63a005c003000a 0x129400587dd021a) (w 0x33c00c801d1722 0x12343cd8129024e 0x403b860f0c0a 0x1e6c004400b800a)) (q (w 0x12004c005091a 0xf32006c003001a 0x153c1c582e9168a 0xecc00687df0fc2) (w 0x1c23480090bfa 0xc0008005002e 0x20744b982248013 0x243ee88210bfa)))) (q (q (q (w 0x2600280130016 0xc0028795000d 0x1d8c00887e0802f 0x17f41d9800d0fbe) (w 0x140018007002e 0x17f42ff8b3c801b 0x3c00687dd1042 0x14009800b0012)) (q (w 0x2430380128013 0x144b980068013 0x406986db0006 0x2407f87ff01f2) (w 0x96400240098002 0x1ddc05280668017 0x1fa4307879b0016 0x221a005c0050002))) (q (q (w 0x2c42085fd130a 0x2e00080050fd2 0x183440c80150521 0xc00082c1105e) (w 0x202c01b800b18c6 0x96409c400b8002 0x3600080050fb6 0x2582007cf0b0009)) (q (w 0x1f843b185c31aba 0x1f7c0958383016e 0x1974302800d001e 0x1d2a006c0030002) (w 0x70c05881770076 0x197440a87db01fa 0x26a2007c0050c0a 0x1f400289730bf6))))) (q (q (q (q (w 0x332006c00d001e 0x34c36d87d90c0a 0x14004800b001a 0x181c00540098002) (w 0x1c0c740098012 0x1e00280030002 0x1a005c4470011 0x40048841010a)) (q (w 0xdb40748d90801b 0x18ec430400f8012 0x31404881231156 0x14417808518da) (w 0x4600180010012 0x348400780c30dd5 0x20429381bd1086 0x1dc07480a314ca))) (q (q (w 0x4004882f06da 0xc240088003000a 0x4420800d010a 0xb04049400d8012) (w 0x20bc4208085001a 0xc0008009000a 0xdb41e78006801b 0x3401088211056)) (q (w 0x1e001800b0012 0x10f2007c6050019 0x434038851b04ea 0x1f940078105000e) (w 0x14005800d0042 0x1e00686070002 0x3040038d871225 0x84415800f020a)))) (q (q (w 0x40058009001a 0x2e2ff80078006 0xc004800508b6 0x1c2fe87c0801b) (w 0x3e0028003001a 0x10e4028836d16fd 0x34003800f0016 0x3694005c009000a)) (q (w 0x348a001c0010006 0x1400680030716 0x17f400585990012 0x1000e) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h28 h32 h33 h36 h44 h52 h53 h56 h58 h59 h64 h79 h100 h120 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753263 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4116,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1026,(R u37 Z1970 37),(R u123 (R u121 Z3029 121) 123)⟩,⟨(R (R Z193 u76 76) u100 100),(R u32 Z1196 32),(R Z2218 u105 105),Z3412⟩,⟨(R Z509 u76 76),Z1500,Z2394,Z3703⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1761 u100 100),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3985⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4138,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1064 85),(R u36 Z2022 36),(R u57 Z3118 57)⟩,⟨(R u79 Z346 79),Z1256,(R u101 Z2317 101),Z3496⟩,⟨(R u12 Z567 12),Z1525,(R u79 Z2426 79),Z3810⟩,⟨Z920,(R Z1814 u100 100),Z2771,Z4013⟩⟩,⟨⟨⟨Z87,Z4166,Z87,Z87⟩,(R u85 Z1104 85),(R u57 Z2080 57),(R Z3210 u122 122)⟩,⟨(R u1 Z417 1),Z1341,Z2347,Z3551⟩,⟨Z690,Z1566,Z2478,Z3900⟩,⟨Z944,(R u101 Z1890 101),(R (R Z2830 u53 53) u56 56),Z4034⟩⟩,⟨⟨Z141,(R u21 Z1144 21),(R (R Z2166 u105 105) u122 122),Z3302⟩,⟨(R u12 Z473 12),(R (R Z1441 u76 76) u96 96),Z2368,Z3647⟩,⟨(R u79 Z753 79),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3944⟩,⟨Z982,(R Z1931 u166 166),(R u120 Z2906 120),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4122,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1036,(R Z1983 u167 167),(R u123 (R u121 Z3039 121) 123)⟩,⟨Z285,(R u120 Z1215 120),Z2261,Z3422⟩,⟨(R u12 Z520 12),Z1507,(R Z2408 u15 15),Z3746⟩,⟨Z883,(R u36 Z1771 36),Z2677,Z3995⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4143,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1073 85),(R u120 Z2045 120),Z3168⟩,⟨(R (R Z379 u16 16) u136 136),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2332,Z3505⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),Z1543,Z2437,Z3817⟩,⟨Z924,(R u36 Z1825 36),(R (R Z2777 u53 53) u56 56),Z4017⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1108 85),Z2122,Z3227⟩,⟨(R u65 Z434 65),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2352,Z3601⟩,⟨Z700,(R u79 Z1595 79),Z2485,Z3907⟩,⟨Z956,(R u101 Z1895 101),(R u120 Z2840 120),Z4041⟩⟩,⟨⟨(R u12 Z152 12),(R u85 Z1159 85),Z2170,Z3317⟩,⟨Z478,Z1447,Z2372,Z3663⟩,⟨(R u79 Z772 79),(R u36 Z1724 36),Z2586,Z3951⟩,⟨Z989,(R u101 Z1936 101),(R u120 Z2910 120),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4126,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1040,(R u101 Z1995 101),(R u123 Z3084 123)⟩,⟨(R Z296 u69 69),(R u120 Z1224 120),Z2276,Z3430⟩,⟨Z532,(R u32 Z1513 32),Z2413,Z3753⟩,⟨Z898,Z1782,(R u120 Z2686 120),Z4000⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4149,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1078 21),Z2052,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z402,Z1325,Z2339,Z3521⟩,⟨(R u79 Z645 79),(R Z1547 u96 96),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3823⟩,⟨Z929,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u120 Z2793 120),Z4024⟩⟩,⟨⟨(R u65 Z116 65),Z1129,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z460 12),(R u123 Z1374 123),Z2356,Z3613⟩,⟨Z709,(R Z1601 u96 96),(R (R Z2511 u33 33) u53 53),Z3911⟩,⟨Z967,(R u101 (R Z1904 u69 69) 101),(R u120 Z2887 120),Z4047⟩⟩,⟨⟨(R u12 Z158 12),(R u85 Z1170 85),Z2188,Z3322⟩,⟨Z492,(R u21 Z1458 21),Z2378,Z3670⟩,⟨(R u79 Z776 79),(R u36 Z1728 36),(R (R Z2592 u113 113) u122 122),Z3956⟩,⟨Z1001,(R u101 Z1940 101),(R u57 Z2925 57),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4132,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1050 21),Z2009,(R u57 Z3106 57)⟩,⟨(R u79 Z334 79),(R u57 Z1242 57),(R u37 Z2287 37),Z3449⟩,⟨(R u79 Z555 79),Z1517,(R u79 Z2417 79),Z3757⟩,⟨Z903,Z1809,(R u101 (R u85 Z2736 85) 101),Z4004⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4157,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1082 21),(R u57 Z2067 57),(R (R Z3205 u122 122) u125 125)⟩,⟨Z406,(R (R Z1337 u89 89) u122 122),Z2343,Z3545⟩,⟨(R u79 Z656 79),(R u32 Z1557 32),Z2472,Z3866⟩,⟨Z934,(R u37 Z1875 37),Z2806,Z4029⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1140 21),Z2154,Z3293⟩,⟨Z469,Z1422,Z2362,Z3641⟩,⟨Z720,(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z2551,Z3917⟩,⟨Z971,(R u37 Z1908 37),(R u120 Z2900 120),Z4054⟩⟩,⟨⟨Z173,(R u32 Z1187 32),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3327⟩,⟨Z504,(R Z1470 u157 157),Z2385,Z3694⟩,⟨Z818,Z1755,Z2610,Z3981⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1959 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4117,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1029,(R u37 Z1971 37),(R u123 (R u121 Z3036 121) 123)⟩,⟨Z247,(R u32 Z1199 32),Z2250,Z3415⟩,⟨Z512,(R u32 Z1501 32),Z2399,Z3706⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1762 u100 100),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3986⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4139,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1066 85),Z2026,Z3158⟩,⟨Z353,Z1288,(R (R Z2325 u105 105) u125 125),Z3498⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),Z1532,(R u79 Z2428 79),Z3811⟩,⟨Z921,(R Z1815 u100 100),Z2772,Z4014⟩⟩,⟨⟨⟨Z88,Z4167,Z88,Z88⟩,(R u85 Z1105 85),(R u57 Z2083 57),Z3211⟩,⟨(R u1 Z420 1),Z1355,Z2348,Z3555⟩,⟨(R (R Z692 u16 16) u142 142),Z1571,Z2482,Z3901⟩,⟨Z945,(R u101 Z1891 101),(R u120 Z2837 120),Z4037⟩⟩,⟨⟨(R u12 Z146 12),(R Z1154 u151 151),(R (R Z2167 u105 105) u122 122),(R u120 Z3304 120)⟩,⟨(R u12 Z474 12),(R (R Z1443 u76 76) u96 96),Z2369,Z3649⟩,⟨(R u79 Z758 79),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3945⟩,⟨Z984,(R u101 Z1932 101),(R u120 Z2907 120),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4123,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1037,(R u101 Z1985 101),(R u123 (R u121 Z3040 121) 123)⟩,⟨Z287,(R u120 Z1218 120),(R (R Z2273 u76 76) u100 100),Z3425⟩,⟨(R u12 Z521 12),Z1510,Z2409,Z3747⟩,⟨Z894,(R u36 Z1773 36),(R u120 Z2678 120),Z3996⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4145,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2046,Z3178⟩,⟨Z382,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2333,Z3506⟩,⟨(R (R Z639 u5 5) u15 15),Z1544,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3818⟩,⟨Z925,(R u36 Z1831 36),(R u120 Z2790 120),Z4018⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1109 85),Z2124,Z3231⟩,⟨(R u65 Z437 65),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2353,Z3602⟩,⟨Z705,(R u79 Z1596 79),Z2486,Z3908⟩,⟨Z957,(R u101 Z1896 101),(R u120 Z2841 120),Z4042⟩⟩,⟨⟨(R u12 Z155 12),(R u85 Z1167 85),Z2181,Z3318⟩,⟨Z479,(R u21 Z1449 21),Z2373,Z3665⟩,⟨(R u79 Z773 79),(R u36 Z1725 36),(R (R Z2588 u113 113) u122 122),Z3952⟩,⟨Z990,(R u101 Z1937 101),(R u120 Z2911 120),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4128,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1041,(R u101 Z1996 101),(R u123 Z3085 123)⟩,⟨(R Z298 u69 69),(R u120 Z1227 120),(R u37 Z2278 37),Z3441⟩,⟨(R Z538 u15 15),(R u32 Z1514 32),Z2414,Z3754⟩,⟨Z899,Z1785,Z2688,Z4001⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4151,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1079 21),(R u120 Z2053 120),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z403,Z1326,Z2340,Z3522⟩,⟨(R u79 Z647 79),(R Z1550 u96 96),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3824⟩,⟨Z930,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u120 Z2794 120),Z4025⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1130 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z462 12),(R u123 Z1377 123),Z2358,Z3632⟩,⟨Z715,(R u32 Z1608 32),Z2541,Z3913⟩,⟨Z968,Z1905,(R u120 Z2888 120),Z4048⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u85 Z1171 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3323⟩,⟨Z495,(R u21 Z1461 21),Z2381,Z3689⟩,⟨(R u79 Z805 79),Z1729,(R Z2593 u122 122),Z3958⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1941 101),(R u57 Z2926 57),Z4090⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4133,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R u21 (R Z1059 u5 5) 21) u53 53),Z2011,(R u57 Z3111 57)⟩,⟨(R u79 Z335 79),(R u57 Z1245 57),(R u37 Z2290 37),Z3488⟩,⟨(R u79 Z556 79),Z1518,(R u79 Z2418 79),Z3767⟩,⟨Z904,Z1811,(R u101 (R u85 Z2742 85) 101),Z4006⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4159,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1083 21),(R u57 Z2070 57),(R (R Z3206 u122 122) u125 125)⟩,⟨(R u1 Z408 1),(R (R Z1338 u89 89) u122 122),Z2344,Z3546⟩,⟨(R u79 Z660 79),(R u32 Z1558 32),Z2474,Z3868⟩,⟨Z936,(R u37 Z1879 37),Z2823,Z4031⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1141 21),Z2156,(R u120 Z3295 120)⟩,⟨(R u12 Z470 12),Z1424,Z2365,Z3642⟩,⟨Z723,(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),Z2560,Z3941⟩,⟨Z972,(R u37 Z1910 37),(R u120 Z2901 120),Z4055⟩⟩,⟨⟨Z179,(R u32 Z1190 32),(R u123 Z2204 123),Z3328⟩,⟨Z505,(R u85 Z1475 85),Z2387,Z3696⟩,⟨Z830,Z1756,Z2613,Z3982⟩,⟨Z1016,(R u37 Z1960 37),(R u123 (R u121 Z3026 121) 123),Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4119,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1030,(R u37 Z1972 37),(R u123 (R u121 Z3037 121) 123)⟩,⟨(R Z270 u5 5),(R Z1205 u56 56),Z2252,Z3417⟩,⟨(R u12 Z515 12),(R u32 Z1503 32),(R Z2404 u15 15),Z3742⟩,⟨(R u85 (R u65 Z862 65) 85),Z1765,(R Z2643 u113 113),Z3990⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4140,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1068 85),(R u36 Z2029 36),Z3166⟩,⟨Z372,Z1296,Z2329,Z3500⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1533,Z2429,Z3813⟩,⟨Z922,(R u36 Z1819 36),Z2773,Z4015⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1106 85),(R Z2086 u33 33),Z3225⟩,⟨(R u1 Z421 1),Z1358,Z2349,Z3557⟩,⟨(R (R Z694 u16 16) u142 142),(R Z1579 u15 15),Z2483,Z3902⟩,⟨Z946,(R u101 Z1892 101),(R u120 Z2838 120),Z4039⟩⟩,⟨⟨(R u12 Z149 12),(R u85 Z1157 85),(R (R Z2168 u105 105) u122 122),(R u120 Z3307 120)⟩,⟨(R u12 Z475 12),(R (R Z1445 u76 76) u96 96),Z2370,Z3651⟩,⟨(R u79 Z759 79),Z1712,Z2579,Z3948⟩,⟨Z985,(R u101 Z1933 101),(R u120 Z2908 120),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4124,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1038,(R u101 Z1986 101),(R u123 (R u121 Z3041 121) 123)⟩,⟨Z288,Z1220,(R (R Z2274 u76 76) u100 100),Z3427⟩,⟨(R u12 Z522 12),(R u32 Z1511 32),Z2411,Z3749⟩,⟨Z896,(R u36 Z1774 36),(R u120 Z2680 120),Z3997⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4146,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1076,(R u120 Z2047 120),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z400,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2335,Z3517⟩,⟨(R (R Z640 u5 5) u15 15),Z1545,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3820⟩,⟨Z926,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u120 Z2791 120),Z4021⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1111 85),Z2126,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R Z455 u89 89) u105 105),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2354,Z3608⟩,⟨Z706,(R u79 Z1598 79),Z2487,Z3909⟩,⟨Z959,(R u101 Z1898 101),(R u120 Z2842 120),Z4043⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u85 Z1168 85),Z2183,Z3319⟩,⟨Z484,(R u21 Z1452 21),Z2374,Z3666⟩,⟨(R u79 Z774 79),(R u36 Z1726 36),(R (R Z2589 u113 113) u122 122),Z3953⟩,⟨Z992,(R u101 Z1938 101),(R u57 Z2923 57),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4130,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1044 21),(R u101 Z1997 101),(R u123 Z3088 123)⟩,⟨(R (R Z326 u5 5) u15 15),(R Z1229 u96 96),(R u37 Z2281 37),Z3445⟩,⟨(R u79 Z550 79),(R u32 Z1515 32),(R u79 Z2415 79),Z3755⟩,⟨Z901,(R Z1791 u33 33),(R u120 Z2691 120),Z4002⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4152,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1080 21),(R u120 Z2057 120),Z3200⟩,⟨Z404,Z1331,Z2341,Z3524⟩,⟨(R u79 Z648 79),Z1553,Z2469,Z3825⟩,⟨Z932,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2797,Z4026⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1131 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3261 u125 125)⟩,⟨(R u12 Z463 12),(R u123 Z1387 123),Z2359,Z3635⟩,⟨Z718,(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),Z2547,Z3915⟩,⟨Z969,(R u37 Z1906 37),(R u120 Z2893 120),Z4049⟩⟩,⟨⟨(R u36 Z160 36),Z1180,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3325⟩,⟨Z502,(R u21 Z1462 21),Z2382,Z3690⟩,⟨(R u79 Z807 79),Z1732,Z2594,Z3959⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1957,(R u57 Z2927 57),Z4094⟩⟩⟩,⟨⟨⟨⟨Z35,Z4134,Z35,Z35⟩,(R u85 Z1060 85),(R u36 Z2016 36),(R u57 Z3112 57)⟩,⟨(R u79 Z343 79),(R u57 Z1248 57),(R Z2299 u173 173),Z3491⟩,⟨(R u79 Z557 79),Z1519,(R u79 Z2421 79),Z3773⟩,⟨Z906,(R Z1812 u100 100),Z2753,Z4008⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4161,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1085 21),(R u57 Z2074 57),(R (R Z3207 u122 122) u125 125)⟩,⟨(R u1 Z414 1),(R (R Z1339 u89 89) u122 122),Z2345,Z3547⟩,⟨Z671,(R u32 Z1560 32),Z2475,Z3896⟩,⟨Z941,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2824,Z4032⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1142 21),Z2158,(R u120 Z3298 120)⟩,⟨(R u12 Z471 12),Z1429,Z2366,Z3644⟩,⟨(R u79 Z751 79),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3942⟩,⟨Z979,(R u37 Z1911 37),(R u120 Z2903 120),Z4056⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u32 Z1193 32),Z2205,Z3375⟩,⟨(R Z506 u76 76),(R u85 Z1481 85),Z2388,Z3697⟩,⟨(R u21 (R u1 Z836 1) 21),Z1758,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3983⟩,⟨Z1020,(R u37 Z1961 37),(R u123 (R u121 Z3027 121) 123),Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4121,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z1033,(R u37 Z1974 37),(R u123 (R u121 Z3038 121) 123)⟩,⟨Z284,Z1214,Z2255,Z3418⟩,⟨(R u12 Z516 12),(R u32 Z1504 32),(R Z2406 u15 15),Z3743⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1770 36),(R u120 Z2674 120),Z3992⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4141,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1069 85),(R Z2035 u56 56),Z3167⟩,⟨(R (R Z375 u16 16) u136 136),Z1305,Z2330,Z3501⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),Z1536,Z2435,Z3816⟩,⟨Z923,(R u36 Z1822 36),(R (R Z2776 u53 53) u56 56),Z4016⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1107 85),Z2117,Z3226⟩,⟨(R Z429 u137 137),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2351,Z3560⟩,⟨(R (R Z697 u16 16) u142 142),(R u79 Z1591 79),Z2484,Z3905⟩,⟨Z954,(R u101 Z1894 101),(R u120 Z2839 120),Z4040⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u85 Z1158 85),(R Z2169 u122 122),(R Z3313 u96 96)⟩,⟨Z477,(R (R Z1446 u76 76) u96 96),Z2371,Z3661⟩,⟨(R u79 Z771 79),(R u36 Z1723 36),Z2583,Z3950⟩,⟨Z988,(R u101 Z1934 101),(R u120 Z2909 120),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4125,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1039,(R u101 Z1987 101),Z3052⟩,⟨Z291,(R u120 Z1221 120),(R (R Z2275 u76 76) u100 100),Z3428⟩,⟨Z528,(R u32 Z1512 32),(R u79 Z2412 79),Z3752⟩,⟨Z897,(R u36 Z1775 36),(R u120 Z2684 120),Z3998⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4147,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1077 21),(R u120 Z2051 120),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z401,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2336,Z3519⟩,⟨(R (R Z644 u5 5) u15 15),Z1546,(R (R (R Z2459 u16 16) u64 64) u176 176),Z3821⟩,⟨Z927,(R (R (R u36 Z1840 36) u44 44) u164 164),(R u120 Z2792 120),Z4023⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1112 85),Z2135,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z459,Z1372,Z2355,Z3610⟩,⟨Z707,(R u79 Z1599 79),(R u57 Z2490 57),Z3910⟩,⟨Z962,(R u101 Z1901 101),Z2858,Z4045⟩⟩,⟨⟨(R u36 Z157 36),(R u85 Z1169 85),Z2185,Z3321⟩,⟨Z491,(R u21 Z1456 21),Z2375,Z3668⟩,⟨(R u79 Z775 79),(R u36 Z1727 36),(R (R Z2591 u113 113) u122 122),Z3954⟩,⟨Z995,(R u101 Z1939 101),(R u57 Z2924 57),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4131,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1046 21),(R u101 Z1998 101),(R Z3104 u122 122)⟩,⟨(R u79 Z331 79),(R u57 Z1239 57),(R u37 Z2284 37),Z3446⟩,⟨(R u79 Z551 79),(R u32 Z1516 32),Z2416,Z3756⟩,⟨Z902,Z1808,(R Z2697 u100 100),Z4003⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4153,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1081 21),(R Z2059 u100 100),Z3204⟩,⟨Z405,(R (R Z1336 u89 89) u122 122),Z2342,Z3525⟩,⟨Z654,(R u32 Z1554 32),Z2470,Z3854⟩,⟨Z933,(R u37 Z1873 37),Z2804,Z4027⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1133 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u120 Z3292 120)⟩,⟨Z466,(R Z1388 u89 89),Z2361,Z3639⟩,⟨Z719,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2548,Z3916⟩,⟨Z970,(R u37 Z1907 37),(R u120 Z2896 120),Z4052⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1182,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3326⟩,⟨Z503,(R u21 Z1464 21),Z2383,Z3691⟩,⟨(R u79 Z812 79),(R Z1737 u33 33),Z2607,Z3960⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1958,(R u57 Z2928 57),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4136,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1061 85),Z2020,(R u57 Z3117 57)⟩,⟨(R u79 Z344 79),(R u57 Z1251 57),(R u101 Z2304 101),Z3495⟩,⟨(R Z562 u76 76),Z1520,(R u79 Z2424 79),Z3774⟩,⟨Z908,(R Z1813 u100 100),Z2770,Z4012⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4165,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1103 85),(R u57 Z2076 57),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u1 Z415 1),(R Z1340 u122 122),Z2346,Z3550⟩,⟨Z688,(R u32 Z1562 32),Z2476,Z3899⟩,⟨Z943,(R u101 Z1889 101),(R (R Z2829 u53 53) u56 56),Z4033⟩⟩,⟨⟨Z139,(R u21 Z1143 21),(R (R Z2164 u105 105) u122 122),(R u120 Z3301 120)⟩,⟨(R u12 Z472 12),Z1435,Z2367,Z3645⟩,⟨(R u79 Z752 79),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3943⟩,⟨Z980,(R u37 Z1913 37),(R u120 Z2904 120),Z4057⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z1194,(R u123 Z2206 123),Z3390⟩,⟨(R Z507 u76 76),(R (R Z1496 u89 89) u125 125),Z2390,Z3701⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1760 u100 100),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3984⟩,⟨Z1022,(R u37 Z1969 37),(R u123 (R u121 Z3028 121) 123),Z4115⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
