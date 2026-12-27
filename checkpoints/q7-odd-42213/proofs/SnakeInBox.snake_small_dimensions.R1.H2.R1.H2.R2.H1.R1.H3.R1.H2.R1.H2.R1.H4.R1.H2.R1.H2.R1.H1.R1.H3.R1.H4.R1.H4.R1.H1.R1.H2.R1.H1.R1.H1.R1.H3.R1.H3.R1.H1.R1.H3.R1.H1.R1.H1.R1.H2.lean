import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2720568 : Store4 := (node (node (node (node (node (lf 57349) (lf 8781505959783715618958) (lf 15101305037) (lf 3211559)) (node (lf 44533509529617) (lf 8254890043) (lf 59380406698020) (lf 83572547584016)) (node (lf 1548449) (lf 745551) (lf 132507192058063) (lf 1548449)) (node (lf 127005875364007) (lf 12470404365078758055954) (lf 68727732019293) (lf 127005875364007))) (node (node (lf 1351813) (lf 1080961229026328744) (lf 12913288357382577635406) (lf 3326257)) (node (lf 14295670931) (lf 12685058221) (lf 128108608413863) (lf 1474612)) (node (lf 10805780625) (lf 14027432077) (lf 62129789599792) (lf 10805780625)) (node (lf 128105521225897) (lf 6308946002) (lf 69827176546398) (lf 128105521225897))) (node (node (lf 1122313) (lf 4026966052) (lf 17114587343) (lf 3195211)) (node (lf 47832446984211) (lf 140200551833775) (lf 68727060930661) (lf 1753174)) (node (lf 10773348923201055662084) (lf 14966972615) (lf 679987) (lf 10773348923201055662084)) (node (lf 1417261) (lf 119311374647448) (lf 141304358904033) (lf 1417261))) (node (node (lf 92919001325701) (lf 9076653869361651925142) (lf 9445746397716005191888) (lf 3318163)) (node (lf 14429642887) (lf 125908377182341) (lf 139104127590573) (lf 138552827412566)) (node (lf 30239321546759) (lf 101553901350691461298487312) (lf 16577781975) (lf 30239321546759)) (node (lf 4228259887) (lf 68725987057749) (lf 3277079) (lf 4228259887)))) (node (node (node (lf 1106053) (lf 62125695688721) (lf 16980353237) (lf 3326247)) (node (lf 7674638247921714299016) (lf 16845873339) (lf 1062977070778040484) (lf 139647641436176)) (node (lf 855771900466610318) (lf 1794255) (lf 132507191861423) (lf 855771900466610318)) (node (lf 1384489) (lf 14430134419) (lf 68727664902204) (lf 1384489))) (node (node (lf 1543577607) (lf 3557187603) (lf 123710025162959) (lf 3309885)) (node (lf 12147957893) (lf 1564735) (lf 8781695141208057757862) (lf 131953475846196)) (node (lf 15100813465) (lf 15906611405) (lf 141303419347153) (lf 15100813465)) (node (lf 8560081976655523119240) (lf 119311441748119) (lf 141304358887615) (lf 8560081976655523119240))) (node (node (lf 2751537159) (lf 1499191) (lf 53332689952801) (lf 3342667)) (node (lf 10256777044238889312262) (lf 1613893) (lf 68726792429645) (lf 1966192)) (node (lf 125905692598437) (lf 16040714383) (lf 2023635) (lf 125905692598437)) (node (lf 4094009381) (lf 6376104027) (lf 141304157569248) (lf 4094009381))) (node (node (lf 13758505101) (lf 101717107974313) (lf 9445746397715736690848) (lf 3178861)) (node (lf 18143619768329) (lf 118211393151111) (lf 1135039063399170220) (lf 131956428636256)) (node (lf 56628540203047) (lf 132506252353741) (lf 8523849851) (lf 56628540203047)) (node (lf 7449468967) (lf 12839492374438441861196) (lf 3178785) (lf 7449468967)))) (node (node (node (lf 2483101701) (lf 11216124826914795126800) (lf 69825498701915) (lf 3260715)) (node (lf 5570224147) (lf 1548349) (lf 1892455) (lf 125354526933016)) (node (lf 999903581619536014) (lf 6241787981) (lf 1080995317645164718) (lf 999903581619536014)) (node (lf 26940786647049) (lf 50583239802948) (lf 1153060609606910140) (lf 26940786647049))) (node (node (lf 11208302727) (lf 12550840499) (lf 15101321423) (lf 3277119)) (node (lf 1745077) (lf 1432213954964701238) (lf 132506789404901) (lf 117659958689846)) (node (lf 24741763391493) (lf 7449747535) (lf 9445818464107209818288) (lf 24741763391493)) (node (lf 385069) (lf 9076770979996205891734) (lf 9445881521099734106334) (lf 385069))) (node (node (lf 22541666230281) (lf 34088551858214) (lf 53332622835744) (lf 3277139)) (node (lf 14429659287) (lf 6778691653) (lf 13429788191944442740780) (lf 123159530176596)) (node (lf 125906229502117) (lf 62128917192783) (lf 2056371) (lf 125906229502117)) (node (lf 12685025453) (lf 14967070931) (lf 3227907) (lf 12685025453))) (node (node (lf 9731956871) (lf 101717040857256) (lf 194620404039779) (lf 3342701)) (node (lf 2147688456) (lf 126457663250566) (lf 62129856897071) (lf 131956697071716)) (node (lf 10847144912193109417990) (lf 1080987069898670284) (lf 8523833403) (lf 10847144912193109417990)) (node (lf 11879702695) (lf 15101305051) (lf 3293473) (lf 11879702695)))) (node (node (node (lf 1122437) (lf 97318390276241) (lf 69825364451415) (lf 3211569)) (node (lf 12147957907) (lf 1423205656064114732) (lf 6913015846) (lf 98967321215016)) (node (lf 158336117121040) (lf 7315628109) (lf 62129856946257) (lf 158336117121040)) (node (lf 26391030824968) (lf 14295916741) (lf 2089087) (lf 26391030824968))) (node (node (lf 11208417415) (lf 33538661834789) (lf 17114587355) (lf 3227973)) (node (lf 47830433718291) (lf 12819325111) (lf 128108541542568) (lf 131953610063926)) (node (lf 55528088969221) (lf 495447641426616334) (lf 1007699) (lf 55528088969221)) (node (lf 1433773) (lf 119311441764505) (lf 9445881518900173848766) (lf 1433773))) (node (node (lf 84122371432583) (lf 101717107859607) (lf 141302345490593) (lf 3277149)) (node (lf 12282159251) (lf 55531042021381) (lf 139104396091597) (lf 138552693194836)) (node (lf 1368103) (lf 7584096337) (lf 1126035161941164210) (lf 1368103)) (node (lf 15906349229) (lf 53332555817045) (lf 3326211) (lf 15906349229))) (node (node (lf 13892722831) (lf 1531963) (lf 59930162520101) (lf 3342703)) (node (lf 1532059) (lf 655368) (lf 69826438291503) (lf 139653412798566)) (node (lf 100616656707719) (lf 5704933395) (lf 17114816731) (lf 100616656707719)) (node (lf 11745419407) (lf 123709890928845) (lf 3227941) (lf 11745419407))))) (node (node (node (node (lf 155653) (lf 1450033) (lf 16980386013) (lf 3227943)) (node (lf 2951695233922430500872) (lf 4228341787) (lf 55531914428452) (lf 1179664)) (node (lf 990895282853200012) (lf 181425459019852) (lf 132507192058031) (lf 990895282853200012)) (node (lf 127005875298439) (lf 14430150867) (lf 68727731888189) (lf 127005875298439))) (node (node (lf 1613957) (lf 1466419) (lf 123710025195735) (lf 3178813)) (node (lf 1253509) (lf 139100905971885) (lf 131407143297191) (lf 123157382692916)) (node (lf 15100813465) (lf 14832738501) (lf 62129655382064) (lf 15100813465)) (node (lf 128105521160329) (lf 51682885648406) (lf 69827176546366) (lf 128105521160329))) (node (node (lf 1140924423) (lf 12685090997) (lf 1843297) (lf 3244363)) (node (lf 47832446984199) (lf 17114325175) (lf 62129722662989) (lf 1835104)) (node (lf 10773348927599370608644) (lf 16040714439) (lf 67076786634802) (lf 10773348927599370608644)) (node (lf 3288703013) (lf 123159866687640) (lf 141304224686305) (lf 3288703013))) (node (node (lf 92919001391241) (lf 9076626847213796245654) (lf 8302034753247350751392) (lf 3228003)) (node (lf 14429905047) (lf 116561924366468) (lf 130307497500845) (lf 139652339056726)) (node (lf 56628540153895) (lf 132506252353743) (lf 16577781943) (lf 56628540153895)) (node (lf 7449485359) (lf 68725987057741) (lf 3326231) (lf 7449485359)))) (node (node (node (lf 1204357) (lf 62125695672361) (lf 16980353229) (lf 3162411)) (node (lf 7674638256168252850316) (lf 12819325083) (lf 1044961022799544484) (lf 100065759117336)) (node (lf 999887088542466190) (lf 14631420108) (lf 140203773452495) (lf 999887088542466190)) (node (lf 26940786663461) (lf 981902380739747986) (lf 68727664771132) (lf 26940786663461))) (node (node (lf 2617319431) (lf 3959873587) (lf 140202833862871) (lf 3326269)) (node (lf 14295441541) (lf 69823216705591) (lf 9076843046387410583718) (lf 139650057355316)) (node (lf 15100813457) (lf 8707854109071898083468) (lf 9445818464107210014928) (lf 15100813457)) (node (lf 8560118005452542083208) (lf 9076798002144061571270) (lf 140204578824415) (lf 8560118005452542083208))) (node (node (lf 1140924421) (lf 34638307680279) (lf 53332555735073) (lf 3178833)) (node (lf 10256777044238822162438) (lf 5704884293) (lf 68726792429613) (lf 2064508)) (node (lf 99517145063557) (lf 1712209) (lf 2023603) (lf 99517145063557)) (node (lf 7315234853) (lf 6376087635) (lf 3162371) (lf 7315234853))) (node (node (lf 112711552868493) (lf 101717107974297) (lf 9445746396616225063072) (lf 3195245)) (node (lf 2147688470) (lf 127007486173319) (lf 1957999) (lf 138553498501216)) (node (lf 56628540137479) (lf 123709085556881) (lf 8389615707) (lf 56628540137479)) (node (lf 4228243471) (lf 12839492372788973043788) (lf 3211553) (lf 4228243471)))) (node (node (node (lf 4630585349) (lf 97318524493969) (lf 53332690001999) (lf 3309867)) (node (lf 369322658980085779) (lf 68723570860085) (lf 61029808365607) (lf 131951596797976)) (node (lf 1318945) (lf 7315529805) (lf 1144046262788145326) (lf 1318945)) (node (lf 26391030841380) (lf 6174711890) (lf 1153060609606779068) (lf 26391030841380))) (node (node (lf 13355786375) (lf 12550856883) (lf 17114603743) (lf 3309887)) (node (lf 14295670917) (lf 1432213954964701230) (lf 128108608659625) (lf 123157516910646)) (node (lf 55528357437477) (lf 7449862223) (lf 9445818464106941382832) (lf 55528357437477)) (node (lf 483373) (lf 9076798002144061472918) (lf 9445881521099734106302) (lf 483373))) (node (node (lf 1677860873) (lf 34088551858198) (lf 53332488618016) (lf 3342675)) (node (lf 100615582834823) (lf 5704818693) (lf 139104396091621) (lf 125358553464916)) (node (lf 125906229436549) (lf 6510223437) (lf 1859795) (lf 125906229436549)) (node (lf 15906250925) (lf 14698569883) (lf 3252619) (lf 15906250925))) (node (node (lf 96216999387271) (lf 101717040857240) (lf 15504023779) (lf 3211631)) (node (lf 119309428007063) (lf 5436383241) (lf 69826572574799) (lf 139653278580836)) (node (lf 100617059377319) (lf 1728595) (lf 17114833147) (lf 100617059377319)) (node (lf 12819243183) (lf 139103053766869) (lf 3326241) (lf 12819243183)))) (node (node (node (lf 13221568645) (lf 132503030833321) (lf 69825364418639) (lf 3244337)) (node (lf 14295441555) (lf 12685107381) (lf 7382818854) (lf 1376296)) (node (lf 1319065) (lf 14027432133) (lf 62129856946225) (lf 1319065)) (node (lf 101716705222823) (lf 990910679573217476) (lf 69827243663455) (lf 101716705222823))) (node (node (lf 13355901063) (lf 32988906012708) (lf 140202699579599) (lf 3293509)) (node (lf 30238247673863) (lf 140200551866551) (lf 131957033582760) (lf 138550679928886)) (node (lf 55528894341157) (lf 14027448519) (lf 1007667) (lf 55528894341157)) (node (lf 1532077) (lf 123709622509721) (lf 9408965512754617893054) (lf 1532077))) (node (node (lf 92918464454791) (lf 105015642742935) (lf 141302345474265) (lf 3342685)) (node (lf 14429642899) (lf 11953940565911115702276) (lf 139104396091565) (lf 139652204838996)) (node (lf 30239724216359) (lf 6510223377) (lf 17114783975) (lf 30239724216359)) (node (lf 8707709976289488437388) (lf 68725987057755) (lf 3350935) (lf 8707709976289488437388))) (node (node (lf 11745222791) (lf 4228358203) (lf 55531981545509) (lf 3252619)) (node (lf 1794203) (lf 5369266184) (lf 13503521126143398363182) (lf 138554572243056)) (node (lf 127005875314855) (lf 6107619411) (lf 17114816699) (lf 127005875314855)) (node (lf 16040452263) (lf 139103322218709) (lf 3309861) (lf 16040452263))))) (node (node (node (node (lf 155655) (lf 26941189333009) (lf 139103053717709) (lf 3260711)) (node (lf 6493974569610265067656) (lf 8254906427) (lf 59380406452260) (lf 123154966773776)) (node (lf 12819112087) (lf 1695949) (lf 140203907735759) (lf 12819112087)) (node (lf 819750800968704134) (lf 14698586323) (lf 68726792364093) (lf 819750800968704134))) (node (node (lf 13221798021) (lf 3691421747) (lf 140202833862875) (lf 3244349)) (node (lf 1482905) (lf 16980091061) (lf 9076870068535266394310) (lf 125356405981236)) (node (lf 15100813457) (lf 15906480325) (lf 141303419363565) (lf 15100813457)) (node (lf 6789194545579406164104) (lf 5839142934) (lf 69827176415294) (lf 6789194545579406164104))) (node (node (lf 22541666164743) (lf 12685058213) (lf 53332690051153) (lf 3260747)) (node (lf 10256632912558071889926) (lf 17114325167) (lf 68727060930637) (lf 1867876)) (node (lf 99517413531813) (lf 13893165199) (lf 2056439) (lf 99517413531813)) (node (lf 4094042157) (lf 123159866671256) (lf 141304291885296) (lf 4094042157))) (node (node (lf 9731940485) (lf 9076653869361651826838) (lf 9445746397716005191840) (lf 3309923)) (node (lf 118209782145159) (lf 125358017388676) (lf 139104127393965) (lf 125359358771296)) (node (lf 56627600613383) (lf 123709085573265) (lf 16577650871) (lf 56627600613383)) (node (lf 4228243495) (lf 68725718556749) (lf 3277083) (lf 4228243495)))) (node (node (node (lf 9798992004) (lf 62125695639569) (lf 1826911) (lf 3195179)) (node (lf 7674638256168252850312) (lf 16845889723) (lf 1062975421309026468) (lf 1245208)) (node (lf 999903581619568790) (lf 1679437) (lf 140203773452463) (lf 999903581619568790)) (node (lf 22542605918217) (lf 1744981) (lf 68726725247036) (lf 22542605918217))) (node (node (lf 2617434119) (lf 3691405331) (lf 15101321431) (lf 3162431)) (node (lf 1482885) (lf 69823216672815) (lf 9076870068535266164902) (lf 1490998)) (node (lf 1351717) (lf 1695823) (lf 9445818464107210014896) (lf 1351717)) (node (lf 8560118009301034123400) (lf 8191327264458147414166) (lf 140204578824383) (lf 8560118009301034123400))) (node (node (lf 22541666164741) (lf 30239992635415) (lf 53332622934096) (lf 3211601)) (node (lf 100615582834835) (lf 6778626117) (lf 13429734148748914294828) (lf 2080894)) (node (lf 125906229469349) (lf 6510223439) (lf 2056419) (lf 125906229469349)) (node (lf 7315365933) (lf 4501428942933745877018) (lf 3187075) (lf 7315365933))) (node (node (lf 13758734477) (lf 101717107875993) (lf 1859683) (lf 3244397)) (node (lf 1677901832) (lf 127008023044231) (lf 69826572574823) (lf 139653010145376)) (node (lf 10846928735012546469894) (lf 132505178579089) (lf 8389615675) (lf 10846928735012546469894)) (node (lf 7449600047) (lf 123709890978005) (lf 3244321) (lf 7449600047)))) (node (node (node (lf 4630618117) (lf 132503030849705) (lf 69825498701911) (lf 3326251)) (node (lf 14161240211) (lf 68723570810925) (lf 7382818914) (lf 138548666662936)) (node (lf 53328528744465) (lf 6241755205) (lf 1144045712428351662) (lf 53328528744465)) (node (lf 22542538801160) (lf 5704925252) (lf 1139548160517701820) (lf 22542538801160))) (node (node (lf 11208351879) (lf 12282388627) (lf 140202699612375) (lf 3326271)) (node (lf 1237015) (lf 1432213954964668462) (lf 132506789404841) (lf 125356540198966)) (node (lf 29139809902597) (lf 6375989263) (lf 9445818463007429755056) (lf 29139809902597)) (node (lf 483375) (lf 9076798001593970114710) (lf 9445881521099733975230) (lf 483375))) (node (node (lf 2751602697) (lf 30239925518358) (lf 123710025212065) (lf 3178845)) (node (lf 118207768879239) (lf 6778560517) (lf 132507057823949) (lf 126458065109076)) (node (lf 810742502202318980) (lf 7583965261) (lf 1859763) (lf 810742502202318980)) (node (lf 12684992677) (lf 9224371956933029675162) (lf 3260675) (lf 12684992677))) (node (node (lf 113809185431687) (lf 101717040758936) (lf 15436906723) (lf 3285391)) (node (lf 7969822190145161576584) (lf 655428) (lf 69826572574767) (lf 131956831289446)) (node (lf 96218610196615) (lf 5839167571) (lf 16980599003) (lf 96218610196615)) (node (lf 16040468655) (lf 14832853205) (lf 3178789) (lf 16040468655)))) (node (node (node (lf 1155205) (lf 132503030833297) (lf 12913153249393756520526) (lf 3260721)) (node (lf 1482899) (lf 139100906021045) (lf 131407277777095) (lf 123156577386536)) (node (lf 1319057) (lf 14832771277) (lf 62129789829200) (lf 1319057)) (node (lf 101716168335497) (lf 1761367) (lf 69827243532351) (lf 101716168335497))) (node (node (lf 13356032135) (lf 4026966066) (lf 14967038159) (lf 3342661)) (node (lf 47830433718279) (lf 17114325179) (lf 131957033566376) (lf 139650191573046)) (node (lf 55528894275589) (lf 14966989007) (lf 811091) (lf 55528894275589)) (node (lf 1532079) (lf 123709622493337) (lf 141304359002353) (lf 1532079))) (node (node (lf 92919001325703) (lf 7010591510958326464662) (lf 141302345441489) (lf 3211615)) (node (lf 118209782145171) (lf 125908377247941) (lf 132507057627309) (lf 125358687682646)) (node (lf 25841275035655) (lf 7583965201) (lf 17114783959) (lf 25841275035655)) (node (lf 1433647) (lf 68725718605909) (lf 3211543) (lf 1433647))) (node (node (lf 13892968591) (lf 4094124083) (lf 59930162274341) (lf 3187075)) (node (lf 1269901) (lf 647245) (lf 13503584177088541343790) (lf 139654083887216)) (node (lf 127004935774343) (lf 5839151123) (lf 16846119099) (lf 127004935774343)) (node (lf 16040583343) (lf 15101305045) (lf 3326245) (lf 16040583343))))) (node (node (node (node (lf 141838207991812) (lf 62125695688745) (lf 14832804045) (lf 3309863)) (node (lf 7674566190327676371080) (lf 12819341499) (lf 1062977070778040516) (lf 131951059927056)) (node (lf 12819062927) (lf 1794253) (lf 140203907735727) (lf 12819062927)) (node (lf 1035923583082487942) (lf 14698602707) (lf 68727664902236) (lf 1035923583082487942))) (node (node (lf 1105927) (lf 3959857203) (lf 15101321435) (lf 3277117)) (node (lf 1745049) (lf 16980091053) (lf 9076870068535266394278) (lf 126455917625396)) (node (lf 10805780625) (lf 13758931085) (lf 132507192107217) (lf 10805780625)) (node (lf 8560118009301034123428) (lf 6308945942) (lf 69826371108926) (lf 8560118009301034123428))) (node (node (lf 1677795335) (lf 846777897163571364) (lf 53332690051105) (lf 3293515)) (node (lf 10256777027746147745798) (lf 1144019321196298414) (lf 68727060930605) (lf 1884262)) (node (lf 95119098552453) (lf 16040845519) (lf 2023651) (lf 95119098552453)) (node (lf 7315267629) (lf 1794139) (lf 141304291786976) (lf 7315267629))) (node (node (lf 11611021453) (lf 9076653868811560468630) (lf 9445746397716005126304) (lf 3342691)) (node (lf 1253401) (lf 127008023109831) (lf 1080994217999302828) (lf 126458870415456)) (node (lf 30239724199943) (lf 132505178595473) (lf 2056315) (lf 30239724199943)) (node (lf 3154436111) (lf 12839366271999406669900) (lf 3326235) (lf 3154436111)))) (node (node (node (lf 1089541) (lf 11215841098488869093392) (lf 53332690034775) (lf 3244331)) (node (lf 7674638256168252833928) (lf 9224227824150620029082) (lf 1062977070777794724) (lf 123155503644696)) (node (lf 999903581619568782) (lf 5436448837) (lf 131407143362735) (lf 999903581619568782)) (node (lf 26940786663433) (lf 51132995625029) (lf 1153060609606910172) (lf 26940786663433))) (node (node (lf 10134560903) (lf 12282405043) (lf 140202833862863) (lf 3211583)) (node (lf 1745029) (lf 1432179320012849198) (lf 9076870067985174806694) (lf 116560447045686)) (node (lf 29140078370853) (lf 6376005711) (lf 8892402629997261095088) (lf 29140078370853)) (node (lf 8560118009301034107016) (lf 9076798002144061571222) (lf 140203773386943) (lf 8560118009301034107016))) (node (node (lf 1677795333) (lf 34638307581975) (lf 53332622934048) (lf 3227987)) (node (lf 12282175639) (lf 5167947781) (lf 13429788193594314162220) (lf 117661971955796)) (node (lf 125905424130181) (lf 7583965263) (lf 2056403) (lf 125905424130181)) (node (lf 11879686309) (lf 14832853203) (lf 3195139) (lf 11879686309))) (node (node (lf 918828891648401540) (lf 101716973658265) (lf 6913040483) (lf 3309933)) (node (lf 17593863946248) (lf 117661570228358) (lf 62129856897103) (lf 126459138850916)) (node (lf 10847144907794660253702) (lf 132506252353681) (lf 8523833435) (lf 10847144907794660253702)) (node (lf 4058562945784431820814) (lf 139103322218715) (lf 3277089) (lf 4058562945784431820814)))) (node (node (node (lf 4630814725) (lf 132503030849681) (lf 69825498701903) (lf 3178801)) (node (lf 1253523) (lf 1423171021246464044) (lf 60480052543526) (lf 139648178307096)) (node (lf 158331889188880) (lf 7315497029) (lf 1974385) (lf 158331889188880)) (node (lf 26391030841352) (lf 6174711876) (lf 1153060608667254972) (lf 26391030841352))) (node (node (lf 13355835527) (lf 1482805) (lf 14967070935) (lf 3350935)) (node (lf 30238247673875) (lf 11732696719070832541742) (lf 132506789388457) (lf 126456051843126)) (node (lf 55528894308389) (lf 7449731087) (lf 1007715) (lf 55528894308389)) (node (lf 163831125229612) (lf 123709622509781) (lf 9445881521099197104318) (lf 163831125229612))) (node (node (lf 2751668233) (lf 34088551759894) (lf 141302345490649) (lf 3244381)) (node (lf 118209782161559) (lf 55531042086981) (lf 132507057823917) (lf 131955623329876)) (node (lf 1026915284316102788) (lf 62128917192781) (lf 1728691) (lf 1026915284316102788)) (node (lf 15906218149) (lf 1810525) (lf 3293443) (lf 15906218149))) (node (node (lf 11745239183) (lf 101716906541208) (lf 1876069) (lf 3309935)) (node (lf 155037179789339) (lf 557064) (lf 69826438291535) (lf 138553901154406)) (node (lf 127005338443943) (lf 6107603027) (lf 16980598971) (lf 127005338443943)) (node (lf 12819226791) (lf 16980353243) (lf 3195173) (lf 12819226791)))) (node (node (node (lf 13221601413) (lf 132503030800529) (lf 12913288357932669026382) (lf 3309873)) (node (lf 1745043) (lf 16980091067) (lf 131407277777063) (lf 100067638165556)) (node (lf 1843361) (lf 15906513101) (lf 62129789829168) (lf 1843361)) (node (lf 128105521160359) (lf 52232641470487) (lf 69826438225983) (lf 128105521160359))) (node (node (lf 7305658333200028598407) (lf 3557179428) (lf 17114587351) (lf 3162443)) (node (lf 47832447000599) (lf 12819292335) (lf 1941613) (lf 1736788)) (node (lf 10773132750418941878276) (lf 16040730831) (lf 811059) (lf 10773132750418941878276)) (node (lf 12483674284) (lf 123159866687700) (lf 141304359002337) (lf 12483674284))) (node (node (lf 92918464454789) (lf 9076653869361651925158) (lf 141302345441441) (lf 3293535)) (node (lf 12282159239) (lf 125907840311429) (lf 139104127590605) (lf 126458199326806)) (node (lf 56628003282983) (lf 62128917192721) (lf 17114783927) (lf 56628003282983)) (node (lf 3288719399) (lf 53332555767885) (lf 3227927) (lf 3288719399))) (node (node (lf 927837190414786694) (lf 4094124059) (lf 59380406698052) (lf 3219847)) (node (lf 12684845197) (lf 745549) (lf 140203907735783) (lf 139654889193596)) (node (lf 100617059360903) (lf 6107586579) (lf 2072701) (lf 100617059360903)) (node (lf 16040452239) (lf 139103322218701) (lf 3162407) (lf 16040452239))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x97612e854b04c9 0x1692132c22f04c1 0x14e41c847018ad2 0x14e42d247038b0e) (w 0x1c1e112823c8e0b 0x1c2624c853f04a9 0x6dc156815b04a1 0x174c2fa860f0282)) (q (w 0x1c2e585d10b9a 0x152c2aa84a68e17 0x1c3605f80ea8a97 0xb92387c4ed0b45) (w 0x163c1cd84d30046 0xe8a388c3850aea 0x89412947138a82 0x1c5e2b9858e8e2b))) (q (q (w 0xeba38cc3750725 0x1c76068871b8aba 0xeca38fc5690b15 0x18121d6c3ad0a92) (w 0x48c07a43b38cea 0x9be137869a8c0b 0x1c5a390c46f0929 0x1b3436486c509a6)) (q (w 0x19fc32047238d96 0x1c9e2b985928e4b 0x1b0a394c2c5037d 0x1cb607a872b8246) (w 0x120a397c2c304b9 0xb0c13047318a7a 0x9b435647338abe 0x1cde34687358d36)))) (q (q (q (w 0x8fa39cc5690b41 0x14e42d0473b844a 0x1a3239fc3a10e7b 0x15a42d1426f84de) (w 0x1d0e2b985908e83 0x31a3a2c5bf0e4d 0x4439d47478bba 0x7ac0f382508e93)) (q (w 0xf5c25f859483cf 0x1d2e269859683d7 0xc0c30986610c8d 0xcdc39f474d836e) (w 0x6dc2ed8614866f 0x1cfe2af82608c2b 0x120a3a7c17904b9 0xa942c947518a7e))) (q (q (w 0x1c7621f871c8ea7 0x178a2efc67b0bbd 0x73c0df45e38bb6 0x1d5626c8596839f) (w 0x1d5e0bd85630959 0x120a15dc2bb037d 0x11642c9475988de 0x1d6e25f859688b3)) (q (w 0x16923aec42d0759 0x155c131475f8ade 0x15d41ea45498a92 0x1d8e1ff84608ec3) (w 0x6da3b2c5410729 0x13b42d346138c26 0x1da620187528ecf 0x11bc3b5c4ed0929))))) (q (q (q (q (w 0x136c10d85348edb 0x1dc62b282628edf 0x28c3b9c0970019 0x15f62be85588eeb) (w 0x19ca3bbc5410479 0x1de627d83030e4a 0x16c23bdc2c905e9 0x154340477d8ae6)) (q (w 0x1dfe33d85d08d03 0x13a23c0c0070c1e 0x1e0e243848b03ae 0xa7614e82a3037d) (w 0xc0c003877f0c85 0x1e16112823a8eff 0xe823c3c5370901 0xfdc1ea4789882a))) (q (q (w 0x894128478b81f6 0xa7c15381be8f1b 0x42c14582c6853f 0x176c2ec42c78222) (w 0x176e29e847e8bb3 0x4dc0c9478f8722 0x1e4e11981be8f23 0x161a3cac3750741)) (q (w 0x15d42ac47978ad2 0x1e6e09b84828f33 0x114a3cec2d10d89 0x1374185479f86b2) (w 0x1e86299852d0676 0x14ae29981d30a55 0x1e8e0f8819b0309 0xe9a3d2c57b037d)))) (q (q (q (w 0xb441c847a7817e 0x1eae25f85868f53 0x17462e985d1000d 0x174e11f85410725) (w 0x15f23d6c0f90219 0x15c17b457d870e 0x1ec616886b48f5f 0x9823d9c3170b0d)) (q (w 0x1ed60c087938f26 0x6fa3dbc22f048d 0xaa42d147b982ee 0x1ef61ac82f88f77) (w 0x1e040db47bf80ae 0x1f060a887b68f03 0x6da3e1c53b0479 0x14fc128460f8c1e))) (q (q (w 0xe4c29c85868f8b 0x1f2608980f08f8f 0x6fa321c6430605 0x162a3e5c2a10536) (w 0x1f3e1c887cd8a72 0xf523e8c2d105e9 0x15e421c87d381f6 0x1f5e27184888fab)) (q (w 0x76a3ecc765047d 0x138424447db80ce 0x1f7e29d85a48fbb 0x172e2e685cb000d) (w 0x3ba2e6c0b5074d 0x122c36247e18176 0x16ca3f1c12d026e 0x89412a47e58ae6)))))) (q (q (q (q (q (w 0x1fa602080ee8fcf 0xe92170c2e10915 0x13042c347eb8a82 0x1fbe16185ba8fdb) (w 0x22a3f8c1370329 0x87404547f380ce 0x1fde02b87f08feb 0x1a6a3fcc2bd0b75)) (q (w 0x1ff635687fb82f6 0x214046806906e1 0x200602082f88fff 0x1622401c383075d) (w 0x1972402c4c7052a 0x1084392c3030e4a 0x1fe62bd87f88843 0x118a03fc1f900fd))) (q (q (w 0x14fc24048078676 0x65a405c23f1013 0x14f424a480d80ae 0xbe2408c3a5101f) (w 0x13b42d0481386ba 0xe1c21183aa902b 0x3741c483b0902f 0x1cc41ca48198aca)) (q (w 0xb24246481b85a2 0x207e3ce8394903b 0x6ec1188157048d 0xec01e826282af) (w 0x20861a185128377 0x208e27b84f90e99 0x129a412c53d0931 0xc407a482788e6)))) (q (q (q (w 0x20ae21684689053 0x20b61b1842908d1 0xbea417c01901e9 0x1dc100483186ba) (w 0x20d623784989067 0xa3a41bc8250749 0xedc401483981f2 0x20f641283a09077)) (q (w 0x7dc12d80390309 0x1b5c27686d484b7 0x73e0f981ce907f 0x1ce2420c0330955) (w 0x6c245484389da 0x211e2aa8246908b 0x12aa2ecc5d9000d 0x212623984b10ac2))) (q (q (w 0x148a425c05505f5 0x60c131484d86ba 0x214603b8110909f 0x97a15dc2c10575) (w 0x15cc16085b303f6 0x7dc13148538abe 0x6fc42ac22f04ca 0x97242bc5450aee)) (q (w 0x147a42cc1590552 0x7e4088485b89da 0x99242ec2bf04ba 0xdbc047485f8576) (w 0x217e2af885e90c3 0x218e11788530539 0x219601880350109 0x1222433c4730949))))) (q (q (q (q (w 0x834364486983a6 0x141c3d2486b8d06 0x1cca436c5b90b6a 0x1232437c22f019e) (w 0x21ce2c788718a9a 0x1e940df82bd0b69 0x16dc2a285b890eb 0x1fe01a807e8b6f)) (q (w 0x1ed22dcc26b10dd 0x106c19b47b58ac6 0x260048774866f 0x1a2ebc5d7000d) (w 0x175400345cf8b9e 0x175630581b6800f 0x6da305c60d036d 0x18fc18141b78c22))) (q (q (w 0x184632083028c1b 0xc0a31fc6450605 0x192418146418c8e 0x191632783808607) (w 0xe02323c6510701 0x198c23843818ca6 0x193e33384708c93 0x18b2238c66508e1)) (q (w 0x19f42ff462d8cfa 0x175633e85d48bff 0x17da306c67d0c19 0x19fc33545f78cfe) (w 0x173e33f85ce8ca3 0x1842305c67f0c15 0x19ec2fc46118cfe 0x180e33d86028bf3)))) (q (q (q (w 0x191231cc67b0c71 0x19ec32446458cf6 0x187633a861c8c93 0x6da003c675000d) (w 0x19d431f41b78cea 0x17c633085f08c7f 0x197a31dc6610c75 0x19842eb46538cc2)) (q (w 0x190633086408baf 0x17f231ac6370c69 0x18dc2f345fd8c6e 0x182631b86088bcf) (w 0x17ca315c6370c55 0x18dc31045f38c6e 0x18de3da825c8c43 0x8fa32fc3070e21))) (q (q (w 0x4dc40546618a7e 0x34c066800c8cc7 0x4dc3a8823a819b 0x8a411387808ccb) (w 0x90411e81350ccf 0x19d62b184aa8cd7 0x7642c9467b82f6 0x1cfa273c4e70cfb)) (q (w 0xb44379467f8576 0x139e273858e8e23 0x139a39fc36308c1 0x8ea3dac39b064a) (w 0x13ac2d1480b826e 0x21be2a68567095e 0x8c443bc021048d 0x14dc2c3415782ae))))))) (q (q (q (q (q (q (w 0xddc3bf48798902 0xd6417d487b86f2 0x21fe1ab845290fb 0x162a3b2c7650479) (w 0x5943c048818f86 0x15cc2da488382be 0x4b40ac8192910b 0x222605b85d0910f)) (q (w 0x125a445c05701e1 0x223623784ed02c6 0xc0a3afc4110ebd 0x16521a8c35106ae) (w 0x153c1d843578aa2 0x1c2f080ca911f 0x114c0f585228197 0x2246118883883d7))) (q (q (w 0x150a449c87b0725 0xe1c3c5489588e2 0x21923c5c575086e 0x19bc268486581fa) (w 0x2dc07548978c82 0x226e11682529133 0xf641c8489d816e 0xf64208844e913f)) (q (w 0x157421f88849143 0x22962ae88849147 0xac615881b50569 0x94a15ac47b0a85) (w 0x21ec1ca48a78a82 0x21fe1ef887e9153 0x22ae306865507d5 0x47434148ad8792)))) (q (q (q (w 0x22c62048594915f 0x11bc459c1630931 0x22de02b8198916b 0x148a194c3290b25) (w 0x58412a48b988fa 0x22f625f851c9177 0x22fe03880670109 0x1472460c3c50759)) (q (w 0x2ec44448c38666 0x2316276851c9113 0x114a463c4c108fd 0x188c14b48c987c2) (w 0x6dc31848cb8baa 0x233e13d88cd8566 0x1e7a468c3590a41 0x8ac2a148d387c2))) (q (q (w 0x235e2b6858a91ab 0x16ea46cc5d70bf5 0x78c2d148db8aba 0x78c2d348dd83c2) (w 0x1e743d748df83c2 0x183433484ce91c3 0x239605886be91c7 0x185a473c12d0329)) (q (w 0x23a610886178baa 0x192a472c8e111c9 0xaac128464b8c1a 0xafc41948eb8456) (w 0x23b62de877c9067 0x2292477c2c31109 0x14fc24c48f18b7a 0x39406e800c91e7))))) (q (q (q (q (w 0x7840ef825691eb 0x23e602b82f891ef 0x3c247dc1e104a1 0x7142c6405180a2) (w 0x132416b878e91fb 0x23fe21f86cc85af 0x3c237bc4ff0ded 0x11bc2404901809a)) (q (w 0x241619984949207 0x1262483c0570329 0x10fc2da4909805a 0x1ab42b982c30aba) (w 0x1bfa485c6cb0d9a 0xaa4128490d887e 0x14ce27f8532921f 0x238a488c46f08fd))) (q (q (w 0xc6424249138632 0x38c1334915862a 0x19c248cc565122f 0x15c42d2491b8c2a) (w 0x1b342de86c8923b 0xc6423f491f8d96 0x248e25f858e9243 0x1682492c44b11f1)) (q (w 0x249e20b84510662 0x24a626581c50b11 0x11e62c084790a85 0x160626587871251) (w 0x17223c3c1c711f9 0x23f62da85bb09fe 0x1692494c18d04a9 0xb443d7492b8552)))) (q (q (q (w 0x24be2b885a2925b 0x24c615184db0e85 0x22a499c217037d 0x1eea49ac07906ce) (w 0x16f4393493789d6 0x2d40ac82668e4f 0x190433784cc9273 0x13ea49ec1cd1277)) (q (w 0x96c1da493f8cf2 0x15dc41c425b8b76 0x250e2b5858a9283 0x25162818181094d) (w 0xada4a3c5bd1261 0x15342dd42b78c62 0x252e15d85b49293 0xe424a6c3830769))) (q (q (w 0xae40df494f86ee 0x25462bb85948573 0x22a4a9c2d505ed 0x7f443a495580ca) (w 0x24c649888a50efa 0x6fc14e84db0b21 0x256616482f692af 0x1902436c2c510d9)) (q (w 0x190a4adc4170822 0x227a4aec4170822 0x38c399489f86ee 0x2586260852292bf) (w 0xdc24b1c3430b75 0xd6c22849658676 0xed42a984aa92cf 0xf84260878e92d3)))))) (q (q (q (q (q (w 0x25b6050800c92d7 0x161a4b7c5670b0d 0x7f428849718ad6 0x2296452877d12e7) (w 0x1c5a4bac3890019 0x22a4bbc4d9080a 0x2124bcc21700ee 0xcfc289497b80e2)) (q (w 0x25fe1a682f492fb 0x260616684c908fd 0x19ba4c1c32505c9 0x5ac12a49858c76) (w 0x183c2eb8889130f 0xcc424a49898c26 0x1c4032800c9317 0x32032c08d011e))) (q (q (w 0x13f24c6c05b00be 0x5cc12f498f8ce6 0x264e21a83aa9323 0x125a4cac2d9072d) (w 0x159c29b85bb09d6 0x178406249978b16 0x4544b34007800e 0x17862af87e4818b)) (q (w 0x163a22ac45508b1 0x134c2c744598b86 0x2666168839692cf 0xbda427c563109d) (w 0xc4420499b85a2 0x267626a848e9083 0xeba4cfc4bf08fd 0xd6422849a181ae)))) (q (q (q (w 0x269627784949347 0x269e26b81510911 0x12224d4c3590899 0x72c47149ab88e6) (w 0x2e405e85d8935b 0x26c618183a7135f 0x13cc19bc3370671 0x26d62fc86429367)) (q (w 0x20c24dbc2c90735 0xfec2cb49b980a6 0x204e02988129377 0xe4a150c2a10f81) (w 0xe923e0c3c90796 0x8c1cd49bd817e 0x27061128542937f 0x4424e1c5070b6d))) (q (q (w 0x4424e2c5b703fe 0x13fc2d8407d80fa 0xa0446a49c78ab6 0xe0c1dc871c91ab) (w 0x201e21488068e3b 0x2726282842f0b6d 0xec24e5c04105ed 0x10c403e49cd8ac2)) (q (w 0x141422085b680fb 0x274626f8594939f 0xec61d783410761 0x274e1d5803b075d) (w 0x275607082e90759 0x12224ebc0e10769 0x47c23249d989a6 0x134c26c82e493b7))))) (q (q (q (q (w 0x277e02980ee93bb 0x25ce2d889730b69 0x164a4f0c2e90769 0x153c4e949e38a9e) (w 0x13b43a049e58a8a 0x27a60f9853093cf 0x1d824f5c4730915 0xe1c4e947618846)) (q (w 0xdb4034808e93db 0x27c6152874a93df 0x123a498c5bd1261 0x142429649f3825a) (w 0x27d617883aa8a13 0xeba4fbc387075d 0x99a4fcc387086e 0x157c2ab89fb8586))) (q (q (w 0x27fe2e1874a93fb 0x163a500c56504cd 0x280e2b984d30b7a 0x1fba27ec1e909f9) (w 0xfec1cd47ef8abe 0x281e0bd8262940b 0x1652401c5651005 0x13ac3f24a0987ae)) (q (w 0x157c4fd4a0b8abe 0x1f2c15e889093f7 0x87410b81bf0f4a 0xebc1768974842f) (w 0x32448c561075a 0x7d428949758146 0x28361ba83a483eb 0xc0a507c55b0949)))) (q (q (q (w 0x12b2508c3190792 0x1d32509c4ff0ab6 0x55250ac2ab055a 0x7a40b64a17804a) (w 0x19ea50cc4950932 0x3a42284a1b88e6 0xa7c4a84a1d85f2 0xf843e74951837e)) (q (w 0xfbc1c387608f9f 0x178615d85e08ec3 0x163c0ec8287037d 0x199c11e41d98b26) (w 0x15741c389928ccf 0x8a400b80069327 0x287e11e8241044a 0x288606b83bb0759))) (q (q (w 0x286a511c4e30919 0x72c2c64a1b8966 0x7fc1a48510944b 0xa54512823a83ff) (w 0x289e06183a4944b 0x21e2514c31b0a5d 0x60441348798982 0x1cf639e83a2904f)) (q (w 0x1f92515c1510fb9 0x1652516c4ff0ab6 0xc5c17a4a2f8522 0x28ce1eb844c9463) (w 0xed251ac32505c5 0x168251bc5bb0a9e 0xbba51cc569082a 0x28ee33d84a70686)))))))) (q (q (q (q (q (q (q (w 0x164a51ec2910eb5 0x11aa51fc5730812 0x37c088433d867a 0x209e2b188269483) (w 0x97241cc2331071 0x2202521c4150b9a 0x941714a4587c2 0x13641b48534804b)) (q (w 0x28b62de8a2c8a6b 0xb5a32fc3f30cbd 0x247c39142d787ca 0x22962ae88a48e47) (w 0x1602437c54510dd 0x157412d45818386 0x19608e806484b7 0x23f24d9c41b1365))) (q (q (w 0x151c25648fd8ab6 0xd3c4d944a98952 0x24c62ae8930895b 0xc0a4d9c1370e75) (w 0x1e6a523c3d907be 0x100c4f84a4988de 0x1a0602b868093e3 0x150a525c0e30d59)) (q (w 0x4f411f4a4d8c9e 0x29462df877c949f 0x1562529c16304a9 0xc942cb447588ea) (w 0x29561918024864b 0x295e1be80b90749 0x23ba52cc3c108c9 0x9f412848ef8abe)))) (q (q (q (w 0x1f1424b4a5b84f6 0x29760f181e10f8b 0x156252fc0bf01d9 0xe4a530c5730abe) (w 0xac0b64a638a7a 0x184432e841e94cb 0xb34261847e94cf 0x2cc4b644c38a7a)) (q (w 0x15741c383b492db 0x304116825494d3 0xf943d9839094d7 0x29be0e1814294db) (w 0x1a1e1ac835b0d0d 0x1192538c50d0b75 0xf84226433d867a 0x29d6201859494e7))) (q (q (w 0x29de2ae842b0769 0x29e61b4840108cd 0x29ee0ef81e90a41 0x225a53ec3b71409) (w 0x29fe28e8521038e 0x31a323c3cb0c8d 0x31e1298251005a 0xbe01780330759)) (q (w 0x2a062b784190b41 0x1d32541c1250215 0x8f2542c4190836 0xd941854a87844e) (w 0x16fc477436b86d6 0x1144188844e9513 0x2a361a6874c9517 0x2a3e2eb860702dd))))) (q (q (q (q (w 0x11cc0bd84b3094d 0x236646c81409523 0x2a4e307860302d9 0xfde20583f70615) (w 0x8fa192c3230649 0x15442c74a95826e 0x2a661358854952f 0x1472401c0d71005)) (q (w 0x2a6e27985a1065e 0x1eda15bc1b7056d 0xbb42554a9d84d2 0x190a54fc56102fa) (w 0x16ea550c413081e 0xb2c3bf4aa38576 0x281e2b18a068eff 0x2a9611280bf04a5))) (q (q (w 0xe4a553c5631521 0x12c42534aa987c2 0x129c01e84a49557 0x2abe02b8a5e955b) (w 0x98a4ebc2ed13ad 0x58c1284ab181ae 0x2ad60b181969567 0xe5a559c2251565)) (q (w 0x131c3a64ab78592 0x17362e682669573 0x15044de4abb8ac6 0x121a55ec0bf04aa) (w 0x150a50bc489142e 0x3041d14abf8c92 0xe601c88289583 0xe92414c0d701e9)))) (q (q (q (w 0xff42334007800e 0x2b16056800c9587 0x229e05f88a71379 0x26fa53ec38314f9) (w 0xeba563c3fb0706 0x7243054ac98a92 0x14dc24a4acb8c02 0xbd2387c4ed0e1e)) (q (w 0x8bc12f4acd9316 0x7240e6848084bf 0x89c1148882959f 0x2b4e1688a4895a3) (w 0x20da3a3c5cf0e8d 0x17e430748378186 0x15ac1ee858695ab 0x58c479825095af))) (q (q (w 0x2b66278874c91e7 0x162256dc1371205 0x28741d34add8ad2 0x175c3034a1d86b2) (w 0x4b412046079432 0xd6420a844c95bf 0x344417889095c3 0xdc1784ae38246)) (q (w 0x2b961688394806f 0xe02573c3e11331 0xb4c44943818bb2 0x89c11d48938596) (w 0x23ae47588e895d3 0x2bae20b84f70b41 0x118a576c2d10ec9 0xff4577c42d076e)))))) (q (q (q (q (q (w 0x253e1ee894e95e3 0x10641d04af385a2 0x8a40654af586f6 0x192e325836095ef) (w 0x4e609c82d90905 0x114a57cc1651069 0x2bee1a982cd1242 0x3b257ec293150d)) (q (w 0x8b42a14aff80ae 0x2c0e1f285869603 0x1482483c163120d 0x15c17d4b0589e6) (w 0x2c260f28196960f 0x2c2e30781610ba1 0x2c362b785710e99 0x2c3e2b583c90b0d))) (q (q (w 0x2c462b682930b11 0x992589c2910b2d 0x7143a64b1584d2 0x2c6601d82ee962f) (w 0x21258dc2d1118d 0x11bc58d4107820e 0x2c760e3851c9637 0x19641f44b1f8a42)) (q (w 0xb3417a463f8c7e 0x2c8618a863e8cb3 0x3da591c3df08a5 0x182c3004b258506) (w 0x161c188851c964f 0xcbc17a4b29898a 0x2cb6071883a9657 0x2cb2593cb2702dd)))) (q (q (q (w 0xdd45364b2d8aca 0x2cc61ae8a7a965f 0x2b82599c1590935 0x1c141d04ae187ae) (w 0x2cde29b8496966b 0xa6259cc4ed102a 0xbe259dc5d50c46 0xf6c5464b3d80aa)) (q (w 0xf8c1a98452951b 0x2d060f68520967f 0x20da5a1c0c30ba1 0x7b424b483782d6) (w 0x19843cd4b4583ca 0xe5a3cdc13705a2 0x7342914b4785a6 0x1cc616887309693))) (q (q (w 0x2d2e02280bd01d9 0x2d36199832f0a41 0x662544c4331511 0x16fc4424b4f802e) (w 0x2d4e4d783a496a3 0x26bc3e0865b07d1 0xe5418a83a50742 0xfa25aac3750726)) (q (w 0x17042db4b578602 0x2d6627f84330586 0x1b325adc3dd1285 0x2d7636186ad1512) (w 0x6540cc81df02e1 0xfc4200830a96bf 0x3ac4d78a468803 0xdd41c984470826))))) (q (q (q (q (w 0x2d8e1ba89bc96c3 0x2d962ca85670b41 0x27ea4f8c5c313e1 0xcbc1814b67845e) (w 0x1b325b4c9af11f2 0x1b325b3c6ad16ce 0x65a5b5c6ad11de 0x3c2537c19514de)) (q (w 0xe4c5b084470026 0x9025b0c375072a 0x6dc3134b6d8b0a 0x2dbe16983948c4f) (w 0xc543e08b691419 0x1e541ba8393072a 0x15a45978302941b 0x2dba597c4190836))) (q (q (w 0x2d7a506ca0d06ea 0x182c1998601092a 0x6540cc81df0e9a 0x2836506869a96d3) (w 0x1f92345ca890d15 0x1f962ad850d058a 0xe4a52cc5c114b1 0x1a825b8c3951642)) (q (w 0x4c5a74b73814a 0x2ce442c8766969f 0x2dd6052868c90b3 0x9825bbc1830955) (w 0x2de62a285671256 0x2d7a3b4c5bf0ed1 0x28343464b7b8c02 0x2dfe0e3819896fb)))) (q (q (q (w 0x18dc15cc2bf0571 0x9040e684ce8c6f 0x2472267c1370cc6 0x4bc3854b818556) (w 0xfa385c137044a 0x2dd4350403f80e2 0x15c413d85a496eb 0x13fc2398a0e9707)) (q (w 0x19042384b858962 0x2e262af8266970f 0x2e2e10582070c1d 0x2e361f283dd0c85) (w 0x1b0a5c4c2bb1711 0xa4c5744b8f8806 0xbf617e8b5695d3 0x161a5abc1350e75))) (q (q (w 0xaec4424b918a76 0x163c35c84e10abe 0x23ba5c9c57312ce 0x2e5635a86f10b7a) (w 0x1434185829f13a1 0x16ec07d834903fe 0xb0c08d810d0222 0x16f434986b90abe)) (q (w 0x27462b98b951726 0x16f434980cf0d71 0x1a4e5ca89d11726 0x1d2c1488adf10e5) (w 0xa417c487389a6 0x2b7e47786b293a3 0xe9401680290329 0x1bc45c986fc972b))))))) (q (q (q (q (q (q (w 0x1a4c37946f18df6 0xb2437886cb10e6 0xdd41c9839507ae 0x1b0a349c91f081a) (w 0x15d418546f18b86 0x119c4b3836906c6 0x1b0c34681230d8a 0x1b2c36486f1171e)) (q (w 0x1a4e2068693082a 0x8a426785d10cd9 0xe5411f891505b2 0x4dc5ca81370726) (w 0x1e5450683750d26 0x1a4e18b8522899f 0x1bb2345c68b0d2d 0x1a4c18146fb95be))) (q (q (w 0x16fc361469386a2 0x2d7436549158d9a 0x15cc3f786ac95bf 0x29fc275840d0d9a) (w 0xe4c1ef84450d96 0xdd456f8413081e 0x2dc2267c4cf0f2a 0x105420c841b06ea)) (q (w 0x1762267c4cf0f2a 0x8a40034adf8452 0xe5411f82d9000f 0x4dc5ca813706ea) (w 0x28341ba84cf05b3 0xe9406085ca899f 0xfa618a83e90caa 0xe925c9c0c10125)))) (q (q (q (w 0xfa455085d10182 0xe4c1ca87c1062a 0xfa61ba8a2716ae 0x94c0b1859d1499) (w 0xc4417a459d84aa 0x133c1f48794949b 0x1e1ba800687d3 0x57c20f88230935)) (q (w 0x18443a686490cba 0x63417c44cf8c86 0x7ba327c64f0936 0xac417c8191031a) (w 0x106c32786350c2a 0x133c19783350666 0x4bc14985830a86 0xf84003823f047a))) (q (q (w 0xdd43e0839307ca 0x81c1028360800f 0x19340ae82f9032e 0x576308874d0092) (w 0x57419789d10749 0x2e54097822702bb 0x8f4149815c8323 0x1c5ca812f0322)) (q (w 0x1f041c983e507c2 0xa545b4400786ea 0x8fc120853f044e 0x1c00081350026) (w 0xe4c1ca87c107ca 0x13fc555400786ea 0x1a0aec55b08e6 0xb641f48795141a))))) (q (q (q (q (w 0x193a003ca0d06ea 0x30419783330bb2 0x160c2a183a5099e 0xf841f2812f0526) (w 0xe4c39d87c1047a 0xdd41128a2716ae 0xb660b1849a8323 0x1c1f481910f29)) (q (w 0x1bea003c0071366 0x104c20d86eb122a 0x13b444a4191881a 0x18ec2fd43618b36) (w 0x133e2a6848687d3 0x193635985c30d71 0x1e0038a0d16e9 0x1ab434685b90d99))) (q (q (w 0x12c424345b98d42 0x1ae6060889a8c9f 0x16da44ac4e102a9 0x1264275853f121e) (w 0xc2a44dc16305b2 0x193a4e8c3ef07fe 0x624003464f88e6 0x283606f825c800f)) (q (w 0x1d02555c029032d 0x299a5b4c1e903ca 0x14ec2c44b95942a 0x299c19788c28b13) (w 0xbe2461c4c1161e 0x82408b40438086 0x52426b848e8413 0x8243074b97896e)))) (q (q (q (w 0xb144e142098bda 0x252a5ccc29d1387 0x242450c494b8abe 0x2e6e29d823a9433) (w 0x2e76135826916f9 0x162a4f5c4b313d5 0x3645624b9f9736 0x2e86117873301be)) (q (w 0x16dc5d1c1ff0221 0x21d40df855b057a 0x271616289c4974b 0x29c62ad82c514e1) (w 0x2e925d3c4eb0b6d 0x2d8434649c5938a 0x16f45cc872696c3 0x2e665ce8ba08e4f))) (q (q (w 0x2943468b630d59 0x27ae0a689ea814b 0x2924c8c2bb1321 0x212052c6a11732) (w 0x5ec0ff4b9980ee 0x1c641f086c2973b 0x1d3e069874e9743 0x2e9610a821b037d)) (q (w 0x174435c8b251725 0x89411f8395002e 0x179e2f38375144e 0xc541e481910c7d) (w 0x1a3c5b18375072a 0x6465d0871916c2 0x1ab2592c0f9037d 0x291c1ef86430bce)))))) (q (q (q (q (q (w 0x29438c83c90826 0x34161874e96c3 0x2e4e04b80a30d36 0x2e742dd4ba98e6a) (w 0xb0c2de872f0222 0x2d825cec0cf0236 0x190c2f380071752 0xf242098a4707be)) (q (w 0x2d8605281910e32 0x157c2b98b9d0df5 0x64420686b304da 0x2d8437580070d3a) (w 0xc541ca41919742 0x195a359c3c914ce 0x1acc17e865b0bce 0x6442f3c3750792))) (q (q (w 0x29438c8ba116c2 0x27ec0cf848e8323 0x904111812d0e66 0x1b1425f8585047a) (w 0xcbc36488c30a3a 0x110c1e48a670666 0xe54164811f14b2 0x10341ba839d071a)) (q (w 0x2df40c880a507ae 0x2d4356871907ca 0x50237dc375074a 0x71414c48c38bea) (w 0x17cc08c82270106 0x3c411f82410c56 0x4c00b80150cb6 0xe54197833505fa)))) (q (q (q (w 0x1c641ba8b550d66 0x560c88443014a 0x1bec00a868b0d29 0x2e4c35640158322) (w 0x286c36340838e6a 0x54003808285fb 0x172c14a88c2802b 0xb441698a1f0e76)) (q (w 0xf24533832f05ea 0x1c1d280c107ca 0x2d8c1ba8a270886 0x64438c80a5002a) (w 0x64422187190bce 0x2a7200ac0a5002a 0x543664083829a 0x45434140158f2a))) (q (q (w 0x6461af8682814b 0xcd621c84410615 0x12d427f821b0a59 0x196e27885208bcf) (w 0x5ba345c22f140d 0x29ac35c869583ca 0x1bee16982f68d67 0x283239ac9af165d)) (q (w 0xa3c0df48c382f2 0x281e00785d8851f 0x168a3bfc2d30efd 0x7cc0d24a1f89ea) (w 0x20845484a59853a 0xe52548c5631436 0xd8c2334a9d86ea 0x6fa5aac5c3165f))))) (q (q (q (q (w 0x2e5c5b0c2b90f5a 0x1d3a5b1c85d103e 0x1b1c00689e70552 0x25f45538009012e) (w 0x1b2440f85c508ce 0x16641ba857f16c6 0x21741eb82c9002a 0x1d3e1368123019e)) (q (w 0x18fa4bec5c30d95 0x106418a84150e9e 0x103454e80150836 0x5420a86c30e32) (w 0x106c20c8b208e9f 0x1ab2590c015082a 0x1cd4346474f8e9e 0x1d3c1ba82d3074a))) (q (q (w 0x2a7239ac015153a 0x1a6c38c87351642 0x133a003c795000e 0x133e4b384b709a6) (w 0x1c66305862f055d 0x5020ebc1d7037d 0x8fc11e87358392 0x1dfc52683028e9f)) (q (w 0xe945b780c10bb2 0x10640038375144e 0xe4c3ca80150836 0x2d44fd400786ea) (w 0x2084253401581d6 0x1e560e688ca86eb 0x91452c4a2783da 0x1f760a487dc848b)))) (q (q (q (w 0x119a52cc503094d 0x10cc273858f063e 0x22fa54ec5730b7e 0x170c4b348bf80b6) (w 0x2d8e27081be9643 0xb8a5bec1f30221 0xd4c4d643238646 0x12240118a349727)) (q (w 0x86445f4a358916 0x2ae62628ab8917f 0xa7a547ca7b151d 0x21b443a4b9783fa) (w 0x21d602380ec90db 0x2e7608881ff0b75 0x21a60a488690351 0x325d0c0170ec9))) (q (q (w 0xf743a64ba98376 0x11ec1ca4bab87ca 0x2eb60f288ce88f7 0x2ec65528baf84aa) (w 0x1eb248dc91b0999 0xafc13347ad857a 0x2ed60bd8a911767 0x2a82389c40d0e25)) (q (w 0xd8c28a4bb78c06 0x1e060b587808a2b 0x5021afc35f0a41 0x158c5da4ad595aa) (w 0xa641568626976b 0x8cc52c81be8c4f 0x158c15c82670aaa 0x2eee0e48b3a9773))))))))) (q (q (q (q (q (q (q (q (w 0xd6c17c4bbd84f6 0x18fe1aa863e977f 0x164a5e0c0bd1021 0x2b2c0b74bc3853e) (w 0x1c2e09a870a9597 0xe8e1d180b510b1 0x221242cc35b1095 0x22162b985b3068e)) (q (w 0x2e2a028c11500a1 0x2f165af81990c06 0x198a5e3c1fb04b9 0x122a51ec241147a) (w 0x129a44ac487112a 0x1cd43834bc98a1a 0x136c2f34bcb8e76 0x6fc3dc8bc88bcf))) (q (q (w 0xcd44e347b98ab6 0x2f3626d81be9793 0x15342bb89450b2e 0x7442964bcf8b26) (w 0x20e40df4bd189b6 0x1ca615e87289073 0x15342bb8945037d 0x2f560ee829e97a7)) (q (w 0x26aa5ebc2b90221 0x15dc5b149ab8962 0x138415c883896c7 0x102c2c748398b2a) (w 0x1c2c11d440b89be 0xc7e18f84e697b3 0xa7c2c98b630b2d 0xc7e18f858e89cf)))) (q (q (q (w 0x1ef25b1c1811765 0x14344134bb38092 0x2b662778ad897b7 0xb0c0678ba30fdd) (w 0x2f76097823a9747 0xe2a5b1c56316c5 0x2d8a04ac09507a6 0x1240cb43d38aa2)) (q (w 0x29a621a8a6897bf 0x2b1a401c3b91005 0x9a43454ac7876e 0x14d62e185348d17) (w 0x2512578c11f15e1 0x10fc49849458ac6 0x2a8e2af8aa29263 0x2b224b4c56112d1))) (q (q (w 0x10b45714ac98aca 0x29760b48a5c95c7 0x9125bcc55116f1 0x1435942438486) (w 0x91608e88be800b 0x20e2359c3bb15c5 0xaf44ab4839853e 0x2b8e2b982c5117f)) (q (w 0x2f325f0c33b0949 0xa7c2c985970aee 0x15142a88266979b 0x2f960e6851e97c7) (w 0x214615c885116c1 0x75a194c3290e85 0x218c123874302ae 0x8fa0abc26b10a6))))) (q (q (q (q (w 0x8bc0ab41d7826a 0x214e1b2846682af 0xb8a163cb7d058d 0x75450b48638636) (w 0xaea0eac4731356 0x179e2de8a2d0bce 0x1e865d287a10f71 0x1ee250bc54d0b25)) (q (w 0x2a425bec5550466 0x4dc51e4a9183fa 0x2f9e114823e947b 0x27fa0b8c02b02e1) (w 0x27fe25884d303aa 0x10161f984050615 0x2de2010c02105c1 0x19f438b4be9882a))) (q (q (w 0x222c34d467d8ae6 0xafc52186cc97d7 0x1b1427381810fca 0x1a8413b8409147a) (w 0x2bfa521c0070d7e 0x290c34d4bed816a 0xf0c4df4a438d5a 0x155c11a8183001a)) (q (w 0x9dc2b1826104ba 0xa7c26d859497df 0x171c3668be90c6e 0x18dc5f781b90586) (w 0x102413b8443073a 0x2fa65f680070d7e 0x2f165e28227047d 0x1ab434d8be91485)))) (q (q (q (w 0x2fa60c081be9487 0x198a521ca430d19 0x139c2cb86d3097e 0x18dc0dc8403054e) (w 0xaa450f44e78da2 0xa4413085670cd6 0x1b244dd8a970b1e 0x70436289ff09c2)) (q (w 0x2d741fd8637147a 0x158c13b84e70d86 0x1b4e09a8b5e89cf 0x11cc27089590919) (w 0x2f1409681370d8a 0x139c37886370d92 0x1c2488b4b1486 0x9dc05a8beb01d2))) (q (q (w 0x1ab434d8aff0d42 0x10c403c811089cf 0x72c0e1852293ff 0x139e273868c9487) (w 0x6fa5afc1f50351 0x158c51d41f383e6 0x1c35f4a3b82f6 0x158c2048bce978b)) (q (w 0x1ddc3c44beb978a 0x2fb635086c30d9a 0x179e2f38beb0522 0x129c1a88a33142d) (w 0x72427584f50c2a 0x14e41bd823f0b42 0x10543c48b830a82 0x1b0c2b186cd17da)))))) (q (q (q (q (q (w 0xd465e28a3f0d42 0x2e242da80b50e25 0x88c204867d0576 0xa445f6823d0ae6) (w 0x179c35086c906a2 0xd460bd8563178a 0x4b40d481d31161 0x1554119823f0f72)) (q (w 0x27ec2b9817b0446 0x152c2e645e782f6 0x1c142d082a909d6 0x158c20a87890a72) (w 0x8640c881ea8b9b 0x1ee409681a90406 0x88c2aa8233047e 0x3c405a804113f6))) (q (q (w 0x15cc2bf891f01d6 0x6460bd85cd0d9a 0x7ae04f898d0bcd 0x3642f3c0af0019) (w 0x1a0c0f580d981be 0x1c35f8191022a 0x6460bd85cd0d9a 0xa7c28682131065)) (q (w 0x88c00a81150d06 0x1b340c88291047a 0xd4435086c30b9a 0x2d7a00ac4e702f6) (w 0x8fc33d812d0686 0x5ec11185550a96 0x120418b8a848323 0x8e43ef8a1f0906)))) (q (q (q (w 0x28ea0f5c53b0a7e 0x158c2aa81911082 0x8e65488aa68323 0x2ee4133893717a1) (w 0x2d43f543518ac6 0x8f4111853b06a2 0x158c2e18bcf0522 0xdd4437435182f6)) (q (w 0x8fc11381ea86eb 0x15341ba41eb8482 0x13ac1ae851c86eb 0x2bc00680330952) (w 0x110c0bd8119013e 0x1e418544818d92 0x173c2f584808907 0x3c407680b9017a))) (q (q (w 0x12fc0e981a90082 0x1afc1fd817b0b2a 0x2f433341d3800e 0x14ec0208a1f01da) (w 0xa440e8823d0352 0x4b409e837503a6 0xaa415c81c103d6 0x2ed41338b630d8a)) (q (w 0x644364817b0ac6 0x1c35f83fb06a2 0x2d7406c839d1512 0x1a8400386bf0886) (w 0x2a5a00ac01509ce 0x6462a885570f6a 0x40a0e9c9830b29 0x68c14f8067020e))))) (q (q (q (q (w 0x98c5b182b90342 0x41e0bd856304ce 0x914502845710a1 0x29d42c98983001a) (w 0x155c11e8291015e 0x12cc08382230aa2 0x68e04f811f07f6 0x68c0f5c8130d05)) (q (w 0x1c35f84b50d92 0x68e00386bf01b2 0x4f452782d50ea1 0xdd620a83a686a3) (w 0xe6c032831b05c9 0x1cbc2ab81a1137e 0x1024259817b020e 0x37c2f342e5813e))) (q (q (w 0x1a0c1ba86cd05ca 0x3b408981150082 0x1c35f809f01d6 0x44c083868285cb) (w 0x171c4d180c50322 0x1b242598599082a 0x1afc20486c3096a 0xa440e940c5800e)) (q (w 0x155c11e89bf0736 0x1b342b989fb0446 0x102417280b5018a 0x12cc00386bf02f6) (w 0x1a840d183c30d86 0x1ab4273839d002a 0x11c56540158d1a 0x297c383827b03ca)))) (q (q (q (w 0x89439d825304aa 0x124435080c5817e 0x32083c0150312 0x24a40624191813e) (w 0x68e05f82250e76 0x297c0d18aaf0d31 0x1a3400a8491020e 0x41e06183a6802b)) (q (w 0x2aea0d1c4091785 0x74e2b3892b0aa2 0x2dea172c2dd0615 0x47c5aa43758b9e) (w 0x74e0c081d28903 0x16f42b987e50345 0x7c00d808689cf 0x10e1ae80428bcf))) (q (q (w 0x1e3233dc37d1581 0x52389c2ad02b6 0x1c40434751814e 0x16740f28614810f) (w 0x30453586b90cf6 0x8944d9870b06fa 0xdf639d87070392 0xdf42cec0c31175)) (q (w 0x175c1b0437d844a 0x94c35c8161073e 0xaac52d892f1706 0x1cec4d9813506fa) (w 0xda4185437d844a 0x11ac19e865f073f 0x48c2e183bd07f6 0x164c1e98bcc867b))))))) (q (q (q (q (q (q (w 0x1ae6404880a87a7 0x24fa3c4c1370481 0x12fc40e47b58c2a 0x1c3a886be8f73) (w 0x1fae067872e8fcb 0x68a404c22514a5 0x15cc4bb83351386 0x134c25881d48347)) (q (w 0x207629e83a083ab 0x2cf2420c3530cb1 0xaf44e7486f86b6 0x24a61c285589177) (w 0x23a2495c5410741 0x15d4172493783be 0x2efa267c967099e 0x2b6c373493f80a6))) (q (q (w 0x260e351869d0dca 0x271a4dfc3fb1479 0x13ac3904a05884a 0x2e9428481be942f) (w 0x134c2a685770fba 0x109c3e94509896e 0x1f4e1fd8575070a 0x12d427587210d8d)) (q (w 0x15dc5d285350a62 0xc2c26c836908b2 0x116636283fb0fa6 0x1f4e15c88c30019) (w 0x12061fd84310901 0xe82267c509099d 0x58c55e4509901e 0x3ac0898a9c901f)))) (q (q (q (w 0x16645ae48c387f6 0x20441548ba69467 0x26da51dc0bf114e 0x4043a24a5386e6) (w 0x2b3c4714a5f87f6 0x29244058903059a 0xe9a166c46f026e 0x28ee05f8a3b081a)) (q (w 0x1782351c0b10d45 0x12fc275874317a2 0x240c39084b90d5a 0x1b1409b84911366) (w 0x2f2436344b98d36 0x12e64bb85730972 0x17861618a0b0e41 0x22fa34cc0b10d31))) (q (q (w 0x1a6245fc5b71386 0x22ec1854699916a 0x1c9c4e183f312ae 0x25dc2b986a7066a) (w 0x1a6634c84e789ce 0xc2c1f984390e4d 0x1a643528ae3139e 0x178434f469992ee)) (q (w 0x15cc19a88be8bc3 0x1a644bb85e1142e 0x139e25c84e70972 0xaec32f88850615) (w 0x157c0ab89470786 0x1a6427386b50d4a 0x55e1ce89770972 0xb3225cc9b30d35))))) (q (q (q (q (w 0x1c842a0837b09ee 0x1b3420a84e78742 0x178634d85170afe 0x1e24148840907a5) (w 0x1b1c3568015019e 0xf4e2f082370d36 0x10641818adf0599 0x2be4273831705aa)) (q (w 0xcb437389831492 0x28f420286ed0fca 0x15fc25c83d30d3a 0x1b1411b81570a2e) (w 0xb3605886a082af 0x12fc35c415782ae 0x4dc2c987170522 0x15fc39142d58ae6))) (q (q (w 0xf4e20484770a2e 0x167433d82ab17b1 0x24e41d34405844a 0x101435686c7107a) (w 0x134c54b823703aa 0xaa43a582910a8a 0x10544b385670b4a 0xa9435041d587a6)) (q (w 0x7563a581d5054b 0x8ec2ce891d0e15 0x8ee112867b080a 0x55c34d840903a9) (w 0x2340e8893283ab 0x1a3c34280790242 0xd2c020805700aa 0xb2417282f505ee)))) (q (q (q (w 0x15dc0ea869d10e6 0x1a8c0ab89670aea 0x1d2a0eac40903aa 0x55e0ab81d50812) (w 0x10243628a3d0599 0xcd44a541d58d36 0xa4438343d38d5a 0x137c33e857307a6)) (q (w 0x102436682a50e2e 0xf4e3668a3f03aa 0x1d9c40a8285055d 0x10162b38922850b) (w 0x1b1c40a85390745 0x8ec356801504ee 0xa4420a80a7046e 0x55c1e9869b0d92))) (q (q (w 0x14e41d043a3854a 0xdf411d44b9902a 0x74c35682cd082a 0x15dc40a81bf0d8e) (w 0x165c2c984e10ace 0x1a6c3648ae1082a 0x7540ab83d30746 0x2054202885a82af)) (q (w 0x55e0ab86c283a7 0x29020eac04d135d 0x54363423b80e2 0x1d9c0f2828486fb) (w 0x7b427d42859672 0x14e438283a38b42 0x123c23984ba87a7 0xb2425f812d091a)))))) (q (q (q (q (q (w 0x15442585230332 0x17a408b420d841a 0x26dc17b44058c1a 0x1054273c3a106e6) (w 0x1efc204857f123e 0xf0c34d868d00ae 0x110c0ab839d014e 0x14f450c83a689f7)) (q (w 0xd9c18545758742 0x180c57586428b3b 0xe842ba853906f6 0xbf617e86ac8aeb) (w 0x2d0a2f0c9a30d91 0x7a44c7460d8182 0x197e39088350c22 0xbe417a801305b5))) (q (q (w 0x1a3e55086390cfb 0xbe457d8bb714c9 0x1c8441a846f09e2 0xc5434744f186b2) (w 0x197a347c45305ea 0x153425746598cb2 0x247c0d186c88d33 0xbd20d1c5990afe)) (q (w 0x2fc20483a514a6 0xf0c0d183590d1a 0x1a760538443073a 0x114c28e83191155) (w 0x1a9620a86cc8d47 0x1e9c353c0a70d19 0xa7234ec69d0d4a 0x8bc13482a31322)))) (q (q (q (w 0x13c434746a58abe 0x268c0d144f186b2 0x6242ba86cc8d73 0x1ae4545869d09f6) (w 0x15d4053837c8aeb 0x443308a1886fb 0x15d607580f1135e 0x198620784130d45)) (q (w 0x15d618186090ae9 0x104c20a86590d1d 0xd4c1be8007081e 0x1a7427d81890aea) (w 0x1a9c1be840f0826 0x62434e837d09e2 0x1982278c00709f6 0x16f427586a906b2))) (q (q (w 0xb0c47785730b76 0x13c434f86ab0abe 0x103434e80070afe 0x1a8a278c37d082a) (w 0x16f427586f506b2 0xb0c47785730b76 0x13c435b86f90abe 0x103420a8413081e)) (q (w 0x1c2bf801506fa 0x1ab21bec69d014e 0x2c41be44f18d3a 0x1a9c50e81a286fb) (w 0x1cf407484e68347 0x5cc41984eb0786 0x2542273c21f073a 0x263403282450a52))))) (q (q (q (q (w 0x2f34057809f001a 0x1b24204821f09ce 0x13ec22186cd0d06 0x1a9c1be8115014e) (w 0x5b2122c1a309e2 0x237c318802d0766 0x74c1428b390e7a 0x1b342e3840909da)) (q (w 0x110c0d182450a2e 0x68e34e84fb0312 0x74e2bf891f16d5 0x157c16180d91739) (w 0x145c36681130ae6 0x74e206841503a6 0x540e981a30d8d 0x13c41be869d014e))) (q (q (w 0xcf434641a38162 0x1b144df86a083a7 0x68c3788156848b 0xa1616487ae82af) (w 0x55c34d85c30489 0x15c4ac8872848b 0x1a3434d82450d42 0x55c2e183fb067a)) (q (w 0x68c36141578162 0x1db416a86cc848b 0xfec36486c50d42 0x1a6c12281570d8e) (w 0xc0c503889485ab 0x125424d846d02ca 0x23e4164830f095a 0x13b454087af14ae)))) (q (q (q (w 0x1a344078b5d067b 0x1b1c0d186c9014e 0x1a6c0ab84bb05aa 0xd2c3bd889485ab) (w 0xef409184630042 0x1b14236833d0d1a 0x12e4206876d092a 0x245436386c909da)) (q (w 0x12ec0d1869b05aa 0x2c412283fb02ae 0x55e09284668043 0x16fc18f8a5f08d5) (w 0x1f5216ac3fb0ae6 0x37c133431f870a 0x1bc42408458867b 0x74c122437d8346))) (q (q (w 0x11663b686cc83a7 0x74c36486c505aa 0x74e3468245077a 0xb56122837d0041) (w 0x1d1414887071465 0xdf60d186c307f6 0x1a9435680bf1185 0xfec3a2837d0d42)) (q (w 0x1b2422c81a30d86 0x840e982d50d8a 0xb56027895283a7 0x2c821beca570c0d) (w 0xef62e183fb099e 0x1b3222cc6a50105 0x68c5ae446b9476 0x12060d1891508d6)))))))) (q (q (q (q (q (q (q (w 0x12e61d3859f1021 0xbe2267c0bf154a 0x18442e78355009e 0x168c0f2816d0c02) (w 0x2a0424a849b0a6e 0x1b2427684ad1782 0x62452b8481099e 0x1ab20b6c245077a)) (q (w 0x1a84366845908d6 0x1a9c0b681a3122a 0x229a0d1c02103a6 0x1f4a122c0bf0972) (w 0x20c13480a10546 0x91435086ad0166 0x74c35381a302da 0x13c17b40218042))) (q (q (w 0x19742e782cf0107 0xdec199841f14ce 0x20dc4de8811074e 0x1b1a0b6ca57017e) (w 0xcf2010c7510042 0x158c12f41a38306 0x820e9c17b04d2 0xd0c28840218162)) (q (w 0x2f8c1da81fb0946 0x157c2da85b70a9e 0x97e168896a83f7 0x1522167c55712bd) (w 0xf842c5433d8752 0xe0c1db83aa8753 0x107e2808866877b 0x2c2a22cc7770725)))) (q (q (q (w 0x35c133446b82b6 0xc5e18b84cc8903 0x12b64c5832f1039 0x129c252803d0309) (w 0x133e2df88a48973 0x1b021f7c3ef13b5 0x2bda273c6bf0042 0x8f4014804f044a)) (q (w 0x99a278c0eb01e2 0x77c0cc44fb807a 0x144609b80570fe2 0x1ba294c2d11221) (w 0x12ba037c103003a 0x2942081c47317d2 0x10b423245758aba 0xfbe21183ee8b3f))) (q (q (w 0xc7a303c545111d 0xcfc507431f87ea 0xc6e18d837112ca 0xfd628582e7141d) (w 0x9822f0c5e10d85 0xae40718a010336 0x10ac5a8419b8aca 0x15cc2e346098aba)) (q (w 0x6a232cc5970b2a 0x6e0a7848b0036 0x53e5c2803d02b9 0xc0a330c29517b9) (w 0x4c43d468f87b6 0x3c41cb83930052 0x1c357469d81d6 0x1c360469f8d62))))) (q (q (q (q (w 0x832352c4e70d47 0x19c426846a786ba 0x8436846a98c2a 0x134c4d546ab800e) (w 0x1bc618a8a4c8d73 0x15d237ac7250839 0x137c24645758856 0xd141a48a36891b)) (q (w 0x126a1a4c1110aba 0xde41c9416b82d6 0x1c8e1a281108e2f 0x2baa392c33b05e1) (w 0x1c9e27b84950a6e 0x24ba30bc617041d 0x1314381473d8556 0x160c11e47458596))) (q (q (w 0xf843e345838a76 0x1dde215883a8ea3 0x11923c4c31d08c9 0x38c4fd43ed87da) (w 0x1f1e1a7887a8f4f 0x1f4e572853d118d 0x1d6c23f47d585a2 0x38c428475b87ae)) (q (w 0xeec068875c8fcb 0x1fc621f83b48ebb 0x1fb23a2c3e50e89 0xedc1cd48118ad2) (w 0xa5409d8b9a903b 0x2c3c1d0413b900a 0x108c4e9483386f6 0x15ec3d08a0e906f)))) (q (q (q (w 0x13fc25a854d0af2 0xe923d0c5c1138e 0x1cc41c8483d8a72 0x13c023837c8723) (w 0x107e173841e86fb 0xeb2398c4d5090d 0x3ba425c343068e 0x1f82433c047005a)) (q (w 0xa4c23547e1808e 0x223e5d78252910b 0x18fa44ac30f05b5 0x108c4fb463f869e) (w 0x7140e18240914b 0x14ce2e08532914f 0x3245ac36d12f1 0x224406dc0e101b6))) (q (q (w 0xde1a280369123 0x22ee15582ad1195 0x107a45fc3590a39 0x1354327441f8ac2) (w 0xe6a463c2e51187 0x27b41784407880e 0x15941da48ef9326 0x11c2e8490381c6)) (q (w 0x15944d0491d809e 0x2e140a782ee9247 0x251e48489869273 0x164e2ca85250b25) (w 0x2e9410d82330335 0x221e44384888337 0x133a3f4c0b50fd1 0x157447644cf8856)))))) (q (q (q (q (q (w 0x252e282843b11db 0x107a4a9cb6f0285 0xe8c2d2441f8962 0x16602c80868747) (w 0x11323f2c11d0fc9 0x1ce24abc417069a 0x1c7c13d8587144e 0x2a7a4b2c5690e02)) (q (w 0x27324b5c4730966 0x374131497985da 0x6424c1c565046a 0x7242424191815e) (w 0x261e4448642890b 0x22a4c5c11513bd 0x15e44b9498f80e2 0x25de2de897692e7))) (q (q (w 0x16d40ec81fd0ef9 0x26462de81d98ae6 0x190a4c9c0e113c1 0x7f428949a1923a) (w 0x11cc25987dc935f 0x7c19382e28fbb 0xa1c0e881f2803f 0x7ce3a480f083a3)) (q (w 0x11f418b89851129 0x245a143c0170396 0x38c1d785571666 0xbbc1a08962864f) (w 0x1b6400386e0922f 0x7f60fe826692c7 0x209e2b18181104e 0x121a4c2c1531469)))) (q (q (q (w 0x134c5e985930646 0xbac4138513053a 0x60c33a84a70076 0x11cc515822f0ac6) (w 0x1b42175c09d001a 0xc8e3608a39000e 0x164e37180070db5 0x261417543238646)) (q (w 0xc8c36582eb88e6 0x60c4c2800c8647 0x2742398563094e 0x25414e828e936f) (w 0x29842b9850d0576 0x8bc2398a2b05d6 0x54c1714095936e 0xc1c27487830912))) (q (q (w 0x158c3d285590716 0x25404e822f08e6 0x28d204ac9b709fe 0x1182147c47302a2) (w 0xb8c24385250a4e 0xe2c1e883cf060e 0xf04191828d0ab2 0xec410826b04ce)) (q (w 0x158c0c186750376 0x13ac04e822f08e6 0x6fc04e800d136e 0x11cc4c2828f012a) (w 0x209c58c8674812b 0x11cc04a81810a1e 0xc2a04ac9b7045e 0x15641c282e50e62))))) (q (q (q (q (w 0xbbc01d8267051a 0x269c0df822f0946 0x158c04a8473128a 0x54c00641bb8a02) (w 0x32147c183051b 0x60c14782e185c2 0x2740dd84ab051f 0x6ee2b1809508e6)) (q (w 0xb86006815305c1 0x274239828f094d 0x122a147c563012a 0xaec2ac81510732) (w 0x209c13388210b5a 0xb840c186750076 0x25404e822f08e6 0xa3c0dd828f0ac6))) (q (q (w 0x158c1768b76812b 0x8e011800c8377 0x274011828d0915 0x8e23980950376) (w 0x256176809d0019 0x1232146c3870f31 0x252147c30b05be 0x54c1474095815a)) (q (w 0xb863d7868c851f 0x119a171c09d1589 0xbae1a582f30f92 0x1a8a177c9830019) (w 0x2a0a04ac6bf012a 0x1afa183c0fb084e 0x2c404a43238d46 0xd1c2d589ae812b)))) (q (q (q (w 0x60c1da84af1402 0x15644b6856301ca 0x8bc23985630706 0x2c604a80230962) (w 0x6fc081818103f9 0x40e04a822f0ac6 0x288a0d1c5630345 0xaec0d141fd82a2)) (q (w 0x6f611781bd0a26 0x12bc0de80df0205 0x158c059800d0306 0x28404a80230962) (w 0x11cc16e81fd060a 0x16b4494830a837b 0x1b2c3a086cd0a16 0x8bc15484eb0d4a))) (q (q (w 0x158c0c184af037a 0x68c058809508e6 0x34c42740b1845e 0x2c4059800c81a7) (w 0x34c00640a18142 0x26411780a904d6 0x1c07186c08163 0x2d9a059c0a10d7e)) (q (w 0x99c27582a90e82 0x8bc2b18249095e 0x6f60c182e281a7 0x1b2c04a847301a6) (w 0xc940fe40d38166 0x10a4081830b0546 0xed41e2857708ae 0xa341c488190ab2))))))) (q (q (q (q (q (q (w 0x28405980b10d4a 0x11cc11780d3012a 0x26bc13341038ac6 0xa3c0068183095e) (w 0x25405986a5051a 0x8bc06980230962 0xb76081856308e6 0xc962c8845b0b29)) (q (w 0xa7419284e10571 0x8bc24f850f04ce 0xeb42b183b50a9e 0x2cc35282dd0852) (w 0xe16011809501a6 0xe2e340886b032d 0x22603c83650111 0x64044838b0d35))) (q (q (w 0xc942708221003a 0x6040c1829d001a 0x153c1c284af02b2 0x1a9421483b5075a) (w 0x12cc04a80b30162 0x11cc06980230962 0x6616e81030ac6 0xf1442581bd095d)) (q (w 0x2c435282dd0032 0x34c04a80a10166 0x99a00cc56308e6 0x340c184af0b5e) (w 0x1a94146843b051e 0x8bc06980950166 0x64081856308e6 0xeb43b483c4803b)))) (q (q (q (w 0x1a9400c8573003a 0x28406980b30162 0x155c2034019812a 0x8e168878e803b) (w 0x1e52044c233039d 0x295435c409584f6 0x1a6a050c4d30c9e 0x2c636186c90f42)) (q (w 0x2ce41a84fd0e41 0x1142069c55d0eed 0x40e545844f151a 0x606129869504a9) (w 0x6f620185bf03b1 0x28c20e7c8a506d5 0x88637887970626 0x1c04146c1ed0e71))) (q (q (w 0x43e07c810e851f 0x27fa16ec42d1659 0x15942404325824a 0xe661c38836870b) (w 0x21421a4c4410691 0xb441c843c1823a 0xdf602b837c8723 0x12e21e7c1890d4d)) (q (w 0xf4629784a703e2 0x101e2e085791409 0x15343d281f1094d 0x2e1c2a141f18ab6) (w 0x2b740e587848883 0xf242c54457852a 0xd4c591445b8ad6 0x11c44c85d888c3))))) (q (q (q (q (w 0x64a240c0f1009e 0x9ec129448d91f6 0x10ac4e9449f84fa 0x170c4dd44ab8aba) (w 0x53443183d08973 0x26ac239856102a6 0x20aa1e8c4b10c9e 0x1b52274c42d0f12)) (q (w 0x1ada27ec0070042 0x1aa428e450f8aca 0x149e3e086f48a27 0x1ce227ec4fd0dbd) (w 0x22c2198c331065e 0x7b424d456b853e 0x225417b45ab83ca 0x109c1f645ad85f2))) (q (q (w 0x3ec1f883d487db 0x15e421c85b487ab 0x2a404c8ba887e3 0x224c1cb4439845e) (w 0x19d611787708b5f 0x192e1ee83e50c95 0x75607581d501e1 0x132e2658acf15b9)) (q (w 0x205a340c415051d 0x10fc2d8469585e2 0x1cc610e89328d4f 0x15a43cb80950b15) (w 0x1da603387f4812b 0x16ea0fdc0e303f5 0x17223b8c3b50946 0x7c0ed47778ae6)))) (q (q (q (w 0x77c0f1849a8f07 0x113418985868937 0x24243bf478987c6 0x1e5626a852e8f1f) (w 0xbea3ccc4111571 0x2ec43a47a1809e 0x1fd605188908f93 0x185a40bc30912e5)) (q (w 0x71e28e8521038e 0x185e068872313a1 0x99605480cd04c9 0x2cba246c15b0919) (w 0xc543d94723885e 0x1094217830a8f67 0x11cc25889a6884b 0x156c2bc85b4885f))) (q (q (w 0x1d8e2e187629033 0x29ca410c7b30e99 0x374133482786b2 0x158c4b5800d046a) (w 0x20de463830a906b 0x205a06ac0d512f1 0xc5c1cb4817886a 0x145628a852c909f)) (q (w 0x2dc05d870b0e75 0x58c3c688090556 0xf5621383d48a5b 0x13e40b48a5d03dd) (w 0x22220b4c2ad03ce 0xa4c46b41ef83e6 0x127c0f28bba884f 0x16ea129c25504a6)))))) (q (q (q (q (q (w 0x7943c046998d32 0x1c2e112871504aa 0x1a5a3c0cbab0725 0xb244f9485181da) (w 0x2c443a64863897e 0x224e0e5824090eb 0x1c0244cc29515ba 0xcfc1b848b18e32)) (q (w 0xb7e16f830a86e3 0x1ec42ed87b10729 0xc841b845db8d6a 0x38c0e784628643) (w 0x1e6c35f4371885a 0x239435048c78d8a 0x219e433837491af 0x140628082e70951))) (q (q (w 0x21d2472c43f1121 0x10042324875900a 0xa5444248fb8252 0x1660908058910b) (w 0x1bd2456c8ad08a1 0x10ec3be49298ade 0x13cc55c477d8a16 0x1b7621686dc9267)) (q (w 0x147c291831115b1 0x11a609484688623 0x19f21cdc2e50735 0x2f2a33ec4c1098a) (w 0x1eaa4a2c5d70bf6 0x14c62d885310ace 0x1a8247bc8f71681 0x13c076487790ee)))) (q (q (q (w 0x9be13786a092d7 0x8fa4b6c47d072d 0x11ee29f853d08f6 0x237e27a88df0a41) (w 0x1fcc04280330e49 0x1e5a392c03700ce 0xf8411083a9127a 0x24f620b84110ad2)) (q (w 0x111430886730745 0xda43b14973869a 0x141c4f485b28ec7 0x21b621f886c8b67) (w 0x23ba4bcca571341 0x1482477c309086a 0x216a4c2c4f511ba 0xd5417d485b8396))) (q (q (w 0x51435049a78f66 0x91e12386a0828b 0x1a82056c0ad0d41 0x264350409d813a) (w 0x2a605486a08133 0x1a820a5c14b0d41 0x9ac350426984d2 0x8be11786a084d7)) (q (w 0x1a82118c2310d41 0x534350429b8536 0x5460a886a0829b 0x9da0a9c1530d41) (w 0x8dc1394277846e 0x9c611b827084e7 0x1a820aac23702a9 0x1d4c35042a38546))))) (q (q (q (q (w 0x1ede3db86a08ea7 0x1a823e5c7cb0d41 0x217c350429d853a 0x215642a86a090bf) (w 0x1a82423c8470d41 0xa8435049319262 0x85e10b86a08543 0x1a824d7c9f10d41)) (q (w 0x2c5435049b79532 0x215e42b86a09377 0x1a824dfcb670d41 0x27ac350468b8d16) (w 0x90e12186a09387 0x520e9c1d30d41 0x7f43504015846e 0x8de17186a083fb))) (q (q (w 0x1a8200cc0190d41 0x19d435042e387a2 0x10e621c86a087a3 0x1a82132c2650d41) (w 0x443ec442f885e 0xdb404740138026 0x1c0419986f4811f 0xbe233ac5690b46)) (q (w 0x222407646a18662 0x273e5d08240939b 0x9021e7c517079d 0x237458b49db825e) (w 0x2a6c28f8b0f04f6 0x2ca439c874115ba 0x1ddc2db49df8ad2 0x12a23bbc55b0b76)))) (q (q (q (w 0x1d5c2a6855304b6 0xb9c21d83f50a16 0x15ec118855884b7 0xedc1c1839a8877) (w 0x12a62ae894c8737 0x16c22acc11f14f1 0x16c62ae8579086a 0x12e456389dd14f9)) (q (w 0x1d5e1ce84e68973 0x1bac37082dd0d75 0xb74273494d8db2 0x253436186ad0d7e) (w 0x1d5e3ab86ca929b 0xc944e8494d929a 0xd2c1ae84670d06 0x2d824eec6c90a42))) (q (q (w 0x2786191842d01c6 0x1ff40cf85150edd 0x1ab42b28a0104c2 0x27420cfc4db0312) (w 0x155c54b83b5068a 0x66c4f084db033e 0x4442b2859913ba 0x1ab419180e3085a)) (q (w 0x1544517823c8337 0x149c59c419f8446 0x67c50087fd0d8e 0xd74341832513a2) (w 0x148425f834f0626 0x66c4be86c90a3e 0x26ec0c486c3000e 0x1b2c19180e30aca)))))))))) (q (q (q (q (q (q (w 0x1b0c08f86ad071a 0xeec30b83708337 0x1a3434181230eba 0x1a6c0cb805700aa) (w 0x1594361842d0336 0x1ab41c686cb0646 0x7840f281ed129a 0x15615481dd055a)) (q (w 0x22420cdc01911ad 0xc9621683b7015e 0x1ac27184010655 0xcae1c383d480d7) (w 0x2de431b806b0616 0x9dc57f80b50a4e 0xd3c1ae80190d06 0x1b1416482cb0696))) (q (q (w 0x15c4cd82f711f2 0x39c221839d0d36 0x1ae36483250d7e 0x8e40fa801b1069) (w 0x5ec23984b3154e 0x99c28c87ba8037 0x12fc0cf8a4b0fa2 0x11fc365853907ae)) (q (w 0x11ec3e9881f072e 0x1e7436282490ac2 0x6940e88876833f 0x37447a898d0296) (w 0x8bc0e9868b04d2 0x1e744dc8683033e 0x1664035817b0036 0x6e36483250d7e)))) (q (q (q (w 0x9a44c6824310ed 0x1ae117817b03a6 0x171440883d702ad 0x52e2cc86c90d96) (w 0x2c03587af0d35 0xc9435f80190f3a 0xe240dd800c8017 0x1a2c1da84bd0aa6)) (q (w 0xd940a5800b11ea 0x1b143ce89b90d06 0x1afc21685610032 0x6c17386c9064a) (w 0x13d41058b0c8017 0xaa42d3880d0b4a 0x1524130852702b2 0x286c18a869b04ee))) (q (q (w 0xdcc40f8393072a 0x15841ce83b50aae 0xbf40cf406b81ce 0x2d457f869b0ffa) (w 0xcb4173800b00d6 0x1afc22184910036 0x1b24124842d064a 0xc9447086be8017)) (q (w 0x8fc14287e28037 0x2c366895f0446 0x624073801904ee 0x29da035c01b08e6) (w 0x38c00586cd059e 0x39c00d801904ee 0x1284397414b8312 0x38c00586cd0296))))) (q (q (q (q (w 0x39c00d801904ee 0x21a200dc06b0312 0x2df40068149108a 0x2682035c473046a) (w 0xf741bc814b869e 0xe5c1ca82f705ea 0xbac45e848e82af 0x1d1420081570592)) (q (w 0x16a43ee81490d96 0x13ac03582671712 0x130c0a5406b954e 0x1f444cd837906ee) (w 0xbb403586c5103e 0x10b42b0825b12d2 0x15d2035c3250d7e 0xdcc36583b5093a))) (q (q (w 0x12cc362881f0faa 0x6c34d87fd00d6 0x92400586cd01c6 0x10b419286bf0ac2) (w 0x130c3e3400b8d92 0x1b1440f82d50fa2 0x21ec3bf80828037 0xddc1bc834f06aa)) (q (w 0xb4c4a289c280d7 0xde403582f50592 0x2dc0c0406b88ee 0x2f2c2fa85ff0b96) (w 0xb2416989c3044a 0x124434d806b072a 0x462035c4770f92 0x2dc16985d10bda)))) (q (q (q (w 0x3c407682f706ba 0x6c035805711f2 0x1ab419286bf0f92 0x1fd200dc4430d92) (w 0x1d1a035c3bb085a 0x15041bc8255128e 0x52e0978b7e8107 0x13320abc0d10769)) (q (w 0x26143cc417b8632 0x7a40f6878c833f 0x74e103852103a3 0x2ba4588813702f5) (w 0x21ec572417b8366 0x7d6103865a83db 0x123a01dc03b09f5 0x2522111c4d702a2))) (q (q (w 0x13bc28442398a8e 0x26d40a042438826 0x99e2e089c884b7 0x17544ad828d0ebd) (w 0x255c334866f1276 0x168a146c585099a 0x12fc46242cf83a2 0xa4411e82a485fb)) (q (w 0xc562d08b650a76 0x1e2413d81cd0519 0x1c041d483e10f2e 0x2eac4a1428d8ad2) (w 0x15e419543458e9a 0x2b7426383448657 0x10fc2e38a96868b 0xa9c14f83c116c6)))))) (q (q (q (q (q (w 0xd3c28e43658cb2 0xf061dd892286e3 0x2c02209cb6d0ba5 0x29ec59b44a186f2) (w 0xbd2271c4ed130a 0xc9a27dc2cb06a6 0x77c59b43278aca 0x2c745a641df91ba)) (q (w 0xf7c210432f865e 0x145622983d90a13 0x5041bb82cb1369 0x174c1c98397002e) (w 0x95c0b388ca8a3f 0x1c520b3c0bb093e 0x1a7212bc78d005a 0x18fa24fc397061e))) (q (q (w 0x25fc32145a986b2 0x18245cb85968c2f 0x18fe20185bf0aea 0x159c29b899f0b29) (w 0x12160e684848cb7 0x11fc29b897305e9 0x25fc1ef88e30a52 0x1dbe2c283968d17)) (q (w 0x214a1ffc3ff0ea9 0x24840f644318862 0xb4423d813d072e 0x1d5619f8be0827b) (w 0xb4439d8acd0279 0x4f6112846f128e 0xed23c4c02b1335 0xb3a079c3ab01e6)))) (q (q (q (w 0x62410642cf855a 0x13dc20d8336841b 0xafc50043378662 0x14c20bfc0e502fe) (w 0x2ec2e543ab87ae 0xac0c04531816e 0x17fc29887e701da 0x1b0a015cbcb0bea)) (q (w 0x10ac05841818036 0xb7c4ce40b18d86 0x89401542df8616 0x6be0d7869a8057) (w 0x23420a6c14d0d35 0x17fe36d86d7107e 0x113a3ccc0d7136d 0x1a6a3ddc4610842))) (q (q (w 0x6ac34d405d80ba 0x1f1e13d892e8357 0x1f4e06b826b10bd 0x1a9e2b9855d0d4d) (w 0x287a3dac3330f69 0x131446247dd80aa 0x204603480868fc7 0x20d626487b31221)) (q (w 0xffa422c7c10839 0x15cc19443ff8b86 0x1ac4010869e8653 0x16bc4848afe8d3f) (w 0x298c0e489a50a3e 0x214e2e984591332 0x16bc48e890901d9 0x26941bc82cb0c86))))) (q (q (w 0x298c1c983970f82 0x21a6438859490bf 0x1142438c2570b5d 0x3443f848e185e6) (w 0x10f44ea47f18aba 0x205e2ae881691c7 0x1df2391c5c10e45 0x1574477477d8ab6)) (w 0x10c6092843091df 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,10847144930335655264275),(3,712789),(4,1253509),(5,8855477610603995389977),(9,46732801024005),(10,1139537709519003701),(12,127008962437172),(13,8855477610603995381785),(14,972894631259308211),(15,14228693133),(16,16980287575),(17,59380406648917),(18,116561924366501),(21,30831297996714905113403396),(23,999917878961578119),(27,15436669071),(28,7969822193993922060423),(29,9076694405056833142919),(31,7305658333200229924999),(33,7583440903),(40,53329065615377),(42,572025328839942191),(44,936832844864520327),(46,84121834545192),(50,936845489315389576),(53,127008694263961),(55,66498447197157976790220944),(62,8301967182757513920662),(63,113260906021007),(65,2089330851418863430236513182613508),(67,7674566190327542120583),(68,860288146155643045),(71,72845344589573133771571336),(74,4686035995257410584622),(76,10268860468),(78,1204276),(80,9335137995816192155860),(82,79171347030041),(84,10268745780),(86,1089588),(88,9408879927310810873896),(89,13503584177088004661326),(98,3763527634444456624153),(99,84023517582450822507331602),(101,3173083187703512612868),(102,100615582834820),(105,1148541614467752086),(106,8523368657784918974599),(108,14295687319),(109,14429642884),(121,74357129229057803179991193),(129,37782510954677715259981856),(131,51682885427207),(135,999903583431557262),(156,454917444138770437),(157,563012082606710829),(158,463926292661067829),(162,95119098552372),(165,490921499461754888),(166,125905154768936),(167,1148550411634647175),(168,125905692565556),(169,125905155432500),(170,774711505958502453),(171,9076798001593970114713),(174,1148550411634647206),(179,18740600954530314533937159),(180,572013781216280623),(181,60480052191239),(182,4649043430118823223321),(184,10847144912193109417993),(189,110016861775403971802210345),(191,968374537145409671),(192,8855477605104221945881),(200,1745030),(205,1040432122726522905),(207,21104030036377521703014940302641840186),(209,1040435979809603719),(213,8560118003803140194344),(215,8560118009300698333224),(219,220455974060076),(221,8560329705974398378119),(222,1148557009711014110),(227,34156213048129349400985616),(231,74357239914028594581651601),(232,61026586763311),(233,4169324478868675223593),(234,1842020079102066713),(235,29140413915141),(236,9445881522749001416924),(239,572017632728195119),(243,30239925592079),(245,9664602137),(246,3726625151743709724676),(247,14646962521644095184919),(248,77078282337941882249027756),(249,247727118711201797),(250,508963388110790697),(253,77380661375799829842084023),(254,8449626711987856973876),(255,131957436235919),(260,119687825367244666030006296),(262,8855468541823028633617),(267,1148550408010080308),(272,8523849805),(273,8892375604548789968948),(279,12282388532),(280,12550823988),(283,1097780),(284,1148548762098712766),(285,8191210153272293859463),(289,508963389251969103),(290,572013783363805209),(291,846777896962129972),(297,4575067280097163911190),(299,34088551882759),(301,247615211566051757398566412292),(302,855785096552431766),(303,563012082607071317),(306,9076653869361651720244),(307,1148550411231813822),(308,101717107875892),(309,101717107744820),(311,101708315557912),(312,101717040758837),(313,101717040627765),(315,101716101103669),(322,13220782105),(323,4132561611055247695909),(326,38388006963241044042039381),(327,69827377741871),(333,12685107252),(334,139100905914420),(335,16980091054),(336,1031425482019938356),(337,139100905906228),(338,16980090932),(344,174830805049398),(346,4501460462632102674469),(347,4648863265240792809516),(348,12819292332),(349,140200551833772),(355,76774980719650129333895310),(358,1744948),(359,572024226576769071),(362,6778200069),(363,68726255427661),(364,60480052191273),(366,123709488275639),(367,72846340952475784269037701),(368,10201104425),(369,4888650045273899197649841059971124),(370,1031444175731146949),(373,77379554490089505471111193),(375,7932928714642998476932),(382,1067422938259316816),(385,224306412503116),(387,1013430322749120654),(392,279807093676073700546348187692),(394,9335115471763895337054),(395,13429734148748914237484),(397,631421964145050523924038295749),(399,17114554581),(400,1080995317242536077),(401,1753300),(402,127008694264021),(403,67103352950430147493609575),(404,1153061709319610556),(405,140202833830103),(407,508967237408383021),(408,69827377635407),(410,17114587340),(411,572025879065714767),(414,8006855317920656318630),(418,2576175538828874190838386907365422),(420,9408807865323961450646),(424,6778429445),(427,1139540462862303411),(431,508967237542346769),(432,1000293939306824141793743487026),(434,42041703729380363155399135358583226513),(437,123709689569425),(440,62129789829199),(442,252556090025577527100190015492),(446,3800470679780029833225),(448,27204004159657834113449988),(450,7932955736241568268441),(453,1080947483116642342),(456,55531511914532),(460,9076811514592278274183),(461,69219305198682468769243342),(463,1085491219885859022),(465,110621398517234025747955790),(468,563017030140862524),(469,42540468488705584999568908849211900029),(470,999917878962077846),(472,9076770979996205965462),(473,3285287),(478,9076811516241478590662),(480,8302034750498168823961),(487,125901665017873),(488,7932928714642998607924),(489,110621398472192531379150926),(490,137454054760658),(500,2662693),(502,9445746396066469290144),(503,9445872500154771898583),(504,1153061708849963198),(506,9408884439714182652111),(507,16980353230),(511,1139543211977056444),(512,15101305038),(514,3320765255822310834192),(515,1148550411634614491),(517,1153060609606852813),(521,563009882509713444),(527,1085494519158989007),(528,4649007398023202455628),(530,140202833862860),(531,68725651234869),(535,1085494519158644788),(536,1153045214430617745),(540,9076694401758298054708),(541,9408947487359112798260),(544,302088200883787143912926838834),(554,9335178524913900683425),(555,572025875844210733),(556,50583239622709),(557,68725852823612),(560,53332018831392),(564,9445746397715736690841),(565,17531453724441157293981700),(568,222108194734179),(570,9224480048822248685746),(572,37782953708079925550268453),(573,55531981676597),(576,224853819129881),(577,119860458823823),(578,55529901105197),(582,247725470450524196),(589,6912614447),(591,3394583760066339667993),(592,549493036313665555),(596,9408839394920943370390),(597,9408852906269715611783),(598,56630687965263),(604,9335137992516717682876),(609,62129185644621),(613,572025878931587117),(615,77078356133924276428005582),(625,572019281995890735),(627,16980295764),(628,9445746394417134674080),(632,387342556859727897),(637,6510256205),(638,139103657705574),(640,8892375605649576943782),(644,311990209856341742286021501006),(647,1112515566226948150),(648,454892702577008665),(649,2515298598550835377058386100469804),(650,311990209856310214339448127520),(655,30226540074124144762257448),(659,3542202751401538994252),(660,59380540940373),(661,9445818464106941382829),(662,4685936895723972141081),(664,1751930493294796804),(665,77077913376038260135559344),(666,9335137996365679403184),(676,950360688727212182),(677,1071984270166614182),(684,1153054010859307213),(693,1139548160517644462),(698,1148557009174143191),(702,9076816018191838306482),(704,68726255132717),(705,68727731888181),(708,68726724984883),(713,139652339761278),(718,1085487370991141009),(719,9445746396616225120416),(724,558508482442772561),(725,6912729135),(726,1459221260486639620),(727,50583239770118),(728,1153061708313092311),(729,633902378359595188228338614447),(731,1153061708313116862),(732,69272856854552),(741,213856219611140),(742,70126220757660545743331415),(743,216055242866692),(744,218254266122244),(745,50583239565348),(746,213858904293420),(747,222652312633348),(748,224851335888900),(749,1026920777847054390),(751,3252503),(752,131956428488736),(753,3350807),(755,7674732831760427630725),(760,3318049),(761,3350817),(763,3219749),(764,3252517),(766,3350821),(767,76775645018628802216624176),(769,3252519),(770,8302007711854148894856),(771,1130522268155822230),(772,1148557008301646014),(773,216057927548972),(774,1787976884513071108),(775,217707194990636),(776,216060075294796),(777,222105241501740),(778,224854020571180),(779,1783478784793083972),(782,3285297),(784,3350833),(787,38387969849055071787474988),(789,3350845),(790,3187007),(794,3350847),(795,1040432681274671254),(796,3252549),(797,3318085),(799,1148557009039925463),(800,222657145061452),(801,217709342736460),(802,14647120165776485146642),(803,14757823148216879308818),(804,218259904036963),(805,309518863286488021993932832784),(806,9482765964655509372982),(807,1085497268072390852),(808,3219821),(809,3318111),(812,9335133494965008302268),(813,9335043396577402855492),(815,38085295852459622939607116),(816,562979093835259945),(817,59380406329385),(818,454900949786730537),(819,2213848004917117108228),(821,2213848004917117394950),(826,38388006891177951707627582),(829,51682885427219),(830,11954053171846933282896),(831,9408668240540568223894),(832,572025878663061551),(835,131951059804241),(837,21104009729205490045438192053901623340),(839,15053106167432971141196),(841,123314603001751481291939888),(842,609136020865056176677292982406),(844,631423777755140872551546732710),(846,3394583758416938008601),(847,139102583701558),(848,69827377618952),(849,1753173),(850,2072790),(851,1153061709319880919),(852,37480722248663321169739820),(853,139103254085719),(857,1040455223410622617),(860,1139543212379906212),(873,727939572700690847966047551493),(878,1026944425064693846),(888,761933),(890,3542202753600629358668),(891,9408974517205159870566),(893,5704318981),(896,69827377741886),(897,563009333223923780),(898,69825297276990),(899,4026982453),(900,56628540129302),(901,255033179546553311831286497284),(902,47832447057945),(903,69826572509246),(904,1144039658134085701),(905,571987392802971689),(906,34088551882774),(907,6174711827),(908,283758665985802284),(909,9408839395470833500310),(910,140202162692249),(911,69827377725500),(912,7382818917),(913,9408924968811891384480),(914,8486398587000874860689),(915,69825901371471),(916,17114325164),(917,10805780576),(918,7969822186296669438048),(919,1148519072331514006),(920,132503634845841),(921,1148519072331612310),(922,10773348932546904498180),(923,101708449775640),(924,69827377872990),(925,3691421732),(926,69826370822199),(927,77380144799411771899838671),(928,69827377872958),(929,1153061709319864508),(930,68727060734029),(931,3172948079714691497988),(932,30240126607365),(933,9445872508951536042172),(934,3320765255823988736044),(935,10773348928149529100292),(936,68726725288021),(937,1153060609606778932),(938,9076843046387410673871),(939,8322211924),(940,56631627382820),(941,77380587354569826074599492),(942,123709488152729),(943,69825498669118),(944,1139534415481462938),(945,9335137992517187469517),(946,46733808074805),(947,572019281996005438),(948,8892267487368991350926),(949,69826572509282),(950,69826572509285),(951,563009882509836349),(952,42374213577181429352227435052864430230),(953,10268754052),(954,1253510),(955,77077876509571710413684926),(956,33854018585810625662386222),(957,1613904),(958,9445881522747994726607),(959,3320796782121629925382),(960,37782068178787746623897644),(961,71334445664062866655125668),(962,32989040255012),(963,68725651152941),(964,55531041775623),(965,16980336855),(966,34088551882790),(967,255045270096165677165629857810),(968,454892702644117542),(969,74355948497810652302508182),(970,72846562326921515114274992),(971,69827377856604),(972,9076766458802043297844),(973,55531041890345),(974,15301517381),(975,62128917282848),(976,43985028718597),(977,833265998501306502),(978,140204578291884),(979,1148536114761842854),(980,55531511914578),(981,130300517498972),(982,1148539963320828054),(983,4563738649),(984,1026920776303419446),(985,68727664648261),(986,33854018585813373099032620),(987,846777897297674292),(988,1031448570488528965),(989,311990209745647764845791658016),(990,7584096264),(991,62128916865049),(992,6376087637),(993,8254881845),(994,495452588020785190),(995,69826370838587),(996,3691192327),(997,12685000756),(998,68725651431484),(999,563003285440069692),(1000,6778691664),(1001,9408807852128613900340),(1002,68727060865109),(1003,8560320698774472466596),(1004,46733808017444),(1005,8707709976289488437393),(1006,4686031508153813434415),(1007,69825297104947),(1008,30238717452295),(1009,4686036006804967260237),(1010,999917327058567313),(1011,30240126844950),(1012,83022322073625),(1013,1148519072331514009),(1014,563017031214735452),(1015,1148555359906676919),(1016,1148536116573946009),(1017,7674638263316085088398),(1018,1040453574210543769),(1019,454892702174330905),(1020,1148553160883421371),(1021,127005875298344),(1022,127004800630824),(1023,594278926303732231058777817224),(1024,1122384),(1025,999917329071923353),(1026,563017031214342189),(1027,68010194893611054185111712),(1028,463901001746030614),(1029,454896551270432809),(1030,26391030841369),(1031,463918594066292761),(1032,7674768860557446545543),(1033,7583506449),(1034,572024230469492830),(1035,9445881515601102069975),(1036,9445881510652762874046),(1037,6778691620),(1038,8302025743299115630788),(1039,15301517394),(1040,309521885379608566890307633196),(1041,38387490413869084560539692),(1042,6912892966),(1043,563012082338611285),(1044,65289927187904618030112904),(1045,9445746394417134698656),(1046,77380144799408473029337248),(1047,7969822190145161576581),(1048,62126970511368),(1049,68726725238871),(1050,563017030543646797),(1051,8892371100950639321294),(1052,9335178527112722571438),(1053,9076811516241478590614),(1054,8255102998),(1055,8855473099851636269140),(1056,6778789965),(1057,572025879736934494),(1058,12913153249393488076878),(1059,1022420481855488052),(1060,8892371100950437871782),(1061,1076479072627450006),(1062,62129655119889),(1063,110016382146551106977308716),(1064,1143997876691714056),(1065,4169428082003217391641),(1066,9076626847213594787892),(1067,76473819184913245789143092),(1068,53330877685777),(1069,4685981958108189401125),(1070,8191183131675536392342),(1071,4169428083652954857497),(1072,72846082459336082153635976),(1073,1044961014946766885),(1074,6494006103054866325639),(1075,16948752297899146146178560586592354308),(1076,76473265985273360310304932),(1077,131951059410985),(1078,9445881518900375117996),(1079,6509895697),(1080,3394583758415998672949),(1081,77380587593330983257538613),(1082,2535603291982183741980529763196974),(1083,846777896961876020),(1084,563012082607030308),(1085,3136320334185749331972),(1086,62128917086216),(1087,508960089911697440),(1088,68725651243061),(1089,31131979875570177766735876),(1090,309503447969474753250602401796),(1091,71335183677961893228970025),(1092,1787959290313760772),(1093,2751725593),(1094,4685981958111746252841),(1095,4648854256392002174998),(1096,1040453574210543748),(1097,59927410679853),(1098,11953940565911451246596),(1099,37480722248671019093557292),(1100,69827377405997),(1101,9445881505696973250601),(1102,34088551653395),(1103,53332421550148),(1104,572010485097603104),(1105,1153061709319692478),(1106,9076811514592278274198),(1107,3557171245),(1108,3136297815087563980804),(1109,4575211414528975290444),(1110,307038449625372706996845379616),(1111,1318928),(1112,38388006882153158119112748),(1113,56631425949737),(1114,8892253977669620867212),(1115,26391030824985),(1116,4169419068205819101221),(1117,4685756755037546512428),(1118,130299712094288),(1119,62129789829217),(1120,67708037221178442230464662),(1121,1085494519158907076),(1122,572019282331623504),(1123,125358553079849),(1124,563003285440167968),(1125,274751466596843564),(1126,567488191557648428),(1127,567488191758975020),(1128,62129789739056),(1129,563012082338537504),(1130,441397847553171511),(1131,125347815563289),(1132,30224768984008543076139012),(1133,9408965508355497582782),(1134,69827176046639),(1135,572019281391910959),(1136,436900845532217353),(1137,118761685901447),(1138,1148544913069760644),(1139,90712461066248),(1140,4132331908230449299472),(1141,314470621930798349222781698064),(1142,9408979020804720935127),(1143,1148544363515281623),(1144,9408979020803647135934),(1145,56629010030633),(1147,4169324483266855952406),(1148,5369045017),(1149,9445746397715736674457),(1150,77078319285472674971369662),(1151,14967038078),(1152,22542136057861),(1153,999917328870719671),(1154,56631426277455),(1155,463901000940683289),(1156,56631425687559),(1157,1153039710563565622),(1158,1135029716073300092),(1159,105007051849766),(1161,37480832969669508069965868),(1162,141304223744096),(1163,77078245480472634096861318),(1164,968378385771675814),(1165,33853944789819433645621292),(1166,218254735982601),(1167,141295700902000),(1170,436900293897363481),(1171,572024229395554336),(1172,38387933104204405648506956),(1173,6308945971),(1174,55531041792025),(1175,69826370846779),(1176,1148557009375387700),(1177,314474553079813667132507897902),(1178,8892262985418631422092),(1179,4132331908230315040784),(1180,9408924972111030304974),(1181,33853944789827131569438764),(1182,38388006963241044042047573),(1183,6509764625),(1184,1139515171947372722),(1187,463924641380319239),(1189,1148557009375387855),(1191,68725584339012),(1192,1139540462862188716),(1193,88255274563533723457126437),(1194,7674638256168252850309),(1195,69825498677327),(1196,1613832),(1197,1824027674583752780),(1198,1783495277937418316),(1199,1148536114828992690),(1200,563012082606932016),(1201,138552828133500),(1202,572025878461775924),(1203,9445872513900143747292),(1205,1677901829),(1206,490947890895298597),(1207,137997098778716),(1208,68726725247067),(1210,10268852358),(1211,1148557009375371469),(1212,3320805789321354485769),(1213,6493974569610130817159),(1214,141303419248764),(1215,6510207044),(1216,68726255534157),(1217,968375087236694163),(1218,572024230469304367),(1219,27203708975708465048772612),(1220,2089231806845254059076751080964100),(1221,53327991848977),(1223,7674638256168252833927),(1224,9408979023553701331164),(1225,9076798001593970188423),(1226,55531511914501),(1227,5172623582532897679568312717508646),(1228,6778749013),(1233,62128917299232),(1234,62129319985231),(1235,563017031214538760),(1236,62128917299292),(1237,1085497268072390820),(1238,37480832969667857997201445),(1239,1139543212245655604),(1240,28413077566733106960080900),(1241,55529028624425),(1243,9076622339214444511284),(1244,62126970576913),(1246,47834259185689),(1247,747680009971744820),(1248,549493036112338997),(1250,77380661375799826956157078),(1251,9445881521099398504670),(1253,1122372),(1254,1787959290313637892),(1255,46733271146501),(1256,139103322218702),(1257,9076798002144061571207),(1259,9076838537839242788999),(1260,9335137996365948010660),(1261,32988905971753),(1263,572025879736991852),(1265,1153060607593439420),(1266,1130525566757953671),(1267,572025879736934462),(1271,8892253978219376681096),(1274,609136020754362200886062203014),(1276,1108005919353659542),(1278,1148533915738488982),(1280,7932955736241568268438),(1281,1148557009375502556),(1284,1139548160517439581),(1286,855785096552431751),(1288,1837528577726980174),(1289,9408924972660920205478),(1290,38386715538020300621275180),(1294,508960090515759129),(1295,572024230469156911),(1296,8302034750497363517593),(1298,563000534513369133),(1300,72846562344937562689806512),(1302,1148557009375518910),(1304,7315521613),(1306,1044961022799675556),(1307,631423777755100336306609701014),(1313,62127776047141),(1314,563003285440004149),(1315,1837521980522930254),(1317,14429642806),(1319,55528894382085),(1323,5838675987),(1324,74357830281905344559308966),(1325,33539064520742),(1326,56628540219439),(1329,6644531285),(1331,4649011904371877331020),(1332,1148538315932745878),(1334,563017029335531597),(1335,88255274414892394825711620),(1336,1148555359436914863),(1339,9408852905719624155286),(1341,62127776063527),(1342,1139534415213011140),(1343,307043285955912527111399260236),(1347,4027015221),(1351,279805279438555332391464910852),(1353,17531416839961858464342022),(1354,55528894382121),(1360,1783478785128718412),(1361,9408965508355497320620),(1362,391847256133115929),(1364,68725986992210),(1365,216195324652478471),(1366,9076870068535266394247),(1367,47832447131673),(1368,74356870835014338048475289),(1369,463904850171043881),(1370,463901001410486280),(1371,13221199957),(1375,14647264289761727758386),(1377,9445746397715535364256),(1380,67103352950426848959185046),(1382,56631426146372),(1384,31131795439656287464644612),(1385,463926292661051433),(1386,30225285519868054475153412),(1387,68726725238869),(1388,34156250045217882449068076),(1390,69827377856572),(1395,68726255525973),(1396,68723436593188),(1398,55531041947701),(1399,8302025743299115614368),(1400,123709488275664),(1401,68726255476821),(1402,8523571287),(1406,8389091381),(1407,2751668246),(1409,563017030879060045),(1410,572019280452378672),(1411,43985028849689),(1412,283753167957860360),(1415,68726725271643),(1416,68726724976693),(1417,1153060608667254845),(1421,563012082741321813),(1423,62129789599789),(1426,11678351515),(1427,30829748429675369062522886),(1428,563017031214809165),(1429,6375989316),(1432,62125561405457),(1434,69825297309758),(1437,558479892791279660),(1438,5369045009),(1439,68725986926624),(1442,56631426015279),(1443,6174711813),(1444,508950742452011053),(1445,47831507476487),(1446,62128782958640),(1447,37936372719621),(1449,1842020081853472772),(1450,76473450434700800018735264),(1451,30240126869509),(1452,1148550411634614455),(1453,68725584339004),(1456,8191178623127905370262),(1460,69827377356839),(1464,4575224925327924543566),(1465,1253428),(1466,426008),(1468,9261094287949012394078),(1472,69825297080375),(1473,69825297096763),(1474,1148550411634647238),(1477,1783487578738401321),(1478,1783494178157273166),(1479,16980353120),(1480,68726725247027),(1481,307042983687550624507871477797),(1482,237713202851774116047855476780),(1484,6494042131851214160008),(1486,5172633493308612027649046307143830),(1487,563000534983155748),(1489,631424986754742959874925396121),(1493,37782363340203724858834988),(1494,567488191758958631),(1496,2555799030065094259274660068925462),(1497,62128916865031),(1500,72846340961463739788607638),(1501,558479892791279653),(1502,558480992504234021),(1503,6509699080),(1506,1736791),(1507,8818399452329718177942),(1509,10773348929249242054660),(1514,16980090927),(1515,8191178622027588354190),(1517,9408884439714383716527),(1519,26391030841351),(1521,1130507972356915350),(1522,508967235126427693),(1523,3557064723)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720568,get4 s2720568 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720568 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x99221cc26b0871 0x1574436426584d6 0x77e0f181de90db 0x1dc247ac4f51265) (w 0xf8432547718ab6 0x86610c869a8c97 0x1a6a10dc21b0d35 0x51434d4147828e)) (q (w 0x12de25b869a828b 0x1a6a259c4b30d35 0x87c34d44b5896a 0x85610a869a843f) (w 0x1a6a109c2130d35 0x18c34d41a18342 0x186030869a80c7 0x1a6a02fc05f0d35))) (q (q (w 0x9b434d405b80b6 0x9a6134869a84db 0x1a6a0b9c1730d35 0x5dc34d417582ea) (w 0x5f60be869a82ef 0x1a6a0a4c1490d35 0x5e434d419d833a 0x69e0d3869a82f3)) (q (w 0x1a6a0d2c1a50d35 0x6a434d41ad835a 0x6160c481848353 0x5520c3c189030d) (w 0x62413a41558312 0x12f60c484bc84eb 0x9da25dc1890975 0x62413842778312)))) (q (q (q (w 0x83628b820c8313 0x52e14a814b15b9 0x612138c14d0915 0x12dc13841f783ee) (w 0x14a43b78aec8d37 0x1dbc3b2491185a2 0x24da209c41308fa 0x16060cc81950b02)) (q (w 0x2cc1bd8b530cf1 0x4ac43040b38cbe 0x1fec25a81a88cbf 0x86c0a481a88cf3) (w 0x9b403082ee8edf 0x15941368ab085df 0x248600986fa90c3 0x2882491c53104a5))) (q (q (w 0x158c47e85bb0946 0x23e10f808e8947 0x158e162850d0eed 0x291a499c7170bad) (w 0x24de2298451082e 0x105c22289850e99 0x6fa4a1c56907c6 0x55a10ac21b042a)) (q (w 0x2e74088854f006e 0x46c068855d087e 0x20761c1881c82af 0xdc24a2c071030d) (w 0x14f44de437189de 0xe7400a84fc89df 0x9741548b34802b 0x13f63fd83a7016a))))) (q (q (q (q (w 0x198a4a4cafd0c15 0x39412e46638982 0xc94363494d82f2 0x2b440168374864b) (w 0x2a541a880ed0452 0xdd63fb8057026e 0x236a022c045032d 0x22cc275853f121e)) (q (w 0x442459c16305b2 0x2a2487c3ad006e 0xbba054c0f50312 0x1aac37542ef8ff6) (w 0x98c04481ac8d57 0x5cc0df408984ba 0x19fc15d823304ba 0x6b600b873a82e7))) (q (q (w 0x130409d8b111199 0x131437885868467 0x239c245425d972a 0x57423984b102b2) (w 0xc6618c891a8577 0x19c33fc05b12f5 0x2240d548e78432 0x6ae52b891c8113)) (q (w 0x16ca390c8230e41 0xca42c7829d063a 0x16c218ec57309b2 0xc7414e830b0a0e) (w 0x280a14ec94b0aba 0x23022c7c94b07ee 0x26b22d9c2f10952 0x11bc2948759159a)))) (q (q (q (w 0x2306124890a8eb3 0x2362485c4ff0d4d 0x5140d748d985a6 0xc60ba8031037e) (w 0x5d625a817714b1 0x920bbc1630f89 0x85424389d90a6a 0x1d2c4b382890a9a)) (q (w 0x1cfa012c4b709a6 0x27440ec42898852 0x766215855d0efa 0x21cc14882c90ec9) (w 0x121448945358e96 0x14a41cb8377159a 0x1e7440f846f15da 0x145c2bf85350d8a))) (q (q (w 0x12fc5898aec8e7f 0x14d629a85db0d6a 0x123a234c36308d1 0x27d22edc4b7029a) (w 0x12ae2ae842b0956 0x2ca3a5c79d072d 0x260416a82f9095a 0x7c2059c46f06fa)) (q (w 0x7c627f85330a56 0x14340df81490fad 0x20642db857b0616 0x12aa16ac4730b6a) (w 0xedc1de85b70686 0x226a286c42b0706 0xc40d3452b8856 0xe661cc86948063)))))) (q (q (q (q (q (w 0x13a41f6882d0615 0x13a603b894487db 0x26c21f6c3b707d9 0xe842a0837b03ae) (w 0x52426b89aa8743 0x23419080848a67 0x13ac0ff85210406 0xf5c14f8594810b)) (q (w 0x1f04482878e8af7 0x113453183970e2e 0x1afc36483590af6 0x10fc5d14695922a) (w 0x13840a484888f1f 0x174030800c8f8b 0x17242b9878e80bb 0x172030c11b0d5a))) (q (q (w 0x33c39980f5046a 0xefc34f811b04da 0x1eda030c5c900c2 0xb0c5ce40cf828a) (w 0x16ca0a2c55f087e 0xeb42ab83430076 0x10fc16183af0fde 0xf142b983438abe)) (q (w 0x18435685c901c6 0xf42030c5c90d4a 0x396134817901ca 0x33e13482a3019d) (w 0x7ee21f82c303f5 0x18619186ad00c2 0x15ea151c1c51691 0xdc40ab84bf058a)))) (q (q (q (w 0x118422983c90842 0x15cc1ce85990bc2 0xefe36483590d8e 0x1b1427086950e85) (w 0x1c5438387d10522 0x2e741548729058a 0x23fc06883bf0226 0x1afc36386c906b2)) (q (w 0x1842ae85990ae6 0x1cce15481568d2b 0xaa44388a631349 0x1b1c36483e102ae) (w 0x18434a86cb0d7e 0xddc2d482fa82af 0x1cec1cb83950022 0x55c3614011835a))) (q (q (w 0x14a436241578646 0x55e0ab8b728a53 0x16ec5ce87e90109 0x2f2c49185f48d2b) (w 0x4f41f080110e87 0x1a343838853047e 0x55c35f86c70d92 0x4f63618061044a)) (q (w 0x8da3c7c7250e51 0x1c941d647b781c2 0x1ede39487b70432 0xcbc1b882d109a1) (w 0x1084338897f0666 0x120422988c90792 0x1c36385e108c2 0x36a3ebc6c906b2))))) (q (q (q (q (w 0x2e7404287e980be 0x20662ae86c90b76 0x209a3dbc5730f6e 0x1edc36583e110be) (w 0x1f5c08981150d06 0x1a34191835911fe 0x166435f86c70d92 0x4f40ab83c500c2)) (q (w 0x149446d40618d86 0x88c2a6886d0e52 0x12dc21f82710bb6 0x55e1f08ab6827b) (w 0xb7c1b6898f0019 0x4f400f89350616 0x4f610f84b7029a 0x1b1444f84fb0eb1))) (q (q (w 0x145c2bf858f0f3a 0x1afc363832300c2 0x6bc0a481728447 0x39c356873701ae) (w 0x161c29b894682e7 0x894512893b0b5e 0x9c61e38482835f 0x49c4f7808d035e)) (q (w 0x1a0c10f806302e6 0x114c1a5834d06b6 0x12dc1f0851708c2 0x123a0b9cae70d8a) (w 0x12dc26b814902ae 0xdc2838a3682af 0x1ca43d68111037e 0x15742cc88ff01a2)))) (q (q (q (w 0x1b140b9811302ae 0x1b1c191806115ce 0x2dcc35f82230d96 0x1d44431839682af) (w 0x4f20b9c3e10ba6 0x24fc341809d115e 0x23bc3a584b702e6 0xf840ab83c50d1a)) (q (w 0x1afc19182230d96 0x1092030c6c300c2 0x15cc2df81bd0816 0x55e1368828827b) (w 0x15d4201833f08cd 0x5ce21585bf099e 0x18fc09e84bf0a51 0x96a09ec6c70aba))) (q (q (w 0x14ec29f8805134a 0x273c5ad823d0482 0x161453141af8e8a 0xc420dec9a506e2) (w 0xf742c28bab0936 0x6bc14a81bd0a3e 0x4f43658b1b15fa 0x18419186c70d92)) (q (w 0x1a403a830a827b 0xdac03ac98f011a 0x153c01b8a76835f 0x15742158b9d0222) (w 0x19c03981be837b 0xe6422e898f011a 0x16c0d78309102e 0x3840de40738aba))))))) (q (q (q (q (q (q (w 0x88e11b811f035f 0xaf411b821900e5 0x1a0c08f82230e52 0xc8c3648b751026) (w 0x1ce35f813d00c2 0x252c26d89d10b2d 0xa2c3b0413d8b82 0x4f4283830b037e)) (q (w 0x18242ba894b07fe 0x99c1f8830a827b 0xeac39142238b82 0xcac18583630a0a) (w 0x10ac2e0811f0ab2 0x21b410d825b8aba 0x7a60f48a928517 0x252c49889d10e7d))) (q (q (w 0xaf635f83230b82 0x1b1c15e828b0d95 0x18403985c10646 0x1ce0ac81a680c3) (w 0x1cec38382250e85 0xaf602588308517 0xb7e0d6874910f9 0xbd417c87b312f1)) (q (w 0x2302121c3590486 0xc2628b8599123e 0x1e3410c81590349 0x3aa0d2c2a90e52) (w 0x252c4e841ef83de 0xcae1bc80928623 0x19620fdc5c903f5 0xf642108333117a)))) (q (q (q (w 0x2adc247433f87ae 0x2b521b8c4bf06c7 0x1c1c39d8afd052a 0x19c33f87728733) (w 0x114a033c11b0146 0xcfe43f8451067e 0x1a1c1d5c7d10d89 0x1eb40df8067078f)) (q (w 0x34421f8a710236 0x1f421f8c5c90ae6 0x6fc033868506ba 0x34421f8a710f5a) (w 0xfc437286e90236 0x1fc2033c5c90ae6 0x12cc03343f18aa6 0xc2c148832880cf))) (q (q (w 0x1a9c24e8a690e0e 0x1b2a194c0d10efa 0xca41ffc6c515ce 0x19e03386c30966) (w 0x1eb41e38219037d 0x10fc2b180d10236 0x12cc34680670d1a 0x225a033c6ad0d86)) (q (w 0xb24595889f09f6 0x12fc2bd8487089a 0x1ddc2758b1f0a3a 0x15fc2b987c50e52) (w 0xd642b1847308ee 0x1e3453d83988653 0x172436582d50552 0x156c1ac82df0652))))) (q (q (q (q (w 0xfd4356843f08ee 0x1b24030806708e6 0xb561ac87d080cf 0x19e03386c90d8a) (w 0xca61fa82e707e1 0x2392033c0670d85 0xb5436143c7801e 0x1ab41e3802b0d92)) (q (w 0x124403380e7078a 0x222033c32300c2 0x1fec06b826d05de 0xeac25984730376) (w 0x1b24361868d06b2 0x22603080670ab6 0x23fc52589fd075d 0x166404480e7078a))) (q (q (w 0x19c3fd82490ab6 0x762033c32300c2 0xeec3fa40898b7e 0x6c34641d98856) (w 0xc8c033806103b2 0x35c1368ac88037 0x2c34641d98776 0x19c21581d90017)) (q (w 0xc8c030801b0ff6 0x1fec2a587a68037 0x236c29987a480cf 0x89412882a911fe) (w 0x5740ba81590ffa 0x13fc2ad859908e6 0x242a0ecc0610036 0x145c2cc86cb123e)))) (q (q (q (w 0x7643628ae705ab 0xc8c030801b0d86 0x7c41fa839e83b3 0x170421589c70a9a) (w 0x76419181f1880e 0x6e030801b096a 0x76616f8359151d 0x11cc259814d1469)) (q (w 0xe7e056800c85df 0x122c25f82c90e05 0xeae239814d0912 0x16f418e85b10615) (w 0x8c4123431d9296 0xfc63c5830a878f 0x18921d5c4b30755 0x1b2a1fac2970bf2))) (q (q (w 0x29c218ec4ff063a 0x101e2ad81750a9a 0x2392205cae70d89 0x2dcc212c3c5015a) (w 0x117635180610036 0x5f402d80e1007d 0x224365403f85da 0x182233c06108ba)) (q (w 0x1f5436242ef85de 0x119c17784430162 0xc8c22e801b00c2 0x14740f1820e8037) (w 0xb6c26089610276 0x190431c861f05ea 0x1742030c3590c86 0x268a002c603000a)))))) (q (q (q (q (q (w 0x2582058cb3f1542 0x17ec0e481410412 0x175c39d870715fa 0x8cc1cc413b8cf6) (w 0x78e306871511ee 0x19e25a84ff00cd 0x2a8a00dc01b0d7d 0x6e60dc82c1178e)) (q (w 0x144a119c16517bd 0xefc1e242c195b2 0xb0c08984eb064e 0x292c35681450fde) (w 0xbbe3638573087e 0xf3c47f88af1739 0x1b042ae85730b32 0xaa44d986c5000e))) (q (q (w 0x1b1c40480b51566 0x6c00386c105de 0x7ec35642ef8d92 0x1c17786c1064f) (w 0x1034413890c877f 0x2f8c274807e88bb 0x38c0a283490222 0x5163998ab280ff)) (q (w 0x15741d7854f1165 0x166422e83c508cf 0x202405a81450036 0x1b1c1df801b05de) (w 0x2ecc16f8746828b 0xf8438b80071012 0x258c36f83e110a6 0x6c00383bf028a)))) (q (q (q (w 0x16ca0a2c6c905de 0x155c01d85bb1096 0x157438d83ad0a9e 0x5160a286c285df) (w 0x47c03fc2c300fd 0x51400d842b0d5a 0x119c22f81bc877f 0x202444d82a9016a)) (q (w 0x51421583bf1566 0x61a0a2c6c70036 0x51436041bd83f2 0x1c43ba4145800e) (w 0x148443581210222 0xd6416187ef09d6 0x15cc06b801b0d86 0x486365843f0d5a))) (q (q (w 0x1ab4090857f03f5 0xc2c27285948243 0x15ec43841fb87ee 0xd2425e82a909c2) (w 0x6fc0fd832d0652 0x158c3c587ad053e 0x6c0a2811b01a2 0x233a0fdc1210ae6)) (q (w 0x7ec36543298546 0xea62b683a883f7 0x81c55543bf8526 0x1e343f388cd0e8e) (w 0xf8438b83bf08d6 0xe742cc81fb0cc2 0x4845ab822501ce 0x48621f86c30036))))) (q (q (q (q (w 0x7ee39785570ee1 0x48400d87bf0d19 0x203405b88848243 0x484361445d95fe) (w 0x128c1c241218d92 0x117e0c486b2870b 0x153c2ab82c30709 0x22422f842b0782)) (q (w 0xe1600d8121028a 0x1b2c09080890289 0x38c2a881fa8113 0x2c35641fb92be) (w 0xe1409081450017 0x11744448b8a8243 0x75c57e814595fe 0x224112868d0e0e))) (q (q (w 0x1b2400d83850242 0x6fa044c0070d82 0x2245b941218876 0xd0e0718342870b) (w 0x1ab221dc90d0b6d 0xe141e283431166 0x23fc2b986c70036 0x10921a1c6cb0b32)) (q (w 0xd0e1a183850112 0x2aa2212c5990b71 0xc9c22ec163104a 0x6c1a1857f0d8e) (w 0x119e469834288bf 0x122e4a787b915ad 0xccc59587b90a39 0x544245c48b0842)))) (q (q (q (w 0x97c3a286c508e6 0x166422680d1138a 0xd641f08113073a 0xd0c2bf80890b92) (w 0x1ab212fc46708be 0x122a233c68d0336 0x1d141e288e502a6 0x1134239839d0b32)) (q (w 0x22422f825f02a7 0x232a245c34307c2 0x1634099856d040e 0x130443c87ed12c2) (w 0x97c1f0848b0d22 0xd6400d80890686 0xd0c1f081528267 0x4cc46b845f04be))) (q (q (w 0x10fc1ac80890036 0x341e289d28267 0x4ce09986c282a7 0x97e3e588471469) (w 0x10ac00d807f0d59 0xe14099800b0266 0xd0e1c2868c80ff 0x8dc0d782c504bd)) (q (w 0x241c58d812d0d8a 0x9d41a186cb0d8e 0x1fc12483850112 0x6c25d813302e6) (w 0x5ce118857c8113 0x92422181810685 0x1fe099808900fe 0x1fa044c35d11f1)))))))) (q (q (q (q (q (q (q (w 0x1f6a03fc133023e 0x4ce152815109c2 0x1fe351807f0d91 0x1afa0c0c3c505dd) (w 0xd40de407f80fe 0x4d45a787d8806b 0x1b0418486ac835f 0xada0dec07f000e)) (q (w 0x2e7c29b812f168a 0x14f455442318b16 0x8c414a82b7168a 0x5c2118c3e1077e) (w 0x4dc3c8819903ca 0x1d4414a884e82e3 0x145c1188171148a 0x18bc32883e100fe))) (q (q (w 0x166415886310766 0x50a0b8c1bd0036 0x65c4cb81c9009a 0x1b1c23b81590326) (w 0x23fc0cd88d7137e 0x166435685b91496 0x5c4026c55d0036 0x1664158862f0bee)) (q (w 0x1a8c0de83e10552 0xc5c2c641718d86 0x1b2a0ccc3e10f9e 0x145c2cc891f1146) (w 0x1c36082a90337 0x15c3a341e580fe 0x65c38b8b570052 0x1c5c330846b0fce)))) (q (q (q (w 0xf845ab8225077e 0x17f44a9848c8053 0x15b433486710baa 0x162c0cc87cd0a76) (w 0x213c3a8419987c2 0xfd40a1423187c2 0x66413d8bad0326 0x11f424688cc8287)) (q (w 0x1f3c2c6853b0ada 0x1d420ccc3e10b16 0x2eb40c983e112da 0x2d1c01481430332) (w 0x24cc319402987c2 0x72c0c981610566 0x6cc1f08b470b1a 0x7343a841438362))) (q (q (w 0x16641ce80290286 0x5c400d807f0a2e 0xa636186a303ca 0x16d42bc85590615) (w 0x99c2e0855d0856 0xaa403f80290287 0x6662ac822282e3 0x1fc2e082a90866)) (q (w 0x5c4358855f0052 0x50c03f4171800e 0x6c44d86c68287 0x1b0421585b709fe) (w 0x6c603f85c1000e 0xa6154802902e2 0xe4a0b8c19b00fd 0x6bc1df8883104a))))) (q (q (q (q (w 0x24ca0cdc3e10e2e 0x26fc2fd8159008a 0x2d1c2dc8a4b009a 0xf8400d85990336) (w 0x57425f8886808b 0x6c1ff85870962 0x159c1f0857f00fe 0x1b1c27f88fd0472)) (q (w 0x15fc03f86c3008a 0x16da022c43f02e2 0x10fc47888f30dee 0x1fc28b8599123e) (w 0x1c5c235404d8036 0x5c61f0878d077e 0x161c25f82e30815 0x1b1c27f88fd0ace))) (q (q (w 0x1b0c1f08b4702e2 0x6c124807f11e6 0xa4022804d0afe 0xb0c35d4045887e) (w 0x66e16186ac809b 0x11212fc0490efd 0x53c0fb42678336 0x2acc363414f82ba)) (q (w 0x57603f82d50036 0x1b1c47684eb02ed 0xc7403f801b0d96 0x10fc2ae807f02ba) (w 0x1b1c0a7874a82bb 0xf84124807f08ba 0x11400d802902ba 0x1c36086c304ce)))) (q (q (q (w 0xf8414a8b9e808b 0x5de00d812f037a 0x5640c981c9132d 0x292c47f86c7137e) (w 0x166435687d308ce 0x5dc1f0855d0036 0x1c36086c3037a 0x5de0cd80450382)) (q (w 0x576003815d0d81 0x161a0c9c2250cc1 0x1b1a0e6c58b039a 0x10fc0fbc57f11fa) (w 0x9440b187290d82 0xf840e6853b0ace 0x1140e0802902ba 0x1b0c0bb801b000e))) (q (q (w 0x280c463829c8053 0x1162e08311027a 0xa400381430d81 0x11a447d413d8336) (w 0x1fc21585c10776 0x9240a7879d05c2 0x6c29581b10d8e 0x170400386c1027a)) (q (w 0x246a014c07f0052 0x8c209ecb9114da 0x1fc28b85d50cd2 0xf8421380290f0e) (w 0x50c24d86c68287 0x292c0c041438052 0x1664356826511fe 0x6f423b81430aba)))))) (q (q (q (q (q (w 0x174a0bbc6c30336 0x6c0a18181826e 0x235c212414387c2 0x6f4361801b0286) (w 0x50e00386c102ee 0x5de0a181e502b9 0xefc0b881e11199 0x5c61f0878716ae)) (q (w 0x14ec2a0822b0279 0x233446783a8827b 0x58c52e813d04a2 0x1ea209ec3e10f0e) (w 0x11bc46b81390106 0x1b1c0b1813d08ee 0x145c2cc83e102e2 0x1c00d802900fe))) (q (q (w 0x20e0a181770d86 0x1b041548a2d0875 0x145c2cc891f02ba 0x1c03f808309fe) (w 0x230c1854139837a 0xd2c3ca413d8af2 0x103421a844d0616 0xc2c26b8a288287)) (q (w 0x23f42bc87a5027a 0x50c2bf86ad17b6 0x13fc1f084b1083e 0x1fc01482030106) (w 0x4f4161814e827b 0x1c00d81390d82 0x4e209ec07f0106 0x7da09ec13d0816)))) (q (q (q (w 0xb8c0a184bf12de 0x80c258841f029e 0xf8404184ff0922 0x16640b886c10492) (w 0x6c0148139027a 0x23a2041c00700fe 0x150452d825103c2 0x1ea43e788590316)) (q (w 0x1b141f082d10722 0xf8409e87870106 0xa403f85170036 0x273430740838272) (w 0x20e04186c28273 0x6c36080450d95 0x6e041800700fe 0x6c014820304b5))) (q (q (w 0x1fc04180070d82 0x170416181988037 0x6c35f40298abe 0x642022c71d0037) (w 0x20e1c1855d1326 0xd6415488af0d29 0x195c37883ea827b 0x1a0c09e87151112)) (q (w 0x1e7c17c83c900a6 0x15fc00d838d0bc2 0x1b2436182df06b2 0x15aa09ec55d0ae6) (w 0xc2c162872909ca 0x1a0c18f80831032 0x6c09e8113022a 0x1b241ac868d0ae6))))) (q (q (q (q (w 0x23fc02286ad0d86 0x6c2e482cd0b32 0x16c02f800c8107 0x4b40d285b680b7) (w 0x9cc457873b010a 0x1a0c02086ad0106 0x268c20682f900a6 0x1a3436186c906b2)) (q (w 0x4f600d82cd008a 0x7fc04287e90221 0x1b0c36483590b6e 0x36c38a80ac810b) (w 0x86439284a9016a 0x1a0c04282a90e52 0x4f4089811511fe 0x20c36186ad0d1a))) (q (q (w 0x20e022801b0b32 0x1a0c161811d0d29 0xd642ae82f900a6 0x200c34686c30d92) (w 0xb0c40c40858036 0x21408981150d06 0x1b0c36483590ae6 0x6c04188030d1a)) (q (w 0x23fc0418249064e 0xfcc18540838b32 0x15744bb894b1322 0x34034867e810b) (w 0x1a3209ec0af0616 0x6a20a1c01b0e3a 0x4f20a7c14d096e 0xcec578413d823a)))) (q (q (q (w 0xe0c255855d077a 0x20e00d8083076e 0x6c1c1855d13ad 0x5740c8801a82bb) (w 0x95c0ec40838106 0x1a620aec89d0f1a 0x1c543f382a902b2 0x142c17383b5016a)) (q (w 0x5c600d83830aba 0x23a0bbc8ad08a5 0x23e34188af00d2 0xc2c1da8033127e) (w 0xe0c2ae899301c2 0xce00d831f0106 0x1084047832d0615 0x11441ed804100a6))) (q (q (w 0x2cfc1ce845305f2 0x36c02f808e8317 0x23e34185b30616 0x1fcc06d87290691) (w 0x87c047807912aa 0xd2c1ad8683115e 0x1e4400808c8333 0x1a0c047821f06ce)) (q (w 0x6640c58113022a 0x50c365831f0066 0x214361871d0b32 0x1b2a019c01b0106) (w 0x23e00d8085810a 0xd2c1b680a50315 0x166418584dd0a5e 0x20c2ae87f9042a))))))) (q (q (q (q (q (q (w 0x1ab40b8868d063e 0x6c38e84b5011e 0x13fc2ae87f9037e 0x23e0198083080e) (w 0x1b0a052c8890fcd 0x5d43d2408f811e 0x62e27f88fd0472 0x23e00d808f0599)) (q (w 0x23c04180670065 0x19e082850c8067 0xfb403384b503e1 0x20c01985c101a6) (w 0x109a019c01b0aba 0x29744c4866d02f6 0xca033c0b71112 0x1b24022868d0f7e))) (q (q (w 0x214041c6c3008b 0x19c55a40858036 0x75c0c986c71012 0x1b12033c6ad044a) (w 0x5c441b808f9366 0x15c356831f00ce 0x50c28b80330036 0x61a033c083010a)) (q (w 0x1cbc2a8803d0372 0xe0c525890312be 0x200c01982770492 0x7ea01ec01b00ce) (w 0x200c13b803d0586 0xf6019801b00ce 0xca033c7251205 0x7f409040839116)))) (q (q (q (w 0x1dc172830b08e6 0xed40888349006e 0x1e3a042c3830aba 0x3404283b513ae) (w 0x2bc04e831f01b6 0x44c08a8683042e 0x6c1c1855d0106 0xf40a1803311ae)) (q (w 0x50a01ec6c3008a 0x34c05a803315fe 0xce21f801b007a 0x27ba01ec0ab0019) (w 0x1e2c3654045824e 0x1afc46986c88107 0x1e2c37f40838106 0x5e419e83b4810b))) (q (q (w 0x1b6a055c56505d2 0xf24196839d0a12 0x1f4453f40d38066 0xf7c1ac86c709da) (w 0x34c1e4832d07c2 0x1afc4d1835908a6 0xe7428a89a281a7 0xd1c257410586b2)) (q (w 0x21842a48555076a 0x158413680d70ff6 0x41436d412185ce 0x12cc35a41058066) (w 0x13ac2cd89c1094a 0x29fc32483730aa6 0x257406887d1076a 0x12441ac83e107be))))) (q (q (q (q (w 0x50e1e4840d0ac2 0x11044c284c110e9 0xdcc37888ab0ad2 0x1abc0688225076a) (w 0x10341e481050286 0xb9c09089a308a6 0xcb406984910ac2 0xc2c364868d06b2)) (q (w 0xcb41f840838106 0x23241ec84210dfe 0xd643cf89a310fe 0xcc1ce86fd0db6) (w 0x7b40a08be681a7 0x4c02382a3123a 0x3c4278895d0bfa 0x105c1ac887f126e))) (q (q (w 0x2bf44a141059346 0x1e2c36c8569100a 0x4143cf89a30792 0x24fc1074121873a) (w 0x22fc58f8a110c42 0x17fc36a883f03be 0x105c3cf83590066 0x50e1ce81051346)) (q (w 0xb9c1d680b501d5 0x1034090830b0286 0x110c07383c51346 0x2f9a090c08301a6) (w 0x7b42fc891d0e6a 0x11c009841712ba 0xd3417988a882e3 0x11c0b8817988a2)))) (q (q (q (w 0x4e07884f10026 0x34c09086d708c2 0xcfa041c083073a 0x1af4136885d053e) (w 0x19c42fe81410e76 0xb4428e8b1f09a2 0x3444bf833305a6 0x110c1ce84210236)) (q (w 0x1bfc1ec840d061a 0xcc1ac845307c2 0xcc36d86971346 0x9c3ba40d38106) (w 0x29fc1b082290bb2 0xbd43e882d3071e 0xd6422983e112b6 0x105c18684110606))) (q (q (w 0x20c069868d1346 0x124c25040d38d7e 0x34e06986c88243 0x254425984730f89) (w 0x1ffc26f8077006e 0x1a241018711023a 0x14c1d68b4d12fe 0x2d421086ff0082)) (q (w 0x1b6c07588c901e2 0xc341828033073a 0x110c07383c50106 0xf241eb840d06b2) (w 0x61e06989a30f3e 0x224449f800f00c1 0x50c082841702ee 0x1e7c20683c9030e)))))) (q (q (q (q (q (w 0xc341ce83591346 0x110c07383c50106 0x4c37e400f81a6 0xe74069800f0dae) (w 0x3e041830d0066 0x121c37c846d1209 0x1c4426c84b71186 0xcb44bf830b0592)) (q (w 0xf8437f84210f16 0xcc1ce84530792 0x9c43dd401388c2 0x49c10f8045011a) (w 0xd34222868900c6 0xe74009834b06b6 0x1e41f840138066 0x49c10f8045011a))) (q (q (w 0x192c34486ff00c6 0x113c1a5835b069a 0x1b6c34b801308a2 0x4e00785170066) (w 0x5ba022c0ab12e9 0x1cf406382570242 0x28540da857114b6 0x1cec38381c90532)) (q (w 0x1140ab4061844a 0xc2c03086ad0e6e 0x1b2c068878b012e 0xf8420b840d073a) (w 0x18a44ae86030bbe 0x1b12022c11b12b6 0x76c09681491036 0xa7c5b0821b00da)))) (q (q (q (w 0x1ab452584d910ba 0x46c20686cb008a 0x256c31480610e6e 0xf844ae85df0c06) (w 0x2284400839d082e 0x192022c45308c2 0x1a0c031821f012e 0x1141ad80618696)) (q (w 0x4e009800f0d1a 0x11639d8bbb0e0d 0xd6c346806108a1 0x4e007801308a2) (w 0x1afa030c4830119 0x232404240138026 0x1b6196834d0616 0xf641ca842111c1))) (q (q (w 0x27bc036869d10f6 0xe74344821f023a 0x13c02084610066 0x13c2036c04700a6) (w 0x3c4230839d02e2 0x13c023806d02f2 0x1b635f846101e2 0x18608e89ef00c1)) (q (w 0x3e007806d0025 0x87c4f7859d00c1 0x18601986cc8027 0x2534130823512e9) (w 0x32036c26d0aca 0x25c05185af004e 0x20e4008012804f 0x11415681d10b4d))))) (q (q (q (q (w 0x20e4382881e810b 0x1b45bc82a9057e 0x1cdc06886cb0d5a 0x3c22383d700c2) (w 0x2e04042406d87c2 0x111c1f0806d010b 0x9a036c00f00c2 0x1a34036806112ae)) (q (w 0xe5c0d685ce804f 0x89412b80c70bba 0x2e0c543406d8e2e 0xa8c3ef823c811b) (w 0x291c31a874d055e 0x237c04683df07b2 0x23446f81c709e6 0x2ac04186c88157))) (q (q (w 0x44c366844b088e 0x27e408a86830066 0x20e52586ad0aca 0x11644cc81c90a3d) (w 0x1b3404189570ba6 0x39c1e2800f0066 0xa2a041c0270886 0x3a417d82d305a2)) (q (w 0x89422583e104a6 0x2362055c73b0e0e 0x31e38b83971332 0x1cec3e481c90156) (w 0x9c00780830e0e 0x111c1f08084801f 0x3e00786be804f 0x1cf415584ed02b9)))) (q (q (q (w 0x21621e87e48107 0xf32055c77b090d 0x24bc141841107b2 0x1aa444b887b0ae2) (w 0x63c17d82cb05a6 0x2ac23689a5092e 0x234445f8b1f097e 0x11dc5d984ed03ea)) (q (w 0x2ae00786c706b2 0x13843c580850615 0x2ac364408589be 0x2ae030800f0976) (w 0x15a41ac819f104d 0x1e5c4ab86c901a7 0x2ac090c3e1077e 0x1f1c59d40ab80c2))) (q (q (w 0x50e56986c4824f 0x2ac0a1879b0ddd 0x2141b240ab801e 0x50e22183d70d06) (w 0x113427d84110809 0x55e1ac895708a6 0x50e1ac820d0285 0x38c0a187bf02ad)) (q (w 0x1ab40078359041a 0x1b2a055c0610156 0x1b2403080ab0242 0x2ac3cd86c48157) (w 0x22d418540ab801e 0x1f94084843d01fe 0xa7c15382bf00ee 0x1de3c5811d01c6))))))))) (q (q (q (q (q (q (q (q (w 0x1e43b4843d17ad 0x3fe08e80e306ce 0xdc500855701e5 0x159415f811103f2) (w 0x97c17c40f381ae 0x1643ba412185ea 0x12c40dd877480b3 0x324049414388e6)) (q (w 0x21a45ea874c8193 0x5520abc12d025e 0xa6405188690382 0x5560ab82410522) (w 0x1f643b2812f0531 0x291c31581550592 0xf7c1ec83e107ae 0x5940ca415589a6))) (q (q (w 0x21ec06440498092 0x6bc119827f0bb2 0x6d41138211047a 0x32631085e30366) (w 0x2cf406481550d95 0xe7452383df088a 0x39c28b8ad30d8a 0x8cc33340c987c2)) (q (w 0x6d45c18211139e 0x1a402c41558366 0x1b2c07f878b0616 0x1a0c08b84510696) (w 0x291c2f980c910de 0x1ab407380ab07c2 0x16600780610e4e 0x1240e181df0421)))) (q (q (q (w 0xd6c30f85af0466 0x104427d812112b6 0xaba024c7170e4e 0x18743af81550b56) (w 0x17a42f786110c5a 0xd6c1a981170bd6 0x164024844d089e 0x2ac28b800f0e4e)) (q (w 0x1b1a024c0e700c2 0x121433240598286 0xf641f082d10d16 0x16602c86c48193) (w 0x2ac28b800f0192 0x32602486ad00c2 0x12435680590155 0x12600780c90302))) (q (q (w 0x1a3402cc9251115 0xebc1b983928193 0x4862b2840d01c6 0x14e45dd88dd032d) (w 0xe4c22c85af005a 0x15c57f85d3011a 0x604090828d0d1a 0x1241e280c912ae)) (q (w 0x3c22180610d5a 0x1ef2024c0ab0a2e 0x1cec0228a5b031a 0x2361ac81d30e0e) (w 0x2acc12b887b0881 0x9c2b882ab124e 0xf845ab8225008a 0x26cc38983df07b2))))) (q (q (q (q (w 0x9e024800f00c2 0x2343cb842701a5 0x58452d408d92ae 0x2ae38380450b5e) (w 0x236030808d0d91 0x2aa064c93d0519 0x324030871312ae 0x23428b80610302)) (q (w 0x9e024800f004e 0x12611e8bbd047d 0x24ec31d82db12fd 0x2ba4405866f026a) (w 0x89c588829302f6 0x2361ed83e30366 0x4a013c0270d7d 0x3fc09e4013823a))) (q (q (w 0x123a055c09f043e 0x86c26b81490f06 0x34e15c87928193 0xe1c21b80670fc9) (w 0x4041f64067823a 0xc2a07fc4b90b86 0x10b408f855916aa 0x15141ea41018b86)) (q (w 0xc2a090c387114a 0x170c3b183ef0512 0x1b0c1f086ca827b 0x2e620aac6bf0287) (w 0xa543a641578426 0x276a0b2c70715fa 0x5c16d4171852a 0x10a41cd4179847e)))) (q (q (q (w 0xdc1da417b8846 0xf5407d85450216 0xb4c3d040fb870e 0x1be592806e8303) (w 0x61e14982950c1d 0x24ea0c6c78b0155 0xe5c2c383770596 0xd4500418f8726)) (q (w 0xd601b89030aae 0x100c07f85c30049 0xd601a8110806f 0x3d402ec09700b9) (w 0xd60718034812f 0x3d60af81df032d 0x57e341886b06bd 0x44612c84e90221))) (q (q (w 0x1c620c9c11903a9 0x66620c8701051e 0x2ec20cdc91d05f1 0x67e14a80bf044a) (w 0x152c01d854d122d 0x1fec1618a13094e 0x6963fd8bb88077 0x6a63fd8be311f9)) (q (w 0xf20d7c2a31675 0x18c009403d8136 0xa621980288027 0x55c03a83210401) (w 0x1ca408781bf0426 0x4744738071023a 0x231431c867c80c7 0x210c1ac87e312ba)))))) (q (q (q (q (q (w 0x43e1568ad48137 0x11e423e86450c2d 0x1c7c56e83e307b6 0x43a08ec785044a) (w 0x1b240ae82df0106 0x1b34112823f0392 0x5bc52d410f8d86 0x173c14c8601036a)) (q (w 0x94c29880b70c46 0x2c9c05241578392 0xa4c1678187014b 0x293c0e481570ad2) (w 0x5be11287c9047e 0x784468410f821e 0xd640ae832903a2 0x183a087c10f0dfa))) (q (q (w 0x43c36140a5814a 0x6ba087c7070d1a 0x5a404d83590106 0x1c1c1c686c9044a) (w 0x26e00783228107 0x112041c6cd0106 0x13b439e822502d2 0x26e442f817882bb)) (q (w 0x46459484c10b0a 0x5742b4884313be 0x183c31c870703de 0x13b439e86130be2) (w 0x2f920aec22502d2 0x1c1c0ae8179838a 0x20c37486ed09da 0x66a041c68d021e)))) (q (q (q (w 0x43e1ac823d0452 0x183a0cdc20f0d25 0x83c291410f821e 0xbd4065847d1316) (w 0x6be2e7861906b2 0xbe200ac0150d95 0x2a1c08741b1808e 0x13cc20b85a0821f)) (q (w 0x43c3e189848367 0x290c12041b586b2 0x5da0dac359036a 0x6e61ac879f0de2) (w 0x6ee027801710f9 0x186c08a819b05e9 0x5042fe85f90372 0xd64360800f071a))) (q (q (w 0x8fc0dd84f309ea 0x41442081768337 0xad2082c4f306b2 0x246076887d0122) (w 0x187c10788b905e9 0x3a404984c30c82 0x6bc08281150122 0x6ec27984f506b2)) (q (w 0x9fc3af819b047e 0x2cec2b8827b04fa 0x6c40da82a3002a 0xbd2048c4f506b2) (w 0xa4c38c875f1042 0x13d427980910ad2 0x2461ac81b50546 0xbd2049ca31112d))))) (q (q (q (q (w 0x14ec11f809308fa 0x237c4c28411082e 0x22fc1ac82a31676 0x261438c40938f8e) (w 0x1f1c04985690e82 0xd640da82a30122 0x24636680830d92 0x13b458f84e3021d)) (q (w 0x1c644f3409386b2 0x2c7c04987c71676 0x1b241ac84ed09c6 0x1b0c04180910d9a) (w 0x2e0c59d40838d1a 0x1b243df80828123 0x1c1c491873a8107 0x1b0a049c22516ae))) (q (q (w 0x2c2450f40838106 0x17ac08c4105840e 0x5de57e810f8c16 0x1a320cdc43d1325) (w 0xcc27340838106 0x20c365807f071a 0x6c601986c0835f 0x6c4356819f0e0d)) (q (w 0x67e04181af0b32 0xb0c36380d90351 0x67c2bf808300fe 0x3660d789a3081a) (w 0x18e18f80630321 0x155400e81a10635 0x68c33f80870e5e 0x1a4057800d01be)))) (q (q (q (w 0x1a0c02d8063066a 0xb0c36387fb013e 0x20c01983c300fe 0x36408a8113033e) (w 0x7636487bf0d92 0x20f2031c0210d95 0x6ac12180b101d2 0xd6450e82f9081e)) (q (w 0xcc0d786c10d92 0x76361801d0106 0x26941bd880504b9 0x13bc4de83a7107a) (w 0x1a32034c0bf154a 0x824291401d803a 0x2a842138a25098a 0x45c021813b088e))) (q (q (w 0x89416f81e30bda 0x1584287404386b2 0x21e192801c8107 0x1b34015816f0e0d) (w 0x2e00586c681b3 0x2c35f801101b1 0xc2a008c087003a 0x1b02043c36b1022)) (q (w 0xf3c08c40118022 0x110c04988c70bd2 0x74192800b1116 0x29f2008c0110d82) (w 0x2bf40524093850a 0x20143f081f3059e 0xff42cf40d98ad2 0x15fc2e283b7023e))))))) (q (q (q (q (q (q (w 0x6b415e81188277 0x1f2430980a50be2 0x15a4167845715fa 0x1f2414a80a4833f) (w 0x4ec36040a58e0e 0x7406c800a8277 0xac00540d98022 0x1b6c3ea80f1009e)) (q (w 0x74008813b01b2 0x3640cf800a81b3 0x1b34008801d0886 0x2bf409c40d98d82) (w 0x1b7209cc22503ae 0x20ec1d8840102f6 0x4e40418aff016a 0x15c2b48105100a))) (q (q (w 0x741db86630706 0x2242041c01101b2 0xedc1fe80af02f6 0x198c04186f90de6) (w 0x20e00e801101b2 0x201409c800b0039 0x2be02b8569020a 0x2bf45ab81450e0d)) (q (w 0x160c1148abe8277 0x16bc0658b8d10f6 0x4d453d802d069e 0x43c10388b7101a) (w 0x5c43ea87450112 0x1b6c428813b15fa 0x110c4458083015e 0x36402b8011003a)))) (q (q (q (w 0x222c04481768107 0x15c2b48805020a 0x110c06c80830dc6 0x1d9a008c011003a) (w 0x1f741a783551252 0x90202ac4e300aa 0x20e0bc88a710b6 0x1c642d1408989da)) (q (w 0x49c11e853b044e 0x110c02a84ed02ba 0x4400e84ed0106 0x16ac38c40558d9a) (w 0x279c57e815d0107 0x110c3668569100a 0x6c4008801d00aa 0x1c418380868023))) (q (q (w 0x21e00a801080ab 0x2be30186d30ba1 0xe7435282450dfd 0x164c01086fe8197) (w 0x1f1c38c40d9873a 0x14dc11e87dd0b46 0x13b43b580890a7e 0x110c04380cb01b2)) (q (w 0x152043c011003a 0x16c218819101be 0x1a0c2e283fd013e 0x15fc40986ad115e) (w 0x15600386bf018a 0x2e2c08c8b311019 0x2e405785ed0c1e 0x5c45578b4b01da))))) (q (q (q (q (w 0x15402b80899116 0x20a02acafd0886 0x1b3457e89e71132 0x21c221805500d2) (w 0x1fa02ac011003a 0x20e008805500c6 0x642043c5890479 0x4ac21982c30476)) (q (w 0x3140f586ad015f 0x15403f8011003a 0x15c57e80888197 0x4400e84430196) (w 0x1a435640898106 0x740f58443015e 0x20c02a807f0022 0x11fa008c6c90112))) (q (q (w 0x4e200ec47b0826 0x1ed43a040558e26 0x190a034c7190e02 0x664147841b0442) (w 0x60c506407f8c1e 0x1d342d587408107 0x2bd411088991046 0x1a32044cafd066e)) (q (w 0x1ae437240118022 0x55c08a8a4f0dd6 0x1c1c112805301e2 0x2be39d812d0f92) (w 0x5643c68a5b0c4d 0x2bc341821f034e 0x1c1c39d81c9025a 0x2efc36140af896a)))) (q (q (q (w 0x9cc05740cb80a6 0x1b3a057c0110d8e 0x1ab206fc6d1001e 0x1a9437040af815e) (w 0x43e0578325020b 0x1b141cb847b0eb5 0x1ae4095c6bf0f3a 0x4b438382910b86)) (q (w 0x40209ac6cb0e76 0x1b1a080c4030f16 0x2bc008810f026a 0x2843d88396821f) (w 0x3fc357853507ae 0x1ac435d86b70c9a 0x145c0578443021e 0x18408240a18022))) (q (q (w 0x63434140618142 0x4436580cb0143 0x3c36140af80c2 0x4aa057c6c1015e) (w 0x1afc3ce87650522 0x170c4e88025020b 0x4425a87fb0a02 0x2bc36382dd0d96)) (q (w 0x9600a86c100c2 0x18626982850c9d 0x23e012808f0d59 0x1fdc02b890110cd) (w 0xd5a057c13717ce 0x18dc131807709b6 0x9dc52586830812 0x1fdc0ac80af022a)))))) (q (q (q (q (q (w 0x4403085610d8a 0x23c36180270492 0x1b1c012801100c2 0x18408240778d82) (w 0x1dc36085c30126 0x1b2c01280110d8e 0xc041e94015802a 0x292012c6450c8e)) (q (w 0x19242a180250006 0x1c1c1498187036e 0x115c11289490ce6 0x472001c569059e) (w 0x292012c0b702de 0x944b587150556 0x941c68002804b 0xe2b482cf071a))) (q (q (w 0x1cec1f087c9018d 0xe22b800301be 0x2e0426483c90ce9 0x9658884270556) (w 0x1b0a03bc3510149 0x4428b80150006 0x17c33c40038d5a 0x86c01f800d028e)) (q (w 0x32c0d2809f0d06 0x1b0425a82491496 0x255c4cc818e807f 0xfc06f83e11132) (w 0x1b0c2b485170d8e 0xe00a80110006 0xfe02b814b00a9 0x4dc2888ae900d1)))) (q (q (q (w 0x1ab202ac0570296 0xfe0018015007e 0x15a446e8b69032d 0x109c1df808c80bf) (w 0x15c02f814b00d2 0x4b425f89aa811b 0x1a43728ae91622 0x15c02f814b00aa)) (q (w 0x92428b808d0dce 0xc01f8011002a 0x1afc490802a8007 0xac01280768057) (w 0xc2b482cf0886 0x1b040018325002a 0x256424740258d5a 0x1dbc0a484d70082))) (q (q (w 0x1b143ce801c8057 0x1ff452581a50056 0xc9435f84b50492 0x5400886c10d8e) (w 0x1a2001c0250006 0x145c09c801d95fa 0x54008805f0296 0x72001c00300ae)) (q (w 0x7602b805f0296 0x9600180c50d59 0x1b0c3fe84b50b99 0x4400182490d8e) (w 0x174403f402b804a 0x69429986c506a2 0x92405a80bd0172 0xfe57e8899096a))))) (q (q (q (q (w 0x1a0c1b7821f00c9 0xfc076804100a6 0xe7419186c7013e 0xc00a80250056) (w 0x2abc00e40258022 0x145c0018015004a 0x2c9c12840038022 0x6c4366401d919e)) (q (w 0x1ab2015c003004b 0x156c27f80c50076 0xe7400886c7096a 0xee00186cd0056) (w 0xaea01fc1370b01 0x343aa80790bce 0x27c49c84730962 0x9dc34186c50106))) (q (q (w 0x156c00d80110586 0x44c08a8427007e 0x1b0c02b888b00b2 0xe7436386cd0d5a) (w 0x145c001802b155e 0x5600880150076 0xfe37c80290d6d 0xfc3668b590d59)) (q (w 0xc0088aaf002a 0x2352001c02b0076 0xd4444e875f0702 0x8940228049047a) (w 0x8940b4846f128e 0x4b410a8072802b 0x8f439d827914b6 0x1b1425b8225008a)))) (q (q (q (w 0x3c1c6801504e6 0x8940b482490022 0x5636186c10006 0x1ab4007893f0141) (w 0x5400886c10d96 0x2e3c39f40158d86 0x3fc35f402b8886 0x1b044be86cb0056)) (q (w 0x940018011002a 0x150c1bf8720802b 0x1c2c1cc846f1302 0x5a422b856912d6) (w 0x6b417b402b844a 0xac0f7888901d2 0x8940b48afd0c1e 0x19c055402b88ae))) (q (q (w 0x3c49f8683043e 0xac35686c10922 0x194c27b88448077 0x1c6430987410e02) (w 0xa4429f823c807f 0x2d843a080c9168a 0x12dc01f81dd09f2 0x1afc488811f0d8a)) (q (w 0x1b04525842d05ba 0x226457e802b0d5a 0xc008803b0d86 0x13344b84015802a) (w 0xbec1a9844b02ca 0x13c527867112fe 0x262430a81f3035a 0x1cec0e4822515fa)))))))) (q (q (q (q (q (q (w 0x54012402b8e0e 0x1c0448756802b 0xfe34f86ba8077 0x14fc23785fb0e9d) (w 0x2f4027837d0bae 0x295c38680eb01e2 0x2a942d5802a808b 0x111c495402b94ae)) (q (w 0x8fa024c881047a 0xbe400b84491256 0x16b202ac04f05ee 0x17ec2e5863b008e) (w 0xb40f440598bea 0x150424a8499074a 0xb60a0823f0a7e 0x12402a8059052a))) (q (q (w 0x1d5c57e802b0166 0xec52b80070a2e 0x724385402b808a 0x2fc39d870712d6) (w 0x1262022cafd14ae 0xa5429f849503d2 0xbdc00b8241047e 0x657e8001009e)) (q (w 0xb414a8893010d 0x114059800100b2 0x652b800715fa 0x5b406c8029007d) (w 0x145c000802b0d56 0x4400a803b073a 0x2e0c11e40018006 0x8cc48488e90a7e)))) (q (q (q (w 0x54048866a802b 0x4bc45388b6802b 0x5457e88b08053 0x222c49f88f90892) (w 0x3d4296802901da 0x14fc484401580ae 0x65a015c66b047a 0x17cc24981190102)) (q (w 0x22541e5863d0a86 0x2e0c0eb85270dea 0x2cec27b82270502 0x541ba888b024e) (w 0xa429680f50056 0x23e4187805701da 0x246c587402d8f5e 0x194c27b841d05fe))) (q (q (w 0x184c38c85a50b46 0xac01682930ad2 0x14b407a8375002a 0x56014805701da) (w 0x92015c42d0069 0xc0088517002a 0x2b0c35f40158002 0x754355811312fa)) (q (w 0x2bd420a83030112 0xe84206834b000e 0x23e425687af061e 0xfe40268222805b) (w 0x1afc175855f0042 0x1aac01f891f01b2 0x64a01dc39d0a2e 0x2bf448d85f3040a))))) (q (q (q (q (w 0xc5c1438671116e 0x1c28b803b1066 0xdd45338029061e 0x203c44580290892) (w 0x1ebc18783a1081a 0x5401688f9095a 0x1a3400880030002 0xe1f1868e8003)) (q (w 0x1b1c360806b0001 0x5619882f48023 0x332008c0110d85 0x413680970146) (w 0xb605380008053 0xee00880070d7e 0x14cc1a087290315 0xfe2ad8b851272))) (q (q (w 0x2c2022c0630049 0x39c1ac804303c6 0xec16f803b0002 0x1264208aa08087) (w 0x12422683390005 0x741ad81e703a2 0x183436286830bb2 0xfc00980c10186)) (q (w 0x110c000888f063e 0xa4c14a839d044a 0x1b3401d80210e0e 0x9402280430d92) (w 0x12c17d40038922 0xc7c009401d86b6 0x4c00e86828027 0x10c3648003035a)))) (q (q (q (w 0x9401d80010d9a 0x1ab2001c0450922 0x1cdc36687fd0fd6 0xe00080e70006) (w 0x39c081801d022d 0x1a0430985f10002 0x6b420a8b8108ae 0x1a043838187000a)) (q (w 0x105408380210d96 0x1624880030076 0xc20a84fd0d59 0x1439b84910076) (w 0xf2001c00101ce 0x1b041dc838301aa 0xc8c001c0030002 0x124401d8003001e))) (q (q (w 0x1601683228007 0x2bbc1a5877b1039 0x26a007c3fb0246 0xbf42ca4013805a) (w 0xbc41a586c913ca 0xa444038463027a 0xaa4036870707ae 0x344091842d121e)) (q (w 0x1b0c36583bb0eba 0x407386bf0d5a 0x4c008802d0006 0xe740128005073a) (w 0x13dc293401d800a 0xaa411087410e02 0x4a4068842d121e 0x435f86c30776)))))) (q (q (q (q (w 0xe740098011005a 0x940018005003a 0x1b0a001c005073a 0xc08d80290776) (w 0xe00280130002 0x16361802d004d 0x118c18583690b89 0xeec019880708ca)) (q (w 0x4621680010eba 0x1814417802f0ee5 0x4e06883bb085a 0xf5c07988390021) (w 0x28c40f83931122 0xf0435f854f06e6 0x484009818905ba 0x110c39580d1085a))) (q (q (w 0xc00080050776 0x5cc000c02d0646 0x1600082cc8007 0x1b02008c00116e5) (w 0x70c4754013864a 0x58c4838ab501ea 0x86363801d80ae 0x1ecc53783e905b5)) (q (w 0x740408b07002e 0x15c0b18907156a 0x5e44580010ad2 0x24ec18987b3160d) (w 0x762b48797039a 0x15c35089650822 0xc6456e40278002 0x28241b140298e3e)))) (q (q (w 0x27642a682a5005b 0xdc43cb402f89a6 0xee008868c8067 0xba01ec0051789) (w 0xbe00084b7029a 0x2b4185843d02a5 0x19644f1854509be 0x2743c582a50ea6)) (q (w 0x1afa01fc001000a 0xbc3654043800a 0x11602183e1005f 0x12dc0228033005d) (w 0xbe0008043029a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,53),(1,1108009767845683387),(2,213),(3,712789),(4,1253509),(5,8855450583504444506166),(7,1139534415213011097),(8,153),(9,123709353148502),(10,69827377619012),(11,2576175538527306917804972670525465),(12,127008962437172),(13,2089172),(14,2576175538527196201315033472639001),(15,14228693133),(16,69517920605269297358643216),(17,59380406648917),(18,1032278),(19,314474553042870632792252031001),(20,314474553042870612449005256748),(21,69521536631052732615360553),(22,626473226450036497233533501525),(23,1085493412801290280),(24,574460400068223070638363279400),(25,70126146885094417374085205),(26,69521425950588290358050857),(27,9335137994716412043304),(28,7969822193993922060423),(29,24),(30,87),(31,633901773527673928898972410008),(33,84),(40,53329065615377),(45,80274080735272),(46,10268778536),(48,9335137995816190681113),(55,66498447197159077107204240),(58,65894131807253458274287751),(62,8301967182757513920662),(66,9335119980317231210641),(74,4686035995257410584622),(76,10268860468),(78,1204276),(84,534845108999723981186414977065),(86,1089588),(103,1139511322648936488),(105,9076626847213527859350),(109,14429642884),(114,968374534258720808),(122,572013780679335944),(125,69521536662593875073040534),(128,139104395993303),(136,4665503911648129457602633107906601),(153,9335083922380335226932),(161,138553498247253),(166,125905154768936),(167,72846230033291969760231464),(168,125905692565556),(170,138553499222109),(175,8855085735856715866153),(179,18740600954530314533937159),(181,60480052191239),(186,9076883578784056729640),(190,127004801294376),(191,968374537145409671),(192,46734613094405),(194,819750800901324841),(205,1108003719927685255),(206,101716033871912),(217,572024230469443663),(219,220455974060076),(227,34156213048129349400985616),(230,68727664771117),(231,74357239914028594581651601),(266,132503634845736),(271,132503030603816),(279,12282388532),(283,1097780),(291,846777896962129972),(308,101717106917416),(309,101717107744820),(311,101708315557912),(314,101717040627753),(333,12685107252),(335,16980091054),(336,1031425482019938356),(338,16980090932),(348,12819292332),(352,20605326101997283227819880855571382316),(355,76774980719650129333895310),(363,68726255427661),(364,60480052191273),(369,4888650045273899197649841059971124),(385,224306412503116),(394,9335115471763895337054),(401,1753300),(405,382833457862197267),(407,508967237408383021),(418,2576175538828874190838386907365422),(427,1139540462862303411),(433,8707908163809546305621),(437,123709689569425),(453,1080947483116642342),(456,55531511914532),(463,9798991924),(465,110621398517234025747955790),(469,69823915254531130474790952),(483,846779546632224820),(487,125901665017873),(488,7932928714642998607924),(507,16980353230),(527,1085494519158989007),(535,1085494519158644788),(540,1107994922022281268),(554,9335178524913900683425),(557,68725852823612),(560,53332018831392),(568,222108194734179),(570,9224480048822248685746),(576,224853819129881),(591,3394583760066339667993),(601,128108608659496),(603,132506789388328),(605,131957033582633),(613,572025878931587117),(659,3542202751401538994252),(664,1751930493294796804),(724,558508482442772561),(741,213856219611140),(744,218254266122244),(746,213858904293420),(747,222652312633348),(760,3318049),(761,3350817),(771,1130522268155822230),(775,217707194990636),(776,216060075294796),(777,222105241501740),(800,222657145061452),(801,217709342736460),(813,9335043396577402855492),(815,8892344050210917417096),(826,38388006891177951707627582),(845,8892362092100639424552),(848,69827377618952),(890,3542202753600629358668),(893,5704318981),(896,69827377741886),(900,56628540129302),(903,69826572509246),(911,69827377725500),(912,38387195256956705952972844),(918,7969822186296669438048),(920,132503634845841),(924,69827377872990),(926,69826370822199),(928,69827377872958),(940,307042983466207710022134759492),(943,69825498669118),(950,69826572509285),(956,33854018585810625662386222),(960,37782068178787746623897644),(964,55531041775623),(965,16980336855),(971,69827377856604),(972,9076766458802043297844),(974,15301517381),(977,833265998501306502),(980,55531511914578),(981,130300517498972),(992,6376087637),(997,12685000756),(1021,127005875298344),(1030,26391030841369),(1034,572024230469492830),(1039,15301517394),(1042,6912892966),(1045,9445746394417134698656),(1050,563017030543646797),(1057,572025879736934494),(1060,8892371100950437871782),(1062,62129655119889),(1066,9076626847213594787892),(1067,76473819184913245789143092),(1071,4169428083652954857497),(1074,6494006103054866325639),(1083,846777896961876020),(1085,3136320334185749331972),(1093,2751725593),(1094,4685981958111746252841),(1096,1040453574210543748),(1102,34088551653395),(1103,53332421550148),(1104,572010485097603104),(1111,1318928),(1115,26391030824985),(1117,4685756755037546512428),(1121,1085494519158907076),(1125,274751466596843564),(1131,125347815563289),(1137,118761685901447),(1146,38388006967750691788636218),(1152,22542136057861),(1155,463901000940683289),(1164,968378385771675814),(1166,218254735982601),(1171,572024229395554336),(1174,55531041792025),(1184,1139515171947372722),(1191,68725584339012),(1192,1139540462862188716),(1195,69825498677327),(1197,1824027674583752780),(1202,572025878461775924),(1215,6510207044),(1217,968375087236694163),(1219,27203708975708465048772612),(1226,55531511914501),(1233,62128917299232),(1234,62129319985231),(1235,563017031214538760),(1236,62128917299292),(1237,1085497268072390820),(1239,1139543212245655604),(1243,9076622339214444511284),(1244,62126970576913),(1253,1122372),(1263,572025879736991852),(1267,572025879736934462),(1290,38386715538020300621275180),(1296,8302034750497363517593),(1306,1044961022799675556),(1313,62127776047141),(1317,14429642806),(1325,33539064520742),(1366,9076870068535266394247),(1370,463901001410486280),(1387,68726725238869),(1390,69827377856572),(1401,68726255476821),(1409,563017030879060045),(1410,572019280452378672),(1415,68726725271643),(1428,563017031214809165),(1447,37936372719621),(1464,4575224925327924543566),(1481,307042983687550624507871477797),(1506,1736791)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720568 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x116002844302a9 0x2404493898701d5 0x80443281088093 0xc542d284eb0552) (w 0x22bc3988049088e 0x2544028807b0d06 0x2740a880db001a 0x1b0413a824710ee)) (q (w 0x16541ab85670aee 0xf7c02284d3054a 0x1c07383d707b2 0x4017803b0086) (w 0x11dc01386ca800f 0xec01780070a2e 0x114c20b849e808b 0x1840104049889e))) (q (q (w 0x10c28b8049022a 0x114003802f0076 0x1ab4002801b0d9a 0x17445a783aa800f) (w 0x190c363851b072e 0x1d7c4f3874102ce 0x13140d988bb113a 0x1c7c3cb8569098e)) (q (w 0x1b340a186cb0d92 0x4002801b0886 0x8601d8043000e 0x1419185c7007d) (w 0xf144718236805f 0x110c191802f07ee 0x4002801b01ce 0x22842408302807f)))) (q (q (q (w 0x1c01f8020808b 0xd8a003c6ad0076 0xa6c1e340218f56 0xc41cf403f8002) (w 0x53404e803f042a 0x87c34140318002 0x126164894e807f 0xa5a025c0010159)) (q (w 0x409f404d8002 0x156000822e809f 0xa9202cc00102a1 0x4137405f8002) (w 0x18e00087ca80c3 0x272032c00110a9 0x446b40678002 0x1ae000887680d3))) (q (q (w 0x26ba036c0010541 0x44db40738002 0x1e6000885680ef 0x22ea03dc0011195) (w 0x44b2407f8002 0x6600080188103 0xf42041c00105c5 0x404a40878002)) (q (w 0x23600084388113 0x9aa047c001085d 0x40a640918002 0x25600082688127) (w 0x26204bc0010f31 0x406740998002 0x276000869a8137 0x8da04fc00101c9))))) (q (q (q (q (w 0x409940a18002 0x6000814e8147 0xc8a052c0070d85 0x1fc01440a7800a) (w 0x8ac3c040298556 0x1ea055c2510a82 0x6540ee8a5b0392 0x12fc0ac818515ba)) (q (w 0x140418aad094e 0x1ee2b084b108e6 0x20e00285471469 0x183c2eb891d0df5) (w 0x12c00640ad8c26 0x82057c84905da 0xfc000402187ba 0x93c076804100a6))) (q (q (w 0x1354185400182b2 0x11b40df848900fa 0x2b42a180f90382 0x2ec125810d01f6) (w 0x12dc04980b5016e 0x47c154842d0922 0x15a400088250e12 0xaac01b86cb0086)) (q (w 0xe740038675055a 0xcc1f285690042 0x1b2c0218093096e 0x601d80a5006e) (w 0x18c037801f0cbd 0x6743d1809d09aa 0x23c4d5817502fa 0x47c36380af08e6)))) (q (q (q (w 0x24c002803100ce 0xcc1eb8001096e 0x10c25b80930106 0x9405280370d96) (w 0x1cc3654001873a 0x5a010c0a5003f 0xa4055401788ee 0x1a8455a80f50386)) (q (w 0x5c0b18057120e 0x8401d800108ee 0x230c02486f4802f 0x6fc001830b061a) (w 0x1ec27585030e72 0x107c2b080570d42 0x1c3638473011e 0x8400b8043073a))) (q (q (w 0xe74012803b0002 0x1de439c4001814e 0x2241f283dd0dea 0x600086c88007) (w 0x5e17f83e50039 0xb62000c0010d59 0x344396401d89da 0x1a3403083bb00ba)) (q (w 0xb02010c007014a 0x26945b84025865e 0xa629b85390ade 0xd5416589b9038d) (w 0x149c2d480248063 0xc41ce87c110be 0x1c3c1568029102a 0x1cf400384770d7e)))))) (q (q (q (q (q (w 0x84000800509da 0x195422d83e6804b 0x131c2ea807f0112 0x1ce439e800713be) (w 0xab427685691652 0xcaa014c00113ce 0x2b407b80b7045a 0x6dc2f2816b0f82)) (q (w 0x1ce439e89df098e 0xa44f382ad09da 0x860108001004a 0x17cc240884d0231) (w 0x28541818345038a 0xab415584f311ea 0x8601086c6804b 0x28d2014c071058d))) (q (q (w 0x24c01084730966 0x743634021800a 0x22a00ec0210002 0x38408582c701fa) (w 0x1e2c050836b00e2 0xd3c5824031885a 0x17c408c888a8067 0x82c1038612806f)) (q (w 0x150c12680ee807f 0x190c2f6856f0232 0x4c41aa85d110f6 0x5840ad86131486) (w 0xfc01988b7101a 0x3b2019c03700ae 0xc4341403f816e 0x16641e788af0d96)))) (q (q (q (w 0xc605280210002 0xce01b84710065 0x19d4587851905f1 0x15a44d387410e02) (w 0x20ac06881ce806f 0xeec09185c50d06 0x16642bf85610d1a 0xfc01940418a2e)) (q (w 0x18a4026403380ae 0xdc1558032807f 0x10c1e7804100ae 0x1c23b801d0922) (w 0xc40528021073a 0x145e286c10002 0x1400d86cc8003 0xa403a40018002))) (q (q (w 0xdac025800d01c2 0x10b4033805b0f16 0x43564007824a 0x7604f80a08003) (w 0x442010c0a70002 0x25040df4029824a 0x154033800d02fe 0x400c80288063)) (q (w 0x1b406940298042 0x38c34680770122 0x401e86c10aca 0x17c15c80308067) (w 0x1a0c10e80a28063 0x4025803100a2 0x9a018c0330042 0x1b2401886cb02aa))))) (q (q (q (q (w 0x1b04019800508ee 0x66a013c6c30042 0x16441fb800d0a9e 0x17c042802f0096) (w 0x159401980e700ce 0xfa017c5c70002 0x734594827b12b6 0x15a44f388430e3e)) (q (w 0x57c01786cb02aa 0x1b0c013851709da 0x1b1c3608599000a 0x9e01080010032) (w 0x149a00fc01f0d91 0x15c38086a1002e 0x11dc08f802b0552 0x7c22180210066))) (q (q (w 0x400c86c1004e 0x159c01640178086 0x168c14f805909c2 0xac15482bf0572) (w 0x12ec1e78683024a 0x1b1c27685170042 0xe2a00fc0010032 0x246413081590052)) (q (w 0x7c36589e70552 0x9c21680170a2e 0x1b1c3608a4b0aca 0x400c80550492) (w 0xcc010804301ce 0xf4002801b0d9a 0x2bcc16b86748003 0x19dc32d83a2800b)))) (q (q (q (w 0x554320875900be 0x113c4bf83d707c2 0x1b0c1c689a308c2 0x207a00bc0010d8a) (w 0xbec023897f10f6 0x1b0c1ef844b0302 0x2e4a00cc0010f3a 0xe444ab89a90102)) (q (w 0x5c00c844d0046 0x1b14361879d113e 0x111c02240178002 0x95200cc41707be) (w 0x17d429885cb0f12 0x72c027854106f2 0x265401183910f52 0xec03480170032))) (q (q (w 0x10c36286ad0d86 0x1a400e40178002 0x1b0400080170076 0x6600086c4802f) (w 0x11d200bc03d002d 0x3744c180790ff6 0x26c035800d0712 0x1542b28095013e)) (q (w 0x404365401f8002 0xaac3904021802e 0x20d400b84430cea 0x8e23784cb0ad2) (w 0xa009c0130d7d 0x2bcc15680150046 0x5c221800505a2 0xe01080430032))))))) (q (q (q (q (w 0x7c14f8a4b00c9 0x1b2c3568565012a 0xc00e86ac803f 0xaa42488034803b) (w 0x47c00283a3085a 0x184432e8673083a 0x743ce8af3002a 0xc00b84430d5a)) (q (w 0x6401082d70ad2 0x1b2436080010086 0x562648b028007 0xe2001c03d0005) (w 0x34510860708aa 0x21c14f8009011a 0x159406b80970132 0x1a3404880170776))) (q (q (w 0xc3b680188013 0x26e40038682801b 0xec36580130f3a 0x166400b80030d82) (w 0x7a003c00d0002 0x1e36080070492 0xc003888d0d59 0x272c054401d8032)) (q (w 0x10b406888910f3a 0xeec00786bf0246 0x5c365868d0d8e 0x24b4009400f8002) (w 0x1c00c801d001e 0x1b2a003c0170d82 0x3400540098012 0x39c12480030a2e)))) (q (q (w 0x5c36080070012 0xec0128004800f 0x277c0218ad7002a 0x110c36286ad0982) (w 0x1c0018569002e 0x4400540018002 0x9240018517002e 0x6426089df09da)) (q (w 0x1b040008003000e 0x6a000c6cd007a 0x8043071a 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h32 h33 h35 h36 h44 h52 h58 h59 h60 h64 h74 h78 h79 h96 h100 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720568 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1180,(R u78 Z2370 78),Z3500⟩,⟨Z373,(R u21 Z1456 21),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3895⟩,⟨(R u78 (R u74 Z709 74) 78),(R u37 Z1879 37),Z2838,(R u78 (R u74 Z709 74) 78)⟩,⟨Z980,(R Z2086 u33 33),Z3166,Z980⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),(R Z1230 u96 96),(R Z2408 u15 15),Z3551⟩,⟨(R u74 Z495 74),(R u78 Z1543 78),Z2630,(R (R Z4035 u32 32) u96 96)⟩,⟨(R u79 Z808 79),(R u101 Z1935 101),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u79 Z808 79)⟩,⟨Z1033,(R (R (R (R Z2191 u35 35) u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191),Z1033⟩⟩,⟨⟨Z141,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R u79 Z2428 79),Z3663⟩,⟨Z528,Z1597,Z2764,(R (R Z4069 u32 32) u96 96)⟩,⟨(R Z906 u17 17),(R u101 Z1995 101),(R u57 Z2928 57),(R Z906 u17 17)⟩,⟨Z1076,(R (R Z2273 u100 100) u124 124),Z3298,Z1076⟩⟩,⟨⟨Z181,Z1390,Z2482,Z3756⟩,⟨(R u79 Z556 79),Z1758,Z2797,Z4131⟩,⟨Z944,Z2035,(R u121 Z3039 121),Z944⟩,⟨(R u21 Z1131 21),Z2341,Z3427,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1192,(R u78 Z2374 78),Z3506⟩,⟨Z402,(R u85 Z1482 85),(R Z2589 u122 122),Z3917⟩,⟨(R u79 Z771 79),(R u101 Z1895 101),Z2842,(R u79 Z771 79)⟩,⟨Z989,(R u121 Z2106 121),(R (R (R Z3180 u58 58) u64 64) u190 190),Z989⟩⟩,⟨⟨(R u1 Z90 1),(R u57 Z1245 57),Z2413,Z3603⟩,⟨(R u74 Z499 74),Z1553,Z2643,Z4046⟩,⟨(R u78 Z816 78),(R u101 Z1939 101),Z2899,(R u78 Z816 78)⟩,⟨Z1038,Z2200,Z3246,Z1038⟩⟩,⟨⟨(R u36 Z151 36),Z1341,Z2444,Z3670⟩,⟨(R Z537 u15 15),Z1712,Z2770,(R (R Z4075 u32 32) u96 96)⟩,⟨Z922,(R u101 Z2000 101),(R u121 Z2937 121),Z922⟩,⟨(R u21 Z1081 21),(R u37 Z2278 37),(R (R Z3316 u96 96) u124 124),(R u21 Z1081 21)⟩⟩,⟨⟨(R u78 Z288 78),Z1422,Z2486,Z3810⟩,⟨Z570,Z1809,(R Z2803 u117 117),Z4137⟩,⟨Z954,Z2051,(R u57 Z3106 57),Z954⟩,⟨(R u21 Z1142 21),(R Z2353 u14 14),Z3469,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1206 u32 32),Z2385,Z3522⟩,⟨(R u1 Z421 1),Z1500,Z2594,Z3932⟩,⟨(R u79 Z775 79),(R u37 Z1907 37),(R Z2855 u117 117),(R u79 Z775 79)⟩,⟨Z1001,(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3206 u122 122),Z1001⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1268 121),(R u79 Z2417 79),Z3610⟩,⟨(R u78 (R u74 Z504 74) 78),(R (R Z1576 u15 15) u32 32),Z2674,Z4055⟩,⟨Z895,(R u37 Z1961 37),Z2909,Z895⟩,⟨(R u21 Z1044 21),Z2220,Z3258,(R u21 Z1044 21)⟩⟩,⟨⟨Z158,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3703⟩,⟨(R u79 Z545 79),(R u36 Z1726 36),(R Z2778 u53 53),Z4115⟩,⟨Z927,Z2019,(R u121 Z2941 121),Z927⟩,⟨(R u85 Z1104 85),(R u101 Z2313 101),Z3321,(R u85 Z1104 85)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1442 u96 96) u124 124),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3817⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R (R Z1814 u97 97) u100 100),Z2813,Z4144⟩,⟨(R Z962 u17 17),(R Z2058 u100 100),(R u57 Z3118 57),(R Z962 u17 17)⟩,⟨(R u85 Z1156 85),(R u78 Z2359 78),Z3473,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z1220,Z2394,Z3546⟩,⟨(R u74 Z488 74),(R (R Z1524 u14 14) u32 32),(R (R (R (R Z2618 u35 35) u52 52) u59 59) u179 179),Z4017⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u37 Z1913 37),Z2862,(R (R (R Z801 u14 14) u15 15) u32 32)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u74 Z2152 74),Z3211,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z128 65),Z1293,(R u79 Z2424 79),Z3635⟩,⟨Z516,(R u79 Z1591 79),(R (R Z2697 u100 100) u124 124),Z4061⟩,⟨Z899,(R (R Z1983 u35 35) u167 167),(R u57 Z2924 57),Z899⟩,⟨(R u85 Z1060 85),Z2253,Z3262,(R u85 Z1060 85)⟩⟩,⟨⟨Z172,Z1375,Z2471,Z3746⟩,⟨(R u79 Z550 79),Z1732,Z2793,Z4122⟩,⟨Z936,(R u36 Z2028 36),(R (R u121 Z2945 121) u122 122),Z936⟩,⟨(R u85 Z1111 85),Z2330,Z3327,(R u85 Z1111 85)⟩⟩,⟨⟨(R u79 Z335 79),Z1447,Z2548,Z3825⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R (R (R u36 (R Z1843 u35 35) 36) u44 44) u52 52) u164 164),Z2824,Z4153⟩,⟨Z970,(R u57 Z2074 57),(R u121 Z3143 121),Z970⟩,⟨(R u85 Z1167 85),Z2366,Z3491,(R u85 Z1167 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1182,(R u78 Z2371 78),Z3501⟩,⟨(R Z376 u136 136),(R u21 Z1461 21),(R (R (R Z2565 u52 52) u58 58) u178 178),(R (R Z3903 u32 32) u96 96)⟩,⟨(R u78 Z721 78),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2839,(R u78 Z721 78)⟩,⟨Z982,(R u121 Z2093 121),Z3168,Z982⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),Z1235,Z2409,Z3598⟩,⟨(R u78 (R u74 Z496 74) 78),Z1544,Z2639,Z4041⟩,⟨(R u79 Z810 79),(R u101 Z1936 101),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u79 Z810 79)⟩,⟨Z1035,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191),Z1035⟩⟩,⟨⟨(R u36 Z148 36),(R u74 Z1326 74),Z2435,Z3665⟩,⟨Z532,(R u79 Z1598 79),Z2765,(R (R Z4070 u32 32) u96 96)⟩,⟨(R Z908 u17 17),(R u101 Z1996 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z908 u17 17)⟩,⟨(R u21 Z1077 21),(R (R Z2274 u100 100) u124 124),Z3304,(R u21 Z1077 21)⟩⟩,⟨⟨Z184,Z1391,Z2483,Z3769⟩,⟨(R u79 Z557 79),(R (R Z1760 u97 97) u100 100),Z2798,Z4132⟩,⟨Z945,Z2045,(R u121 Z3040 121),Z945⟩,⟨(R u21 Z1133 21),Z2343,Z3430,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1195,(R u78 Z2375 78),Z3517⟩,⟨Z403,(R u85 Z1487 85),(R Z2591 u122 122),Z3924⟩,⟨(R u79 Z772 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2849,(R u79 Z772 79)⟩,⟨Z990,(R Z2112 u97 97),(R (R (R Z3181 u58 58) u64 64) u190 190),Z990⟩⟩,⟨⟨(R u1 Z91 1),(R u57 Z1248 57),Z2414,Z3604⟩,⟨(R u74 Z500 74),Z1566,Z2644,Z4049⟩,⟨(R u78 Z818 78),Z1957,Z2906,(R u78 Z818 78)⟩,⟨Z1039,Z2217,Z3251,Z1039⟩⟩,⟨⟨(R u36 Z154 36),Z1353,Z2450,Z3689⟩,⟨(R Z538 u15 15),(R u36 Z1723 36),Z2771,(R (R Z4077 u32 32) u96 96)⟩,⟨Z923,Z2011,(R u121 Z2938 121),Z923⟩,⟨(R u21 Z1083 21),(R u37 Z2287 37),Z3317,(R u21 Z1083 21)⟩⟩,⟨⟨Z289,Z1423,Z2487,Z3811⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),Z1810,Z2806,Z4139⟩,⟨Z956,Z2052,(R u57 Z3111 57),Z956⟩,⟨(R u21 Z1143 21),(R Z2354 u14 14),Z3470,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1214,Z2387,Z3524⟩,⟨(R (R Z429 u10 10) u137 137),Z1507,Z2607,Z3936⟩,⟨Z777,(R u37 Z1908 37),(R Z2856 u117 117),Z777⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R Z3207 u122 122),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z118 65),(R u121 Z1274 121),(R u79 Z2418 79),Z3611⟩,⟨(R u74 Z505 74),(R (R Z1577 u15 15) u32 32),Z2677,Z4056⟩,⟨Z896,(R u37 Z1972 37),Z2910,Z896⟩,⟨(R u21 Z1046 21),Z2221,Z3259,(R u21 Z1046 21)⟩⟩,⟨⟨(R u36 Z159 36),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3706⟩,⟨Z546,(R u36 Z1727 36),Z2790,Z4116⟩,⟨Z929,(R u36 Z2022 36),(R u121 Z2942 121),Z929⟩,⟨(R u85 Z1106 85),(R u101 Z2320 101),Z3322,(R u85 Z1106 85)⟩⟩,⟨⟨Z332,(R (R Z1443 u96 96) u124 124),(R u121 Z2516 121),Z3820⟩,⟨Z601,(R u36 Z1831 36),Z2814,Z4147⟩,⟨Z967,Z2064,(R u121 Z3132 121),Z967⟩,⟨(R u85 Z1157 85),Z2361,Z3475,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1221,Z2399,Z3547⟩,⟨(R u74 Z489 74),(R u78 Z1532 78),(R (R (R (R Z2619 u35 35) u52 52) u59 59) u179 179),(R (R Z4019 u32 32) u96 96)⟩,⟨(R u79 (R u78 Z804 78) 79),(R u101 Z1932 101),Z2863,(R u79 (R u78 Z804 78) 79)⟩,⟨Z1020,(R Z2164 u122 122),Z3225,Z1020⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2425,Z3639⟩,⟨Z520,Z1592,(R (R Z2698 u100 100) u124 124),Z4063⟩,⟨Z901,(R u101 Z1985 101),(R u57 Z2925 57),Z901⟩,⟨(R u85 Z1062 85),Z2256,Z3263,(R u85 Z1062 85)⟩⟩,⟨⟨Z173,Z1384,Z2473,Z3749⟩,⟨(R u79 Z551 79),(R Z1737 u33 33),Z2794,Z4123⟩,⟨Z941,(R u36 Z2029 36),(R u121 Z3036 121),Z941⟩,⟨Z1128,Z2332,Z3328,Z1128⟩⟩,⟨⟨(R u79 Z343 79),(R u21 Z1449 21),Z2551,Z3854⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R Z2829 u53 53),Z4163⟩,⟨Z971,(R u57 Z2076 57),(R u121 Z3144 121),Z971⟩,⟨(R u85 Z1168 85),Z2367,Z3495,(R u85 Z1168 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1188,Z2372,Z3503⟩,⟨Z400,(R u21 Z1462 21),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3909⟩,⟨(R u79 Z756 79),(R u101 Z1889 101),Z2840,(R u79 Z756 79)⟩,⟨(R Z983 u81 81),(R u121 Z2096 121),Z3178,(R Z983 u81 81)⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1239 57),Z2411,Z3601⟩,⟨(R u78 (R u74 Z497 74) 78),(R u78 Z1545 78),Z2641,Z4042⟩,⟨(R u79 Z812 79),(R u101 Z1937 101),Z2887,(R u79 Z812 79)⟩,⟨Z1036,(R (R (R (R Z2194 u35 35) u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191),Z1036⟩⟩,⟨⟨Z149,(R u74 Z1331 74),Z2437,Z3666⟩,⟨(R Z533 u15 15),(R u79 Z1599 79),Z2767,(R (R Z4071 u32 32) u96 96)⟩,⟨Z920,(R u101 Z1997 101),(R u121 Z2935 121),Z920⟩,⟨(R u21 Z1078 21),(R (R Z2275 u100 100) u124 124),(R (R Z3312 u96 96) u124 124),(R u21 Z1078 21)⟩⟩,⟨⟨(R u78 Z284 78),Z1392,Z2484,Z3773⟩,⟨Z558,(R (R Z1761 u97 97) u100 100),Z2799,Z4133⟩,⟨Z946,Z2046,(R u121 Z3041 121),Z946⟩,⟨(R u21 Z1140 21),Z2346,Z3446,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1201,Z2382,Z3519⟩,⟨Z404,(R u85 Z1488 85),(R Z2592 u122 122),(R (R Z3925 u32 32) u96 96)⟩,⟨(R u79 Z773 79),Z1905,Z2850,(R u79 Z773 79)⟩,⟨Z992,Z2117,(R (R (R Z3184 u58 58) u64 64) u190 190),Z992⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1251 57),(R u79 Z2415 79),Z3606⟩,⟨(R u78 (R u74 Z502 74) 78),Z1571,Z2645,(R (R Z4050 u32 32) u96 96)⟩,⟨Z883,Z1958,Z2907,Z883⟩,⟨Z1040,Z2218,Z3252,Z1040⟩⟩,⟨⟨Z155,Z1355,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3690⟩,⟨Z541,(R u36 Z1724 36),(R Z2776 u53 53),(R (R Z4078 u32 32) u96 96)⟩,⟨Z924,(R u36 Z2016 36),(R u121 Z2939 121),Z924⟩,⟨(R u21 Z1085 21),(R Z2299 u173 173),Z3318,(R u21 Z1085 21)⟩⟩,⟨⟨(R u78 Z293 78),Z1428,Z2488,Z3813⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z1811,Z2811,Z4140⟩,⟨(R Z957 u17 17),Z2053,(R u57 Z3112 57),(R Z957 u17 17)⟩,⟨(R u21 Z1144 21),Z2356,Z3471,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1215,Z2388,Z3525⟩,⟨(R u65 Z450 65),Z1518,(R (R (R (R Z2615 u35 35) u52 52) u59 59) u179 179),Z3938⟩,⟨Z795,(R u37 Z1910 37),(R Z2858 u117 117),Z795⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R Z3209 u122 122),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z126 65),(R u121 Z1277 121),Z2420,Z3612⟩,⟨Z512,(R (R Z1578 u15 15) u32 32),Z2680,Z4057⟩,⟨Z897,(R u37 Z1973 37),Z2911,Z897⟩,⟨(R u21 Z1050 21),Z2222,Z3260,(R u21 Z1050 21)⟩⟩,⟨⟨(R u36 Z160 36),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2465,Z3742⟩,⟨Z547,(R u36 Z1728 36),Z2791,Z4117⟩,⟨(R Z930 u81 81),(R u36 Z2023 36),(R u121 Z2943 121),(R Z930 u81 81)⟩,⟨(R u85 Z1107 85),Z2325,Z3323,(R u85 Z1107 85)⟩⟩,⟨⟨Z333,(R (R Z1445 u96 96) u124 124),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3823⟩,⟨Z616,(R (R (R (R u36 (R Z1839 u35 35) 36) u44 44) u52 52) u164 164),Z2815,Z4150⟩,⟨Z968,(R u57 Z2067 57),(R u121 Z3137 121),Z968⟩,⟨(R u85 Z1159 85),(R u78 Z2362 78),Z3488,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z1224,(R Z2404 u15 15),Z3548⟩,⟨(R u78 (R u74 Z491 74) 78),Z1533,Z2626,Z4025⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 Z1933 101),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u79 (R u78 Z805 78) 79)⟩,⟨Z1023,Z2170,Z3227,Z1023⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R u79 Z2426 79),Z3641⟩,⟨Z521,(R u79 Z1595 79),(R (R Z2699 u100 100) u124 124),Z4064⟩,⟨Z903,(R u101 Z1986 101),(R u57 Z2926 57),Z903⟩,⟨(R u85 Z1066 85),Z2262,Z3292,(R u85 Z1066 85)⟩⟩,⟨⟨Z175,Z1388,Z2478,Z3752⟩,⟨Z554,Z1755,Z2795,Z4125⟩,⟨Z942,(R u36 Z2030 36),(R u121 Z3037 121),Z942⟩,⟨Z1129,Z2335,Z3424,Z1129⟩⟩,⟨⟨(R u79 Z346 79),(R u21 Z1452 21),Z2560,Z3866⟩,⟨(R u78 (R u74 Z702 74) 78),(R u37 Z1873 37),(R Z2830 u53 53),Z4164⟩,⟨Z972,(R u57 Z2080 57),(R u121 Z3150 121),Z972⟩,⟨(R u85 Z1170 85),(R u78 Z2368 78),Z3496,(R u85 Z1170 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1189,(R u78 Z2373 78),Z3505⟩,⟨Z401,(R u85 Z1475 85),(R Z2588 u122 122),Z3914⟩,⟨(R u79 Z764 79),(R u101 Z1891 101),Z2841,(R u79 Z764 79)⟩,⟨(R Z985 u81 81),(R u121 Z2102 121),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z985 u81 81)⟩⟩,⟨⟨Z88,(R u57 Z1242 57),(R u79 Z2412 79),Z3602⟩,⟨(R u78 (R u74 Z498 74) 78),(R u78 Z1546 78),Z2642,Z4043⟩,⟨(R u78 Z814 78),(R u101 Z1938 101),Z2888,(R u78 Z814 78)⟩,⟨Z1037,(R (R (R (R Z2195 u35 35) u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191),Z1037⟩⟩,⟨⟨(R u36 Z150 36),(R Z1336 u122 122),Z2439,Z3668⟩,⟨(R Z534 u15 15),(R Z1601 u96 96),Z2768,(R (R Z4072 u32 32) u96 96)⟩,⟨Z921,(R u101 Z1998 101),(R u121 Z2936 121),Z921⟩,⟨(R u21 Z1080 21),Z2276,(R (R Z3315 u96 96) u124 124),(R u21 Z1080 21)⟩⟩,⟨⟨(R u78 Z287 78),Z1393,Z2485,Z3774⟩,⟨Z565,Z1808,(R Z2802 u117 117),Z4134⟩,⟨Z953,Z2047,Z3105,Z953⟩,⟨(R u21 Z1141 21),(R Z2351 u14 14),Z3449,(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨Z35,(R Z1203 u32 32),Z2383,Z3521⟩,⟨Z405,Z1496,(R Z2593 u122 122),Z3931⟩,⟨(R u79 Z774 79),(R u37 Z1906 37),Z2851,(R u79 Z774 79)⟩,⟨Z995,Z2122,(R Z3205 u122 122),Z995⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z1265 121),Z2416,Z3608⟩,⟨(R u78 (R u74 Z503 74) 78),(R (R Z1574 u15 15) u32 32),Z2646,Z4054⟩,⟨Z894,(R u37 Z1960 37),Z2908,Z894⟩,⟨Z1041,Z2219,Z3257,Z1041⟩⟩,⟨⟨(R u36 Z156 36),Z1358,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3701⟩,⟨(R u79 Z544 79),(R u36 Z1725 36),(R Z2777 u53 53),Z4114⟩,⟨Z925,(R u36 Z2017 36),(R u121 Z2940 121),Z925⟩,⟨(R u85 Z1103 85),(R u101 Z2307 101),Z3319,(R u85 Z1103 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1434,(R u57 Z2490 57),Z3816⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R Z1813 u97 97) u100 100),Z2812,Z4141⟩,⟨(R Z959 u17 17),Z2057,(R u57 Z3117 57),(R Z959 u17 17)⟩,⟨(R Z1154 u151 151),Z2358,Z3472,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1218,Z2390,Z3545⟩,⟨(R u78 (R u74 Z486 74) 78),(R (R Z1521 u14 14) u32 32),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3939⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u37 Z1911 37),Z2859,(R (R (R Z798 u14 14) u15 15) u32 32)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R Z3210 u122 122),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z127 65),Z1288,(R u79 Z2421 79),Z3613⟩,⟨Z515,(R Z1579 u15 15),Z2686,Z4058⟩,⟨Z898,(R u37 Z1974 37),(R u57 Z2923 57),Z898⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2250,Z3261,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u36 Z161 36),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2467,Z3745⟩,⟨Z548,Z1729,Z2792,Z4120⟩,⟨(R Z932 u81 81),Z2025,(R u121 Z2944 121),(R Z932 u81 81)⟩,⟨(R u85 Z1109 85),Z2329,Z3325,(R u85 Z1109 85)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1446 u96 96) u124 124),Z2541,Z3824⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R (R (R (R u36 (R Z1842 u35 35) 36) u44 44) u52 52) u164 164),Z2823,Z4152⟩,⟨Z969,(R u57 Z2070 57),(R u121 Z3138 121),Z969⟩,⟨(R u85 Z1166 85),(R u78 Z2365 78),Z3489,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1227,(R Z2406 u15 15),Z3550⟩,⟨(R u78 (R u74 Z492 74) 78),(R u78 Z1536 78),Z2627,Z4034⟩,⟨(R u79 (R u78 Z807 78) 79),(R u101 Z1934 101),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u79 (R u78 Z807 78) 79)⟩,⟨Z1024,Z2183,Z3231,Z1024⟩⟩,⟨⟨Z139,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u79 Z2427 79),Z3661⟩,⟨Z522,(R u79 Z1596 79),Z2753,(R (R Z4068 u32 32) u96 96)⟩,⟨(R Z904 u17 17),(R u101 Z1987 101),(R u57 Z2927 57),(R Z904 u17 17)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2270 u100 100) u124 124),Z3293,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z179,Z1389,Z2480,Z3755⟩,⟨(R u79 Z555 79),Z1757,Z2796,Z4126⟩,⟨Z943,Z2031,(R u121 Z3038 121),Z943⟩,⟨(R u21 Z1130 21),Z2340,Z3425,(R u21 Z1130 21)⟩⟩,⟨⟨(R Z349 u69 69),(R u21 Z1455 21),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3868⟩,⟨(R u78 Z705 78),(R u37 Z1875 37),Z2837,Z4167⟩,⟨Z979,(R u57 Z2083 57),Z3158,Z979⟩,⟨(R u85 Z1171 85),Z2369,Z3498,(R u85 Z1171 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
