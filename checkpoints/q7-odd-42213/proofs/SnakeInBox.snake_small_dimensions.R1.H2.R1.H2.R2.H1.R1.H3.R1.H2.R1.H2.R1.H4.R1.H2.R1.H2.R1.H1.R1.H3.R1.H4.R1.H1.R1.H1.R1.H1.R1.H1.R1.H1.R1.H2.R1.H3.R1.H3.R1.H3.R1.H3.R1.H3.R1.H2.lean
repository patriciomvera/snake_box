import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s2755963 : Store4 := (node (node (node (node (node (lf 57349) (lf 12953526453) (lf 12913288357382577635406) (lf 98967321215016)) (node (lf 5570207763) (lf 35738356260913) (lf 1958123) (lf 136353669906516)) (node (lf 123708011454609) (lf 1925325) (lf 139104060407996) (lf 123708011454609)) (node (lf 7315267629) (lf 51682885648454) (lf 3227973) (lf 7315267629))) (node (node (lf 872488965) (lf 104466222637210) (lf 53332690051153) (lf 13087703092)) (node (lf 5704687637) (lf 869299194036617376) (lf 69826438291503) (lf 138553498501216)) (node (lf 99517413531813) (lf 15906480325) (lf 3195139) (lf 99517413531813)) (node (lf 7449485359) (lf 15101272277) (lf 3244369) (lf 7449485359))) (node (node (lf 4764917767) (lf 8389107765) (lf 55531981545509) (lf 125357211287616)) (node (lf 2214780949) (lf 13758931077) (lf 15839396016) (lf 16913358972)) (node (lf 15503581351) (lf 53331750412305) (lf 3326231) (lf 15503581351)) (node (lf 106114751783081) (lf 53332555817045) (lf 3252619) (lf 106114751783081))) (node (node (lf 5167521805) (lf 12953575611) (lf 468430992672604198) (lf 15436636262)) (node (lf 14966595735) (lf 14564253833) (lf 1876149) (lf 14966595735)) (node (lf 828755251310133384) (lf 5839167571) (lf 3309867) (lf 828755251310133384)) (node (lf 1482805) (lf 123709890978005) (lf 136349106503696) (lf 1482805)))) (node (node (node (lf 155655) (lf 16711688377) (lf 123710025162959) (lf 116559507521576)) (node (lf 10134659219) (lf 292768064666468384) (lf 68726792233005) (lf 125358687682646)) (node (lf 811043) (lf 1925339) (lf 69827176546398) (lf 811043)) (node (lf 7315365933) (lf 122610110881991) (lf 3211591) (lf 7315365933))) (node (node (lf 4630814725) (lf 68723839311931) (lf 53332622835744) (lf 125356405981236)) (node (lf 98966046916740) (lf 581699) (lf 16040911055) (lf 15772450916)) (node (lf 125906229469349) (lf 5436465223) (lf 3293443) (lf 125906229469349)) (node (lf 11879702695) (lf 1794139) (lf 3211615) (lf 11879702695))) (node (node (lf 1122313) (lf 106115557138605) (lf 486445941139456036) (lf 136352327729216)) (node (lf 2147663880) (lf 1630279) (lf 811091) (lf 139654620758136)) (node (lf 22542605918217) (lf 15101206735) (lf 3227941) (lf 22542605918217)) (node (lf 11879702673) (lf 6241869909) (lf 92368640737296) (lf 11879702673))) (node (node (lf 112161729912964) (lf 17114341567) (lf 15973802150) (lf 16643981379)) (node (lf 270353) (lf 118760544960648) (lf 16711876792) (lf 270353)) (node (lf 385059) (lf 5839151123) (lf 3309873) (lf 385059)) (node (lf 29140413874196) (lf 139103322218701) (lf 12080021539) (lf 29140413874196)))) (node (node (node (lf 9518817198302440767492) (lf 1116998273120764072) (lf 15101321423) (lf 126455112319016)) (node (lf 3556941843) (lf 35738154827808) (lf 15906676941) (lf 136353804124246)) (node (lf 29139809902597) (lf 6241787981) (lf 572024230268092478) (lf 29139809902597)) (node (lf 12684992677) (lf 118761685827734) (lf 3162443) (lf 12684992677))) (node (node (lf 11074117765) (lf 35738221977645) (lf 1013431976714764448) (lf 136351522422836)) (node (lf 1252047976952643590) (lf 1630403) (lf 16040714415) (lf 15435915366)) (node (lf 1368103) (lf 7449731143) (lf 3326217) (lf 1368103)) (node (lf 1450033) (lf 6241869851) (lf 3195245) (lf 1450033))) (node (node (lf 2751537157) (lf 1135012671898730668) (lf 130307497435301) (lf 14228676692)) (node (lf 6241394709) (lf 12027736546106338197510) (lf 2072825) (lf 6241394709)) (node (lf 468400752277372964) (lf 123709085573265) (lf 3211559) (lf 468400752277372964)) (node (lf 12953460909) (lf 6510321749) (lf 13087408144) (lf 12953460909))) (node (node (lf 927837190414786694) (lf 1564859) (lf 57731273498665) (lf 17046683715)) (node (lf 6509830161) (lf 876621) (lf 8523833435) (lf 6509830161)) (node (lf 10994736881380318609442) (lf 51132995510293) (lf 3277107) (lf 10994736881380318609442)) (node (lf 12819308695) (lf 69825498701915) (lf 14227767331) (lf 12819308695)))) (node (node (node (lf 1597575) (lf 4228341811) (lf 14967038159) (lf 138549740404776)) (node (lf 434197) (lf 106115288670369) (lf 15906480301) (lf 126458870415456)) (node (lf 55528894275589) (lf 7315628109) (lf 140203706269886) (lf 55528894275589)) (node (lf 8707709976289488437388) (lf 14564384981) (lf 3293515) (lf 8707709976289488437388))) (node (node (lf 2617319431) (lf 68723839311917) (lf 6913040483) (lf 13087801408)) (node (lf 1237127) (lf 11953868503918561476612) (lf 15973843120) (lf 139653412798566)) (node (lf 10847144907794593103878) (lf 4058707078566841466894) (lf 3293453) (lf 10847144907794593103878)) (node (lf 35737416605713) (lf 14967087323) (lf 3211631) (lf 35737416605713))) (node (node (lf 11342520455) (lf 69823350956079) (lf 61029808136231) (lf 15033983072)) (node (lf 414348759649124364) (lf 15503909063) (lf 2072805) (lf 414348759649124364)) (node (lf 101716168319113) (lf 1843409) (lf 3162411) (lf 101716168319113)) (node (lf 12953460881) (lf 68725718556749) (lf 125353990062096) (lf 12953460881))) (node (node (lf 97317584773257) (lf 17114325167) (lf 909419) (lf 125358553464916)) (node (lf 6510092321) (lf 876635) (lf 68727664902236) (lf 6510092321)) (node (lf 128655344124076) (lf 50583239688212) (lf 3309887) (lf 128655344124076)) (node (lf 12752191638) (lf 69825364451415) (lf 1925155) (lf 12752191638))))) (node (node (node (node (lf 155653) (lf 12416622761) (lf 123710025195735) (lf 105564391079976)) (node (lf 1812127763) (lf 35738356260897) (lf 1941613) (lf 138552693194836)) (node (lf 303139) (lf 1695939) (lf 2089087) (lf 303139)) (node (lf 4094009381) (lf 51682885648406) (lf 3293509) (lf 4094009381))) (node (node (lf 2483101701) (lf 1548349) (lf 53332690051105) (lf 116560312827956)) (node (lf 5704425477) (lf 869298094524989600) (lf 13503516619794991923246) (lf 139653010145376)) (node (lf 95119098552453) (lf 14832738445) (lf 3227907) (lf 95119098552453)) (node (lf 4228243495) (lf 16711885013) (lf 3293521) (lf 4228243495))) (node (node (lf 4765048839) (lf 8389107757) (lf 57731139018789) (lf 126456722931776)) (node (lf 1543675913) (lf 14295801989) (lf 1007715) (lf 17046683755)) (node (lf 15503515783) (lf 53331750395921) (lf 3244315) (lf 15503515783)) (node (lf 11879702697) (lf 68725987057755) (lf 3187075) (lf 11879702697))) (node (node (lf 9887797121270329483268) (lf 140200686117051) (lf 495453140528185382) (lf 876611)) (node (lf 999903581619536014) (lf 14564335753) (lf 1745077) (lf 999903581619536014)) (node (lf 828759099802173576) (lf 6107603027) (lf 3326251) (lf 828759099802173576)) (node (lf 33538661834773) (lf 139103322218715) (lf 138548129792016) (lf 33538661834773)))) (node (node (node (lf 286727) (lf 16711622825) (lf 140202833862871) (lf 117659019165736)) (node (lf 10403111059) (lf 35738289143856) (lf 13429720636300764741676) (lf 126458199326806)) (node (lf 1351717) (lf 1053962173398220994) (lf 69827176546366) (lf 1351717)) (node (lf 12685025453) (lf 122609976533143) (lf 3227975) (lf 12685025453))) (node (node (lf 10000343173) (lf 4094124085) (lf 53332488618016) (lf 126455917625396)) (node (lf 1237015) (lf 680003) (lf 16040911023) (lf 136354743648356)) (node (lf 125905424130181) (lf 6376005711) (lf 3326211) (lf 125905424130181)) (node (lf 12819243183) (lf 6376104027) (lf 3293535) (lf 12819243183))) (node (node (lf 1140924423) (lf 139101174472885) (lf 468429893160960036) (lf 138551351017536)) (node (lf 2147647496) (lf 56630687948871) (lf 811059) (lf 139654889193596)) (node (lf 26940786663433) (lf 1712335) (lf 3309861) (lf 26940786663433)) (node (lf 106114751766697) (lf 8389369947) (lf 98965710602256) (lf 106114751766697))) (node (node (lf 1215997189231337478) (lf 12953575599) (lf 15503769766) (lf 16644595832)) (node (lf 532513) (lf 118761216065672) (lf 8523849851) (lf 532513)) (node (lf 483375) (lf 102157552558725185994768402) (lf 3326257) (lf 483375)) (node (lf 32988905898004) (lf 1008927827197329612) (lf 12885426211) (lf 32988905898004)))) (node (node (node (lf 1106053) (lf 1531963) (lf 17114603743) (lf 11275165736)) (node (lf 5704425491) (lf 106115691421857) (lf 15906676909) (lf 138552827412566)) (node (lf 55528894308389) (lf 7315529805) (lf 17114710238) (lf 55528894308389)) (node (lf 11611185293) (lf 999917878962077846) (lf 3195211) (lf 11611185293))) (node (node (lf 13221798021) (lf 4362575925) (lf 1013431976714698912) (lf 138550545711156)) (node (lf 1237139) (lf 1613893) (lf 9372022478413690945710) (lf 15772467302)) (node (lf 56628003282983) (lf 5302181903) (lf 3178765) (lf 56628003282983)) (node (lf 35737416622121) (lf 6376087635) (lf 3309933) (lf 35737416622121))) (node (node (lf 2751602697) (lf 1135011022429913260) (lf 129757741613220) (lf 14362001475)) (node (lf 6241624097) (lf 12027736550504384708614) (lf 2040037) (lf 6241624097)) (node (lf 468396903785332744) (lf 15101206733) (lf 3227943) (lf 468396903785332744)) (node (lf 11879686289) (lf 68725987057741) (lf 116557896908816) (lf 11879686289))) (node (node (lf 1187857) (lf 17114325179) (lf 66527500754985) (lf 17047249022)) (node (lf 6510092321) (lf 647235) (lf 8523833403) (lf 6510092321)) (node (lf 1433773) (lf 50583239802948) (lf 3309875) (lf 1433773)) (node (lf 12416508055) (lf 53332690001999) (lf 14362001443) (lf 12416508055)))) (node (node (node (lf 1597587) (lf 4228341787) (lf 17114587351) (lf 139649252048936)) (node (lf 696341) (lf 869299194305118384) (lf 9298226494919463764140) (lf 15033262176)) (node (lf 88253503491431971867082756) (lf 14832771277) (lf 140203706269886) (lf 88253503491431971867082756)) (node (lf 1433647) (lf 15101272279) (lf 3342667) (lf 1433647))) (node (node (lf 4764803079) (lf 8389140541) (lf 1876069) (lf 116561118134336)) (node (lf 14429642887) (lf 11953940561512599404548) (lf 130857723101360) (lf 16643981419)) (node (lf 11745435815) (lf 14966972615) (lf 3293455) (lf 11745435815)) (node (lf 35737416572945) (lf 14832853147) (lf 3285391) (lf 35737416572945))) (node (node (lf 9731907717) (lf 1432179870104240174) (lf 495453140528414790) (lf 15301640259)) (node (lf 414364153214566412) (lf 14430036103) (lf 2072789) (lf 414364153214566412)) (node (lf 101716705222793) (lf 15101206673) (lf 3195179) (lf 101716705222793)) (node (lf 3959857203) (lf 6241820749) (lf 126453501706256) (lf 3959857203))) (node (node (lf 7674566190327676371080) (lf 2089151) (lf 876643) (lf 126458065109076)) (node (lf 12953329809) (lf 12175328519692063703106) (lf 68727664902204) (lf 12953329809)) (node (lf 1417261) (lf 990910679573102740) (lf 3350935) (lf 1417261)) (node (lf 12349390998) (lf 69825364418639) (lf 16643981347) (lf 12349390998))))) (node (node (node (node (lf 286725) (lf 16711622837) (lf 140202833862875) (lf 11274838056)) (node (lf 3422740499) (lf 35738356162593) (lf 68726792429645) (lf 139652204838996)) (node (lf 319523) (lf 1925327) (lf 69827243663423) (lf 319523)) (node (lf 3020201997) (lf 47834259308566) (lf 3342661) (lf 3020201997))) (node (node (lf 4630585349) (lf 35738222026805) (lf 53332622934096) (lf 117659824472116)) (node (lf 5704687637) (lf 1597507) (lf 13503584176538449985582) (lf 126459138850916)) (node (lf 125905692598437) (lf 8707854109071898083468) (lf 3252619) (lf 125905692598437)) (node (lf 7449468967) (lf 16711950553) (lf 3162451) (lf 7449468967))) (node (node (lf 13355786375) (lf 106115557187765) (lf 59930162274341) (lf 12885778496)) (node (lf 2147663892) (lf 15369543813) (lf 1007699) (lf 17047576702)) (node (lf 1035923583082487942) (lf 1513254010252525584) (lf 3293467) (lf 1035923583082487942)) (node (lf 106114751783057) (lf 6510321755) (lf 3219847) (lf 106114751783057))) (node (node (lf 94567664820356) (lf 12953575599) (lf 131407143297191) (lf 1925187)) (node (lf 999903581216882830) (lf 118761216065732) (lf 2039929) (lf 999903581216882830)) (node (lf 828759099802157192) (lf 5704933395) (lf 3178801) (lf 828759099802157192)) (node (lf 32988906012708) (lf 123709890928845) (lf 139647641436176) (lf 32988906012708)))) (node (node (node (lf 548871) (lf 106115288703145) (lf 15101321431) (lf 123156577386536)) (node (lf 1220629) (lf 35738289143840) (lf 13429788191944845393964) (lf 14362173526)) (node (lf 29140078370853) (lf 1679437) (lf 69827176415294) (lf 29140078370853)) (node (lf 11879686285) (lf 122060287959238) (lf 3293511) (lf 11879686285))) (node (node (lf 11074084997) (lf 68723570860085) (lf 1013431976714764496) (lf 12080472116)) (node (lf 5838659603) (lf 811075) (lf 17114718415) (lf 138553766936676)) (node (lf 810742502202318980) (lf 7449747535) (lf 3350935) (lf 810742502202318980)) (node (lf 12819226791) (lf 6241869907) (lf 3318163) (lf 12819226791))) (node (node (lf 2751537159) (lf 139101174472877) (lf 486444291670442020) (lf 139650862661696)) (node (lf 1270064576834265106) (lf 56630687883271) (lf 679987) (lf 1270064576834265106)) (node (lf 26940786647049) (lf 14027448465) (lf 3326245) (lf 26940786647049)) (node (lf 11879686313) (lf 53332555767885) (lf 105562780467216) (lf 11879686313))) (node (node (lf 11745239183) (lf 140200686117039) (lf 130857387475110) (lf 16912449603)) (node (lf 794657) (lf 118761216049288) (lf 8389615707) (lf 794657)) (node (lf 876591) (lf 1744981) (lf 3195187) (lf 876591)) (node (lf 846777897163456660) (lf 1826911) (lf 548899) (lf 846777897163456660)))) (node (node (node (lf 1204357) (lf 4228358203) (lf 14967070935) (lf 15771959336)) (node (lf 46732801122323) (lf 106115691323553) (lf 16980484301) (lf 139652339056726)) (node (lf 55528088969221) (lf 6241755205) (lf 17114710206) (lf 55528088969221)) (node (lf 15906218149) (lf 122060220711062) (lf 3244363) (lf 15906218149))) (node (node (lf 1105927) (lf 68723839311925) (lf 1013431976446263456) (lf 139650057355316)) (node (lf 14429642899) (lf 55531042086981) (lf 16040960177) (lf 136354877866086)) (node (lf 56627600613383) (lf 7449862223) (lf 3195149) (lf 56627600613383)) (node (lf 26941189333009) (lf 8255168603) (lf 3342701) (lf 26941189333009))) (node (node (lf 9740061023700435124228) (lf 1564735) (lf 1892455) (lf 14362894422)) (node (lf 6241296397) (lf 14430101703) (lf 2040021) (lf 6241296397)) (node (lf 468400752277372936) (lf 1712333) (lf 3260711) (lf 468400752277372936)) (node (lf 12953460905) (lf 6510321741) (lf 117657408552976) (lf 12953460905))) (node (node (lf 26939175837705) (lf 17114325179) (lf 66527500738601) (lf 117661971955796)) (node (lf 4362346513) (lf 876623) (lf 2072701) (lf 4362346513)) (node (lf 1532077) (lf 50583239802900) (lf 3211583) (lf 1532077)) (node (lf 12819161239) (lf 69825498701911) (lf 15301640227) (lf 12819161239)))) (node (node (node (lf 106662426886276) (lf 8254906427) (lf 17114587343) (lf 105565196386356)) (node (lf 3556941829) (lf 869299194305118368) (lf 1957999) (lf 15772418144)) (node (lf 88255274378863047984037892) (lf 15906513101) (lf 3162371) (lf 88255274378863047984037892)) (node (lf 3288719399) (lf 136904298930391) (lf 3178833) (lf 3288719399))) (node (node (lf 1543626759) (lf 4094074925) (lf 59930162520133) (lf 117660629778496)) (node (lf 1761431) (lf 14295867589) (lf 130857723101360) (lf 16644923512)) (node (lf 11342766215) (lf 16040714439) (lf 3162391) (lf 11342766215)) (node (lf 11215841098488869093392) (lf 122060556427418) (lf 3309935) (lf 11215841098488869093392))) (node (node (lf 11342520453) (lf 1432213954964701230) (lf 495453140528414758) (lf 15302418532)) (node (lf 10805797015) (lf 15503777927) (lf 2072757) (lf 10805797015)) (node (lf 828759099802173604) (lf 1712273) (lf 3244331) (lf 828759099802173604)) (node (lf 3557187603) (lf 8389369941) (lf 9664552976) (lf 3557187603))) (node (node (lf 7674638256168252850312) (lf 17114325167) (lf 1007723) (lf 14227955796)) (node (lf 15100813457) (lf 1695949) (lf 68727664771132) (lf 15100813457)) (node (lf 3288703013) (lf 1761367) (lf 3178821) (lf 3288703013)) (node (lf 104465954029718) (lf 12913153249393756520526) (lf 16912449571) (lf 104465954029718))))) (node (node (node (node (lf 548869) (lf 12953526441) (lf 15101321435) (lf 13087604776)) (node (lf 5570224147) (lf 35738221944865) (lf 68726792429613) (lf 123159664394326)) (node (lf 417827) (lf 1794243) (lf 69826438225983) (lf 417827)) (node (lf 7315234853) (lf 51682885550102) (lf 3162439) (lf 7315234853))) (node (node (lf 4630683653) (lf 4362575931) (lf 53332622934048) (lf 123157382692916)) (node (lf 46732801122309) (lf 565315) (lf 17114718439) (lf 15301697636)) (node (lf 99517145063557) (lf 1695823) (lf 3260675) (lf 99517145063557)) (node (lf 7449600047) (lf 1117015867454570708) (lf 3195219) (lf 7449600047))) (node (node (lf 11208417415) (lf 139101174472891) (lf 486445941139456068) (lf 15772155968)) (node (lf 1476558856) (lf 8412670172895966150788) (lf 1007667) (lf 138555109113976)) (node (lf 1384489) (lf 1513262256791060496) (lf 3178789) (lf 1384489)) (node (lf 12953460911) (lf 68725718605909) (lf 9663963152) (lf 12953460911))) (node (node (lf 112159850864772) (lf 1581247) (lf 15973802182) (lf 1597547)) (node (lf 1318945) (lf 114362498449544) (lf 16711884985) (lf 1318945)) (node (lf 483373) (lf 6107619411) (lf 3211569) (lf 483373)) (node (lf 32988906012692) (lf 139103322218709) (lf 11274616867) (lf 32988906012692)))) (node (node (node (lf 548883) (lf 136902151184553) (lf 140202833862863) (lf 125355600674856)) (node (lf 172051) (lf 35738289045536) (lf 16980484325) (lf 15772336214)) (node (lf 55528357437477) (lf 5436448837) (lf 69826371108926) (lf 55528357437477)) (node (lf 15906250925) (lf 122060287959190) (lf 3342663) (lf 15906250925))) (node (node (lf 13221568645) (lf 8389107771) (lf 8302034753247350751392) (lf 15772057652)) (node (lf 5838659591) (lf 1614019) (lf 17114718383) (lf 139653278580836)) (node (lf 1026919682631049348) (lf 6375989319) (lf 3211529) (lf 1026919682631049348)) (node (lf 16040583343) (lf 8255152219) (lf 3178861) (lf 16040583343))) (node (node (lf 1140924421) (lf 864795044787683500) (lf 486445941139210276) (lf 14227767363)) (node (lf 14698373275) (lf 12027664488512300269574) (lf 67076786634802) (lf 14698373275)) (node (lf 57727649128485) (lf 15101206735) (lf 3162407) (lf 57727649128485)) (node (lf 106114751766673) (lf 68725987057749) (lf 9664225296) (lf 106114751766673))) (node (node (lf 13892722831) (lf 17114341567) (lf 66527500755045) (lf 16913031292)) (node (lf 4362346513) (lf 630851) (lf 8389615675) (lf 4362346513)) (node (lf 876603) (lf 51132995624981) (lf 3227955) (lf 876603)) (node (lf 12819308711) (lf 53332690034775) (lf 1597475) (lf 12819308711)))) (node (node (node (lf 1597573) (lf 4094124083) (lf 17114587355) (lf 136350717116456)) (node (lf 172037) (lf 106115557105825) (lf 16980484269) (lf 125359358771296)) (node (lf 55528894341157) (lf 7315497029) (lf 17114579134) (lf 55528894341157)) (node (lf 15906349229) (lf 123709622509781) (lf 3260747) (lf 15906349229))) (node (node (lf 1543577607) (lf 4362575917) (lf 1013430876934635680) (lf 12885450816)) (node (lf 14429642899) (lf 55531042021381) (lf 15973843152) (lf 138553901154406)) (node (lf 10846892702916925472774) (lf 7449731087) (lf 3244301) (lf 10846892702916925472774)) (node (lf 35737416605737) (lf 6376087579) (lf 3162479) (lf 35737416605737))) (node (node (lf 9731907719) (lf 69823350956091) (lf 61029942616135) (lf 15033172035)) (node (lf 270233571573268492) (lf 15503843527) (lf 2039989) (lf 270233571573268492)) (node (lf 468400752277356552) (lf 15101206733) (lf 3326247) (lf 468400752277356552)) (node (lf 11879653521) (lf 8389402717) (lf 123154966773776) (lf 11879653521))) (node (node (lf 2951623176328392572936) (lf 1564847) (lf 893035) (lf 123159530176596)) (node (lf 6509830161) (lf 745539) (lf 68726792364093) (lf 6509830161)) (node (lf 1532079) (lf 46734747664404) (lf 3277119) (lf 1532079)) (node (lf 12752191654) (lf 69825498701903) (lf 15435874339) (lf 12752191654)))) (node (node (node (lf 1089541) (lf 12819341499) (lf 1843297) (lf 12080144436)) (node (lf 5704425477) (lf 869299194305052832) (lf 69826438291535) (lf 136354475212896)) (node (lf 88255274414894044026257412) (lf 14832738501) (lf 3187075) (lf 88255274414894044026257412)) (node (lf 4228259887) (lf 16711885015) (lf 3211601) (lf 4228259887))) (node (node (lf 2617434119) (lf 68723570810925) (lf 59930162520101) (lf 123158187999296)) (node (lf 14429642887) (lf 15369609413) (lf 15973613744) (lf 16912449643)) (node (lf 15503532199) (lf 1712209) (lf 3277079) (lf 15503532199)) (node (lf 11215908654132681342992) (lf 1810525) (lf 3342703) (lf 11215908654132681342992))) (node (node (lf 11342585993) (lf 12953575611) (lf 4058752127208773959718) (lf 15435874371)) (node (lf 14966595739) (lf 8486466157489704943750) (lf 1876181) (lf 14966595739)) (node (lf 792726454291169416) (lf 15101206673) (lf 3260715) (lf 792726454291169416)) (node (lf 11289668610479358230546) (lf 8389369933) (lf 15771762704) (lf 11289668610479358230546))) (node (node (lf 1543675923) (lf 1581121) (lf 1941739) (lf 15772319828)) (node (lf 15101075617) (lf 1679555) (lf 68726725247036) (lf 15101075617)) (node (lf 4094042157) (lf 52232641372183) (lf 3195205) (lf 4094042157)) (node (lf 12752044182) (lf 12913288357932669026382) (lf 17046683683) (lf 12752044182))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1432366c0a10189 0xd841c146cf89d6 0x13e426283728da3 0x98c13681788da7) (w 0x1b56262850c84c7 0x109a36bc0a103cd 0x101c18546d987a6 0x13341c146db8822)) (q (w 0x1b7e1b083748dbb 0x1b8620482d50725 0x1552371c09903cd 0x123c33c45558b76) (w 0x137436346e58d06 0x3fc32546e789ae 0x9ac0bc46e98d42 0x10e422d426b84c2))) (q (q (w 0x18c41d186228dd7 0x1a7c07f86488ddb 0x1bc61b083808ddf 0x10b2379c5c50b25) (w 0x9f40bc46f586b2 0x1be613785168def 0x4fc37dc27b03f9 0x1bfe13d81f88dfb)) (q (w 0xb641c847018c9a 0x1c16206838e8e07 0xe04383c4c50a11 0x1c2e16d83928e13) (w 0x5e2386c46f0d2d 0xaf41bd470f8396 0x1c4e0ea82a28e23 0x1c5626b84d10c65)))) (q (q (q (w 0x1c5e26884db0d01 0x1b9628084db0dc9 0x137438cc4db0c45 0x15842d685988e37) (w 0x18c238ec17105f6 0x1c2238fc4dd09a2 0xa6a199c333066e 0x9540fc433783aa)) (q (w 0x5c429685628e13 0x1c86265844a8ac7 0x722a0c52d0a81 0x1254280466b8cd6) (w 0x1c9609f846c8e47 0x5e2393c13b03f9 0x7540b2427384e6 0x1cae24185008e53))) (q (q (w 0x1432396c36106ed 0xfa4216472f89e2 0x1cce26683768e63 0x7ea2b0c56102e1) (w 0x7342604735827e 0x7540b14737892e 0x1cee11981e68e73 0xf5c39ec24109f9)) (q (w 0x1d0608981ea8e7f 0x8d43a1c4eb09f9 0xaf41aa82ec8e8b 0x1d1e26384fc857b) (w 0xe023a4c4cd03cd 0x8cc148474b87ea 0x1d3e2e085228e9b 0x16523a8c0110aba))))) (q (q (q (q (w 0x1d3e17d80110e9e 0x16523a9c48309f5 0x130c22447558b82 0x1d6611184fa8eaf) (w 0x112a3adc3610e95 0x14b4295475d8226 0xdcc26484468a57 0x1d7e08981508a5b)) (q (w 0xf443b0c0a506e9 0x1d96164874a8ec7 0x13f23b3c1b10521 0x3e42134769846a) (w 0x1daa3b6c61d0ed7 0x63c25b476f879e 0x9ec28a4771897e 0x1dc424d446588ca))) (q (q (w 0x2640654771896e 0x1cfe275873e8ee7 0x1a123bac415071d 0x135c26a86230e7e) (w 0x13ac27c477788ca 0x149429180108ef3 0x44c26986ae8a47 0x1dee26683748a4b)) (q (w 0x14940f4477d8142 0xf3c30d80a10efa 0x14963bb8465027e 0x1df60d681a90535) (w 0x14941e784eb0e79 0x1dec0f445258eee 0x1dee13381f88e7b 0x18d416c875b0c49)))) (q (q (q (w 0x1ddc29282c909ae 0x14c064452588ca 0x1dfe2b185be8eef 0x13e23c0c0ab0189) (w 0x9542854783862e 0x1d463a881708f0b 0x2843c3c4c703cd 0x5c23b4c769046a)) (q (w 0x131427c455d8aba 0x130c223478986ea 0x16562ca82fa8f17 0x13f23c6c24502f1) (w 0x1e461b9878f898a 0x7a23c9c0490195 0x2840f447958e66 0x1e6604d83788f2f))) (q (q (w 0x423cdc4c70a19 0x32a28ec51f0a3a 0xf441ba451f8142 0x1e7e1e886de8f3b) (w 0x1e8616c86930136 0x109a3d1c3d1084d 0x28436f47a581da 0x1ea605583868f4f)) (q (w 0xdd23d5c27b0a35 0x14943d047ad8136 0x26c06247a189a2 0x1ec61b083848f5f) (w 0x69c25182570efd 0x109a3bfc5090a1a 0x149434147b387ea 0x1ed604e80ca8a4b)))))) (q (q (q (q (q (w 0x149626887a10a49 0x79a3a9c2350ea5 0xf5c21347a18e8e 0x186a3dcc3ed0f6f) (w 0x146a3ddc60b07ea 0x4fc30147bd84ea 0x149626a85248f7f 0x16a23e0c0a50f3d)) (q (w 0x1004379c2fb0de6 0x1f1605583848f87 0x13fa3c6c2490f19 0xe9427447c78906) (w 0x1f2e05081ea8f93 0x1f3e11a87cd8226 0x135436586af0d0a 0x7aa3e8c4d109a6))) (q (q (w 0x1f4432647d38216 0x135c31a87c90412 0x1194351813f0c36 0x103421744658a4a) (w 0x1f56159837a8fa3 0x1f5e11d80eb0521 0x11223ecc3dd09f9 0x1b7a3edc1e90996)) (q (w 0x1f7e05287dd87ba 0xc7625f831d0971 0xa823f0c09b0fb9 0x1b403e47e3838e) (w 0x1f9e1ee83748fcb 0x145a3f4c0b70721 0x1fb613487eb8816 0x1fbe12586c10f19)))) (q (q (q (w 0xa8a3f8c4130a2d 0x17142bf47f383a2 0x1f623fac59f0aff 0x2ac38047d989d6) (w 0x127c250871c8e03 0x1fe61ac82ec8fef 0x1fca3fdc1c70f19 0xd4c21b47f38492)) (q (w 0x1b6a3fec3e906a7 0x9aa36dc6210c5e 0x1ffe14e82a303a2 0x10d2400c40d0869) (w 0x9aa401c34f0812 0x73e14e82a3039e 0x7da402c14103ed 0xe5c1c7480784d2))) (q (q (w 0xac01681ec9013 0x203624e84669017 0x144a407c2630fc5 0x14ac0084811894e) (w 0xa84132878c8a57 0x9e413948138546 0x7e40d681fa84e7 0x205621c845c84f3)) (q (w 0x7da40bc40b071d 0x9cc0fc481984aa 0x207621c84609037 0xa8240fc26903f1) (w 0x1f8a410c0ff04d6 0x934123817904ca 0x93412381788fc7 0x2036164880c9047))))) (q (q (q (q (w 0x94e0b9817704a5 0x142a412c26703f9 0x1d542c0482789d6 0x145a3aac2bb05f6) (w 0x1ffa37bc7bd0dee 0x145a3dec8130ff6 0x12ca13ac17904ea 0xac416f44b38902)) (q (w 0xb1e15782c685bf 0x126a370c39b0dc1 0x80440f449b88fe 0x123623b848c8ff7) (w 0x4da245c4770915 0x41409c4137820a 0x77e08381de8273 0xaea1b5c2ab06d5))) (q (q (w 0xaa416742bb854e 0xb4e15482d2859f 0x46a168c2a905a1 0x11e4252411b8206) (w 0xae615382b8894b 0x472251c4790945 0x40c08f411d8206 0x1b9627a86e4823f)) (q (w 0x1fda199c3fb0665 0x14a400847f788f2 0x148629080108a53 0x5c2008c5270021) (w 0x156c0b845278ab2 0x5c62af81708ab3 0x77a2adc56f03bd 0x15b40ef455f8ae2)))) (q (q (q (w 0x77e2b981de8adb 0xbea2b7c59105f5 0x165c17d45718b26 0x16462cc82fa8ae7) (w 0xdaa17dc59b05f5 0x16941b545938b4e 0x14f62e1853c86d7 0x161a2a7c5c30a9d)) (q (w 0x170c2db45878b86 0x149e2e185268b2f 0xdaa2b7c5c30add 0x171429a436b8b86) (w 0x16662e285b08a6b 0x1562290c5c50a41 0x17142b645598b8a 0x15c62e285708adb))) (q (q (w 0x15222c9c5c50b25 0x17042a945498b82 0x16062e085808aa7 0x156a2c5c5c10b15) (w 0x16ec008455b8b82 0x5c62dd81708023 0x14e22b9c5bb0ae5 0x16b429d45398b5a)) (q (w 0x15162d685448a77 0x16322c1c5ad0b05 0x16b42d1458d8b5a 0x168e2d685aa8b37) (w 0x1642294c5ad0a51 0x15ec2a645918b5a 0x155e2bd85568a9b 0x15aa298c57b0a61))))))) (q (q (q (q (q (q (w 0xc0c00e456b8af6 0xabe157801c8607 0x722bdc5ef0039 0xa9400e45a58cce) (w 0xac6158801c854b 0x7217fc2ff0039 0x181c00e4307860e 0x16ae32e801c8b4f)) (q (w 0x722d6c6510039 0x19bc00e45b18c72 0x16ee339801c8b6f 0x722e0c6550039) (w 0x196400e45c38cc2 0x17be310801c8b8b 0xc2a00ec5d10039 0x5c185401b8036))) (q (q (w 0x6600c830a802f 0x113a185c1130fb5 0x1c840f245d18226 0x76c3a846078226) (w 0x79c088862183ba 0x6c335463983d6 0x194635e80170032 0x6232ac13f08d5)) (q (w 0x1c7232cc405081e 0x112c23b8181062e 0xd3c216465d8892 0x199e09f84688cc3) (w 0x994150466f894e 0x73c41181c50ce7 0x73e2be82b8838b 0x1c8622484c309f1)))) (q (q (q (w 0x1f6e1b283630e9d 0x32a3ccc3d10f31 0x42c22548138136 0x20a602687da903f) (w 0x1d42399c73303cd 0x1cba3a8c133026a 0x25c065472f87e2 0x41408181509057)) (q (w 0x2c4008853e905b 0x27c049803f105f 0x20b406580c902aa 0xdd402888289063) (w 0x20a61e8809b0196 0x804419c0bd0ef5 0x1e060738780906b 0x109a41bc3c106e5))) (q (q (w 0x20ee1e0883987e2 0x133a41ec41b0a2d 0x106c37c44418882 0x20e61e28838907f) (w 0x111c22481150571 0x36604780d89083 0x16c2421c08f0a51 0x211600b80190036)) (q (w 0x1b1400b80190b75 0x21261df8374908f 0x7e2425c26f053d 0x20d4320484d8402) (w 0x42422485f4909f 0x2fc2dd48518206 0x2ee05d870a90a7 0x1afa385c3cf0855))))) (q (q (q (q (w 0x215623b847d09f6 0x1f0a42bc47d09f1 0x1d0c42cc4fd09da 0x158410a850a90b7) (w 0x13f242ec5910f86 0x2186117885f89de 0x218e0cf81a10a15 0x219615582a706e5)) (q (w 0x219e0cf81a10a1d 0x54c082803f0a39 0x27c04984450192 0xd141ba837300a6) (w 0x16cc2b7859b06c6 0xc4c195848d0b5e 0x11dc432842b084e 0x54a434c18101da))) (q (q (w 0x21ae02680c9007e 0x145a436c0531025 0xcac414486f84f6 0x1afc076842b084e) (w 0x214429682b509ba 0x159a434c86510d2 0xc4c0df848d0b32 0x16bc24648718302)) (q (w 0x1440a948738ade 0x21ce23b887290eb 0x128c28448778302 0x5f432e84c30872) (w 0x159c2dc81bf02ce 0x149c2b248798ae2 0x15bc2ce487b837e 0x604246487d868a)))) (q (q (q (w 0xae4295858490ff 0xe3a440c2a7004e 0x9c06548838732 0x11ec2a082fa910b) (w 0x150643584490162 0x1572443c47b0891 0x142a10cc2190ab6 0x2f444148898946)) (q (w 0x223627186829117 0x21a6434888f89ba 0x12140df856b05f5 0x13e4431817f08ee) (w 0x13ac3a183f107ee 0x21ec10b84ce9123 0xaac2f68663055a 0x1d0c448886302fe))) (q (q (w 0x11dc42b489189d6 0x10ac195887d10af 0x13ac27c848507e2 0x10fc23084a29127) (w 0x21ac01f804110ba 0x32404980b10016 0x218c44980530196 0x15cc29f874302fe)) (q (w 0xfc443285910b7a 0xcac27584f9090a 0x133a42ec8570856 0x3c156855d0ab6) (w 0x224c11482ab0bda 0x13ac43188571122 0x1c72448c74302fe 0x14fc058800b045e)))))) (q (q (q (q (q (w 0x193a29fc07f0ae6 0x32429f889389c6 0x78444880530196 0xfc4215832b10ae) (w 0x12143a1817f10c6 0x14fe42e84eb09f2 0x21762518439099d 0x2246082810302a5)) (q (w 0x121c44ac17f09fd 0xcac42b8828912f 0x14b244cc8650856 0x226444dc485056a) (w 0x22762cd83449133 0x22640b481bf0ad2 0x226c215832b112e 0x227644e85609133))) (q (q (w 0xcac42b885b0452 0x8a442f485b90ca 0x216e42d842a90bf 0x117c2fb84a70975) (w 0x161c2cb82cf094a 0x214424183450b3a 0x41400581090bfe 0x6c444c81b310b6)) (q (w 0x10ac195833f112e 0x21ea005c86d1136 0x117e44b885710c2 0x167c2b6c56d099d) (w 0x54c03f843f068a 0x161e0f080cb0192 0x14d4290806301b1 0x14402683450b3e)))) (q (q (q (w 0xecc1db84f90b0e 0xcac42b87c309da 0xede07d884a81b3 0x18dc2e786710f1a) (w 0x36621580d90cca 0x1214187878b09f1 0x5ac0ce80d88a6b 0x225c0d8845f0336)) (q (w 0x366076842b0a6a 0x6fc15c85830ad1 0x40c08481690896 0x14d444b80d9000a) (w 0x227206cc0ed0856 0x10ac29a832b10ae 0x1fd41a2416b90be 0x40c084844b0572))) (q (q (w 0x3640d9816b000a 0x10ac29a832b112e 0x10fc267400581da 0x25c291886b0abe) (w 0xbdc27683b309f2 0x5c42ae85a30802 0x215c0f088610ac2 0x32c064889100fe)) (q (w 0x2c0028053036a 0x3b4215832b0a7e 0x163d28869112e 0x205206cc04108c1) (w 0x32a084c1a1033a 0x11220b5c051013e 0xad43ed41718872 0x6d6432837506f2))))) (q (q (q (q (w 0x100610087ef03d9 0xcbc21fc33508b5 0x15a6028888488bf 0x32c064807f0a55) (w 0x3622c3c14d022a 0x9ec41e40d9807e 0xae22d1c64d0b3b 0x106c36545cf861e)) (q (w 0x5a443888508bef 0x17fe16c846a82d3 0x21d2332c439088d 0x16bc2da851d0b0e) (w 0x1e2e26e864a8b0f 0x137435f44018802 0x32c04684008fdf 0x13743fd86ca8803))) (q (q (w 0x212e134829a8feb 0x6fc2b383d50ae1 0x5343f784010336 0x21ca42dc10b02fa) (w 0x197422481670632 0xc5418c844e8cbb 0x1654047852290d3 0x59c12d850a90eb)) (q (w 0x16f443181bf0946 0x164426185770ad6 0x112423d857305f6 0x216c434887702e2) (w 0x59e1fb83ab0846 0x20bc01e80d500ed 0x150201ec07f022a 0x1fc01e886910ee)))) (q (q (q (w 0x14c06480cb1122 0x10841d583f702ce 0x2041b5403d8846 0x7fa03bc36f075a) (w 0xcb442e4081817a 0x1dc28685090432 0x1594279807f0b2e 0x6fc43d80c90196)) (q (w 0x7840be814d0fde 0x15fc2e7407790ce 0x128c43c85b90782 0x11ec2b48509065a) (w 0x5c4224844f0986 0x219c438816900ee 0x1e2a03bc4290622 0x2ac20082790402))) (q (q (w 0x197206ac0530192 0x954397850d0986 0x42c0a9813103fe 0x32444880ab01aa) (w 0x10a403b80530682 0x1401e886701da 0x21041b88446807b 0x35624b826a80ef)) (q (w 0x59e2d7853d0161 0x18dc223824b0e55 0xf415382ad0cda 0x21da01ec005077e) (w 0x16e444441698632 0x11ec38e857104ae 0x21a422481710986 0x21fc2b185b4837f)))))))) (q (q (q (q (q (q (q (w 0x11e4284427988ee 0x130c284436b88fa 0x5a412b872e86df 0x130c3bf440184f2) (w 0xdac200844902e2 0x130c13c84488803 0xcb4287850904ae 0x1da200c3110802)) (q (w 0x13cc28584a30872 0x1c742dc858104ae 0x223203bc5710b2a 0x5340658077079a) (w 0xeac1fb8169037e 0x1afc0db81b301f2 0x13cc28640778bfa 0xcb41b7416984ae))) (q (q (w 0x5a413c871d088e 0x138c341883b06e2 0xc44200814d0196 0x1afc2fe80770852) (w 0x6cc07c800509ba 0x32203bc03d036e 0x111c0a6887f02ce 0xa9c15682ef0896)) (q (w 0x3e403b800d001e 0xeac3e1403d807a 0x59e1b8888080ef 0x168a0dfc2d30671) (w 0xc6422342d3906a 0x1006253851885df 0x108636586b70bee 0xb4a0b3c08f02cd)))) (q (q (q (w 0xb6423342d3807a 0x3622a0c4a7088f 0x9ec21040d98872 0x364210c4dd0d96) (w 0x32c03f8115105e 0xf407c814d0192 0x11ec32e456585a6 0x1de43483ab00ee)) (q (w 0x113c43f808f0b0d 0x324062814b02ce 0x15c20b3c86910d6 0x11242e7847b0782) (w 0x15fc2cc887f089e 0x15ae43483450b3e 0x154443f81710271 0x1fc29585210b6a))) (q (q (w 0x10a22b9c1530196 0xb9a03bc0770ad6 0x10822b5c2d906ba 0x15de1978421903a) (w 0x15dc21483290841 0x21ac2b9814b00ee 0x6ec0d9816710d2 0x153c09c407781f2)) (q (w 0x112c43f84390b5e 0x1442b48153089e 0x1594435886900ee 0x6cc07c803d000a) (w 0x13742fe403d85a6 0xf426e866c80ef 0xcb4284403d80ee 0x221a03bc3f70852))))) (q (q (q (q (w 0x5fc27d416788ee 0x95c14642d3890e 0xce01982ae8843 0xb4e243875705a5) (w 0x1600283d70079 0x141eb84dd0d59 0x113e2718678807b 0x153e049808706e9)) (q (w 0x153c417804d1025 0x3e40b5865b0bea 0x213c22780f90f5e 0x6c00c85aa8acb) (w 0xf42b24569802e 0x60444a4005800a 0x4540288156807b 0x15ce1cc87028acb))) (q (q (w 0x15de1e883d7111d 0x21122bfc4a708d9 0x8ec14845818c8e 0x14271888f0c76) (w 0x148c2d04587906a 0x14c0da83450126 0x14b22cbc865009a 0xd12296c30f0626)) (q (w 0x13402985230b42 0x26c1ba80cb06ca 0x10ac213832b0a5a 0x1666416816b10ca) (w 0x162c38577000a 0xdcc1da844509f1 0xfc29187db0b2a 0x3240ab81550a9e)))) (q (q (q (w 0x21940b588570b2e 0x3b4002403f8656 0xed62568512800b 0xac22bbc49d0f09) (w 0xc4c36945878036 0xcac4148597861e 0x1a9c1e7842b084e 0x1ab4227865b0bea)) (q (w 0x16cc245444f89ba 0x16fc251459f8b22 0x14076844e8b9f 0x1342a7882e800b) (w 0xf4404d80cb018a 0x17d4271867902d6 0x1600284750cb6 0x113e05e83ed0729))) (q (q (w 0x35614f80d50981 0x11a2002c0ed0009 0x8a4210454f894e 0x6cc0db85608843) (w 0x197612c828e8bef 0x1cbe255814108d1 0x2c3abc4dd0d25 0x140c1e88599084e)) (q (w 0x138c33a868908ea 0xcac43e400b800a 0x109c215852d0376 0x1a5441d83d10b32) (w 0x194c27186750016 0x1a2423a863d0d1a 0x9cc28b400b800a 0x13741eb86928b33)))))) (q (q (q (q (q (w 0x109c1f686f88f0b 0x19d23c2c7850f5f 0x642e0403f807e 0x1fbe347801b002e) (w 0x14fc29a84e3007d 0x17cc1eb84270856 0x11d400587850d2a 0xa6a005c0050d12)) (q (w 0x2c3ab403f84ce 0x13fa002c0ed000a 0x8ec42c823b090a 0x19a435d842b0656) (w 0x2e21380050d56 0x21f429ac48509f1 0x13ac33486bb0856 0x14fe1f883f70376))) (q (q (w 0x226c43e80531061 0x1aec441842b0d02 0xfc41fb83ed0cd2 0x109c34880bd0a7e) (w 0x192435583d70016 0x129c233400b800a 0x109c16c844e8a7f 0x1aac1eb84710d6a)) (q (w 0x2e00286910016 0x1b9a3abc13102a5 0x1452005c0050016 0x112a373c1d104c6) (w 0x20d434847858872 0x13e2002c0050016 0x3ec14f400b8626 0x3ec06a482983b2)))) (q (q (q (w 0x1206ac1d906ba 0xcac213400581da 0xfdc1f885909063 0xfdc1f885949083) (w 0x12a416b846c908b 0x20de1b18836909f 0x211e362801b108d 0x109a42cc41b0d09)) (q (w 0x2f437f485b879e 0x7440e3817890bb 0x1d5e3ab81fa90cf 0x161a434c1d90bbd) (w 0xbb22c3c2d505b6 0xbc172486b8582 0xb1c172402f85d6 0x21c62758508858f))) (q (q (w 0x145243bc4ad0ee1 0x1213ec4af04fa 0x26c3f3400589ae 0x21fe084828e90f3) (w 0xb3a22fc45f0851 0x160c2d948858086 0x1b4a443c48b0576 0x10aa369c485056a)) (q (w 0xca422d48319062 0x117e22f8889865a 0x7da446c1b90521 0x49c0b248918276) (w 0xadc04f8378912b 0x119c2328468912f 0x8d427d44658a06 0x22762d7848a9133))))) (q (q (q (q (w 0x10d244fc0f30f45 0xb7a1a4c4110692 0xfb41c0433b8676 0x1f8e3f187fe9143) (w 0x1302373c4a70dcd 0x98c14e48a38922 0x15f415d48a58fe6 0x1494234457d8a3a)) (q (w 0x11c0a248a788ce 0xcce19983389153 0x1eea19cc1c70535 0x6a40a247bb906a) (w 0x22ae1f385008353 0x712456c3590981 0xf414841c58202 0xd6421a48af8472))) (q (q (w 0xdd2459c39b1163 0xdda1d9c3ab0766 0xa9c15588b58142 0x22e604d8376916f) (w 0x133a45dc2a70556 0x3b406248bd89d6 0x230611d87d8917f 0x312432c3cf10c9)) (q (w 0x231607688c38132 0x227a463c0f90189 0x12bc28c489f87ea 0xd641cd842c9193) (w 0x23361af84329197 0x112a16bc2d708cd 0xaa43a548cf88ea 0x103c28c48d18556)))) (q (q (q (w 0x29439d48d3895a 0xa9c08988ce8e77 0x107428c48cf855a 0xbc1634519895a) (w 0xd641cd8495058f 0x22ec32748d5915a 0x2366119828c91af 0x1c1246dc8b70c9d)) (q (w 0x234432b48dd873a 0x1b8e12086e291bf 0x1192470c0fd0869 0x3ac1464465894e) (w 0x103405d48e38476 0x239e20588b291cb 0xa42474c0530195 0x104421a40ef81de))) (q (q (w 0xab415588bc91d7 0x238620988e0917b 0x12fa476c3cf0ed1 0x42c22948ef8696) (w 0x23ce249845291e3 0x118247ac1a50949 0x4c437d48f78262 0xe1440e86710156)) (q (w 0x11bc15582a90e96 0xed620783b48df7 0x193a0c9c1930259 0x7fa47cc8b709be) (w 0x1d2c33888fb84f6 0x193c09f83a10cae 0xaac1c280ab116e 0x23f646786050552))))))) (q (q (q (q (q (q (w 0x133c060821d0519 0x156411281db03ce 0x69408b81370aa2 0x11bc40e845b0896) (w 0x196c46788fd0cbe 0xaac154838511f2 0xa9c00686630bda 0x1cb210ec653055a)) (q (w 0xa9c32782ad8136 0x87430f84e30ca6 0x22e4327421d8732 0x87615382ab043a) (w 0x224a2f6c4df11ad 0x1bf433848939176 0xe143a5865f0156 0xe8432986570df6))) (q (q (w 0x233c30282070732 0x22ec32788930c3e 0x87431b85ed0cb6 0xa3210ec2ab0552) (w 0xd3c43b45ed846a 0x6c2d646fb85fa 0x1bf633f8019002e 0xb7a387c1c10e1d)) (q (w 0xb94176833d008a 0xc641d582fa808b 0x11840d28136867b 0x29c295487788b6) (w 0xf3c3c84893812a 0x188631081e691af 0x17d247cc32905a1 0x2e42bd45f589c2)))) (q (q (q (w 0x23fe13385ea91fb 0x17ca480c0eb0189 0x99444845f3817a 0x240e1df87429123) (w 0x15ea482c0f30f6d 0x238c47f4907827a 0x23fe12a84dd0bfa 0x7e2484c0eb0f25)) (q (w 0x58247fc20311fe 0x7d447e81270056 0x17aa0fac0890406 0xac0b2890103aa) (w 0x7dc023857b024e 0x23fc055808903ea 0x17f20fac08d0406 0x138c26e85f10fc2))) (q (q (w 0x238c2fe457b8be6 0x15ec0fc825509ba 0x22c483457b8406 0x97c11081f903ee) (w 0x7b4093812102f2 0x7d410185f90f1a 0x17ac448857b0bd6 0xbb2045c2030af6)) (q (w 0x11d42fa41f586ba 0x135c2fd808b0bce 0x6c41ae84c08af7 0x54c02985c7105a) (w 0x179c2bd8103020a 0x1384428408b8116 0x22e2bd808b0906 0x1452082c39b05d9))))) (q (q (q (q (w 0x4840ae457b894e 0x13ac1fa85088b8f 0x17ae1e786de8bcf 0x1e322f8c0e90195) (w 0x17ce45287f3101e 0x17a4081809903d1 0x23ba045c1070116 0x48c0b24103895a)) (q (w 0x17a61e78374820f 0x1f522fac2230e55 0x12bc41145f9811a 0x17f61fa876a8bf7) (w 0x1cae1ac83a1086d 0x1dc19484c50e95 0x203e07c82908fab 0x1302416c3cf0f41))) (q (q (w 0x2392428c49506ae 0x11bc40e48a58736 0x23be237881491cb 0xeda06cc46f01b1) (w 0x11dc19e43b783b2 0x23f62378170867b 0x1bea369c3d90da5 0x8043de46fb860a)) (q (w 0x14d618885348f7b 0x1e8a169c17d05a5 0xf6444d48ff81da 0x14b6188852c9137) (w 0x1a922cbc3d90b2d 0xbea483c47308ea 0x1d72485c3c1079a 0x25c421475d8872)))) (q (q (q (w 0x1340a948438116 0x22c2be490d826a 0x125c0e984c08afb 0xc861908500921f) (w 0xe12488c35b086d 0x10ca489c369015a 0x1aa42b4491586b2 0xd641d0842c8ad3)) (q (w 0x32403f8880922f 0xe0a48cc08b0196 0x11d430d491b815a 0x2b4165874e923b) (w 0x1d3e04586d10702 0xffe2b885a907fd 0x16a61ec878306e5 0x6400b801b0039))) (q (q (w 0x81c0fe45df8bbe 0x284185491f84ce 0x223607a888c9243 0x13c627883f90a11) (w 0x1c72491c58f05a1 0x249604583f907f6 0x109a36bc1db0dad 0x1dfa188c4290622)) (q (w 0x22c3fb477f8116 0x18e604586388fef 0x14723a8c08b0ea1 0x22c008451d8116) (w 0x148604585208023 0x14aa3edc08b0fb5 0x22c291452b8116 0x14a604585288a47)))))) (q (q (q (q (q (w 0x158a2b0c08b0ac1 0x22c2ae45638116 0x149e04585268abb 0x6d22acc08b0ab1) (w 0x22c41741b58116 0x1c76045871c905f 0x17da10cc08b0431 0x22c43d45f78116)) (q (w 0x21d6045887490f7 0x9e2440c08b1101 0x22c31042798116 0x22e04588928c43) (w 0x1582449c0bd11b9 0x44c30549278a52 0x14a42a549298d12 0x154c09b492b823a))) (q (q (w 0xfec287492d8aba 0xfbc1e08426925f 0x5c00c85c49263 0x12da499c69d0036) (w 0xbea49ac49506aa 0x2dc1c749378a56 0x24ee24784c09273 0xc7c190493d86b2)) (q (w 0x24fe08981e88643 0x5722fdc5fb0a29 0x18d24a0c163005a 0x13f426384eb03ce) (w 0x5cc0bb824e9287 0xfcc1f78594849f 0xf7405287a0928b 0x25260ea8614928f)))) (q (q (q (w 0x25224a5c1130e79 0xd6425b494988ea 0x1aa24a6c47f0902 0xb424a4c94909be) (w 0x21a24a7c5950b16 0xf44215486980a6 0xc1449980f112a3 0x137c33f83090602)) (q (w 0x120425b833f129a 0xc140ec85df08fe 0x7da2efc3010612 0x177c35449538262) (w 0x1aa604888808bbf 0x2556238895302a9 0x2554434c8690c29 0x177c30a82670362))) (q (q (w 0x44c100862e92ab 0x11c40d8886902ae 0x177e4aa85df0c2a 0x21a60fb88a903f1) (w 0x22a642688a903ed 0x13a22efc1d50bbd 0x2640f549558412 0x25661d2895492af)) (q (w 0x1acc24088a70d3a 0x1d7c2b4469d8bbe 0x213426f862f1292 0xe1c3ad80ab0cfe) (w 0x4c409f82c90c2a 0xc040d8846908ce 0x1a7435e8309060a 0x99c28a86c507ea))))) (q (q (q (q (w 0x1acc24084470d1e 0xc244a689330bbe 0x248a180c301060a 0x158c2e743058a56) (w 0x7fc16487a88613 0x18bc26e86c08ad3 0x6c4148874d0476 0xa3a2e7c3010c8e)) (q (w 0x80c0fb45df81f2 0x60c0c484488c2b 0x76c0ee87508c5f 0x1a3e05e83928cff) (w 0x238a34ec52b0b1d 0x2ac0ff46b384aa 0x1572360c2550d7b 0xf1c27c46c58a92))) (q (q (w 0x9ec3f8474d89da 0x191c07585ce8eb7 0x10341c643018602 0x191e08581e48b9f) (w 0x7923d4c4eb09f5 0x28435447f18226 0x11fc24084b88d53 0x99c15043018602)) (q (w 0x120609888ee88ff 0x792454c2011151 0x127c28441e583b6 0xe5c217492387ee) (w 0x149c2d74949881a 0x3641bf8876929b 0x24c063437f8872 0xadc225495b815a)))) (q (q (q (w 0xb34472495d822a 0xfec17d495f826a 0x258e0d2856292c3 0x1b7a3e8c39b0fa1) (w 0x14aa4b2c6d10182 0x14024b3c0ad015e 0x80c0fc49698446 0xf3c4b2885a92d7)) (q (w 0x17b607c85ec92db 0xa824b7c3d70f49 0x223402a4971840e 0x96412b856092e7) (w 0x25c6133897092eb 0xbea2d4c3610b51 0x130c22e49778662 0x68c0d3845c92f3))) (q (q (w 0x25f607887a292f7 0x25fe39d84cd0ec5 0x260602680af018d 0x260e148823712e9) (w 0x23e24c2c02902ad 0x60c2b0469d8d3a 0x55c29481a3042a 0x2bc147829102aa)) (q (w 0xe12061c0c10186 0x261e4b3852b059a 0xbbe15a82ef06e5 0x11f40b7855f099d) (w 0x26261d784ce8abf 0x11e40b381491029 0x1d3c165843e9317 0x442af82fb087f))))))))) (q (q (q (q (q (q (q (q (w 0xf2406280ad12ce 0x78421c895f01d6 0xadc1ba8315054e 0x21c24c6c36106ee) (w 0xfec1c0898f8662 0x264e07a80549323 0x148c2af843f0b29 0x2332008c3610022)) (q (w 0x176c16480fd1142 0x32c024805305ce 0xacc1df835901d6 0x1a641b0837506ee) (w 0xd641d3443f931a 0x1792450c2e905ce 0x3f42ee89751022 0xa3c1488237122a))) (q (q (w 0xe9c0fa85d6931b 0x14a40658053131a 0x2b405783ed01d6 0x228416483850702) (w 0xefc1be836d09ca 0xddc15382b306ea 0x3ac06541f586c2 0xadc48481f4931b)) (q (w 0x22820fac36106ee 0xdf416489099212 0xa3410d80d6932b 0x18c0b38561044e) (w 0x14740658533029a 0x2b405780eb0a52 0xdb42728995070a 0xdd418a82a70566)))) (q (q (q (w 0x6ec1b08377056e 0x10fc0fa81b3036e 0x7d647c838082cf 0x59a10dc0ab1201) (w 0x137430c41678f3e 0x59e0b3843f8fba 0x14ce25384130f55 0x157a3d5c27b0af5)) (q (w 0xf042ca455f88f6 0xe0418884270652 0x59a47cc3610852 0x121c27d41678136) (w 0x26661e48374932f 0x19324cdc2671099 0x192a4cec63f0eb6 0x13744cfc7dd1336))) (q (q (w 0x268636880ab02ce 0x54c0ab819d0271 0x268604d89a08273 0x268e2e688cd0c7d) (w 0x1f9c2f188cd0d41 0x14c073842309ba 0x44056895b018a 0x7841ba83b3077e)) (q (w 0x25744af89a107da 0x26c1b0843905de 0x3144b3890a8023 0xd841ba842307e6) (w 0x14ac02680c685df 0x24168495b92ce 0x259c4ad8589070a 0x267a004c2fb0ae2))))) (q (q (q (q (w 0xd8419783850156 0x26963ee86be933f 0x13744d2899f0011 0xddc1d98315056e) (w 0x4404d836106ea 0x22e2004c1671342 0x261b08009054e 0x10fa008c0ab1335)) (q (w 0x15f2004c09b0012 0xaa40578167815a 0x22e618a8381087f 0xa40a9813108d5) (w 0xb2432188b9004a 0x24ea4cdc3610702 0x3a431f85cd06b6 0x6c40b5864107a2))) (q (q (w 0x15f4012802902ae 0xdd418a80af015a 0xd841bb83810552 0x21c4325499f8da2) (w 0x116447d864d133e 0x9401481530262 0x2b4055899b0afa 0xe0415486d1015e)) (q (w 0xd841ba8377062a 0x267e075816a9337 0x6742a981b70ab9 0xa40a9813902ae) (w 0xdac0b488b9004a 0x267c45c4139815e 0x13bc27d455386c2 0xddc2a9899a89df)))) (q (q (q (w 0x154e368836106ea 0x14a40b485f70185 0x154a061c0ad015e 0x20922a9c0090136) (w 0x20960a981310402 0xddc45c80250052 0xd8436880ab06ea 0x154e00485530136)) (q (w 0x2b44cdc2a70af9 0x3ac07489a2933f 0x108c07383bf07da 0x260418a899f02d6) (w 0xd841ba800906ee 0x9401488250aa6 0x260400480ab133e 0xd841ba8377062a))) (q (q (w 0x26861ad82e6904b 0x108c3aa869b0bba 0xcbc024805100a6 0xe1406380c50592) (w 0xacc1538315104a 0xd841ba83770766 0x19322a9c5530012 0xc3c215482590de)) (q (w 0x269648583731347 0x15f22a9c09b0aa5 0x2bc4c689a7804a 0x181400486d1015a) (w 0xd841ba8377062a 0x943aa49a98aa6 0x26ae1c280c7065e 0x108c4d6c0250195)))))) (q (q (q (q (q (w 0xd841bb837505de 0x259c4b0861a85df 0x3ac06580250eb6 0xecc4d582ef0c1a) (w 0x184c30280091352 0xd841ba8377062a 0xecc4d549a98aa6 0xdd41bb83150da2)) (q (w 0x180c00889af86c2 0x2430986051352 0x269417d40098aa6 0x2604d80088023) (w 0x19122a9c6ff0c69 0x269623b847d1132 0x131c0fc82550a21 0x44c4ce83310f2e))) (q (q (w 0xaa4322861d05f6 0xbea288c3610702 0x262e15483051316 0x5a42fb8983051d) (w 0x189c3ad86349307 0x26c611981ea9353 0x260c4d489b38226 0x3ac065898b05ea)) (q (w 0xc5405583c90a22 0x256c057852906ea 0x1b4405683810552 0x2b42be836106ee) (w 0xe0415486d1015e 0xd841ba8377062a 0x4e422c850e8a23 0xa1414381eb1352)))) (q (q (q (w 0x34c0f541398702 0x1b4409c861d050b 0x55c1b0837706ea 0x94014816b02a6) (w 0xd841bb8511056e 0x187406185528273 0x4e4050809f0c5a 0xaa436880ab0422)) (q (w 0x139400483610702 0x15c00d85ee8187 0x764173885100b6 0x172c1ad8433080e) (w 0x3fc15980cb01d2 0x26842e540578602 0xc9c02b804900a6 0x189c31983c905f6))) (q (q (w 0x1b444b382c90c5a 0xacc1df83810552 0xd841bb8375062a 0x7ac0c4848c80af) (w 0x15c490811300b7 0xe0415489670b6a 0xdd41bb83150da2 0xddc36888b906c2)) (q (w 0x26c3ee836106ea 0x4e626c863280af 0x144614284598c52 0x14422a9c26703fd) (w 0xddc15b80290fba 0x15c04f816b06ea 0x15e00483610186 0x2604316899f1355))))) (q (q (q (q (w 0x77426740c3854e 0x26bc4d3847d08f6 0x26040b34511818e 0x26040618511054e) (w 0xddc18a82a70766 0x26a2061c36106ea 0x59e316896712c2 0x14c07388cd0b95)) (q (w 0x189c0b380c7018a 0xa9c1df83b307da 0xd841ba8377062a 0x256c2da848c82cf) (w 0x1e5c0f581dd0c5e 0x59c4908113087a 0xdd41bb8315054e 0x243ee80c306c2))) (q (q (w 0x14a40ef40c380ae 0x30e04d80c282cf 0xddc15b87dd08b1 0x30c0048361013e) (w 0x1c04322892483bf 0xa1c0bf85530422 0x77c3cb81eb03b6 0x54c0ab8131033a)) (q (w 0x31c18a80290156 0x1440b5837506ee 0x15c0618007013e 0x1e272800906c2) (w 0x148c31680c111f1 0x2b4057879f013e 0x1b441b083810552 0x10aa02bc3610ec6)))) (q (q (q (w 0x26c17740c381f2 0x2402b861f0c5a 0xd840038763000e 0x8c408b81ea800f) (w 0x143c1d7897680af 0x77e29489750a1a 0x28415b805712ce 0xebe05780ad062a)) (q (w 0x1e6a21ec315087d 0xa43cb81eb0506 0xebc4d380cb087a 0x180c10886ff0c36) (w 0xddc18a86130c0a 0xe0430080a106ea 0x2bc05680ab06c2 0x1c27280090da2))) (q (q (w 0x18040508998887f 0x11660048361000e 0x15840cd882301a9 0x17240f586d7022e) (w 0x28430980e901a6 0x12445045118602 0x21c430c85110196 0xdb422c82fb0662)) (q (w 0xc54159861306fa 0x10fc1c082c906ea 0x259c05780ad0a52 0x18040508377056e) (w 0x139400486d106c2 0x186a21fc0070c0a 0x1c306843f0eb6 0x10f40148284887f))))))) (q (q (q (q (q (q (w 0x2bc21f89a70196 0x18143688381015a 0x2841ba8377062a 0x1c00483610c02) (w 0x31401d8992887b 0x14c44b38385018e 0x116605586fe887f 0xcbc1fd83850c36)) (q (w 0x181415b843f05f6 0xdd41bb83150c26 0x84421e83b306c2 0x180405084e50c06) (w 0x1ed2288c0070012 0xbec4b3802501d6 0x2ac37f861b07f6 0x180c1088511135e))) (q (q (w 0xddc18a86130c0a 0x10f41d9836106ea 0x2400386010142 0x3a402a451189ca) (w 0xe1406380c50076 0xfec17d853112ce 0xadc1d98375062a 0x1561b080a106ee)) (q (w 0x9401482850f69 0x3fc48a428592ce 0x183421e83ed0a22 0x18040508375077e) (w 0x1f040048361000e 0x2600380090c02 0xb9221ec239132d 0x8a4277451186b2)))) (q (q (q (w 0x77e29581de8453 0x11aa277c0251309 0x9ac0fc45318286 0x8c40f545538602) (w 0x16c185479f821a 0x854286405b8226 0xc04139421589e6 0x79611681e484e7)) (q (w 0xdd41bb83150af9 0x1f7626c864089e7 0x137431a48b98c96 0xc40c948f98d96) (w 0x43411e81ea8063 0x64e1fc8960821b 0x13fc11ec3170915 0x25862c1854a92b7))) (q (q (w 0x1be430e49778576 0xc0413149838c6a 0x5e6180817884c7 0x1e32135c30104d5) (w 0xc043b8478d8602 0x1ffe18087fe8ee3 0x20823dec3010f79 0xc0441148218602)) (q (w 0x9d618082749047 0x5a40dc3011035 0xc0400c40178602 0x6e180801a8033) (w 0x35232cc3010cb1 0xc0443340d58602 0x17ce18085f290cf 0x1f8a373c3010dcd))))) (q (q (q (q (w 0xc042c347e38602 0x166618085988b0f 0x1c3a0e2c3010389 0xc0437b470f8602) (w 0xc0618085fa8def 0x17ba2fdc8570d7d 0x2e40fe4985802e 0x6940d188269317)) (q (w 0x69626384fa8347 0x170a4c9c01b0b6d 0x265e00b801b0032 0x7da003c147000d) (w 0xd843d6499984f6 0x26860ea8970933f 0x18d24d5c0ff0f79 0x644c249b58ec2))) (q (q (w 0x49447949b78036 0x99c07f829c91e7 0x26ee123870e9373 0x169e00b801b0b4d) (w 0x91c411870f0ce5 0x37411046738e26 0x114a389c81b02f2 0x13f424184c70c8e)) (q (w 0x26f611a84fe8c8f 0x324295803b0709 0xd8407c809312ce 0x27061018008937f) (w 0x264e00b80191325 0x270e11282310ac1 0x189a4e2c0a10c65 0x239435b49c78142)))) (q (q (q (w 0x23d447249c98262 0x28431448f58dd6 0x26fe04f89be9397 0xffa4e6c1d702c5) (w 0x26fc17749cf8756 0x27461f6886e937f 0x267a025c04b0191 0x7340bc49cf939e)) (q (w 0x26720e1c15f0386 0x267648a841f01fe 0x5e24e9c6f90c05 0x25c213bc27704e2) (w 0x25c64dc80ff1376 0x23e405082ef0d46 0x1c30d864d040e 0x27443f086cb0ce2))) (q (q (w 0xfcc4df890a85df 0xdfc27086ae91f3 0x1cd429086b90aa2 0x2ac05780ad004a) (w 0x3ac1bb80c50196 0x186c1b089c10136 0x274433882ef000e 0x61403a806286ff)) (q (w 0x33412a80d70512 0x4fc29b854303fe 0x116c01286b90a46 0x132c0ed80cb03d6) (w 0x2b439d80eb0466 0xcd41c280ab015e 0xddc18a89cf065e 0x23e41bf86350142)))))) (q (q (q (q (q (w 0x267c1d5836105de 0x274433880070c36 0xf444b2842680eb 0x2704103861c830b) (w 0x61603a81848513 0xa6c0e081cb0e25 0x10742c041c184d2 0x116436841cb882e)) (q (w 0x27044d442ef80ea 0x24ca177c18505de 0x12fa1bfc417083a 0x81c37f453786b2) (w 0x150e003860d0c7e 0x175a389c02909e5 0x12402f80cb01ea 0x150c1bb82b305d2))) (q (q (w 0x1b4405583810592 0xdf41b683a7138e 0x78403a84e506c2 0x614003860d05de) (w 0x2ac3bd8700830b 0xefc209899c8a87 0x614050836106ea 0x284177418585de)) (q (w 0xddc159890885df 0x13941be836d05de 0x6141b083810592 0x642d3418580ea) (w 0xa4118892a85df 0x2ac4b687f48b4f 0xf444da47018da2 0x1d41b086a30e02)))) (q (q (q (w 0x99c4b54701830a 0x186c31a86d10156 0x61403a87df000e 0x1b2c41189b88feb) (w 0x2ac48f813b0fea 0x1d410387010da2 0x61432680070c36 0x32c012874e8e03)) (q (w 0xdd418a80eb0792 0x1cd435c809b06ee 0x186c1b086351382 0x2ac0c28671000e) (w 0x1c0403a86d1015e 0xddc1598994830b 0xdb41c081850142 0x1c0403a84e506c2))) (q (q (w 0x259c19482fa80eb 0x27c214883b0622 0x30615483f50182 0x1d43a583f50da2) (w 0x6161b0879d06c2 0x1f843de84dd0dd1 0x4f44c54701830a 0x1f84380878a8f3b)) (q (w 0x18744b886328e03 0x61400487010c4e 0x61600482890fc2 0x934123870f1041) (w 0x24c04f852a8513 0x1e2e0be82908e03 0x10fc3fac0eb1359 0xddc153831505f6))))) (q (q (q (q (w 0x1c1b0809b0dbe 0x1d41fd83f9030a 0x128e0d384a2887f 0x14bc11b89731319) (w 0x104154852103be 0xc543fa83610702 0x10fc368809b0dbe 0xab40038075030a)) (q (w 0x61621f86d1015a 0x22d20efc4c30a19 0x10ca156c18506c2 0x218c145443f869e) (w 0x14be3ef81848517 0x1c02a8285135d 0xc5417d8371030a 0xa9c03a83fb07f2))) (q (q (w 0xd840c28761055a 0xa414181ea80ab 0x2b44d384f30196 0xdc41538361075e) (w 0x1cec3cd8041062a 0xe040c28075050b 0xebe02a86d106c2 0x17c06580e90b99)) (q (w 0xdf41b688a10092 0xe0416482b309ca 0x1ba44d0473b86c2 0x81c4b887f5883e) (w 0x14bc02a83af0e76 0x5721d7c2ad06e2 0xe0239dc941025e 0xa163688361050a)))) (q (q (q (w 0x99c3938823066d 0x2ac350863f040e 0x1b44156828507a2 0x15429783af030a) (w 0x240c287a700ea 0x156433829e8013 0x117405987350d61 0x155400f81370b4a)) (q (w 0x5b40b7855f02ce 0x184c331847b08f2 0x2b4049890080eb 0xb3432a86b082cf) (w 0x1d405783850592 0x59c32240758c26 0x1b7c1ee86bf12e2 0x1a6c3ce80750126))) (q (q (w 0x142428583f504aa 0x11e423e8361099e 0x2704003861308f6 0x1ac203ac0090c5a) (w 0x11e4098813f08ba 0x184c4cc816788f6 0x270403a86c3000e 0x7ea03ac0090c5a)) (q (w 0x184c36880ab02ce 0x142a0c2c0070012 0x11f43ad86c31032 0xa16309816708f2) (w 0xab61fa89990d85 0x59c15682850d35 0x61400480070c26 0x95435e8900830b)))))))) (q (q (q (q (q (q (q (w 0x1a6c3ad86c30a16 0x1914050816708f2 0x1c3098185040e 0x616004847d00ea) (w 0x1b0c06280ab11f5 0x59c0c283f50846 0x1c05086130ec2 0x1d6004807506c2)) (q (w 0x142405588fb0d85 0x11f40b380750da2 0x1c004861308f2 0x2e4059866a800f) (w 0x1b4406083808013 0x22443c6407586c2 0x6161e787b28183 0xa161ed806101b5))) (q (q (w 0x12e2156c3bf0dbd 0xb9a19bc29b0aee 0x17c4e643af85be 0x14be20886508847) (w 0x194221fc411087d 0xadc1bb4555882e 0x1b6c219455f8e9e 0x1b7e1df87ac8aef)) (q (w 0x1d3e16583fb0701 0x1e7624882bf08a5 0xfaa2aac41d0aa9 0xfa44db47a78772) (w 0x96414547ad87c6 0xba416483808517 0x228601487329033 0x22d605980b90b6d)))) (q (q (q (w 0x109247cc94d0915 0x3d406241f583ea 0x242e1aa84c09213 0x31248fc20b0f91) (w 0xb840b1492b81ce 0x1fd2170c13f0caa 0xb2c49b47f584fe 0xa41bb4933859a)) (q (w 0x1d5249bc1e909e6 0xdd4001894d879a 0x1f249bc93706ee 0x44a6496580de) (w 0x1b16362811c929b 0x2840f385a70f2d 0x32c02789668b4f 0xa1417d896b818a))) (q (q (w 0xfec07582330142 0x1b7c466496d87f2 0xfb44b685e101fa 0x7fa36fc66906c2) (w 0x12cc13b896d827e 0x140412789350e6e 0x101c3288357092a 0x21243ad8915087e)) (q (w 0x13c3da424f86c2 0x8cc14282fb12ce 0x7fa142c0a101d6 0x1c4c0f5497384ee) (w 0x8c0f547138e66 0xfd443786c89317 0x81c4b8498d87da 0x125c135829a92e3))))) (q (q (q (q (w 0x19ca4ccc20703aa 0x1cd20e0c2070382 0x3dc474499d8416 0x1dde07b877691d3) (w 0x1df60fb877d10d1 0xc2a4d3c10d0c71 0x98a2fac1eb0bea 0x12a425f4263892e)) (q (w 0x15ec13184b89353 0x7da131c6e7094e 0x22c2c749b984d6 0x22e1b0837503ea) (w 0x39c14f84b508cd 0xca4497842904aa 0xf04280894f0662 0x10404583bf079a))) (q (q (w 0xfd43a586d10592 0x11d434b41f586c2 0xd64247892f8c1a 0x58a247c4bf0972) (w 0x136448349bb8e1e 0x247435749bf8c22 0x98e26c8263123b 0x270631484750c01)) (q (w 0x1fc05180410d39 0xdd43a586d1084a 0x28e1e883f506c2 0x183234ec4d90c1d) (w 0x17c24e6c60f127a 0x7642f089cf80a6 0x1d8c37749d58142 0x99c14f49d786c2)))) (q (q (q (w 0x275626889d713aa 0x81c3e086ef0ce5 0x13444ea861709a2 0x275e1df891493ab) (w 0x13444ea84dd0c61 0x27663a086aa93ab 0x26c318822309b2 0x276e26889d50496)) (q (w 0x1a7a4ebc9d706e9 0x18c410382890f82 0x276c30b84d10496 0x13ca144c4d113aa) (w 0x1762279c8b703ba 0x11d426c80d5139e 0x1bc615486f093ab 0x275600380a113a9))) (q (q (w 0x276e0a384d91381 0x276a4eec263137d 0x275600389d509ba 0x123a4ebc0ff13ad) (w 0x26fc247c8670956 0x1bc4051814713b7 0x276a378c00708e6 0xfd40038823048e)) (q (w 0x91c41189dd0de2 0x1c0a3847313aa 0x28431680748de3 0x7d44cc89be80eb) (w 0x266434e41f5800e 0x22ec00381f508de 0xdd41b583bf0a02 0x11bc05141f586c2)))))) (q (q (q (q (q (w 0x1d40fa84d90c52 0xbba03ac0071176 0xab4280843f092a 0xa7c4338221019e) (w 0x1bc430680ff04ce 0x81c01f40a38142 0x2664456403f83aa 0x28e01f80a283eb)) (q (w 0x180431381d503e9 0x137437880750146 0x1cb44d6857c80eb 0x98c23789be8147) (w 0x1d4003803f0d3a 0x275c30640758de2 0xfc1fa83ed06c2 0x7d603a809b0de2))) (q (q (w 0xfb437889d30c35 0x1d614481f500ea 0x7d60ea82070535 0x123a01fc03f00e9) (w 0x11bc30086110ec6 0x81c09d873a80eb 0x10ec03a870f04c7 0x273203ac00706c2)) (q (w 0xd84300876310ce 0x1c3c26c8262855b 0x9344118075055a 0xfc378824b048e) (w 0x9a4180403f8512 0x1f720e0c1c100eb 0x1b043cd428988ea 0x1cb422187970da2)))) (q (q (q (w 0xab6050800707ea 0x1952180c0ab12e5 0x1cdc18083850592 0x1efc156863f06b2) (w 0x18741b0846f0c86 0x192400382890c06 0xfc3ee803f09a2 0x129c49a81ca855b)) (q (w 0xfc156864d1022 0x190c23788b88397 0x192400384f50396 0x26a201fc03f09a2) (w 0x137401f41cb8696 0xab61fa88fe807f 0x5a180c1c90fc9 0x25d4147443f880e))) (q (q (w 0x12a416b448f8bee 0xfc11987cc85af 0x12a626886ab0e3e 0x21ba0b8c47102e1) (w 0x7740f445558aaa 0x12a626c84a88afb 0x12a625484d10c2d 0x143428482570fed)) (q (w 0x1bc63b186968d3b 0x32a38fc27703f1 0x21ba39dc05301ea 0x25341bb437f86fe) (w 0x3223cbc93706ea 0x1ff436d47e5809a 0x1b6e1a487ad0862 0x1a7a45cc1db0e39))))) (q (q (q (q (w 0x80c39a48bb8eb6 0x1d76238875c926b 0x9e2155c2ab0fb5 0xaa418242798302) (w 0x30610680c0860b 0xdfa339c2070ce5 0xf743a3437f8eb6 0xa9e15387548fb7)) (q (w 0x24ca3aac2a9129d 0x24f446a49338552 0x1dfe1b5877e91ab 0x150a49bc241128d) (w 0x12c425f45438a06 0x24c42af44b18696 0x2bc1b0876b079a 0x157e1fa80f9018a))) (q (q (w 0x19bc32a87650d91 0x13040ad82ea8ecb 0xd5424a84590592 0x26342aa88c70702) (w 0x1d9435a855f0d92 0xfc35d866906c2 0xe9c26884d90d56 0x13441be836d0d3e)) (q (w 0x1cdc10d897282b7 0x56c01f813f06b2 0x1d841e482848437 0xb2c12780fd0bc2) (w 0x1b7c06283810156 0x1aec13f866906c2 0xfc25480eb0d6a 0x12a40ad84d10c62)))) (q (q (q (w 0x93c45d86c8849f 0x12a40ad841f0436 0x101c297415b89a2 0x56e26e815a8437) (w 0x56a127c04905cd 0x6c4c2415b8136 0xa1620784050cb2 0x842175c0ab1269)) (q (w 0xfc13f845989ba 0x1842254c15b09ca 0x14be483860f08de 0x1556003889f125d) (w 0x157e30d84730d71 0x143c05082830f0d 0xca419884290a12 0x19661b083f50e96))) (q (q (w 0x22c1e683c10ea9 0x19641b083830082 0x22e1b083f50e96 0x142426380a10f2d) (w 0x1d2c32c845709e2 0x13c6003836107ea 0x19661fa836b0115 0xd841c082c908cd)) (q (w 0x119e40883ed094e 0x1ad60ad80070a5e 0x15560ad8555007d 0x1c7c07a890f0bb1) (w 0x2b405583150146 0x26044d7872d06ea 0xd8423a89cb0d4e 0x22dc2aa83590952))))))) (q (q (q (q (q (q (w 0x1c35a891d1382 0x26c2254c15b007e 0x183c050872d0886 0xfc00389c10952) (w 0x12a626c84dd02b6 0x19622aac30f1335 0x1f0431a4659916e 0x1ad63d586a30f56)) (q (w 0x2ac36fc2c90f61 0x1d5609f89730caa 0x1cde25483590e6e 0x11bc35c46b58d6a) (w 0x12544b447618d5e 0x11bc221899703d6 0x1cb41ba83bf0de2 0x9ec28c80070142))) (q (q (w 0x56c1b0886f082e 0x18a4237862a8de3 0x1d9437887608ecb 0x1bc60ad80070d6a) (w 0x1d82386c70d0d31 0x1c35a86f10eb6 0x259c0c946b582b6 0xadc4ca87b10702)) (q (w 0x1cb41ba82b3062a 0x13941b0836d0142 0x196434d8193916e 0xb2423542b788aa) (w 0xd8431386598e96 0x196434b46f1827e 0xd8409f86f1056e 0x56c01f86b50952)))) (q (q (q (w 0x22c34c42b78e6e 0x1d9445b846f0d62 0xfc35a8007056e 0x13c434b408b82b6) (w 0x22c45b86a50d4e 0x1ad400382b70eca 0x64a045c15b007e 0xfc35a846f0d62)) (q (w 0x56c00382b70eca 0x24541f6879a8327 0x169c38980e70506 0xefc05780ad0146) (w 0x1cb41ba89af062a 0xd840c986a71396 0x1d9445b84a9028e 0xfc35a8007056e))) (q (q (w 0x137426c808b02b6 0x17d2045c717007f 0x2b406240a38226 0x7ac08c862082b7) (w 0xfd44c1405780ae 0xfd4412419387da 0x12ac25f428387da 0xade06a81d91046)) (q (w 0x123a254c7ab0d09 0x12a429483f502d2 0x123e01f864f0cfa 0x12a6148814d03d5) (w 0x14405684db091d 0x260406580c50f3e 0xd74487871e891f 0x23a406285cb0156))))) (q (q (q (q (w 0x136c304448f891e 0x9fc108848f09e3 0x123e04584e5007e 0x1792141c283084d) (w 0xfd419f86f9056e 0x23a4213842b07da 0x28c3ee42838506 0xada144c61d0512)) (q (w 0x99c2bd85e506ba 0x136c15b85d28b4f 0x10a419f803f056f 0xa2447485a707ea) (w 0x22c2478283077e 0xa0e076803f09e2 0x7fa144c7090519 0x934411826b0282))) (q (q (w 0x123e0d9865c849b 0x12a43ad89c30d0a 0x19f433b863b0a52 0xfc02884db0c9e) (w 0x169e06580af015a 0xa222fac4971155 0x183438f85f50446 0xfc2d386090c06)) (q (w 0xa0c27282110156 0x3f436d408b8116 0xe8406580530b96 0x22c31186010c4e) (w 0x22e0628283007e 0x18ea144c4750615 0x22c01f84db01d6 0xe1419783048117)))) (q (q (q (w 0x169e26681dd0dba 0x38a2fac0eb0c05 0x1bf232ec41100de 0xada352c3e307d2) (w 0x32c02985d306b6 0x1c8a15bc03f0c12 0x233420386fd049a 0x936133865d0d4a)) (q (w 0x2ac12680e90ba5 0x19e2126c0e7007e 0x169c0f4811309b2 0xadc12680c700a2) (w 0x188c30486771302 0x1a5a126c03f08aa 0x93215bc11309be 0x22e045828309b6))) (q (q (w 0xa320d5c1ab02f1 0x8cc07589010d82 0xa0e1df87a4849b 0x95424e856908d9) (w 0x196426286d50a12 0x6440bc44c587ea 0x1c6c126863a8323 0x22c09f803f09b6)) (q (w 0x89c11b85608ad3 0x7ac08b86208b4f 0x3140558734822f 0x15a433980e7040e) (w 0x94225408b8116 0x196609f84c48ad3 0x7aa32ec1db03cd 0x22a118c2310f16)))))) (q (q (q (q (q (w 0xec182408b8132 0xfc045871a860b 0x1ad605787e48117 0xa4414682570bed) (w 0xe141f983048dab 0x107428943058706 0x181c2fc81ea883b 0x77444045f98226)) (q (w 0x44c47e46db83d6 0x1bc626483808dbb 0x1c260ea820d0535 0x1a6220ec4ad0839) (w 0x12b630686970dba 0x20422e8c2b30ba1 0x9bc28c46dd880a 0x1c8e04c80a28e27))) (q (q (w 0x10aa39bc2071095 0x13c295474b87aa 0x23a23b5c2fb10fa 0xfd43d247878132) (w 0x32c01080d68f17 0x2ac0fc4021812e 0x34c06881ea812f 0x1fc436d860681a3)) (q (w 0x1444b340d38226 0x1b6e028882a8c0f 0x10a23cbc0510f69 0xdac361479f8faa) (w 0x1e7e1fa879e8fab 0x8de11b81b70521 0x1ac2251c4a30a11 0x14aa284c6c30af6)))) (q (q (q (w 0x1d2a3eec09d0122 0xd344b243438686 0x1ed408c8568869b 0x1d2e37c86448ad3) (w 0x1ed6321846f0c81 0x149a126c0990499 0x4742a3851d0cc6 0x67c0ed81dd015e)) (q (w 0x79c062823103d6 0x8cc04c8291051a 0x1f964c580ca8a8f 0x151e11980990a8e) (w 0x2096421815b0a51 0xa3414882570bee 0x3fc301482b81d6 0x210e42185a69097))) (q (q (w 0x1caa44fc0b903fd 0x2440ad48ab81fe 0xd2c1aa80169177 0x231e07588d88697) (w 0x236605782cd070d 0x151a487c3691235 0x2bc02b454781d6 0x26411988c304b2)) (q (w 0x882463c0eb118e 0x50c44f422184be 0x185609f8614913f 0xe3248dc1e10115) (w 0x15ea498c40b0736 0x137c33e493584d2 0x24f635f85fb079e 0x1426361827b0a11))))) (q (q (q (q (w 0x205a0f8c1f10a2d 0x253e1cd894d817a 0x24f24b2c0bd0d19 0x12040fd496989b2) (w 0x11e44b289690d4e 0x1b0c284894f0d36 0xe7c27444818d1a 0x1a3424086bb129f)) (q (w 0x23b426886be8903 0x259426a867c92cb 0x814104862d0c8a 0x1afc1eb85fa92cb) (w 0x164c04e856c8bf7 0x23a403f87010a42 0xbe40b7847d0eee 0x116203fc66308f6))) (q (q (w 0xd1421483ed0df2 0x168409b814700fe 0x16242c7858b0aae 0x116c22e8043059e) (w 0x11e4178816d05ea 0x1b0c4b285fb08f6 0x1a9a03fc4810a12 0x1fc09bc46f09b2)) (q (w 0x14244b286bb0bf6 0x106c3a5407f8902 0x1a34361807f01f2 0x205c1cd869a80ff) (w 0x1a3403f80bd0d36 0xb541c6407f8d86 0x2f41c7416d8736 0xbc605e880882df)))) (q (q (q (w 0x1a3417ac39b02dd 0xe3610881f885f3 0xbe6346840d05f1 0x142c12a80bd03f1) (w 0x1222cc47908fa 0x1164101861312d2 0x35223dc69b0d1a 0x3ec071806d1046)) (q (w 0x1a9c49e84590422 0x184c47482890bba 0x142c12a84e508ee 0x19f4050847908fa) (w 0x1f5405e83ed1106 0x1ac2036c62d0a06 0x7fc09f8167026e 0x81c32288990d7e))) (q (q (w 0x11f4285825508ee 0x1b431680bd08f2 0x1fc17c869b08f6 0x1a3403f84590d1a) (w 0x38e104877a80db 0x1baa09bc74906e9 0x1a9a0b3c47908e2 0x82c309816709a6)) (q (w 0xb6435882c9129e 0xdac1f6868e82cf 0x1b435d839f02ce 0x10ba036c68d00fe) (w 0x1bc203fc40707c2 0x219a0b3c8890656 0x1fcc3ff8821048a 0xbe61f186f4848b)))))))))) (q (q (w 0x1c9a22cc4db0c75 0x1364344447b840e 0x120605580c688fb 0x142617c83a10ce9) (w 0x39c07488cd0ba5 0x14861f1891481d3 0x231c11984a90a8d 0x1a1429080ff0c76)) (w 0x26407480cb0eb6 0x136c33e864f0c46 0x74c3e30a12 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1026920227353051177),(3,66527433515093),(4,136349576364152),(5,563017029805285453),(8,8275485590897981956027835883208736),(11,119860593524869),(12,119860593524871),(13,119860593524883),(14,657604719426961424),(16,32987496529925),(23,118761216065669),(24,98967322140813),(25,108312969494662),(30,68725651152941),(31,16979255381),(34,8818579613909079687364),(37,17593662578695),(42,869299194305134752),(43,2150185501824687082370019671310342),(45,901257829137542566309928443924),(54,876630),(58,140204712665277),(59,572024229395554336),(63,8302021240249244057760),(64,14429962406),(69,139103724535895),(75,12752191511),(81,76472675126447617643716628),(93,122060287959175),(96,106115557138601),(97,53332488618049),(104,51130847756321),(105,257522056647699677509469937670),(106,139101174464657),(108,544992186538844167),(113,16711688342),(116,76472860125377992760655956),(119,35738154827793),(129,17114456240),(130,1013428127618597000),(131,6789194547778630516869),(132,468430992873758767),(134,29140078370836),(139,2150185501824502583400235148558340),(141,10773132750418941878276),(142,10773348923201055662084),(143,10773348927599370608644),(155,414377898989232148),(156,125906161991732),(173,47830903455763),(179,3837386685927398170694),(180,69825297129531),(181,46731995906053),(182,123709958054095),(183,14899937495),(184,486445391383175204),(188,12483674284),(194,4686035998007800537120),(200,103916332499109),(201,6641264767931934834740),(209,69827377356839),(210,68726724984883),(212,1035925232349929606),(213,105015844151468),(218,262473817100029646078455365636),(223,6612337908430164117279736797970438),(224,140204712665257),(225,837762450564874376),(226,1139534413736378513),(229,15503843504),(231,1747442840008957956),(239,69825632911422),(242,68723436593188),(248,140202632224919),(250,106115624304809),(266,69825297096763),(268,32038858743756181790359570),(269,1117016417612955768),(270,14563614787),(272,106115490078874),(276,68726725025851),(280,292763115857379348),(283,35737148137504),(286,1639370194458026028),(290,1013416031379955872),(294,11140603957),(295,114362498449417),(297,138551150149807),(305,68915892971991016540569769),(309,12953575596),(313,17114325164),(314,140202632134828),(315,1564844),(316,4575283464424686755886),(318,2089135),(321,14831853662),(322,9408852910117267865652),(324,4464598510126361813012),(325,572024227247915055),(338,80273342496835),(339,32040223973969267557703684),(341,32039670540121858879045636),(342,69825498636373),(343,108311694327940),(344,109411205955716),(347,8265100664522624278565),(348,1459212463857246212),(349,1459221259950268420),(350,118761551667336),(355,8412688191693260423366),(359,1468220762757849094),(360,1468229558850871302),(361,563007134804353069),(363,1892559),(367,1035945575865442438),(368,1040450823283671209),(373,127005741096983),(375,981897982156013608),(376,123709958054101),(378,15101313239),(380,1139534415682822360),(381,15053020595190753755202),(383,112709740839044),(384,936844940499099784),(385,113809252466820),(386,252569087675446006927650267140),(387,120406322233476),(388,33551602663459632861003820),(389,3984965149811403989012),(392,53332622811168),(398,15973589168),(400,139101979844796),(409,38387453479846891496267846),(411,71333744647253470022197370),(412,869299194305118383),(413,1035950524204638342),(414,15053034108739421585474),(417,53331481591825),(420,123709555335328),(421,14631444613),(422,932341890627543176),(425,1013430876934611104),(437,8523702366),(439,69826371149918),(447,17114431584),(454,9150449856154078347414),(471,69521130771166710578872454),(473,52232909922324),(474,17114603727),(475,140200686092433),(511,311992929976338370547801489474),(512,140203236507838),(526,2089167),(528,572025876515348512),(529,101166412513425),(542,563017030409134125),(543,1013432525530955909),(544,4501460462632102674469),(547,15973802199),(551,14430027871),(556,139101106503744),(559,3837386691975785865248),(562,17114800359),(563,140203235401813),(573,869299193432580246),(574,139102583029846),(575,106115221553312),(576,10133602312),(581,1639370194458083372),(582,1639378441399271468),(583,571992889958408224),(589,1135037413527748780),(593,110621398517228527652814911),(594,1648386740299874350),(598,569521335107890976603534786613),(600,13892976815),(601,1144045712428351662),(610,1040422781911310423),(631,468412297619251205),(632,139099495890984),(633,247613700556247612757293187076),(648,123709555261636),(652,17114456254),(654,1751936540138848260),(655,46732801212424),(657,1787965337157812228),(658,1121523314164293729),(659,1751958533056086060),(660,1823994134176776196),(661,1842008532686258180),(662,468429892288651341),(663,1035953269896061033),(664,15503769735),(665,17114652897),(666,563017030409265229),(667,15973753008),(668,3318029),(669,3318031),(670,3186967),(671,17114652870),(672,17114652887),(673,140200081096727),(674,3318043),(675,450407795855368232),(676,3252517),(678,3350821),(679,17114652838),(681,106115221520534),(682,3689713644246086500356),(684,1769972931565568044),(685,1787960941393371154),(686,1783483730447679532),(687,9371981909726180876393),(688,1819512527466643500),(689,1842030525603495980),(690,468429889805295621),(692,3837377684773577949189),(693,1040449724577095816),(695,14352044320389790793794),(696,14499618272979467206722),(697,127008023158934),(699,68010194857576208039936052),(701,17114652862),(702,29139474219027),(703,140203236311206),(704,981897982156210240),(705,3318085),(707,981902929958592644),(709,3252551),(710,3318087),(712,14942340130748496445506),(714,14610298737421724516418),(715,68725181653069),(716,17114579116),(717,3318097),(718,2089175),(719,269902968788186869195566759980),(721,118210385920064),(722,80273342496875),(723,1819512527936528430),(724,563017029469773901),(725,1026900988382969956),(726,954843394345042004),(728,864771401797632064),(731,1134987379439861884),(733,1143994578694602878),(736,963850593599782998),(737,1035908187637710950),(738,1008886589873487968),(739,6789217067426303516838),(743,123709555400902),(744,7268503610982702424105),(751,53330676531248),(755,572025879535558743),(756,563003285440184340),(757,563003285574426644),(758,563003284097843253),(759,810728206269186100),(760,1342316552),(761,1148524020201070752),(762,105564390883361),(763,14905446628855839596585),(764,544758907138607916221928480809),(766,572010485164728385),(767,15503909030),(771,15089828501748629823497),(778,127006345175209),(784,2150098844208105591415719610859524),(791,468429893160902701),(796,2150098844208105591415721020260358),(803,69218234859624297375694901),(808,1117012568181407864),(810,15503769769),(812,1040424431178752087),(814,32989308690452),(816,1013431976714764495),(818,486445941273698372),(819,15973802153),(821,1116972980930379896),(823,17114652841),(825,139101174309024),(831,2150190453584401461496005454520324),(846,2576168108166656024956687278940204),(850,9335065932723455115348),(852,342311508388257798),(857,12818817089),(858,47831507533831),(862,12752044055),(864,11140587543),(866,262473513614020486333089488900),(870,46732801212438),(871,69827377741886),(872,51682885672982),(873,68726255427661),(874,122106193731489567527477280),(875,46733271195701),(876,563003286044123168),(877,2751725573),(878,140203236532443),(879,109407246131222),(880,123709488226454),(881,8389042226),(882,1139531664621076564),(883,140203236270257),(884,1134995625105686592),(885,495453140528439366),(886,977380083239649332),(887,1116981226327769152),(889,12950091770787864870978),(891,140203706269868),(892,17114579137),(893,1148556458747240655),(894,981901280825409620),(895,17114267798),(897,127008090284182),(898,123709555400854),(899,69826371108947),(900,869299194305093801),(901,563003285440167968),(902,8486529217774857560160),(903,106115355779241),(904,990910679573176468),(905,17114456257),(906,16711122996),(907,16979525716),(908,139100301197364),(909,16979230772),(910,262470492037476332793191841836),(911,12349440150),(912,4612172464368527310884),(913,9335043350396437700649),(914,130857387475113),(915,855785096015585430),(916,869295894495002760),(917,123709823819936),(918,47834460618772),(919,1892527),(920,9335065933273479381197),(921,382843355748802580),(922,127005942423702),(923,1148524020469465257),(924,869295894495019144),(925,35736879530001),(926,414377898519330836),(927,69827377766453),(928,454896551270359060),(929,69827377725500),(930,572025878327337013),(931,68725651243059),(934,68726725238869),(935,572013783364026447),(936,2150190453584585897409895756611588),(937,1067421839351357493),(938,1040426083264684117),(939,6789077416246576971784),(940,103912238432364),(941,2089185),(942,463926291520200745),(943,3837377660034230853670),(944,9371981942711529709673),(945,53332018872373),(946,8486529193585601749044),(947,97311141625888),(948,563000536660975669),(949,2150158271677774314969486728437766),(950,7084360425570017443892),(951,563003286044188737),(952,1135037963283595468),(953,3557031944),(954,120411020517526),(956,69827377856604),(958,8486371573100698861736),(959,38387896237737305700835372),(960,10805764116),(961,563017029805252677),(962,468430992873914404),(963,53329871052817),(964,563009333223923732),(965,69825498677335),(966,106115557138606),(967,68725651431484),(968,563000536661000252),(969,9194176532),(970,382843355278901268),(971,29139809861637),(972,6510256196),(973,69825297104947),(974,15369609380),(975,572010484829118496),(976,563000534983155732),(977,53332622876704),(978,6510329948),(979,1008928926910283980),(980,69827377856572),(981,2089191),(982,9335065932723052249140),(983,1148524014361870368),(984,47834460635158),(985,572010485164728352),(986,8486529200182671515712),(987,68725987065888),(988,122603935899680),(989,76773910803985302521897000),(990,12953493664),(991,1040437078246555688),(992,53332153114677),(993,311992929939422362203222278210),(994,83018967040070),(995,130300517253180),(996,16711950520),(997,46733271146532),(998,454910295635566633),(999,4612140928723359014953),(1000,1013430876867526816),(1001,90713736257556),(1003,8389140528),(1004,69827377668156),(1005,68725181481011),(1006,1842008535035191302),(1007,68725315903541),(1008,8389320789),(1009,139101174431904),(1010,270245116848013317),(1011,68725181661204),(1012,118761685827731),(1013,140202833797310),(1014,140202833797313),(1015,981902380337037398),(1016,454896551270432809),(1018,1135030814108885116),(1019,314470321470415540720478142508),(1020,123709555245192),(1021,140200686035094),(1022,1139534415280054432),(1024,1013428677844271264),(1025,1013428677844263072),(1026,127006345199791),(1027,140200686059686),(1029,846777897163235461),(1030,15503056967),(1031,53330676514864),(1032,17114652894),(1033,5704515592),(1034,495453140528439334),(1036,7969876220142590550098),(1037,140200081981590),(1038,468430992873930790),(1039,743151119899574340),(1041,139101174472878),(1042,14942254549158349291524),(1043,69827377872958),(1044,106115624304785),(1045,2576128489248662484062457617760260),(1046,4612122914324513988628),(1047,3173137230899041058820),(1048,53332488609824),(1049,14429987000),(1050,14429986997),(1051,53332421550148),(1052,69825498669088),(1053,572010485097603104),(1054,17114521790),(1055,17114521793),(1056,122408425186410819356295234),(1057,32038969482772916761436166),(1058,119688342092277903713206338),(1059,1144034165945630846),(1060,121501739794452),(1061,1013402285940146216),(1062,106115624247446),(1063,15503843494),(1064,139103322087600),(1065,9371914346387263750270),(1066,16912310332),(1067,8389484636),(1068,1004420928631717972),(1069,563003286044188704),(1070,17114521784),(1071,68725651284027),(1072,8389361723),(1073,69827176046639),(1074,68725986992195),(1075,12953534641),(1076,1035932380249309352),(1077,972891882479747205),(1078,46731995906065),(1079,2089182),(1080,69827377872990),(1081,37480722203628425615786028),(1082,262470492037476332790708486148),(1083,88859885128367218314510342),(1084,8389304402),(1085,32038895664264827462058000),(1086,32039854998555396720312336),(1087,31435871794158843363450912),(1088,3099395315889445421062),(1089,122060220833942),(1090,1468220762757849127),(1091,4021840609817492029444),(1093,14899929301),(1094,35738154803217),(1095,12147720276),(1096,106115221545129),(1097,16711950551),(1098,6789217067426034811013),(1099,55531511914501),(1100,563017030878896181),(1101,563007134804648013),(1102,1747456585514975276),(1103,15503704199),(1104,3136216737647807332357),(1105,125908041703600),(1106,15101255815),(1107,136905171460193),(1108,8486371573100229017768),(1109,123709823819969),(1110,15839535280),(1111,563000535318634528),(1112,123709958062240),(1113,123709958054048),(1114,138548599619708),(1115,5704802357),(1116,2150158270771006118239079124811820),(1117,47832312840211),(1118,69827377520690),(1119,6509740052),(1120,69827377668161),(1121,3557031958),(1122,6509994006),(1124,140202632265903),(1125,123709958095063),(1127,544991084745760809),(1128,69825498636355),(1129,140202833731774),(1130,9335065929424920166576),(1131,563003285440069692),(1132,56631157776391),(1133,14227628085),(1134,136904298913942),(1135,123153825849411),(1136,1148541614534819985),(1137,8389140542),(1138,544992186539229222),(1139,140202833797280),(1140,53329065574417),(1141,1013428677374501024),(1142,563003285440045109),(1143,544996034964398118),(1144,129757741613093),(1145,125907236135081),(1146,906210194384796718875747663942),(1147,752158319288533062),(1148,32947139744644019507281964),(1149,17114120342),(1150,544994935452770340),(1151,6510329941),(1152,4362256404),(1153,121504558719036),(1154,68725987065921),(1155,1035953266741813289),(1156,35735604461585),(1157,15839371440),(1158,468430988847120391),(1159,6308945939),(1160,1013430876934242449),(1161,5839044627),(1163,123709958095061),(1164,3099395315890183536646),(1165,139103723774005),(1166,9371972902526926135401),(1167,16711950505),(1168,3984965149813551570985),(1169,572024229798355023),(1170,2576128491667288936085707345477676),(1171,262463237744553761983627837444),(1172,8412679160296561352741),(1173,10804707348),(1174,32038674249289998237229062),(1175,8412724196295184293984),(1176,140202833797318),(1177,262474421489161483201370275844),(1178,17114652865),(1179,8389304373),(1180,122060287959187),(1181,139103590547632),(1183,454892702778335252),(1184,828759099802173573),(1185,9371756706103030153236),(1186,119687567288493311217205314),(1187,68725181481013),(1188,8302025743299115614368),(1189,3726656680787848798228),(1190,140202833805527),(1191,16711868600),(1192,53332018855968),(1193,12752191527),(1194,16711876801),(1195,4026966052),(1196,16711950529),(1197,110016861721360227189096492),(1198,3837377684775725506565),(1199,4464575992130506661895),(1200,2662693),(1201,15089936610131060293671),(1203,1842020080779714564),(1205,15089828501748025819153),(1206,127006345076886),(1207,8389402718),(1208,139103321989289),(1209,11544084630),(1210,14905541226988472623148),(1211,1319609671501783044),(1212,554003234286264358),(1213,468430992672546863),(1214,53332622876689),(1215,53332018733109),(1216,47831507435527),(1219,123616465476733269268643844),(1220,441403896880578610),(1223,572025878461669447),(1224,572025877991931983),(1225,1135026966690889852),(1229,3689691126247949647876),(1230,136904701190294),(1231,6174728277),(1232,12953395360),(1233,436899746557763616),(1234,105561505751093),(1235,262463237818372264576912883718),(1237,15101075637),(1241,454899300049428500),(1242,9371756706652786171986),(1243,981897982156111924),(1244,106115221520550),(1245,7121280983148990349448),(1246,563009333223759925),(1248,8412526037911579992116),(1249,14905446628856040955950),(1250,1135006070466060309),(1251,1008905279020638229),(1252,76170812890164860013027398),(1255,2751627281),(1256,2089055),(1260,74961813071869564577718292)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755963,get4 s2755963 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755963 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe6c07484f5111d 0xdc06540e985f2 0x100c1cd82f88953 0x188c01f86248a13) (w 0x155e20286f88a43 0x189404c80a308f9 0x11d423e456d89ba 0x15b61f186910ada)) (q (w 0x15b2074c40701d1 0x1424339860b0412 0x3a22b6c0ff0fc6 0x1d7a074c56d007e) (w 0xa7c0d885650cfe 0x43433d82670446 0x26404581eb03d2 0x19f432781e10226))) (q (q (w 0x15b626d860908ea 0x1f8a2c4c3e70e55 0x19e42b686810412 0x19cc26e87190b12) (w 0x1c8a2b6c0ff09b2 0x11d43ab458988ea 0x182408985d300a6 0x1c6c33a80bd0cf2)) (q (w 0x7142b684db0e2e 0x16262c48678838b 0xae445980e70db5 0x26402d85b30b06) (w 0x24fc265844b062e 0x26423a81130512 0x1a042c486a50812 0x19d430486790c46)))) (q (q (q (w 0x13d40e2820909b6 0x198202dc56d09ba 0x136402d41c58812 0x1c9c411405b92e2) (w 0x1892149c2070526 0x15b601f80a109ba 0x1a242c4c1d91275 0xd6c2c4458f88ea)) (q (w 0x15b406580530baa 0x16c01f89710c16 0x15b41df873c8b13 0x18944b885891252) (w 0x28c02d803f09ba 0xd6c2c785890d12 0x1a4406580530baa 0x15b44b8860b09a2))) (q (q (w 0x16c01f84dd0c4a 0x163e068873c8b13 0xfc2c784d91251 0x1374312856d12e2) (w 0x16e2c4805b007e 0x273a0b6c40902d9 0xa5c280456d8136 0x163e1cd88028b13)) (q (w 0x164e00b85870b9d 0xe6c2c945a18b1e 0x12542c488508b27 0xe6c2c983e90ffa) (w 0x16e02d80e902da 0x182c34884750d11 0x1fbc01f86fc81d3 0x16261ab89b682db))))) (q (q (q (q (w 0x22ca2eec40305f1 0x1b822fdc40d01fe 0xaba2c7c58f0f02 0x6d2330c0bf016e) (w 0x225c06280cb006e 0xc441e182fa8cc7 0x13ac03b83f50bfa 0x158c2ac857504ba)) (q (w 0x94155425d81f2 0x32c1bc8375006e 0xec23045fd818a 0xee06c80c90072) (w 0x21c206cc0070c79 0x9040f5468f87da 0x1bc608986a58132 0x114a37ac0ff1341))) (q (q (w 0x79c08584c70ea6 0x2402380c23503d6 0x136c33b47278132 0x14823a4c03f0e57) (w 0x1bcc1fe452189b6 0x1bce197871c87fb 0x2543a5c36506e9 0xd4e1f28352812b)) (q (w 0xdba3a9c78f06e9 0x25d21b7c45d065e 0x221422d47579082 0x161415c477788ba) (w 0xc6e18d84308ef7 0x23ea3c0c3e10861 0xd6c3e847d5817a 0x24c04f85288fa3)))) (q (q (q (w 0x1ff62c587768fe7 0x87c0b9826d04a1 0x1fec023880684a3 0x25ec43f47ff8402) (w 0x1d1c3f848098872 0x205e404871c8fe3 0x1f4a410c0ff0691 0x2d442947d38466)) (q (w 0x214e1f6896e816b 0x21fe0c481810521 0x1a92442c4e30d09 0xe843fc48898216) (w 0x158e2b1833c918f 0x159c057804b0379 0x67c2b085590a52 0xa3a025c291051a))) (q (q (w 0xcac1a241bd81d6 0x3ba1a2c42b084e 0x100c1c740ef8476 0x1c0422186ae8acf) (w 0x1c39682b303d6 0x110e11a80a10d92 0x5f60bf817d03d5 0x1c061e785970855)) (q (w 0x5a24cc4991215 0x26da2c3c58705aa 0x6bc0bc48cd87c2 0xd3e1a78588835f) (w 0x1dc22c4c40d0861 0x22c23b8c49d06b2 0x1484319887107da 0x188c1a9877106fa)))))) (q (q (q (q (q (w 0x14843008473000e 0x188c1d0862b06fa 0x18ac3008473000e 0xfb41d084348ee3) (w 0xdf4290863310e2 0x12dc24e80070c46 0x15da458c60108e6 0x120c2488779077e)) (q (w 0x3fc3b883591162 0xdf429086330c56 0xa7a2bbc9590c62 0x127441382550eb2) (w 0x13ac26084bf0906 0x7541be85210c66 0x6ba2bbc3590aee 0x87c26084bf032e))) (q (q (w 0x6be4818432832f 0x23322bbc0ff0aed 0xe5c2c4880306a6 0x209a3acc0ff0b13) (w 0x16bc3fb852712f6 0x13241b1823d062e 0x13e41bc88610486 0x26c1ee87530fce)) (q (w 0x8f6275862d0c3e 0x8f23b8c32f07f9 0x188c21d860108e6 0x18ac2bb86250eb2) (w 0x4e609c89590c62 0xea443887710dd5 0x130425c834f093a 0x88c27d8483090a)))) (q (q (q (w 0x13ac20f862d0c3e 0x172a11ec62b0c66 0x406073810110da 0x95436783ed1165) (w 0x188a080c101053e 0x18a411e81010eb2 0x15dc312805b0c66 0x18ac30084730272)) (q (w 0x1df2080c9590c62 0x8f614a82970532 0x7fc2b087f30901 0x4c40998135021e) (w 0x9ac029815502ae 0x1804239862d0c3e 0x162431182130c56 0x74443385cb047a))) (q (q (w 0x189408081b103b2 0x18c409c86290aee 0x253c318410192b2 0x1c52087c6310412) (w 0x43c31286310fc2 0x255431883a30c46 0x1f84311410f8c62 0x18944cf86228267)) (q (w 0x4e624e8870826b 0x18ca109c3d70f15 0xe0211ec03f0fc2 0x189214ac871101a) (w 0x8f631a823d0836 0x1be214bc09b0bf9 0x228a11ec635047a 0x97c0ff429986aa))))) (q (q (q (q (w 0x21041a08424869f 0x122c2d785b30ade 0x10ac07686268683 0x189c20f83bf067e) (w 0x30e061861c8903 0x1c2a240c3590901 0xd6408244fb81f2 0xde402482b3020b)) (q (w 0x3ac290809b0196 0x162402d861c8b13 0xb6432a89c08b13 0x1c5431887650a42) (w 0x10644db475989ea 0x14243134415882a 0x13643ac45098a42 0x9e01382a68eb3))) (q (q (w 0x23823b8c37306ea 0x1eb4216435b86b6 0x148431383590736 0x1df407883428efb) (w 0xa5a1a1c52105aa 0x18b426d862307a2 0xd0c29082d50efa 0xb541f6877d01e2)) (q (w 0x148416c862b093e 0xa5c2898634852f 0x1d6437583ed093a 0x18ac16484d90c52) (w 0x1c6214bc52105b2 0xb543be80f10f46 0x25f431140f18a42 0x3c420684db0c4e)))) (q (q (q (w 0x3c62e58521052e 0x3c41ae81d9097d 0x136431486eb093a 0xb6431587590592) (w 0x5bc29042978a42 0x5e413880808687 0x2542040c1c903a6 0x188c15a80f910fa)) (q (w 0x19942c383990752 0x187c24184950686 0x127c07880730c5a 0x144c31a82970c3a) (w 0xb543be86eb093a 0x1d6416484d90c52 0x12ec29082d90c56 0x4c4078835d0102))) (q (q (w 0x1bac24e843908c2 0x1d6416484d90c52 0x1ce29082d90c56 0x17c0eb881f02bd) (w 0x9c4098881c84e3 0x17c17682b30872 0xb2426c86290eb2 0x3c41ae82d90c56)) (q (w 0x9c629080730712 0xb6c0e481450101 0x9c4078852105b2 0x12f424a84148103) (w 0xb243ac86eb093a 0x18a429082d90c56 0x1cc078835d09b2 0x10343be40738102))))))) (q (q (q (q (q (q (w 0x206290862705fa 0xf9c31183bf0b11 0x2044db81c50c4e 0x1484313839b0a12) (w 0x1cc227871b11fe 0x128c28640738a42 0x10d424084308103 0x72605b81fa81e3)) (q (w 0x9c61b083ef0ee1 0xa5e272810f0ed9 0x26da141c3ed0505 0x189c20482b587ca) (w 0x1052141c3b90506 0xa0e0b782830e22 0x5ba16ac0fd085d 0x189c076842707da))) (q (q (w 0x96a1a1c3bf07ca 0x69c10a871d0472 0x15e4275850d10e2 0x214c1c742158b22) (w 0x1cc31943898c4e 0xe2638283890773 0x24ac1a183571291 0xa0c1c480ab011a)) (q (w 0xd0c45f86268687 0xa0c04683890156 0x314055838e8687 0x1054141808d01da) (w 0x10244db42838686 0x189c1a182f10806 0x5fc14742838506 0xa0e1cc828282ff)))) (q (q (q (w 0x205a1a1c96f0c65 0x95428b42d385a6 0xad61f082b48713 0x102616186610ae5) (w 0x10e4084803b124d 0x59e19481668213 0x62e10f818b0355 0xae20d5c0990c49)) (q (w 0x2644d94415804a 0xdd418a899a8863 0x136c327444f86ee 0xb7429844818cda) (w 0x142605e85728947 0x1436304803f0c15 0x188c31880070c49 0x1a0401f86908a27))) (q (q (w 0xc601883248a63 0xbba099c1330c65 0x3ba2bcc3e107ca 0xc4c38e40ef8376) (w 0xa4414684ff033e 0x17c2189c8af10be 0x1ad429145898132 0x81c44845f18db6)) (q (w 0x1b3c0d388708e0b 0xf841f28650834f 0xbc620682f08e33 0x1ca2132c26508f5) (w 0x3f43e8447b841e 0x1ca602d87f48e37 0xc220cbc18b032d 0x5cc131430988f2))))) (q (q (q (q (w 0x15f6048857c84c7 0x85201dc46f0075 0x215c189421586d6 0x42623781088627) (w 0xdae35b846f0d59 0x97c135870f0b8d 0x1d8212fc13f0c2a 0x97c13485c789c2)) (q (w 0xdc432389bc8e1f 0x1d521b8c2350566 0x81c0ae4125824a 0x1b2c221864d03aa) (w 0xfc337813f0c6a 0x49609284e109ca 0x110e41386c10f61 0xacc05588f312e5))) (q (q (w 0xb2409f872d0f62 0x127422189c50caa 0x195409f86670592 0x49601f84e1024a) (w 0x22b2221c24d0c95 0xc43ce46478926 0x14c2c440318922 0x76401f85e30ccf)) (q (w 0xfc31983590982 0xacc3e984528cdf 0x19bc32589c50e5a 0x138431981250c32) (w 0x101c1de466f807e 0x33c1b08375077e 0x12444c984e1138a 0x124c0bc82d7007e)))) (q (q (q (w 0x9a1dec72f0cde 0xf741b9837510ae 0x16a414a83f907f6 0x10ec1b083bd09d6) (w 0xa56158853e804f 0x211c00d8019002e 0x26d425384b686e7 0xafc2488031077e)) (q (w 0xd8427082d706e6 0xc6013812506b2 0x1b2c27089370c69 0xfc01380310dba) (w 0xc623986b6804f 0x49601f87290c95 0x2bc18a80251335 0xdd41bb80cb015a))) (q (q (w 0xd8404d80eb1202 0x1adc2398619024a 0x10ec003803f0fc2 0x9cc0fb4027804e) (w 0xdce11c888c857f 0xef624981cd1159 0x1cb406382b3049d 0xdaa127c7b10592)) (q (w 0x9c01f80070fc2 0x1ab423a86188923 0x9fc3f081248927 0x124e3f08492824b) (w 0x9c01f8007024a 0x1c01f8492824b 0xbac1274027804e 0xdb404d824d0266)))))) (q (q (q (q (q (w 0x1f84325813f007e 0x4942488359007e 0x7bc28b4027804e 0x13b41d584fc8267) (w 0x93e01f867883df 0x18f2175c2011371 0xeae324863b004e 0xc6e206831b1001)) (q (w 0x124601f84db0cf5 0x21c2249c32f131d 0x7fa196c32d0656 0x13c430c44b7817e) (w 0x101e203878089e3 0xb1a2d4c91f0c31 0xba18fc2e5063e 0x2f445a86930dbe))) (q (q (w 0x135434183590156 0x1cec2d4402f874a 0x135c4e289550c96 0x16a626a8683074a) (w 0x178c07e88491221 0x237434983610b52 0x1a0c26b89c5005e 0x38a017c3a509aa)) (q (w 0x3dc2f140e38156 0x41e02e81068b53 0x19be01780270d8d 0xf3429189451031) (w 0x2b40578049004a 0xacc06280cb06ea 0xd8433686bf0e5a 0x1a841be836d074e)))) (q (q (q (w 0xf0443a43a78cde 0x1b4421380410652 0x1afc1c083110852 0x19bc35083610cda) (w 0xc140644041813e 0x441b08967130e 0x24c02083f307de 0x19b435f83a7013e)) (q (w 0x3b433786a106c2 0x592008c66f0d42 0x1d8c35040418256 0x4438a83610cde) (w 0x24e20b85168023 0x1ce2095c46f0cc9 0x181c0654305827e 0xa0c3114329818a))) (q (q (w 0x145e11d8312874f 0x181e03983d70c65 0x19be243862f0f51 0x16fa360c3f5034d) (w 0x106c44545bf92c6 0xd4c14280f08da3 0xa1626a863081e3 0x10520e7c56f039d)) (q (w 0x220448c83290b0a 0xf3c1d343298d6a 0x18744608714874f 0x1d6c31a84e5021e) (w 0xa1627282850c46 0xb16162805d05d9 0xa1431383a70e29 0xfb41428627052e))))) (q (q (q (q (w 0x24e42f7416f82de 0x188c1e78134852f 0xa14313871509aa 0x1dbc30e413582de) (w 0xa143138715021e 0x274409a84e50dda 0x189407c81850c6a 0x189c09a86ed073e)) (q (w 0x1394087861d050a 0x21fc3d4410f8e2a 0x9741e18215026b 0x1dc36784270622) (w 0x13ac07c84210d82 0x13ac040416f87ea 0x1dc2c885bd07ea 0x13ac22a861f0c5a))) (q (q (w 0x22c31983d30786 0x18d407683f5084e 0x43c455838c8103 0xe1c055896d04aa) (w 0x18cc367849304aa 0xc9c15a83fb0116 0x43c31880270c46 0x46c18a844c830b)) (q (w 0x1524242801f09f2 0x157449280b30bde 0x95c12c81ff113e 0x10f430f862d04aa) (w 0x238c30e411b89d6 0x7fc26487c4842b 0x127428582550236 0x1dfc32a84690592)))) (q (q (q (w 0x13ac22a8629087a 0x18cc09f8147030a 0x188c26f861d0116 0x1bd40878631004e) (w 0x9c45586228237 0x61608786310c4e 0x3ac36d86b51055 0x180430f862d0476)) (q (w 0x61430e808b0c66 0xad208dc6270236 0x9c311811b05ae 0x20408786310c4e) (w 0x1a3c1ca40818c6a 0x2f403982d90c66 0x18d40408625093a 0x2060408625088e))) (q (q (w 0x4fc04080b311f5 0x20416e857e8237 0x1740e14185827e 0x46c0c285ef0246) (w 0x189208dc13f02ea 0xfb41c582c9070e 0x7fc05586f70e4a 0x20408d8273027e)) (q (w 0x20208dc081094e 0xfb440841238a7e 0x8a20c2c0af070e 0x17dc1ae84bb0906) (w 0x3bc3eb85cb0362 0x129c30f862d0a52 0x180404085210c66 0x254c0a941c38236)))))))) (q (q (q (q (q (q (q (w 0x6140e18051022a 0x84409182c91226 0x180423a827f0102 0x46c08786310c4a) (w 0x14449a861c80a3 0xfb428d40518102 0x137c31183610702 0x204253853f0592)) (q (w 0x14602886290c4a 0x20420d84010101 0x146040827b00a2 0x18b4013816f0c4d) (w 0x20608786310c3e 0x1c04457859f0ef1 0x3e41e7883b1246 0xb1414b411589d6))) (q (q (w 0x10341ac839b114a 0x20431281150c4e 0x11bc3b2861f0c5a 0x18cc31584730c02) (w 0x144087863100e6 0x104c1de85988103 0x1d3444388368237 0x17f4138809f0f86)) (q (w 0xf3c38088af0656 0x189c07c885b09f6 0x18cc04086350236 0x1d9423780730c02) (w 0x18ac30f862d08e6 0x206087863100a2 0x204289859d0c69 0xe3a08dc10f06da)))) (q (q (q (w 0xdb428981238736 0x189c2068627021e 0xdb40408513017a 0x248c1694153821e) (w 0x13ac08a86d30842 0x4561dc80f91076 0x20430f862d0bbe 0x46c028862b02a6)) (q (w 0x187c316811482df 0x54c04080510c56 0x8e43ab40818236 0x20414883b910b6) (w 0x3e408d861f0c5a 0xee2040c16f02a6 0x54c07c80810e02 0x604492869c8103))) (q (q (w 0x8543eb825704b2 0x13ac13f861f0c5a 0x1d0c3d483cb07be 0x1894028862b0476) (w 0x188c14185210c66 0x145c06141158102 0x1cc31980f90c3e 0x18941f783f304fe)) (q (w 0x20431186350da2 0x189c08a86070c4e 0x30c30384268187 0x10aa061c62701f2) (w 0xf5c11d811b8626 0x3c607380f082a7 0x8ec07883890519 0x188a078c6330742))))) (q (q (q (q (w 0x5be061808105e2 0x18d404080f10c45 0x5bc29080c3022a 0x30c08a86350826) (w 0xf4c00584248103 0x1e9404081928017 0x1cc1a140c38c0e 0x133c01d82aa81e3)) (q (w 0x225c3bb87f7042e 0xd042c5846f0872 0x13f40c4887d108a 0xfc41fb84eb0ef2) (w 0x8f43858597079e 0xa0c31180f101da 0x187c31680c30c4a 0x43c31880510c56))) (q (q (w 0x1cc31980810c3a 0x10602e804080e7 0x180404086f50c39 0x18c4028862b08e6) (w 0xad421940c3821e 0xdf428984130e26 0x187406180ff06b2 0x43c03986270102)) (q (w 0x30c2bb86348187 0x189c040861d00a2 0x120c19b40c380e6 0xf7427e84f90446) (w 0x144080820703aa 0x189c02d863309d6 0x188c040861d00e6 0x14606186250506)))) (q (q (q (w 0x18d406187ed0c49 0x189c040861d00a2 0x3cc0a9405180e6 0x2063c6805080e7) (w 0x142061c57b0d15 0xc543c140f18496 0xf7404d87528203 0x112418b8328821f)) (q (w 0xf4434141158896 0x5be26d824e82a7 0xba20c2c21d0cd1 0x138432041898812) (w 0x44341419380a2 0x1ef402841c38d26 0x11ec0d68190842b 0x87c0cb82e30e72))) (q (q (w 0x75427482a10546 0x2844164191841e 0xfd407b87b6835b 0x6b60d686750ba6) (w 0x1a14107c46510d1 0x83e0e3820e842f 0x28410785eb0d29 0x91c0e181ad042e)) (q (w 0x764130829d0446 0x64423f81c710ce 0x6b6274839f09aa 0x6b20bec17d10f5) (w 0x18320d6c2150412 0x1f2435086970de2 0x64410484d109a6 0x24aa0c8c215035a)))))) (q (q (q (q (q (w 0x38e0c880e30132 0x38c0c8c4d700a1 0x6b618b888681c7 0xefc27b85d106f5) (w 0x85e1f28710841f 0x198a10ec32b0855 0xf5c3a3421f9062 0x2272114c6e30482)) (q (w 0x1ea4089851d0632 0x1a944c08943021a 0x8e602880990482 0xc1211ec20100a1) (w 0x12cc25f424b840e 0x1abc04c830a849f 0x264028425d8c36 0x9c602985d284c3))) (q (q (w 0x1d02139c1d10931 0x182433c82838482 0xa160f08261004e 0x1e7214bc9370ce9) (w 0xa7614b82851112 0x4c02e824b075d 0xd6414e82c105fa 0x92e02d85fb0386)) (q (w 0x19d4305886d0ba9 0xa8e4d58050853b 0xf94455424b8496 0x5a125c24b0557) (w 0xad6134855711a6 0xf841bd802b0ff1 0x208416183a1002e 0xd2421f402b8742)))) (q (q (q (w 0x1cf2162c0ff086a 0x19d449482d38142 0xb161ac82c485af 0xb8e34a80270d09) (w 0x22b408380410935 0x10602d820703aa 0x14437181dd0471 0xa5c0138609020f)) (q (w 0x10407f87bd00a2 0x70c16282e3030a 0x17ec12582b50056 0xae02d80e3003e) (w 0x10624182b311e1 0x18243528111020d 0x70c14b80270c9e 0x14437a82e300b6))) (q (q (w 0x1bf2083c0ff0f7a 0x155c46987ef004e 0x1442083c10704d2 0x6400d82af0562) (w 0xe841a441118742 0x446083811101fe 0x41c08883e11155 0xac417241078056)) (q (w 0x44605f80b70cc2 0x2dc3f485670b0d 0x100c46540b78736 0x41e2fd81068473) (w 0x19ea10bc3a1042d 0xa5a125c68b004e 0x2cc17f4285850a 0x206c25942978172))))) (q (q (q (q (w 0x1cd4132853704e6 0x99617e820703aa 0x70c3fd828500a1 0x12f215ac29900b6) (w 0x6bc24183ed0272 0xa7c17182230f52 0x16c0e18359056a 0x4b43ce82848273)) (q (w 0x1ef4028813903a2 0x70c132826701fe 0x17ec155829700b6 0x142015c02b020e) (w 0x9043a94107906a 0x4e61808822825b 0x7aa0d7c57504b5 0x8fc3d4825b830e))) (q (q (w 0x1be407087fa84cb 0xa5e10082858be6 0x8bc3fb87fd1089 0x10ac3a185350486) (w 0x1a2c344843908de 0xfc41fa84eb0ca6 0x97c270883507ee 0xfd403680ed0402)) (q (w 0x1eec27080048487 0x1443d283f50486 0x70a121c3d70a06 0x90c41a82ab89c6) (w 0x20d4343424380a2 0x24bc12f870c856b 0x13842718677000e 0x75444a425f8402)))) (q (q (q (w 0x14412f82b4858b 0x6a2121c02b0486 0x6a614d87090dce 0x97e10082850d45) (w 0x16e42b884890ab1 0x11742308331094a 0x13f443084c309da 0x1b2c35c83d709fe)) (q (w 0xa5c36186710abe 0x9ac0cd88050276 0x97c10081310f1a 0x92417582490446) (w 0x804387891c8493 0x138448e426b89c2 0x9ae13585c70c2a 0x138400282c50c35))) (q (q (w 0x99c42680b51016 0x221413580070d2a 0xac124825f0402 0x1ffc0d48806816b) (w 0x90c12480b504d2 0x137402882010056 0x161c1ca40b580a2 0x7844e3873c8403)) (q (w 0x92608982d28487 0x271c12183bf0145 0x1a5c08984db0cee 0x1a2a121c1e10c1a) (w 0x1d24343425f8922 0x23a418b86a884d7 0x17543ae890d02e2 0xa1630586891252))))))) (q (q (q (q (q (q (w 0x44c07b857d0229 0x13c424085d30872 0xa1426d803f02de 0x14bc27a825f04d6) (w 0x2c605880c6822b 0xae420a8003013a 0x16bc2d9853d0b06 0xc5c069862f091a)) (q (w 0x44c3ae890d02e2 0xe30486790872 0x44c05183bf05a5 0x31e05088e90bb2) (w 0x3dc142c3d1043d 0x284063860f0b92 0x1b429784f50006 0xd9441788c48007))) (q (q (w 0x1cf41bc83750052 0x12541908325077e 0x80214bc8b706aa 0x19414b80190832) (w 0x33c0a28013006a 0xdf40ba8221069e 0xc8c0334065817a 0x42c0a281990026)) (q (w 0x14041df873d03fe 0x1944338179092e 0x26c0fa80bd1052 0x14bc41481150486) (w 0x19ea032c1f509b2 0x90c26d80650006 0xac414811506fa 0x99c0fa852f016a)))) (q (q (q (w 0x374110400389b2 0x1f8c14d886703f2 0x3a4063867480cb 0x12d4223826b0c16) (w 0x19e0f0808b03b2 0x3a434489210ce9 0x37c1ca40cf8c16 0x33c16c846b03e6)) (q (w 0x136c2418067053e 0x22c26c81f50a02 0x174a033c06503c2 0x1c1c1ba40cf8b12) (w 0x1abc48e875e81bb 0x33c04d80dd0c36 0xc840d882e70092 0x37c1f5829f06aa))) (q (q (w 0x7cc1ca83ed1052 0x111c235849d0262 0x7d426c82d909b6 0x1961dd83bf00ca) (w 0xefc03284db05ad 0x7d426c822100ce 0xa72032c1e10116 0x1e9c1dd80e5017a)) (q (w 0x128c03880e707d6 0x140426084db06ba 0x5e40e5849704e6 0x22c032886700aa) (w 0x38c00181f503c2 0xe13380b50056 0x182c34481ab0511 0x92433b406583c2))))) (q (q (q (q (w 0x9c2033c60d0d2e 0x87c3074071818e 0x1c606580710c12 0x1b426d826100ce) (w 0xefc07d811506fa 0x39c05a81e10056 0x5dc02a872f0a5e 0x136413381f50006)) (q (w 0x136c130807080cf 0x109c1fa806d1052 0x120c12e80e703c2 0x1cbc29780670a02) (w 0xc26c817700aa 0x1c605a826703ea 0xf14014845f039d 0x10e433283d107aa))) (q (q (w 0x1814308860f11fa 0x1b92063c52f0c26 0x1c4063872307a2 0x1cbc29780e7016a) (w 0x7d4001817700aa 0x140424184d904ce 0x7d401584ad00ce 0x99c001872f016a)) (q (w 0x19c280848309b2 0x32c01b89a68007 0x183c07680991186 0x15632d86a70d2e) (w 0x45a033c11312ad 0x3b404c803b0ad2 0x184c30286110872 0x19c306407180ce)))) (q (q (q (w 0x88c297805500e2 0x19202ac8230336 0x12e4236848305b2 0x15425581410116) (w 0x15641181c703c2 0x152032c16f0d11 0x15605a80030056 0x152033c6670ba9)) (q (w 0xc1c0b6405589b2 0xa6426d88330166 0x12c4131894100b2 0x19cc149813b1376) (w 0x91c0e38055040e 0x2d40f080031046 0x1562ac81ae8007 0x14a424789c30da9))) (q (q (w 0x22e0f9839080e3 0x2262063c2350f95 0xbc35040cf898e 0x37e01f868681bb) (w 0x1c84185808d041d 0x33c0f340e58226 0x17e41df87f0819f 0x16002805081d3)) (q (w 0x42e26984310d2d 0x42e08580e30c7d 0x175c0f089c71211 0x4fc26a84230cee) (w 0x18344ce80ab0416 0x75417041158216 0x82c08a863f09d2 0x42e0c8810b0c1a)))))) (q (q (q (q (q (w 0x456232891f0c35 0x182208bc7c90215 0x79c0f581130fb6 0x506028823504c2) (w 0x18ec30182410f99 0xbc26a80510282 0x8d43ec414189a2 0x134c0a086790c82)) (q (w 0x1344017805109aa 0x1a143e7864c8283 0x11940a081150d5e 0x135426984d1005e) (w 0x82408584d700a2 0x3a2017c1170416 0x179c33a410b846a 0x17ac31e41158d0a))) (q (q (w 0x45408bc8ed0142 0x119426b805101c6 0x70c01788a7093a 0x253c08ac4d109aa) (w 0xbc292808a8283 0x4540a084e70bfe 0x22e26a8674805f 0x1c0a08ac8ed0009)) (q (w 0x1f0435141118222 0x37e06f86768283 0x180c0b7c23b0c31 0x5de11d863c82eb) (w 0x1f403d818d00d1 0x18ec01f863c80d3 0x1f6076828480f7 0x1420bcc40d0d11)))) (q (q (q (w 0x8bc3fb418d89ba 0xd4c1a482ee8333 0x66e13f884b080e 0x6ae41f84db0a19) (w 0x6ae0d583d70c31 0x186c0d580ed0f5d 0x10dc20785788357 0x182a0d7c3a1086a)) (q (w 0x6bc304802711ce 0x6ac306884b06b2 0x38c30b827f0c36 0x18241d0819a8357) (w 0x38c30b860b024a 0x268c2fe41258bf6 0x184c04d879907a2 0x71e114860c835f))) (q (q (w 0x38c30b80b5024a 0x4940018618824b 0x38c30b81ab0a06 0x1824003860a824b) (w 0x73e3dd80508397 0x5d209ac13512e9 0xd5c39841f389ea 0x80620d859883eb)) (q (w 0x1e82104c3d70f41 0x22e40f3420f846a 0xa34148819f0462 0x8be1e184268443) (w 0x19f2121c27b0125 0x8c2123c6bf09b6 0x142118c0eb0132 0x81402841218242))))) (q (q (q (q (w 0x7b60f68050840b 0x142054c1e10151 0x1384028424989c6 0x836106805084bb) (w 0x142093c12700a1 0x4a402842038406 0x8460f082108253 0x142097c1e1025d)) (q (w 0x78412942618ff6 0x94e447805083c3 0x142131c8a900a1 0x91402840c18182) (w 0x9c63ff8050848b 0x142142c2ab00a1 0x8c3ca40518352 0x22840f541a9804a))) (q (q (w 0xecc1fe40a7814e 0xa5e264845c8527 0x245a047c08f02b5 0x9043d042998826) (w 0xfa42c3429d8132 0x1c6c2e942ab87c6 0xad63a180ef077e 0x116215cc7850cf1)) (q (w 0xb5e3a482c580b6 0x1a0c35082f10d25 0xb84162872a85c3 0xb8601586a0858b) (w 0xb1616282d70c96 0x48a008c03f0021 0x1a8405e81c3081a 0xa091c36d0386)))) (q (q (q (w 0xb5e16281230a06 0x1ec31f840d05e9 0xb141b6812305ae 0x974002412384b2) (w 0xf941f08580858b 0x16d4120848c85af 0x1d7c27780390a56 0x18bc0ee865302ae)) (q (w 0x132c225831703d6 0xa2423a8113127e 0x75439b40398c16 0x1de03b871c82af) (w 0x83c11a837111ad 0x13643494289879e 0x8a4349417782ee 0xba2175c4d905d3))) (q (q (w 0x52c01c42e99046 0x1a2440a80990196 0xba414f80e705d6 0x129c345826308e6) (w 0x14543058269093a 0x19c131403984d2 0x9a401c86e703b2 0xac13e860b0d0e)) (q (w 0x1c1417440398c7a 0x1a1c01c81570182 0x1a4201cc63d0056 0xe631e803901c6) (w 0x822033c0ff0489 0x1e425f40c18482 0x136c2d44079886a 0x55e3e384528297))))))))) (q (q (q (q (q (q (q (q (w 0x1e7c188876b0851 0x243c07688390196 0x8d406741d987ea 0x52433f81e8819f) (w 0x1a740c087d68293 0x13f43d483190c0a 0x4427841e989d6 0x7a2122c8e30413)) (q (w 0x3ac01084fd0762 0x82427584f502de 0x183c21e89750a52 0x115c48781cb09be) (w 0xdf430286130a0e 0x914166820909d6 0x1ea443f85628397 0x184c0b780eb09fa))) (q (q (w 0x96427584f50c0a 0x21c41fd816f84ae 0x7cc0f442458412 0x141c0e5838106ce) (w 0x238c104827f048a 0x4d414641cb8412 0xd4407e88ea826b 0x72c0b7877e83d3)) (q (w 0x186a0b7c20909d6 0xdcc12a816f11a6 0xc9c092860311c6 0x1724178860b0412) (w 0x334010416f83d2 0x15140dc84210096 0x172404781350522 0x184c1d4807f01fa)))) (q (q (q (w 0x136c0ba82090c0a 0x66c30182f10c16 0x13340f382488043 0x4d41e585911322) (w 0x85c04684eb09fa 0x184c01082ef061a 0x5d40b782090c0a 0x180c178860b09b6)) (q (w 0x17d2010c3590336 0x186a010c0210336 0x5bc2bc80210532 0x12e0e380218742) (w 0xf0c0c0842100ed 0x3e4145829107a6 0x13ac11a87431132 0x140c0e7896e80ef))) (q (q (w 0x12c010860d0356 0x1cc19589048097 0xf5c27e84ed0856 0x180c07c817500ff) (w 0x8430686050096 0x99c414402189ea 0x8426d86188097 0x23e1f389168043)) (q (w 0x8601084d50c2d 0x1972021c0431259 0x49430140cd844a 0x18240ba810e826b) (w 0x9720b7c6190042 0x5fc14641758512 0x218c0ce897882ff 0x6bc1e8821c8303))))) (q (q (q (q (w 0x420cdc0210c12 0x84304819d8fc2 0x6be25088268357 0x182407c819b0f45) (w 0xc3c2fe419b8042 0x103439841b986f2 0x1b840b785dd05de 0x26c07580c50156)) (q (w 0x182c1cd80210c12 0x49430183590356 0x840cd860c8043 0xac3484021826a) (w 0x4d6295877a824b 0xcca038c79700e1 0x5be196849f07f6 0x54a0cdc3cf0f11))) (q (q (w 0xe434a415387ae 0x5960b280208357 0x820e3c1d50041 0x58401041298252) (w 0x72e19a830882c3 0xa34118819f0c41 0x32c0628291006e 0x175a0e7c0990466)) (q (w 0x40409541d581f2 0x3e40e7412b890a 0x7ce32c802083d3 0x72104c4db0b6d) (w 0x169410f80f701aa 0x16b405084d90b56 0x16c206ac5b70412 0x88c10f80d501f2)))) (q (q (q (w 0x13642d585a5026e 0x16dc10485ad0142 0x25fc2d840d58b8a 0x19ac2d685030006) (w 0x3de2db820909a2 0x5b407b85930b89 0x270c11040f78412 0xc1c07b42178b22)) (q (w 0x3de2db830305fe 0x16ec158893101a9 0xbfc183816d01ee 0x35610485b70606) (w 0x3e422f8809042d 0x28c01081c10b62 0x3541df83cd0782 0x170c2e2843908de))) (q (q (w 0x3dc2dd85411262 0x13442d5866b0142 0xac415285a509b2 0xbfc2db830702da) (w 0x35610485ad0606 0x91a07bc0110901 0x3d40ea416d8022 0x7061d0835281eb)) (q (w 0x420eac26d0671 0x11dc47c420990b6 0x87617888d4842f 0x23d20c0c1a10301) (w 0x13ac145421f88de 0x1e61af80788443 0x6a20b7c2cb02dd 0x10e401d409f813e)))))) (q (q (q (q (q (w 0x39607280e88077 0x82074c1cd0041 0x82c01041218242 0x73610380208353) (w 0x82103c20d0041 0x17c01041d783ae 0x16602c802080bf 0x82093c1270041)) (q (w 0x4ec01042038406 0x4fe09f80208277 0x8202ec05d0041 0x4f4010415982b2) (w 0x5760ae8020827b 0x820b1c1630041 0x51c0a2402182be 0x51e0a38210828b))) (q (q (w 0x63203ec09b00f9 0x24dc06ac5b701aa 0x82e0e3816282bf 0x109c1f983ef00e5) (w 0x3541eb82a501f2 0xa542dd40738b8a 0x57c26a85ac841b 0x4fc0e681fc8423)) (q (w 0x8a406a422584ce 0x9041df87a08463 0xabc054837b0132 0x16b411885c5072e) (w 0x16ea0afc0d502be 0x35412087430826 0xabc054837b077e 0x1d0c37c85ba848b)))) (q (q (q (w 0x2a41bd8241077e 0x91615780d5048a 0xdec04c83bf041d 0x16c415780d50152) (w 0x73415040a9848a 0xe840544245838e 0x91e13280548153 0x2a605482310b89)) (q (w 0x23b42e281a90f91 0x16b406a80e30b62 0x1f042e242318152 0x16b40af85c1004e) (w 0xcec03c42578152 0xe94176804505ca 0x1cec2e2801d06b2 0x8c407185b111da))) (q (q (w 0x28412b866b005e 0x3540af80a90b5a 0x19ac0c8801d855e 0xbc440985ac808b) (w 0x124157810480f3 0x3ac2d8407980f2 0x41a03cc0790bf6 0x7bc08d40a9803a)) (q (w 0x41611d842b0656 0x3541eb82a5084e 0x1e42e285b101f2 0x7412e40798152) (w 0x170c156820c8153 0x171405485ab08de 0x17040228007004e 0xe8428840a980f2))))) (q (q (q (q (w 0x2d42d882b100e6 0x1704022801d055e 0x7605485ad00f2 0x10aa022c8ef0d59) (w 0xcfc1ac86a102a6 0xb9c22884c080e7 0xd6407a80728153 0x73432580a906ba)) (q (w 0x1ce26f802102c6 0x1cc0748277096d 0x1adc0e1847300b2 0x80a039c46b09be) (w 0x3560e680a98886 0x11d409f82dd08d5 0xc208dc6ad06d6 0x70a018c13d0286))) (q (q (w 0x46c26f807305b6 0x72403c40318062 0x32a039c02d02b2 0x80c35080a10b52) (w 0x1e43ce81c9016e 0x12402e805f00e6 0x1ce26f81c30d06 0x13ca03cc1cd0415)) (q (w 0x1e422140b7899a 0x80c09481608237 0x1adc23980730236 0x1ce26f81c30bfe) (w 0x4bc10188b503f5 0x1afc33681e88237 0x1a8200fc64b003e 0xb0c03c801f118e)))) (q (q (q (w 0x32200fc02d024e 0x12402f80ab0296 0xac03c81fb0d42 0x46c0908443039a) (w 0x1cc3568475003e 0x11d406a815c803f 0xb600f80730d5a 0x62c044844303d9)) (q (w 0x71c05481f703f6 0x58412682028113 0x192c04485b700ba 0x11d400f802d038e) (w 0x70a00fc0730d5a 0x1cc1b5801f0bfe 0x8cc3f281ce803f 0xc400f402d8132))) (q (q (w 0xc6075802c803f 0x14a2039c66d0d7e 0x192a044c7f30e96 0xa6a054c0e309a2) (w 0x127c37540d5840e 0x4fc0e688068237 0x4be1ce81c4824f 0x97a0a1c40d0ce9)) (q (w 0x4d20a5c37d1236 0x42a09ac4750aca 0xb640c4415988ea 0x57e09f816282bb) (w 0x19720b0c4750ebd 0xcbc1c14163845a 0x9640d74189870a 0x21c44bd86f28317))))))) (q (q (q (q (q (q (w 0x10e43fb850b0dd6 0xfd446c41af89d6 0x7a626f870c839f 0x7320f7c223128d) (w 0x9a40f581f9056e 0x7bc33b8099040f 0x1a8405a80bd0446 0x71c13780d483df)) (q (w 0x9c402881f68417 0x512028c269047a 0x74415f8553008e 0x9a414d81d5038e) (w 0x5140b98200808f 0x1af44614145926a 0x14402381cd028a 0x8020a2c269126a))) (q (q (w 0x5ce073829f03a2 0x81c08980b70ced 0x90404c86e30d4a 0x51401a80bf0f2e) (w 0x14402381cd02e6 0x24d435081ef04d2 0x11e0c686a0806b 0xd5428081971079)) (q (w 0x4dc1df837f092a 0x136c33b8233014a 0x14631f86a104d6 0x24fa052c34b10d5) (w 0x231205bc27903b6 0xf8c2c94145812e 0x16c31d417387d2 0x1bac2df821e832f)))) (q (q (q (w 0x101421941d191ca 0x5c00e41d587c2 0x168200bc01b0032 0xe5c07f831b080e) (w 0x101c20880168033 0x10d420780168037 0xe840e0835903aa 0xd4c00d84348383)) (q (w 0x63c0ca81648037 0x4f405f81fa831f 0x36431d40bf8406 0x4f6101885c81b3) (w 0xde20eac3ad1311 0x284169819b0082 0x7d400b4041879e 0x234c04980168337))) (q (q (w 0x5160e6814483df 0x1262100c67704ce 0x258408e420781d2 0xf640c384450576) (w 0x33c05381eb0e66 0x61e05082350ed2 0x193c33e80f90059 0x70a016c6770c76)) (q (w 0x61c350420d88fa 0x1d6c2ce897f04d6 0x1ed402081c2830f 0xeac06c807b0c7e) (w 0xb42ce84e5030e 0x7bc1038598805b 0xb6016841304f6 0x4f2020c23b021d))))) (q (q (q (q (w 0x6340e1407b805a 0x61e1df871a827b 0x1ec06c80410279 0x1e3c2f4413d805a) (w 0xacc0ab41ef879e 0x11bc34441578f22 0x81e01f825f09b2 0x54c432810510b5)) (q (w 0x70c075825d0e1a 0x1ec09e802d040e 0x41412e87b4820b 0x55a082c13d005a) (w 0x4a40e1817707ba 0x92c2378689040e 0x4f403d8105004e 0xc5c439407b805a))) (q (q (w 0x193c47e82b910fe 0x205424e8514820b 0x80c13d81f70262 0x19ec12e867908de) (w 0x312016c02d00f6 0xa8407380a1012e 0xb40e38269039a 0x4a6114868280f7)) (q (w 0xb403d802b0401 0xc7420b801680f7 0x20412884af1192 0x82c040c0f10206) (w 0xb6016807b038e 0xb6016813f0a9d 0x241a03dc1130359 0x1ada078c02d0af6)))) (q (q (q (w 0x30c081c4d90a82 0x1b340a380968187 0x954272805101f2 0x222028c02d04fe) (w 0x60c08f854b07a2 0x4c40aa8151009a 0x13640e1866d0faa 0x3e4407843b02d6)) (q (w 0x25e0168011000a 0x1404b84730185 0x9540168051008e 0x40c07840478022) (w 0x168a028c02d08e6 0x440238039107e 0x25e49b80478a06 0x30e23a825d0d2d))) (q (q (w 0xb2078c7d7008d 0x25e04b837d058a 0x11d43e080b50325 0xb404b8039000e) (w 0xd4343409781e2 0x24d434c8473000e 0x13d407880970c7e 0x235a01ac02d008e)) (q (w 0xd2023c3cf12b6 0xac32540358eb6 0x1fac2bd824a812f 0x6f2078c02d08e6) (w 0x177c3434103806a 0x1c01a859d0072 0xed417c819a806b 0x1fac01c411f8816)))))) (q (q (q (q (q (w 0x9ec01a8103000e 0x2d449b8050806b 0x11cc2a0864304d2 0x1f0405a4051805a) (w 0xb423986990c86 0xe209ec0510072 0x14609e805108ce 0x3c2081c0350206)) (q (w 0xd6081803504f6 0x11c14387010689 0x1584293859b0b5e 0x632023c3cf10be) (w 0x1c01c81c312fe 0x11c21d811481e3 0x6ec0d981b701e2 0x1b42ce80390d0e))) (q (q (w 0xe601a802d000e 0xd7449d80470d6d 0x6ec0d981b70bb6 0x241c09e86990d62) (w 0xb401c847308ea 0x11a078c0350362 0xf3c01e81bb0366 0x11d42a0820c807b)) (q (w 0xe40788011005a 0xf2081c175008f 0xe423a81030d4e 0x144023802d006a) (w 0x31c008403d8072 0x150431f86870186 0xe40a7803d126a 0x1d6c01a802d01e2)))) (q (q (q (w 0x140c42c886e806b 0x78c0ea4039806a 0x44c05180d3020a 0x136433c895f0872) (w 0x10a418883bf02ce 0xd4341802d084e 0x1a0c0c683ed01e6 0xfb448280350cf6)) (q (w 0xd433a867710de 0xe63ad87ab0072 0xe423987ab0cf5 0x174a01cc035005a) (w 0x1d41db809911d2 0xb401c863b0252 0x384130402d806a 0x19dc01686f9042a))) (q (q (w 0xb601a80390c76 0xb401ec02b0c75 0x1fa016c0350072 0x1a8201ac0f30476) (w 0x1b440164039918a 0x14609d8822808f 0x1c5a03ac163048d 0xf5c363407f87a2)) (q (w 0x13540a940a380fe 0xe3a03fc07f0146 0x10b2051c4e903e2 0x8e400b83570286) (w 0x19dc1ce837d025e 0x134406e40c789aa 0x1fc1df80c707ba 0xf741788680818f))))) (q (q (q (q (w 0x34e063807f0d3e 0x31c03f839b0d3d 0x17740e2801681e3 0x34c36340f383ea) (w 0x1a7c20680f101e6 0x1fe1df80c700fe 0x7340fe80510535 0x31e0e6883280a3)) (q (w 0x34e116823f0ab9 0x136c44187b90d8d 0x3c632480f9017a 0x1fc07881370d01) (w 0x1a7c04c86490466 0x30436340c7818e 0x30634f809909b6 0x28426c894b0d55))) (q (q (w 0x31c49b86c700fe 0x4e2060c0c10d02 0x5a025c04b01f6 0x31e1cd86e10ace) (w 0x1740b280330ff1 0x643244033803a 0x1fc09640198182 0x304324805b0d8e)) (q (w 0x6600c86810142 0x177442885870439 0xaac18f40f18736 0x136420680fb9196) (w 0x40e1cd82f106b2 0x1d1436341058182 0x6603f8019020a 0xe6c00c894d0d91)))) (q (q (q (w 0xf9400b40198182 0x19ec47686b68183 0x193439f80a8820b 0x18fa054c01901c6) (w 0x6407180a91126 0x161c02480a48153 0x24e41c980cb0422 0x2ac1f687750176)) (q (w 0x1a0c05080c5084e 0x29626880f9073e 0x29447687450d09 0x1da433b40a589aa) (w 0x29406e84d51126 0x64268807f0152 0xe7c20d80a280ff 0xb5200cc01900fe))) (q (q (w 0x69c02a407f8436 0x142051c3f90d9e 0x6743484051838e 0xd641d0801a814b) (w 0x4ec02e80788037 0x99c02888230012 0x38413a40098c92 0x24c32882731036)) (q (w 0xf5c3d986c90e26 0xa6c00486c703c2 0x99c00c8691048a 0x3b432481cd038e) (w 0x1463e086808013 0x12e1ae87930095 0x1b1c02587870bc1 0x192437880ed0132)))))))) (q (q (q (q (q (q (q (w 0x14426f86ab0012 0x1c62004c0190d22 0x12e45583a10692 0x12c34080190149) (w 0x1924004869f0dde 0x16541ef80da8013 0x12e11a83f907f6 0x12a028c08f0a61)) (q (w 0x259c29182fb00c2 0x32c1fd83f9009e 0x12e05680af0132 0x1fc034806f0e31) (w 0xb0c02585e101fa 0x1a041d087f9057a 0x1241ac89371202 0x1a7c02886c70196))) (q (q (w 0x19a435d83ed07ea 0x1a4400480eb0132 0x2744364404b8032 0x4cc010404b8096) (w 0x3a44568195031e 0x191c4ec40218b32 0x8402985e103a6 0x8cc2cc87730092)) (q (w 0xdda010c0990012 0x147c0628967004a 0xf6417d83610142 0x136c29840258ed2) (w 0x1b1a028c019009f 0x240258051120a 0x137c02b86aa8097 0xa3412c89370d02)))) (q (q (q (w 0x1b1c35d86690d92 0x26406280af00a2 0x1a44004823301d6 0x104c01040518032) (w 0x1a7c00480eb00a2 0x24cc1c340098096 0x12e26886928043 0x14602e80590039)) (q (w 0x1a62029c1410d09 0x2cc00e4057820a 0x7637f80b90dfe 0x16600c808b0011) (w 0x16400c89370095 0x135431d404b8012 0x4202cc00901c6 0x164030c04b0fbe))) (q (q (w 0x274048802080b3 0x9540fc80ab018a 0xfd42f6822f0db2 0xb9a010c0f90cfa) (w 0x17400b82df0582 0x741a585190026 0x6a4017824304f6 0x19dc01086850027)) (q (w 0x1354341867b074a 0x640d484e909a2 0x164004804b005e 0x1a6c3a78024803b) (w 0xdb401780570cae 0x244768361007e 0x4402c8769078e 0x6a43e4804b003a))))) (q (q (q (q (w 0x4c35140218012 0x4447680190027 0x2402c804b003a 0x240d487c90042) (w 0xc041a6824e8043 0x3d41ae805f03ae 0x140c3e480e7005e 0x16401080090352)) (q (w 0x843e480128043 0x7400888ed0352 0x164004804b0032 0x7626f86ae8027) (w 0x22010c2210c71 0x45c008402589aa 0x12c01280190c76 0x1c202bc00901c6))) (q (q (w 0x1ad445d864f0cfa 0x15c07c80250412 0x15e025801307ea 0xfe01f819701bd) (w 0x28426982830c81 0x2400980e30c76 0x12c02b803f0386 0x1c201fc0250032)) (q (w 0x1c9c05680af01d6 0x19f4025803f0026 0x4202bc0250c9e 0xfc02580571182) (w 0xbc26a867a807f 0x11c408586ca805f 0x1a1400e83a309a2 0x2401f802f0026)))) (q (q (q (w 0x1d9c260400980b2 0x5c1aa84950466 0x16407c8243083a 0x8a40e140098012) (w 0x2601280190012 0x94342875b0ced 0x26030803f0012 0x1ada009c0bd0449)) (q (w 0x16c31e401784be 0x7619782928033 0x7aa012c1970d05 0x1172017c6d70d8a) (w 0x1a4a01fc45b0086 0x6940f340198032 0x1b3c0e588268087 0x11c349404b80aa))) (q (q (w 0x7cc00b40558d96 0x121c3d4405786fa 0x236c0184059847e 0x9940b1804a80bb) (w 0x1a6409f81f680bf 0x18613381cd0d82 0x1a623c85e70d35 0x1be13f89a50061)) (q (w 0x1bc32f813f0499 0x1934023863c80df 0x1e649b868480e3 0x1fe34380470d45) (w 0xf9c079408b8452 0x1b4018408f872e 0x194c178864e8123 0x29632b88b70127)))))) (q (q (q (q (q (w 0x10a054c7490d41 0x582021c23f04b6 0x13ac00488630346 0x401180b0815f) (w 0x7ac0f3811d03ba 0x8ac0f340018132 0x12a4461402383b6 0x12a406240b18132)) (q (w 0x6600c86868167 0x1a8a05cc0250ced 0x15400c804700b6 0xb641cd85ce80b7) (w 0x1adc00186428177 0x37e004850301b7 0x1424070c0030c79 0x3d606f80090a06))) (q (q (w 0x3d433a80130c75 0x2ac46240f581be 0x3d434986830ae6 0xa42aa40df81be) (w 0x2c439e842b012a 0x3b403e83d10f32 0x2c606f80298142 0x37e32185fb0d31)) (q (w 0x4e05d80130c7d 0x140c058801901b6 0xa434240b18012 0x1c4023805b09b6) (w 0x2405881ab00aa 0x2c620688b28053 0xa603680310051 0x22dc028815d0c9d)))) (q (q (q (w 0x61432982d90fd2 0xa400484e50cbe 0x146001863a8053 0xf4404f8095105d) (w 0x3b446280cb006e 0x11c00140f58132 0x3d402840f98012 0xddc1ed8976820b)) (q (w 0x15f40438095023a 0x32c01b809f105e 0x2a2085c0a1018a 0xc40048057012e) (w 0x192a02bc0f702da 0x5c02b86cb024e 0xc4014814b06fa 0xa6014816d01ee))) (q (q (w 0xc4004804701b5 0x15e1be806d0cbe 0x236c023837d0209 0x7d416340978012) (w 0x10341cd84d906b2 0x142404b80f90c7e 0x195c018409785b2 0x17626d805c81b7)) (q (w 0xdf40368057012e 0x25e001864080af 0x15cc17880ab0071 0x1a0c33680f48073) (w 0x24170837d0072 0xc402b864b0d6e 0xe602b866d0d7e 0x246c02bc50301c1))))) (q (q (q (q (w 0xc40048039002e 0x5c48d868d0ca6 0x136c01640e18072 0x384004891b0d2a) (w 0x5f2070c039002e 0x5840ed879b033e 0x13143568131127e 0x70c35f88e909be)) (q (w 0x26434983f50012 0x38401c80170052 0xa401580a88053 0xe407086930c96) (w 0x1afc33680310012 0x24d400b402981c2 0x192c01486cb0072 0x1ba40e0401781c2))) (q (q (w 0x1afc01880168053 0x18da00bc0e10cda 0x11c08240398006 0x2a600484db11b6) (w 0x22070c4df0d11 0x2a40d580a900ae 0x136c016805080af 0x14600480570022)) (q (w 0x17402bc16d00d9 0x15c018405180a2 0x48c00e850e80bb 0x42c40a86eb125a) (w 0xf241ed81830fee 0x7742be809503ce 0x2cc4618023105e 0x2405080cb013e)))) (q (q (q (w 0xc058863e803b 0x140c00e809f81ce 0x2426d80b906fa 0x11bc26c8096803b) (w 0x1b4281801d0012 0x136c012401d86fa 0x661358019004e 0x136c00e88b70171)) (q (w 0x18fa00ec0090032 0x2428182f10006 0xa9c1b784628007 0xddc1e483db0fee) (w 0x1172012c087012a 0x14a426485610942 0x1e5c0a48025089e 0x43446180cb0166))) (q (q (w 0x2423980a10046 0x2e402b8503013e 0x2400e80190006 0x19fc0848160804b) (w 0x252c49f857d01a2 0x94089843912ba 0x15c050810d0046 0x11cc00c80030172)) (q (w 0x140c01c8009003a 0x16c03840038012 0x2400c837d0006 0x21dc24f82ce8007) (w 0x15442b0858d007e 0x17400140198ab2 0x19da001c01700a2 0x3dc052401d83d2))))))) (q (q (q (w 0x7ea001c0510006 0x2ac1c882c911ee 0x1ab421c81cd118a 0x115432584df06d6) (w 0x1a0c1cc8009002e 0x60405b40258006 0x5c418b81351102 0x44c3ae890d0afa)) (q (w 0x9423984df0d5a 0x2400b866d00e6 0x762012c0030d06 0x73c35f866d0132) (w 0x5c00180250d26 0x9415680f4804b 0x22012c0030cda 0x19b4018864b05c2))) (q (q (w 0x9600180250d7e 0x192c365827b0289 0xc0398003004a 0x24014802c8073) (w 0xe401880298d42 0x9436586bf0cda 0x6840b040398006 0x137c022855d0d5a)) (q (w 0x2b43cb87510be2 0x43446280ed0046 0xb400486bf0cda 0xe436580990012) (w 0x240128055002e 0x178006 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,723041006976861454567500775464),(1,16979558453),(2,1026874047126208553),(3,66527433515093),(4,983093),(5,563017030140936269),(8,8322211925),(9,1040449717865545768),(11,8322293813),(12,172881056776406533624432470219193250545670),(13,15101239456),(14,8486511146750425432148),(15,1134998373884960873),(16,172884213733369724469429574436891945762822),(18,8523841589),(19,123703179010133),(20,9408974452874132586549),(21,15101075577),(22,17114497145),(23,17614299395578443004388766032326721540),(24,58278545989685),(25,68010047175521831861927976),(26,68725986836545),(29,544992186538917895),(30,1013426472511766592),(32,8389304385),(33,68723033874452),(35,17114521721),(37,314474552821518692962768633900),(39,139104865665144),(41,9371954912317672185909),(42,1134976383652405334),(44,572025878931218477),(47,314474552821518692962433089556),(48,554655472956682769769066520616),(50,139103523487844),(51,123708011642932),(52,1008876143908839511),(54,876630),(55,563006032876838952),(56,864760405808562240),(57,138546787131445),(58,314474552821347555626837196820),(59,38388006936217794929762357),(60,1144030862041391157),(61,32945774473895789187080196),(62,58280895062101),(63,1008875593884500054),(64,1148524020536574004),(68,14942277077604128309252),(69,8264708867302525419573),(71,1139534415682789589),(72,47283429711925),(73,123700830175299),(81,314474552821469166011654029356),(83,46733271146501),(87,4686036000204541780009),(89,2147647495),(90,12953002036),(93,15503990999),(95,118206560108584),(96,1013431426824708302),(97,8264686338307594289193),(99,123709488201878),(102,35738087759892),(103,563009331411722260),(105,14610384314609596538926),(106,7121298999746991915048),(108,7896161332229927927872),(109,1008864597090246709),(110,138555176222816),(111,1035946118641090624),(112,117662039179350),(113,2040001),(114,534854476883351222128501760041),(116,11879686184),(119,68723839148049),(120,139103322169520),(121,9335065933273747882199),(123,8322211907),(125,626466576952155204010175529168),(128,68727664648261),(129,16980386007),(131,14429986868),(132,164714279950016639465063052577125869699076),(135,8389304380),(136,1040450275608494212),(141,4685941425715100115014),(143,1148557008301654231),(144,95118829191208),(146,1117016417008885846),(147,140203236270120),(149,4612235524109293625421),(159,15503515688),(161,1013432525932642388),(169,138552692973661),(172,534854476883409767271974215721),(173,47830903455763),(175,1040432680804614184),(177,68723436593172),(180,69825297129531),(181,46731995906053),(182,8322375767),(183,572025879065714767),(185,1139534415615680718),(188,1026944425064693846),(191,35738289020960),(195,123709487718493),(196,47834259382294),(197,572025879065534511),(198,2072628),(200,2039860),(204,2576175538225075417860921794994220),(206,712789),(211,69827377741871),(213,117656200593472),(215,172884213733463819398723349341585698930732),(218,262473817100029646078455365636),(220,32039928803547739469381652),(223,6612337908430164117279736797970438),(227,12953460776),(228,118209849376915),(230,12953526312),(231,572013784035155975),(232,20937795367649191050651043086161362988),(239,69825632911422),(242,68723436593188),(246,846777896022474804),(247,563003285440004116),(250,1139534415682797773),(257,12415565864),(258,16711622708),(263,563000535318700052),(265,69827377766487),(267,4021840609816753848364),(268,32038858743756181790359570),(272,572025876515356719),(276,8389402677),(283,35737148137504),(292,1744948),(293,8486515701484524347494),(297,8322187316),(302,1876020),(315,1564844),(316,4575283464424686755886),(322,138552827412532),(329,2150173131189781296628164591108116),(331,495453140528291878),(332,140202833838293),(334,8389361717),(337,15101075508),(346,4564074539116273034472543920554025),(360,1468229558850871302),(363,8302030245798761463872),(369,9371959417022582866041),(376,15101255893),(381,15053020595190753755202),(389,3984965149811403989012),(414,15053034108739421585474),(429,140202833805457),(437,9298194966416557285481),(469,9150598488138068787264),(511,311992929976338370547801489474),(528,572025876515348512),(542,563017030409134125),(544,4501460462632102674469),(581,1639370194458083372),(583,571992889958408224),(657,1787965337157812228),(660,1823994134176776196),(662,468429892288651341),(665,17114652897),(668,3318029),(669,3318031),(670,3186967),(673,140200081096727),(675,450407795855368232),(678,3350821),(684,1769972931565568044),(685,1787960941393371154),(686,1783483730447679532),(688,1819512527466643500),(693,1040449724577095816),(694,5704589329),(710,3318087),(711,123709488226324),(712,14942340130748496445506),(717,3318097),(723,1819512527936528430),(765,15101255873),(784,2150098844208105591415719610859524),(818,486445941273698372),(819,3557105681),(823,4686036001857030864941),(857,12818817089),(858,47831507533831),(864,572025878663061551),(871,69827377741886),(877,2751725573),(881,8389042226),(888,68726255165481),(893,1148556458747240655),(902,8486529217774857560160),(910,262470492037476332793191841836),(911,12349440150),(921,382843355748802580),(925,35736879530001),(929,69827377725500),(933,50583239294995),(976,563000534983155732),(980,69827377856572),(986,8486529200182671515712),(991,1040437078246555688),(996,16711950520),(1006,1842008535035191302),(1012,118761685827731),(1017,1824004582758588422),(1028,3837386693622905561120),(1042,14942254549158349291524),(1045,2576128489248662484062457617760260),(1047,3173137230899041058820),(1057,32038969482772916761436166),(1063,15503843494),(1066,16912310332),(1067,8389484636),(1070,17114521784),(1072,8389361723),(1083,88859885128367218314510342),(1084,8389304402),(1087,59927746158624),(1097,16711950551),(1101,563007134804648013),(1109,123709823819969),(1118,69827377520690),(1120,69827377668161),(1127,544991084745760809),(1128,69825498636355),(1132,56631157776391),(1133,14227628085),(1135,123153825849411),(1136,1148541614534819985),(1137,8389140542),(1143,544996034964398118),(1151,6510329941),(1152,4362256404),(1159,6308945939),(1161,5839044627),(1163,123709958095061),(1169,572024229798355023),(1170,2576128491667288936085707345477676),(1177,262474421489161483201370275844),(1179,8389304373),(1205,15089828501748025819153),(1210,14905541226988472623148),(1216,47831507435527),(1234,105561505751093),(1252,76170812890164860013027398)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755963 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1b2c00b80730051 0x1a12001c003004a 0xf0c3a14017805a 0x1f7429182fb01a6) (w 0x1b3c0058075013a 0x1b041fa8077121e 0x73c468892300d2 0xa005c41f09d6)) (q (w 0x153400040238452 0x122c2d785b50a7a 0x9606f868a8003 0xa634381250c79) (w 0x8c27280250026 0xbc446d40138012 0x11bc0d740258cae 0x1ea41e583df0002))) (q (q (w 0x58c02182410e86 0x139401480250012 0x17ec35140018012 0xa4000804700e2) (w 0x4c04c800909ca 0x1a8a000c0230006 0x4e34c863f024e 0xcf2012c0610c7d)) (q (w 0x17343a187a912d6 0x10bc07380fd0482 0xeac42783a105ae 0xac32186370f7e) (w 0xfb41fd802506b2 0xdf4272805f034e 0x14cc32640258012 0x94009802b0c86)))) (q (q (q (w 0x8c00180990012 0xf7c14e40138002 0x7426f8697035e 0x195c22a80090cee) (w 0x10c0b180a3033a 0x18dc0d78640803b 0x115426f802b0f6a 0x4042428664804b)) (q (w 0xac01287b50c82 0x74013803d09be 0x2402181630146 0x7604c84eb08aa) (w 0x150c0c483ff0705 0xa7426683cb07be 0x18fc35181cd0dc6 0xa6432640258cae))) (q (q (w 0x1e841df80250056 0x240ce8241002e 0x40098099003a 0x1a32000c0230006) (w 0x19f2009c6450bf6 0x3fc00980270036 0x2400086450d36 0x2ec31e40018046)) (q (w 0xbc431d40138c86 0xc0378000803b 0xfe446c8620804b 0x3443b402985ee) (w 0x11bc014871d1266 0x132c0ee81190aa2 0x79c0f58559042e 0x9fc4d280cd0086))))) (q (q (q (q (w 0x1ea418c816f0316 0x26400482350e86 0xbcc23781d0801b 0x10c01885470552) (w 0x9fc4d28099019a 0x4012800d0012 0x884017400d8006 0x33c39981eb088a)) (q (w 0x8d4053804300da 0xa61f080c0804b 0x94017c0930121 0xc0008099001a) (w 0x9434d80da804b 0xa2000c0010046 0x104c26f89170df6 0xbc434a800309ea))) (q (q (w 0x4004802300fe 0xb403c400d801a 0x40018009001a 0x240ac80e08003) (w 0x6a006c3a105e2 0x4006863d01fe 0xba006c2f10006 0x17ec33a401b926e)) (q (w 0x1cca00dc01b0c76 0x7ac3d480a700f6 0xa011c0a10086 0x3400d80230482) (w 0x1a5a006c0030002 0x6e26f82290de2 0x8a400d89370ced 0x3600680030002)))) (q (q (q (w 0x12c0518485035d 0x2bc02c80e503ca 0x24089847502b2 0x8611a80208037) (w 0xc426f802b0c81 0x6e1d080090036 0x2446784df0cb5 0xefc455401b8036)) (q (w 0x6e00d89a510ae 0x864c080430041 0x19f446d80310079 0x3400d8009004e) (w 0x12a00dc0030002 0x2bc1858485035e 0x240b1804308ea 0x960ce86768047))) (q (q (w 0x17a014c69709be 0x8c01486c10016 0x10c0b180210146 0x6c46f809900d2) (w 0x2e0008003001a 0xe8434a88e10ba9 0x83a006c35905e2 0xb417185e5030e)) (q (w 0x36004873b001a 0x3403885fb0355 0x2c00080030132 0xc004808b0012) (w 0x199c2ec400d8016 0x137c1d086af06b6 0x2401380170de2 0x2c00680010006)))))) (q (q (q (q (q (w 0x437880028037 0x411486968003 0x600d800309be 0x4004802d00a5) (w 0x6005800d0036 0x642001c0bd018d 0x403340098002 0xf7c43f82168017)) (q (w 0x922006c7430f52 0x4151401b8002 0x1b1c11d81ee8043 0xa6000825c8047) (w 0x7b2017c3f70371 0x40c640318002 0xf600081068073 0x94a01fc0010ab5))) (q (q (w 0x410c40438002 0x160008004808b 0x2d2023c0010509 0x4102404b8002) (w 0x14e000820280a3 0x35202bc0010241 0x404040598002 0x17600080be80b7)) (q (w 0x1a02000c0010185 0x734005405f9182 0x21e2030c63b0017 0x3743634067852e) (w 0x5e00b868080d3 0x1a52037c07f0d3d 0x1c7a038c691005a 0xf43484073817a)))) (q (q (q (w 0xe401a868280eb 0x19d201ac01b0c9e 0x6c33b40778036 0x6c31d4035806a) (w 0xbc2154035806a 0xc40a9808d084e 0xa3402b80390446 0x2f40fc825504ee)) (q (w 0x1b41b6800500a6 0xbe01480eb006a 0x5fc21c82270031 0x1c3434c828d1012) (w 0x7ec0fc813f04aa 0x31406580ab006e 0x3ac03680530136 0xdda00cc0290d2e))) (q (q (w 0x3141b280850882 0x54402687f30a46 0x77c224403182aa 0x5a413c814d0502) (w 0x23bc1a381be806f 0x7fc09880310a0a 0x35c01b828f04aa 0xf241ed859100c6)) (q (w 0x166c044808300d6 0x20bc29c853b0b1a 0x1b40b485610aba 0x10411b848f02d6) (w 0x2ac05980cb0e76 0x1a62018c0eb018a 0xa4c197811b0ad6 0x1d2c1bb83db0566))))) (q (q (q (q (w 0x124018882f06ca 0x31406580b30bae 0x40b5809b0e76 0xbc34b86570032) (w 0xa401a806d01d6 0x43c0cc80668003 0xe4215864b0a5a 0x9dc32187b502f6)) (q (w 0x7ec0fc81310f7e 0xf4447f83f1017a 0x18fc002805301da 0xd400086410c6e) (w 0xe401140018052 0x4324869f0136 0x1f43434001806a 0xd400086890d1a))) (q (q (w 0x1d402580018052 0x84c000c0090002 0x192423a80d88033 0x11a011c0290c82) (w 0x64000837d0072 0xa403286ac8033 0x244c0c482d0805f 0xc635a80ad06d2)) (q (w 0x64000801b0049 0xe6c1ac80fa8003 0x3ca00cc029011e 0x26c2c7817302f2) (w 0xa434480010736 0x1a2400082f10cf2 0xba012c0290d5a 0x32012c02506fa)))) (q (q (q (w 0x9407584210476 0x36012823b0442 0x400680210c81 0x7d4001400d8052) (w 0xe6c17886830286 0xb244e440038002 0x543f481c90222 0x3c4029805d0066)) (q (w 0x1ca00ac3590736 0x400a80e900a6 0x6d40c385e2802b 0x26c2b6803b0236) (w 0xe4c16482d90d6e 0x3ac20680bd02d6 0x5408180010736 0x3403680010006))) (q (q (w 0x7c09f836a8007 0xc23a80390052 0x1acc0fc4003801a 0x560018053017a) (w 0x4178823b0569 0xe00180150082 0x10342fd80190c95 0x200ac0010006)) (q (w 0x66001803d003a 0x21e44308363035d 0x190c21c866f07ba 0x226c03680010176) (w 0x3400a80030c6e 0x17ec00040158032 0xac0094015802a 0x4001801508de))))))) (q (q (q (q (q (w 0xe43494003801a 0x10403b40138006 0xe001863d0026 0xa3c02481b102bd) (w 0x7ec05580eb0192 0x14c09f81f704aa 0x401080028027 0x107c08180688007)) (q (w 0x1a4200ac0030002 0x107c034801509a2 0x192200ac0030002 0x401e82f100be) (w 0x5400180011126 0x6602887c8802b 0x5400080030d22 0x401380428007))) (q (q (w 0xfc26740158006 0x24942ae8367121e 0x11bc095818b035e 0x4c210824b0872) (w 0x6c33e864f01d6 0xdf400a84eb087a 0x340018001004e 0x4c00d80608027)) (q (w 0x4e0018001004e 0x420f804f00d1 0x6c02f401586fa 0xc0098015802a) (w 0x740058648803b 0x422005c0010026 0x1b6c113884302b6 0x5b4146817f051e)))) (q (q (q (w 0x4e07586b501ee 0x8dc36d882512e9 0x1ad407b816d0026 0xc00680eb091e) (w 0x163401885288027 0x4c36d882b0b4e 0x123c35a80f702da 0x22f2009c00301d6)) (q (w 0x2154415800f008a 0x13d411d88e30db6 0x10f4075848f0d6a 0x4c001800d09d6) (w 0x84011400d8016 0xdf4000800d0036 0x1922005c00b0006 0x40058021002a))) (q (q (w 0x600080190006 0x5c11d809b03dd 0x10436540038002 0x6c00b802d0072) (w 0x2174038400b8002 0x2c364801b00a6 0x6c00b819d0002 0x1b22005c0090002)) (q (w 0x4005864d0096 0x16c1378058801b 0x6c00b400f838e 0x3c32440138002) (w 0x2c009836d005a 0x5a005c009001a 0x36000801b0012 0xa4000800500dd))))) (q (q (q (w 0x11d400380058016 0x400686c90d5e 0x7d2007c0290016 0x2ac02a80c7081a) (w 0xe6c04d89010082 0x43578475000e 0x3c014800b001a 0x1b2423a800700e2)) (q (w 0x3400586af0c9a 0x3e01480010036 0x1400880030d3d 0x34007802d0c92) (w 0x3bc2f040038036 0xb408f806906b6 0x6c005839b083e 0x3c01680030c92))) (q (q (w 0x67403840038036 0xc000800d0036 0xb435540038012 0x4014801b0d5e) (w 0x1c01e8070800b 0x3400286c908ea 0x6c00180010016 0x401680748003)) (w 0x340ce801b0006 0x301c6 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h12 h14 h15 h28 h44 h58 h59 h64 h76 h78 h79 h81 h91 h100 h116 h120 h122 h123 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755963 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u91 Z1421 91),(R Z2408 u15 15),Z4017⟩,⟨(R u1 Z415 1),Z1608,(R u101 (R u85 Z2742 85) 101),Z4121⟩,⟨Z823,(R u101 Z1892 101),(R (R Z3208 u125 125) u128 128),Z823⟩,⟨(R u21 Z1080 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3635,(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z36 1),(R (R Z1496 u89 89) u125 125),Z2437,Z4037⟩,⟨(R u12 Z475 12),(R Z1657 u128 128),Z2824,Z4139⟩,⟨Z920,(R u101 Z1937 101),Z3319,Z920⟩,⟨(R u21 Z1133 21),(R u100 Z2260 100),Z3691,(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u14 Z1519 14),Z2551,Z4071⟩,⟨(R u12 Z566 12),(R u100 Z1751 100),(R (R u120 (R Z2911 u116 116) 120) u128 128),Z4159⟩,⟨(R u91 Z980 91),Z2020,Z3430,(R u91 Z980 91)⟩,⟨Z1213,Z2330,Z3854,Z1213⟩⟩,⟨⟨(R u14 Z262 14),(R u79 Z1582 79),(R (R Z2618 u59 59) u179 179),Z4090⟩,⟨(R u79 Z757 79),(R u100 Z1853 100),(R u122 (R u121 Z2981 121) 122),(R u79 Z757 79)⟩,⟨(R Z1039 u116 116),(R u57 Z2067 57),Z3524,(R Z1039 u116 116)⟩,⟨Z1288,Z2356,Z3915,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z9 1),(R u91 Z1427 91),Z2413,Z4023⟩,⟨(R u65 Z434 65),(R (R Z1627 u28 28) u160 160),Z2773,Z4125⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1901 101),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1085 21),Z2201,Z3644,(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z45 1),Z1504,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4042⟩,⟨(R (R Z506 u76 76) u78 78),(R u37 (R u1 Z1672 1) 37),(R u120 Z2838 120),Z4143⟩,⟨Z924,(R u37 Z1959 37),Z3325,Z924⟩,⟨(R u85 Z1156 85),Z2276,Z3752,(R u85 Z1156 85)⟩⟩,⟨⟨Z141,Z1537,(R (R Z2563 u58 58) u178 178),Z4076⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1765,(R u57 Z2926 57),Z4166⟩,⟨Z992,(R u100 Z2042 100),Z3491,Z992⟩,⟨(R u120 Z1218 120),(R u14 Z2336 14),Z3900,(R u120 Z1218 120)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u91 Z1586 91),(R (R (R Z2642 u113 113) u116 116) u123 123),Z4097⟩,⟨(R u14 (R u12 Z788 12) 14),(R (R u100 Z1868 100) u116 116),(R (R (R Z3103 u116 116) u123 123) u128 128),(R u14 (R u12 Z788 12) 14)⟩,⟨(R u21 Z1049 21),(R u57 Z2080 57),Z3550,(R u21 Z1049 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2369,Z3983,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1446 u76 76),(R u79 Z2417 79),Z4027⟩,⟨(R u12 Z462 12),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 Z2791 120),Z4130⟩,⟨Z897,(R u37 Z1907 37),(R (R Z3237 u59 59) u191 191),Z897⟩,⟨(R u85 Z1107 85),(R (R Z2220 u105 105) u123 123),Z3661,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z67 65),Z1511,(R Z2484 u128 128),Z4047⟩,⟨(R (R Z538 u15 15) u27 27),(R u101 (R u65 Z1698 65) 101),(R u120 Z2842 120),Z4148⟩,⟨Z936,(R u37 Z1970 37),Z3359,Z936⟩,⟨Z1182,(R u37 Z2285 37),Z3811,Z1182⟩⟩,⟨⟨(R u12 Z155 12),(R Z1550 u78 78),Z2586,Z4082⟩,⟨(R u14 Z684 14),(R Z1788 u36 36),(R u122 (R u121 Z2973 121) 122),(R u14 Z684 14)⟩,⟨(R (R Z1011 u28 28) u148 148),Z2046,Z3500,(R (R Z1011 u28 28) u148 148)⟩,⟨(R u120 Z1223 120),(R u14 Z2342 14),Z3905,(R u120 Z1223 120)⟩⟩,⟨⟨(R Z349 u69 69),(R u91 (R u79 Z1591 79) 91),Z2651,Z4101⟩,⟨(R u14 Z792 14),(R u37 Z1876 37),(R u57 Z3117 57),(R u14 Z792 14)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2135,Z3559,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u91 Z1373 91),Z2385,Z3995,(R u91 Z1373 91)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1458 21),(R u79 Z2426 79),Z4032⟩,⟨(R u14 (R u12 Z471 12) 14),Z1649,(R u120 Z2795 120),Z4134⟩,⟨Z903,(R u37 Z1913 37),(R (R Z3262 u123 123) u128 128),Z903⟩,⟨Z1128,(R u100 Z2251 100),Z3668,Z1128⟩⟩,⟨⟨(R u1 Z91 1),Z1515,(R u57 Z2490 57),Z4066⟩,⟨(R u91 (R u79 Z555 79) 91),(R Z1734 u36 36),(R (R u120 (R Z2907 u116 116) 120) u128 128),Z4153⟩,⟨(R Z962 u27 27),(R Z1983 u167 167),Z3378,(R Z962 u27 27)⟩,⟨Z1196,(R u101 Z2304 101),Z3820,Z1196⟩⟩,⟨⟨(R u100 Z177 100),Z1562,Z2613,Z4086⟩,⟨(R (R u14 Z693 14) u142 142),(R u100 Z1799 100),(R u122 (R u121 Z2977 121) 122),(R (R u14 Z693 14) u142 142)⟩,⟨Z1029,(R u120 (R u100 Z2054 100) 120),Z3517,Z1029⟩,⟨(R u120 Z1228 120),Z2346,Z3910,(R u120 Z1228 120)⟩⟩,⟨⟨Z396,(R u91 Z1597 91),(R u37 (R u21 Z2716 21) 37),Z4116⟩,⟨(R u12 Z796 12),(R u37 Z1885 37),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u12 Z796 12)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3611,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2394,Z4006,(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u91 Z1422 91),Z2409,Z4019⟩,⟨(R u1 Z417 1),Z1609,Z2753,Z4122⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1894 101),Z3211,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1081 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3639,(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z38 1),Z1500,Z2439,Z4039⟩,⟨(R u14 Z477 14),(R Z1658 u128 128),(R Z2829 u56 56),Z4140⟩,⟨Z921,(R u101 Z1940 101),Z3321,Z921⟩,⟨(R u21 Z1140 21),(R u100 Z2263 100),Z3694,(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u14 Z1520 14),Z2557,Z4072⟩,⟨(R u12 Z567 12),(R u100 Z1753 100),(R u57 Z2923 57),Z4160⟩,⟨(R u91 Z982 91),Z2026,Z3445,(R u91 Z982 91)⟩,⟨(R u120 Z1215 120),Z2332,Z3866,(R u120 Z1215 120)⟩⟩,⟨⟨(R Z270 u5 5),Z1583,(R (R Z2619 u59 59) u179 179),Z4091⟩,⟨(R u79 Z775 79),(R u100 Z1862 100),(R u122 (R u121 Z2982 121) 122),(R u79 Z775 79)⟩,⟨(R Z1040 u116 116),(R u57 Z2070 57),Z3525,(R Z1040 u116 116)⟩,⟨Z1294,Z2358,Z3916,Z1294⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R u91 Z1429 91),Z2414,Z4024⟩,⟨(R u65 Z443 65),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2776 u56 56),Z4126⟩,⟨Z883,(R u101 (R Z1904 u69 69) 101),(R (R (R Z3233 u59 59) u64 64) u191 191),Z883⟩,⟨(R u85 Z1104 85),Z2214,Z3645,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z63 65),(R u14 Z1506 14),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4043⟩,⟨Z512,(R u37 (R u1 Z1677 1) 37),(R u120 Z2839 120),Z4145⟩,⟨Z925,(R u37 Z1960 37),Z3327,Z925⟩,⟨(R u85 Z1157 85),(R u37 Z2278 37),Z3755,(R u85 Z1157 85)⟩⟩,⟨⟨(R u12 Z146 12),Z1539,(R (R Z2565 u58 58) u178 178),Z4077⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1782,(R u57 Z2927 57),Z4167⟩,⟨Z995,(R u120 (R u100 Z2043 100) 120),Z3495,Z995⟩,⟨Z1219,(R u14 Z2339 14),Z3901,Z1219⟩⟩,⟨⟨(R (R Z321 u5 5) u15 15),(R u79 Z1587 79),(R (R (R Z2644 u113 113) u116 116) u123 123),Z4098⟩,⟨(R u14 (R u12 Z789 12) 14),(R (R u100 Z1869 100) u116 116),(R u57 Z3106 57),(R u14 (R u12 Z789 12) 14)⟩,⟨(R u21 Z1050 21),Z2086,Z3551,(R u21 Z1050 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2377 u78 78),Z3987,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1447,(R u79 Z2418 79),Z4028⟩,⟨(R u12 Z463 12),Z1635,(R u120 Z2792 120),Z4131⟩,⟨Z898,(R u37 Z1908 37),(R (R (R Z3258 u123 123) u125 125) u128 128),Z898⟩,⟨(R u85 Z1108 85),(R Z2221 u123 123),Z3663,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u14 Z1512 14),(R Z2485 u128 128),Z4048⟩,⟨(R u91 (R u79 Z550 79) 91),Z1712,Z2858,Z4149⟩,⟨Z943,(R u37 Z1971 37),Z3372,Z943⟩,⟨Z1187,(R u37 Z2287 37),Z3816,Z1187⟩⟩,⟨⟨(R u12 Z158 12),(R Z1551 u78 78),(R (R Z2590 u113 113) u116 116),Z4083⟩,⟨(R u14 Z687 14),(R Z1789 u36 36),(R u122 (R u121 Z2974 121) 122),(R u14 Z687 14)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u100 Z2048 100),Z3501,(R (R Z1013 u28 28) u148 148)⟩,⟨(R u120 Z1224 120),Z2343,Z3907,(R u120 Z1224 120)⟩⟩,⟨⟨Z353,(R u91 Z1592 91),Z2656,Z4102⟩,⟨(R u14 Z793 14),(R u37 Z1878 37),(R u57 Z3118 57),(R u14 Z793 14)⟩,⟨(R u85 Z1060 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3560,(R u85 Z1060 85)⟩,⟨(R u91 Z1375 91),Z2387,Z3997,(R u91 Z1375 91)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1461 21),(R u79 Z2427 79),Z4033⟩,⟨(R u14 (R u12 Z472 12) 14),(R Z1654 u128 128),Z2804,Z4135⟩,⟨Z904,(R u101 Z1933 101),(R (R Z3263 u123 123) u125 125),Z904⟩,⟨Z1129,(R u100 Z2254 100),Z3670,Z1129⟩⟩,⟨⟨(R u1 Z92 1),(R u14 Z1516 14),Z2541,Z4068⟩,⟨(R u79 Z556 79),(R Z1735 u36 36),(R u120 (R Z2908 u116 116) 120),Z4156⟩,⟨(R u91 Z967 91),(R u101 Z1995 101),Z3388,(R u91 Z967 91)⟩,⟨Z1199,(R u101 Z2311 101),Z3823,Z1199⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z1574 u15 15) u27 27),(R (R Z2615 u59 59) u179 179),Z4087⟩,⟨(R (R u14 Z697 14) u142 142),(R u100 Z1800 100),(R u122 (R u121 Z2978 121) 122),(R (R u14 Z697 14) u142 142)⟩,⟨Z1032,(R u100 Z2055 100),Z3519,Z1032⟩,⟨(R u57 Z1242 57),(R u14 Z2347 14),Z3911,(R u57 Z1242 57)⟩⟩,⟨⟨Z401,(R u91 (R u79 Z1598 79) 91),(R u37 (R u21 Z2719 21) 37),Z4117⟩,⟨(R u79 Z811 79),(R u37 (R Z1888 u5 5) 37),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u79 Z811 79)⟩,⟨Z1076,(R Z2165 u105 105),Z3613,Z1076⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u123 123),Z2399,Z4011,(R (R u91 (R Z1391 u89 89) 91) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u91 Z1424 91),Z2411,Z4020⟩,⟨(R u1 Z420 1),Z1614,Z2770,Z4123⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1896 101),Z3226,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1082 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3641,(R u21 Z1082 21)⟩⟩,⟨⟨(R u1 Z39 1),Z1501,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4040⟩,⟨(R u14 Z478 14),Z1659,(R Z2830 u56 56),Z4141⟩,⟨Z922,Z1957,Z3322,Z922⟩,⟨(R u21 Z1142 21),(R u100 Z2266 100),Z3697,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1527,Z2560,Z4073⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u100 Z1754 100),(R u57 Z2924 57),Z4161⟩,⟨(R Z985 u81 81),(R (R Z2034 u36 36) u56 56),Z3447,(R Z985 u81 81)⟩,⟨Z1216,(R u14 Z2333 14),Z3868,Z1216⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R u91 Z1584 91),Z2639,Z4092⟩,⟨(R u79 Z776 79),(R (R u100 Z1865 100) u116 116),Z3052,(R u79 Z776 79)⟩,⟨(R Z1041 u116 116),(R u57 Z2074 57),Z3545,(R Z1041 u116 116)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2366,Z3917,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),Z1431,(R u79 Z2415 79),Z4025⟩,⟨Z459,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2777 u56 56),Z4127⟩,⟨Z894,Z1905,(R (R (R Z3234 u59 59) u64 64) u191 191),Z894⟩,⟨(R u85 Z1105 85),(R (R Z2217 u105 105) u123 123),Z3649,(R u85 Z1105 85)⟩⟩,⟨⟨(R u65 Z64 65),Z1507,(R Z2482 u128 128),Z4044⟩,⟨(R u12 Z516 12),(R u37 (R u1 Z1678 1) 37),(R u120 Z2840 120),Z4146⟩,⟨(R Z930 u81 81),(R u37 Z1961 37),Z3328,(R Z930 u81 81)⟩,⟨(R u85 Z1166 85),(R u37 Z2281 37),Z3756,(R u85 Z1166 85)⟩⟩,⟨⟨(R u12 Z149 12),Z1541,(R (R Z2566 u58 58) u178 178),Z4078⟩,⟨(R (R Z644 u5 5) u15 15),Z1785,(R u57 Z2928 57),(R (R Z644 u5 5) u15 15)⟩,⟨Z1001,(R u100 Z2044 100),Z3496,Z1001⟩,⟨(R u120 Z1221 120),Z2340,Z3903,(R u120 Z1221 120)⟩⟩,⟨⟨(R u79 Z334 79),Z1588,(R (R Z2645 u116 116) u123 123),Z4099⟩,⟨(R u14 (R u12 Z790 12) 14),(R (R u100 Z1870 100) u116 116),(R u57 Z3111 57),(R u14 (R u12 Z790 12) 14)⟩,⟨(R u21 Z1052 21),Z2117,Z3555,(R u21 Z1052 21)⟩,⟨(R Z1335 u89 89),Z2382,Z3989,(R Z1335 u89 89)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1449 21),(R u79 Z2421 79),Z4029⟩,⟨Z469,Z1640,(R u120 Z2793 120),Z4132⟩,⟨Z899,(R u37 Z1910 37),(R (R (R Z3259 u123 123) u125 125) u128 128),Z899⟩,⟨(R u85 Z1109 85),(R (R Z2222 u105 105) u123 123),Z3665,(R u85 Z1109 85)⟩⟩,⟨⟨Z88,Z1513,(R Z2486 u128 128),Z4049⟩,⟨(R u79 Z551 79),Z1729,(R u120 Z2889 120),Z4151⟩,⟨Z946,(R u37 Z1972 37),Z3373,Z946⟩,⟨Z1188,(R u37 Z2290 37),Z3817,Z1188⟩⟩,⟨⟨(R Z164 u36 36),Z1553,Z2594,Z4084⟩,⟨(R u14 Z689 14),(R u100 Z1796 100),(R u122 (R u121 Z2975 121) 122),(R u14 Z689 14)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u120 (R u100 Z2049 100) 120),Z3503,(R (R Z1014 u28 28) u148 148)⟩,⟨(R u120 Z1226 120),(R u14 Z2344 14),Z3908,(R u120 Z1226 120)⟩⟩,⟨⟨Z365,(R u79 Z1595 79),Z2662,Z4114⟩,⟨(R u12 Z794 12),(R u37 Z1880 37),Z3158,(R u12 Z794 12)⟩,⟨(R u85 Z1062 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3608,(R u85 Z1062 85)⟩,⟨(R u91 Z1384 91),Z2388,Z4001,(R u91 Z1384 91)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u21 Z1462 21),(R u79 Z2428 79),Z4035⟩,⟨(R u12 Z473 12),(R Z1655 u128 128),Z2806,Z4136⟩,⟨Z906,(R u101 Z1934 101),Z3317,Z906⟩,⟨(R u21 Z1130 21),Z2255,Z3689,(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z99 1),(R u14 Z1517 14),Z2547,Z4069⟩,⟨(R u91 (R u79 Z557 79) 91),(R u100 Z1749 100),(R (R u120 Z2909 120) u128 128),Z4157⟩,⟨(R u91 Z970 91),(R u101 Z1996 101),Z3422,(R u91 Z970 91)⟩,⟨(R Z1205 u56 56),(R (R Z2325 u105 105) u125 125),Z3824,(R Z1205 u56 56)⟩⟩,⟨⟨(R u100 Z183 100),(R (R Z1579 u15 15) u27 27),(R (R Z2616 u59 59) u179 179),Z4088⟩,⟨(R u79 Z751 79),(R u100 Z1801 100),(R u122 (R u121 Z2979 121) 122),(R u79 Z751 79)⟩,⟨(R Z1037 u116 116),(R u120 (R u100 Z2056 100) 120),Z3521,(R Z1037 u116 116)⟩,⟨(R u57 Z1245 57),(R u14 Z2348 14),Z3912,(R u57 Z1245 57)⟩⟩,⟨⟨Z404,(R u79 Z1599 79),(R u37 (R u21 Z2720 21) 37),Z4118⟩,⟨(R u79 Z812 79),(R u101 Z1889 101),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u79 Z812 79)⟩,⟨(R u21 Z1077 21),Z2170,Z3632,(R u21 Z1077 21)⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z2404 u15 15),Z4013,(R (R u91 Z1392 91) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u91 Z1425 91),(R u79 Z2412 79),Z4021⟩,⟨(R u1 Z421 1),Z1620,Z2771,Z4124⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1898 101),Z3231,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1083 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3642,(R u21 Z1083 21)⟩⟩,⟨⟨(R u1 Z44 1),(R u14 Z1503 14),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4041⟩,⟨Z479,(R u37 (R u1 Z1666 1) 37),(R u120 Z2837 120),Z4142⟩,⟨Z923,Z1958,Z3323,Z923⟩,⟨(R u21 Z1144 21),(R Z2272 u76 76),Z3699,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z128 65),Z1530,(R (R Z2562 u58 58) u178 178),Z4074⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1763,(R u57 Z2925 57),Z4165⟩,⟨Z989,(R (R Z2037 u36 36) u56 56),Z3488,Z989⟩,⟨(R u120 Z1217 120),Z2335,Z3898,(R u120 Z1217 120)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R u91 (R u79 Z1585 79) 91),(R (R (R Z2641 u113 113) u116 116) u123 123),Z4093⟩,⟨Z777,(R (R u100 Z1867 100) u116 116),(R u122 Z3094 122),Z777⟩,⟨(R u21 Z1046 21),(R u57 Z2076 57),Z3546,(R u21 Z1046 21)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2367,Z3981,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1438,Z2416,Z4026⟩,⟨(R u14 (R u12 Z460 12) 14),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2790 120),Z4128⟩,⟨Z896,(R u37 Z1906 37),(R (R (R Z3236 u59 59) u64 64) u191 191),Z896⟩,⟨(R u85 Z1106 85),(R (R Z2219 u105 105) u123 123),Z3651,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z65 65),(R u14 Z1510 14),Z2483,Z4045⟩,⟨(R u12 Z521 12),(R u101 (R u65 Z1692 65) 101),(R u120 Z2841 120),Z4147⟩,⟨(R Z934 u81 81),(R u37 Z1969 37),Z3352,(R Z934 u81 81)⟩,⟨(R u85 Z1170 85),(R u37 Z2284 37),Z3810,(R u85 Z1170 85)⟩⟩,⟨⟨(R u12 Z152 12),(R Z1547 u78 78),(R (R Z2567 u58 58) u178 178),Z4081⟩,⟨(R u79 Z660 79),(R Z1787 u36 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u79 Z660 79)⟩,⟨Z1002,(R u120 Z2045 120),Z3498,Z1002⟩,⟨Z1222,Z2341,Z3904,Z1222⟩⟩,⟨⟨(R u79 Z335 79),(R u79 Z1589 79),Z2649,Z4100⟩,⟨(R u14 Z791 14),(R u37 Z1874 37),(R u57 Z3112 57),(R u14 Z791 14)⟩,⟨(R u21 Z1057 21),Z2124,Z3557,(R u21 Z1057 21)⟩,⟨(R u91 Z1372 91),Z2383,Z3990,(R u91 Z1372 91)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1452 21),(R u79 Z2424 79),Z4031⟩,⟨(R u14 (R u12 Z470 12) 14),Z1646,(R u120 Z2794 120),Z4133⟩,⟨Z901,(R u37 Z1911 37),(R (R (R Z3260 u123 123) u125 125) u128 128),Z901⟩,⟨(R u85 Z1111 85),Z2250,Z3666,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u14 Z1514 14),(R Z2487 u128 128),Z4065⟩,⟨(R u91 Z554 91),Z1732,(R (R u120 (R Z2906 u116 116) 120) u128 128),Z4152⟩,⟨(R Z957 u27 27),(R u37 Z1974 37),Z3375,(R Z957 u27 27)⟩,⟨Z1193,(R u37 Z2291 37),Z3818,Z1193⟩⟩,⟨⟨(R u100 Z174 100),Z1557,Z2600,Z4085⟩,⟨(R (R u14 Z692 14) u142 142),(R u100 Z1797 100),(R u122 (R u121 Z2976 121) 122),(R (R u14 Z692 14) u142 142)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u120 Z2051 120),Z3506,(R (R Z1015 u28 28) u148 148)⟩,⟨(R u120 Z1227 120),(R u14 Z2345 14),Z3909,(R u120 Z1227 120)⟩⟩,⟨⟨(R Z375 u136 136),(R u91 (R u79 Z1596 79) 91),(R u37 (R u21 Z2710 21) 37),Z4115⟩,⟨(R u12 Z795 12),(R u37 Z1882 37),Z3178,(R u12 Z795 12)⟩,⟨(R u85 Z1066 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3610,(R u85 Z1066 85)⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2390,Z4003,(R (R u91 (R Z1389 u89 89) 91) u123 123)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1475 85),Z2435,Z4036⟩,⟨(R u12 Z474 12),(R Z1656 u128 128),Z2823,Z4138⟩,⟨Z908,(R u101 Z1936 101),Z3318,Z908⟩,⟨(R u21 Z1131 21),(R u100 Z2257 100),Z3690,(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z102 1),Z1518,Z2548,Z4070⟩,⟨(R u91 Z558 91),(R u100 Z1750 100),(R (R u120 (R Z2910 u116 116) 120) u128 128),Z4158⟩,⟨(R u91 Z971 91),Z2011,Z3427,(R u91 Z971 91)⟩,⟨(R Z1206 u56 56),Z2329,Z3825,(R Z1206 u56 56)⟩⟩,⟨⟨(R u100 Z186 100),(R u91 Z1580 91),(R Z2617 u179 179),Z4089⟩,⟨(R u79 Z754 79),Z1817,(R u122 (R u121 Z2980 121) 122),(R u79 Z754 79)⟩,⟨(R Z1038 u116 116),(R u120 Z2057 120),Z3522,(R Z1038 u116 116)⟩,⟨(R Z1256 u27 27),(R u14 Z2349 14),Z3913,(R Z1256 u27 27)⟩⟩,⟨⟨(R u1 Z408 1),Z1606,(R u101 (R u85 Z2736 85) 101),Z4119⟩,⟨(R u79 Z813 79),(R u101 Z1890 101),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u79 Z813 79)⟩,⟨(R u21 Z1078 21),Z2188,Z3633,(R u21 Z1078 21)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z2406 u15 15),Z4015,(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
