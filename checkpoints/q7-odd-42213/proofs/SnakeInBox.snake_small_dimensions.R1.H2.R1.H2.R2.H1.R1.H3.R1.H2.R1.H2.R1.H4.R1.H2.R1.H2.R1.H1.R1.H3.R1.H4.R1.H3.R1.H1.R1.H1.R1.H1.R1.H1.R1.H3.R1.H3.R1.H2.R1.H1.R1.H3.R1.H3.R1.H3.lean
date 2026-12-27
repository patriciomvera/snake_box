import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2752834 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125355600674856) (lf 57349) (lf 57349)) (lf 1532067) (lf 6107603027) (lf 140754468831420)) (node (lf 95117487743109) (lf 1482805) (lf 12839352759550854397980) (lf 3457321)) (node (lf 2293768) (lf 851282596235411612) (lf 1892455) (lf 3408215)) (node (lf 88253503491431971867082756) (lf 180324605132808) (lf 7449976913) (lf 3473789))) (node (node (node (lf 4630585349) (lf 139650057355316) (lf 4630585349) (lf 4630585349)) (lf 15906218149) (lf 1531270608053633044) (lf 1148555359906676926)) (node (lf 114910844559501) (lf 828761849185206420) (lf 1827031) (lf 3522869)) (node (lf 10478164998020038606868) (lf 175926021685296) (lf 136904835916005) (lf 3514795)) (node (lf 3154452519) (lf 1053962173398220994) (lf 2056419) (lf 117657408552976))) (node (node (node (lf 1105927) (lf 138552693194836) (lf 1105927) (lf 1105927)) (lf 11879702671) (lf 119311441748119) (lf 3449251)) (node (lf 7748434236364146507923) (lf 12819341499) (lf 17248755921) (lf 3547567)) (node (lf 12819062935) (lf 55531042086981) (lf 1941613) (lf 3178861)) (node (lf 22542605918217) (lf 1062963875027648652) (lf 136904835801273) (lf 126454307012636))) (node (node (node (lf 2751537159) (lf 15772467302) (lf 2751537159) (lf 2751537159)) (lf 3288670225) (lf 6241869851) (lf 3490073)) (node (lf 99516339626131) (lf 4094074909) (lf 1603340847750594628) (lf 3244363)) (node (lf 303139) (lf 5839052807) (lf 8523735143) (lf 3391859)) (node (lf 8560118009301034123428) (lf 16040714439) (lf 17114816699) (lf 15302156388)))) (node (node (node (node (lf 1204357) (lf 136350717116456) (lf 1204357) (lf 1204357)) (lf 3288703013) (lf 12470404365078758055954) (lf 69826438225983)) (node (lf 918828892453707908) (lf 1387141674136125476) (lf 12839492372788570325020) (lf 3195179)) (node (lf 1270064576834265106) (lf 516155) (lf 1612349146651181094) (lf 3539287)) (node (lf 99517413531813) (lf 745549) (lf 202317522370640) (lf 3383707))) (node (node (node (lf 4630683653) (lf 15436636262) (lf 4630683653) (lf 4630683653)) (lf 1433647) (lf 119311307415701) (lf 17249050873)) (node (lf 7674638256168252850316) (lf 170428463464486) (lf 140202699612375) (lf 3473719)) (node (lf 103914386186381) (lf 21475328048) (lf 128108541542568) (lf 3375461)) (node (lf 56627600613383) (lf 7315529805) (lf 1859763) (lf 15771762704))) (node (node (node (lf 10134560903) (lf 14362173526) (lf 10134560903) (lf 10134560903)) (lf 16040583343) (lf 999917878962176150) (lf 3383707)) (node (lf 5704425491) (lf 12819325083) (lf 122060287901856) (lf 3342661)) (node (lf 14966841487) (lf 125908377247941) (lf 8389501005) (lf 3211631)) (node (lf 1333091880732508168) (lf 7449747535) (lf 136904768684216) (lf 138548935098396))) (node (node (node (lf 2751602697) (lf 16643981419) (lf 2751602697) (lf 2751602697)) (lf 97318457409704) (lf 14967070931) (lf 3391773)) (node (lf 117108525670533) (lf 8389107741) (lf 13134568224772871192612) (lf 3440973)) (node (lf 1351843) (lf 12027736550504854511622) (lf 8523735087) (lf 3408249)) (node (lf 385069) (lf 8781650092566125265038) (lf 68727732019293) (lf 1335403)))) (node (node (node (node (lf 1335431) (lf 116560312827956) (lf 1335431) (lf 1335431)) (lf 7315234853) (lf 14698602707) (lf 1720444884026638398)) (node (lf 11745239183) (lf 101716973740197) (lf 12913288357382577635406) (lf 3326251)) (node (lf 102814874558611) (lf 8523341871) (lf 128108608413863) (lf 3293533)) (node (lf 125905424130181) (lf 1695949) (lf 202317387923504) (lf 3506559))) (node (node (node (lf 11074084997) (lf 16913031292) (lf 11074084997) (lf 11074084997)) (lf 4228243495) (lf 117112082825364) (lf 3195139)) (node (lf 10134659219) (lf 170428463464486) (lf 14967038159) (lf 3277117)) (node (lf 6936696433977169445004) (lf 1859779) (lf 893035) (lf 3506533)) (node (lf 88859811084653856798556166) (lf 7315496973) (lf 3080313) (lf 10469269532))) (node (node (node (lf 13355835527) (lf 139652339056726) (lf 13355835527) (lf 13355835527)) (lf 3288719401) (lf 14564384981) (lf 3391763)) (node (lf 5704491029) (lf 9224227824150620029082) (lf 140751985574048) (lf 3375433)) (node (lf 999903581619568782) (lf 1026937276964839618) (lf 110016824868412175078228012) (lf 3375473)) (node (lf 101716168335497) (lf 7449862223) (lf 8389615675) (lf 12080021539))) (node (node (node (lf 92918464454791) (lf 17046683755) (lf 92918464454791) (lf 92918464454791)) (lf 434227) (lf 68725718605909) (lf 3326245)) (node (lf 954848892909928580) (lf 95509714816837451367415836) (lf 130307766132901) (lf 3277139)) (node (lf 1351717) (lf 127008023044231) (lf 110621361574202983892762670) (lf 3506553)) (node (lf 10994736881380318609442) (lf 663629) (lf 1711436586065690684) (lf 16912449571)))) (node (node (node (node (lf 873787397950718084) (lf 12080472116) (lf 873787397950718084) (lf 873787397950718084)) (lf 12685025453) (lf 1744981) (lf 1153061709118554334)) (node (lf 13892706439) (lf 103916265447573) (lf 17114587355) (lf 3391797)) (node (lf 33537050976269) (lf 17114325167) (lf 1071984270166999206) (lf 3277151)) (node (lf 6641602578041397330052) (lf 1695939) (lf 811091) (lf 92368640737296))) (node (node (node (lf 11074183301) (lf 126458065109076) (lf 11074183301) (lf 11074183301)) (lf 7449600047) (lf 1540282755446358086) (lf 3293443)) (node (lf 12013723795) (lf 1531963) (lf 17248805081) (lf 3440961)) (node (lf 846764701413179532) (lf 5167947781) (lf 1941739) (lf 3424615)) (node (lf 783718705347707014) (lf 14027432077) (lf 3080313) (lf 13087506460))) (node (node (node (lf 7305658333200028598407) (lf 136354743648356) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288703017) (lf 136354006221012) (lf 3375385)) (node (lf 46731190509573) (lf 8389107771) (lf 15504023779) (lf 3490121)) (node (lf 1319069) (lf 1630279) (lf 139104127393965) (lf 3482023)) (node (lf 128105521160357) (lf 14966989007) (lf 17114833147) (lf 14228414548))) (node (node (node (lf 92368641532036) (lf 139654889193596) (lf 92368641532036) (lf 92368641532036)) (lf 417811) (lf 51132995575837) (lf 3326247)) (node (lf 117657878806662) (lf 103915996946589) (lf 1062977070778040484) (lf 3473749)) (node (lf 55528894308389) (lf 4765294601) (lf 140203773255855) (lf 3375485)) (node (lf 1925293) (lf 14027432081) (lf 140754468946156) (lf 98967321215016))))) (node (node (node (node (node (lf 155655) (lf 126455112319016) (lf 155655) (lf 155655)) (lf 1925307) (lf 5704933395) (lf 2089087)) (node (lf 95118293082253) (lf 33538661834789) (lf 12839492372788973043740) (lf 3506473)) (node (lf 18790645768) (lf 1135011022429913260) (lf 56631493189671) (lf 3424599)) (node (lf 88255274378863047984037892) (lf 180325276237832) (lf 7449976881) (lf 3506557))) (node (node (node (lf 1409392645) (lf 14228676692) (lf 1409392645) (lf 1409392645)) (lf 15906349229) (lf 12544200348022960848916) (lf 141304359002361)) (node (lf 6493974569610265067656) (lf 846776247694688404) (lf 17114587343) (lf 3359031)) (node (lf 88521223397525) (lf 21475344444) (lf 128108608659625) (lf 3162467)) (node (lf 25841275035655) (lf 1679437) (lf 2056403) (lf 125353990062096))) (node (node (node (lf 2617319431) (lf 139652204838996) (lf 2617319431) (lf 2617319431)) (lf 16040468655) (lf 122610110881991) (lf 3482023)) (node (lf 1220629) (lf 12685107379) (lf 14564335777) (lf 3178821)) (node (lf 12819062927) (lf 46734412128261) (lf 8389501029) (lf 3309933)) (node (lf 10920688686960707141640) (lf 1695823) (lf 140754200363224) (lf 10469859356))) (node (node (node (lf 1140924421) (lf 136354877866086) (lf 1140924421) (lf 1140924421)) (lf 401425) (lf 6376087635) (lf 3522841)) (node (lf 117108525670547) (lf 8389107765) (lf 1603340847750594596) (lf 3260747)) (node (lf 319523) (lf 6912794631) (lf 7449927759) (lf 3539315)) (node (lf 8560081976655523119240) (lf 13893165199) (lf 16846119099) (lf 15435874339)))) (node (node (node (node (lf 1335429) (lf 138549740404776) (lf 1335429) (lf 1335429)) (lf 4094042157) (lf 14430150867) (lf 1720444884832075870)) (node (lf 9731956871) (lf 1387141674136125460) (lf 1826911) (lf 3244331)) (node (lf 10537361555) (lf 8523341883) (lf 1612345298024710182) (lf 3178845)) (node (lf 125905692598437) (lf 876621) (lf 202317522370608) (lf 3408255))) (node (node (node (lf 4630814725) (lf 1597547) (lf 4630814725) (lf 4630814725)) (lf 3288719399) (lf 118761551708356) (lf 141304291885304)) (node (lf 7674638256168252850312) (lf 20804255794) (lf 14967070935) (lf 3506487)) (node (lf 88521223348365) (lf 1614019) (lf 136355080093864) (lf 3391845)) (node (lf 3154436103) (lf 6241755205) (lf 1728691) (lf 136349106503696))) (node (node (node (lf 11208302727) (lf 15772336214) (lf 11208302727) (lf 11208302727)) (lf 16040452239) (lf 972895731106496662) (lf 3178765)) (node (lf 46731190509587) (lf 16845889723) (lf 140752388292768) (lf 3211591)) (node (lf 855771900466610318) (lf 117111747289221) (lf 8389500973) (lf 3260783)) (node (lf 1333091880732491784) (lf 6375989319) (lf 2056315) (lf 139648446742556))) (node (node (node (lf 139273) (lf 16644923512) (lf 139273) (lf 139273)) (lf 97318457376912) (lf 16846151899) (lf 3178789)) (node (lf 117110136348821) (lf 68723570810925) (lf 1603340847750348836) (lf 3490125)) (node (lf 1368227) (lf 127008023109831) (lf 7449731119) (lf 3424633)) (node (lf 483373) (lf 1712209) (lf 68727732019261) (lf 1925283)))) (node (node (node (node (lf 1597575) (lf 117659824472116) (lf 1597575) (lf 1597575)) (lf 7315365933) (lf 14430134419) (lf 141304358985967)) (node (lf 13892722831) (lf 101716973740181) (lf 1576312102422495310) (lf 3391789)) (node (lf 120407060603027) (lf 8523341883) (lf 127008828350631) (lf 3342685)) (node (lf 99517413499013) (lf 1679555) (lf 1007715) (lf 3539327))) (node (node (node (lf 13221568645) (lf 17047249022) (lf 13221568645) (lf 13221568645)) (lf 3154436111) (lf 118761551593620) (lf 3227907)) (node (lf 10403094675) (lf 136901614280873) (lf 17114587351) (lf 3350935)) (node (lf 720662262378037388) (lf 1613893) (lf 909419) (lf 3539301)) (node (lf 127005338443943) (lf 100344827939109294114897932) (lf 3080313) (lf 10940022812))) (node (node (node (lf 11208417415) (lf 126459138850916) (lf 11208417415) (lf 11208417415)) (lf 3288719401) (lf 136903762043093) (lf 3522835)) (node (lf 3556941829) (lf 1548349) (lf 1859683) (lf 3408201)) (node (lf 999903581619536014) (lf 954875284410613892) (lf 139104127590605) (lf 3408241)) (node (lf 101716705222821) (lf 7449731087) (lf 8523833435) (lf 12080930868))) (node (node (node (lf 92918464454789) (lf 17047576702) (lf 92918464454789) (lf 92918464454789)) (lf 3959857203) (lf 51133398294557) (lf 3211559)) (node (lf 954862087049461892) (lf 103916399665309) (lf 128108474179749) (lf 3375445)) (node (lf 29140078370853) (lf 963883583311200390) (lf 140203773452495) (lf 3539321)) (node (lf 1433773) (lf 5436448785) (lf 1711436586065559612) (lf 16912769148)))) (node (node (node (node (lf 1089541) (lf 15772057652) (lf 1089541) (lf 1089541)) (lf 15906250925) (lf 51132995510293) (lf 1153061709118554302)) (node (lf 13892968591) (lf 101716973625493) (lf 1827035) (lf 3424565)) (node (lf 51129237020685) (lf 139650796044462) (lf 1044962122311188646) (lf 3293535)) (node (lf 8412490009117514285188) (lf 1794255) (lf 811059) (lf 98965710602256))) (node (node (node (lf 13221666949) (lf 14227955796) (lf 13221666949) (lf 13221666949)) (lf 91277957943850287122137102) (lf 188022797295698) (lf 3326211)) (node (lf 14161207443) (lf 4228358203) (lf 14967054497) (lf 3473729)) (node (lf 10805797015) (lf 6778691653) (lf 1958123) (lf 3457383)) (node (lf 1035923583015338118) (lf 15906480325) (lf 141303956185305) (lf 116558702215196))) (node (node (node (lf 1122313) (lf 138553766936676) (lf 1122313) (lf 1122313)) (lf 401453) (lf 1794139) (lf 3408153)) (node (lf 46732801187861) (lf 68723570860085) (lf 8634112179769926238370) (lf 3539273)) (node (lf 1319057) (lf 5839118407) (lf 1067481769849749676) (lf 3506545)) (node (lf 128105521225897) (lf 16040730831) (lf 16980599003) (lf 14362001443))) (node (node (lf 1155085) (lf 12550840499) (lf 68725718556701) (lf 3375401)) (node (lf 18790645768) (lf 139100905971885) (lf 1044961022799544484) (lf 3490133)) (node (lf 55528088969221) (lf 5436399625) (lf 1144045712696983726) (lf 3391869)) (node (lf 1433763) (lf 114912791199888) (lf 1153060609606910140) (lf 13087604776))))) (node (node (node (node (node (lf 1161947396767268868) (lf 11275165736) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 1053944579064430754) (lf 6107619411) (lf 69827243663455)) (node (lf 112710479126669) (lf 29140480991253) (lf 12839492372788972978204) (lf 3522857)) (node (lf 1269787) (lf 1135011022429847708) (lf 61029808136231) (lf 3473751)) (node (lf 88255274414891845003001860) (lf 180325276221448) (lf 7449747505) (lf 3539325))) (node (node (node (lf 4630618117) (lf 14362894422) (lf 4630618117) (lf 4630618117)) (lf 15906218125) (lf 1531274456545656852) (lf 17249067261)) (node (lf 7674566190327676371080) (lf 846777897163456660) (lf 1827023) (lf 3408183)) (node (lf 86322065875085) (lf 175926021685296) (lf 136904835915945) (lf 3309923)) (node (lf 2751782919) (lf 5436448837) (lf 2056371) (lf 126453501706256))) (node (node (node (lf 4764803079) (lf 125358687682646) (lf 4764803079) (lf 4764803079)) (lf 12819226791) (lf 118211661586583) (lf 3514795)) (node (lf 1946329107) (lf 12685107355) (lf 17248755873) (lf 3227973)) (node (lf 14966841499) (lf 55531042021381) (lf 7315693645) (lf 3342701)) (node (lf 1333091880732508196) (lf 5436465223) (lf 140754200363192) (lf 15771861020))) (node (node (node (lf 2751537157) (lf 138553901154406) (lf 2751537157) (lf 2751537157)) (lf 97318524493969) (lf 8255168603) (lf 3293467)) (node (lf 117110136283283) (lf 4094009373) (lf 13134568224772871192612) (lf 3293515)) (node (lf 417827) (lf 56630687948871) (lf 7449927727) (lf 3252619)) (node (lf 8560118005452542083208) (lf 16040845519) (lf 9372081034554964132026) (lf 15436374118)))) (node (node (node (node (lf 1597573) (lf 139649252048936) (lf 1597573) (lf 1597573)) (lf 7315267629) (lf 14698586323) (lf 1720444884832075838)) (node (lf 96216999387271) (lf 1387137825643986964) (lf 69825364451415) (lf 3260715)) (node (lf 12550643867) (lf 516143) (lf 1612349146650951718) (lf 3244381)) (node (lf 99517145063557) (lf 876635) (lf 1657385143260282928) (lf 3441023))) (node (node (node (lf 9463472261) (lf 1925315) (lf 9463472261) (lf 9463472261)) (lf 4228259887) (lf 118761551708308) (lf 3162371)) (node (lf 7674638256168252833928) (lf 20804157478) (lf 17114587355) (lf 3522871)) (node (lf 103914654638229) (lf 1630403) (lf 136355080077480) (lf 3424613)) (node (lf 6912598055) (lf 7315497029) (lf 137454121795762) (lf 138548129792016))) (node (node (node (lf 13355786375) (lf 136353804124246) (lf 13355786375) (lf 13355786375)) (lf 8781505959783715618958) (lf 999917878962077846) (lf 3522833)) (node (lf 1946329093) (lf 12550824091) (lf 140752388227232) (lf 3260743)) (node (lf 999887088542466190) (lf 125907840311429) (lf 68726792429645) (lf 3285391)) (node (lf 101716168335525) (lf 7449731143) (lf 8523849851) (lf 11274616867))) (node (node (node (lf 2751602697) (lf 16912449643) (lf 2751602697) (lf 2751602697)) (lf 97318323159184) (lf 14698569883) (lf 3227941)) (node (lf 117110136283269) (lf 68723570810909) (lf 130307497681061) (lf 3359055)) (node (lf 1466531) (lf 118211393151111) (lf 69826438291535) (lf 3449251)) (node (lf 483375) (lf 663631) (lf 68726792364093) (lf 16643981347)))) (node (node (node (node (lf 1335443) (lf 125356405981236) (lf 1335443) (lf 1335443)) (lf 90673421238059478307602444) (lf 14698569875) (lf 141304358985951)) (node (lf 113811198713999) (lf 99517816152213) (lf 1576329145188302926) (lf 3457327)) (node (lf 14698111123) (lf 8523341871) (lf 131407143297191) (lf 3211615)) (node (lf 125906229502117) (lf 1794253) (lf 1007699) (lf 85771570872336))) (node (node (node (lf 11074117765) (lf 117661971955796) (lf 11074117765) (lf 11074117765)) (lf 7449468967) (lf 1761367) (lf 3252619)) (node (lf 12013707411) (lf 12416614568) (lf 17114587343) (lf 3375425)) (node (lf 846764701413228692) (lf 5704884293) (lf 876643) (lf 3359079)) (node (lf 127004935774343) (lf 14027432133) (lf 3080313) (lf 92369446043676))) (node (node (node (lf 13355901063) (lf 15301697636) (lf 13355901063) (lf 13355901063)) (lf 401455) (lf 16711885015) (lf 3277077)) (node (lf 5704425477) (lf 4094124085) (lf 6913040483) (lf 3424585)) (node (lf 999903581216882830) (lf 1026932878448541828) (lf 139104127590573) (lf 3441009)) (node (lf 128104984289445) (lf 100949364644900102929432590) (lf 8523833403) (lf 1597603))) (node (node (node (lf 92368171745412) (lf 138555109113976) (lf 92368171745412) (lf 92368171745412)) (lf 3557187603) (lf 68725718605853) (lf 3227943)) (node (lf 14429642899) (lf 139100906021045) (lf 130307497435301) (lf 3391829)) (node (lf 55528357437477) (lf 1035941177349128326) (lf 140203773452463) (lf 3187075)) (node (lf 1417379) (lf 663569) (lf 14020088513050138345532) (lf 17046683683)))) (node (node (node (node (lf 1409359877) (lf 136351522422836) (lf 1409359877) (lf 1409359877)) (lf 12684992677) (lf 1531274456545771588) (lf 1153061709118423230)) (node (lf 10035389090457605734408) (lf 846777897163571364) (lf 14967038159) (lf 3473717)) (node (lf 51131384569877) (lf 4228358193) (lf 1071984270166769830) (lf 3318163)) (node (lf 8412526040113556504708) (lf 1925327) (lf 679987) (lf 13087408144))) (node (node (node (lf 13221798021) (lf 15772319828) (lf 13221798021) (lf 13221798021)) (lf 11879702695) (lf 188022327492678) (lf 3350935)) (node (lf 12013756563) (lf 4094124083) (lf 17248805073) (lf 3506497)) (node (lf 12819112087) (lf 5704818693) (lf 1925347) (lf 3506535)) (node (lf 1384489) (lf 13758931085) (lf 141303956185273) (lf 117658213859356))) (node (node (node (lf 2751537159) (lf 139653278580836) (lf 2751537159) (lf 2751537159)) (lf 3288670225) (lf 6376104027) (lf 3424537)) (node (lf 46732801122309) (lf 68723570860061) (lf 1876069) (lf 3162443)) (node (lf 10805813393) (lf 6912860231) (lf 1135037413930401964) (lf 3539313)) (node (lf 128105521160329) (lf 14027448463) (lf 16980598971) (lf 14362632278))) (node (node (lf 9887797121271134789636) (lf 12148170899) (lf 68725718491165) (lf 3408169)) (node (lf 2293780) (lf 139100905971869) (lf 1062975421309026468) (lf 3539285)) (node (lf 55528894341157) (lf 5436383241) (lf 1076488969238724782) (lf 3416479)) (node (lf 1532079) (lf 1728595) (lf 140754468946108) (lf 116559507521576))))) (node (node (node (node (node (lf 1106053) (lf 15771959336) (lf 1106053) (lf 1106053)) (lf 1417261) (lf 5839151123) (lf 69827243532351)) (node (lf 918828891648401540) (lf 33538661720085) (lf 105181121517887267174711324) (lf 3162411)) (node (lf 1270064576834273307) (lf 1564735) (lf 1612349146651181126) (lf 3490135)) (node (lf 88255274414894044026257412) (lf 647245) (lf 7315529777) (lf 3359103))) (node (node (node (lf 2483200005) (lf 15302418532) (lf 2483200005) (lf 2483200005)) (lf 8707709976289488437388) (lf 117112149942421) (lf 17249067257)) (node (lf 7674638247921714299016) (lf 4228276263) (lf 2089183) (lf 3424567)) (node (lf 103914386186389) (lf 21475344432) (lf 136904835899561) (lf 3342691)) (node (lf 6912548903) (lf 6241787981) (lf 1859795) (lf 9664552976))) (node (node (node (lf 4765048839) (lf 126458199326806) (lf 4765048839) (lf 4765048839)) (lf 16040452263) (lf 999917878962176198) (lf 3547567)) (node (lf 3556941843) (lf 16845873339) (lf 140752388292816) (lf 3293509)) (node (lf 14966513807) (lf 11953940565911115702276) (lf 7315693613) (lf 3162479)) (node (lf 1333088032240467976) (lf 6376005711) (lf 140754200232120) (lf 136349911810076))) (node (node (node (lf 73733) (lf 139653412798566) (lf 73733) (lf 73733)) (lf 97318390276241) (lf 6376087579) (lf 3326235)) (node (lf 99516339626117) (lf 8389107757) (lf 1603336999258325028) (lf 3342667)) (node (lf 811043) (lf 56630687883271) (lf 8523735119) (lf 3375481)) (node (lf 8560118009301034107016) (lf 16040714383) (lf 2072701) (lf 1925155)))) (node (node (node (node (lf 1204359) (lf 13087703092) (lf 1204359) (lf 1204359)) (lf 4094009381) (lf 14295916691) (lf 1720444884831944766)) (node (lf 113809185431687) (lf 1387141674136010772) (lf 69825364418639) (lf 3309867)) (node (lf 14698127515) (lf 1040447) (lf 131407277777095) (lf 3277149)) (node (lf 125906229469349) (lf 1486246157188972620) (lf 202317522141232) (lf 3473791))) (node (node (node (lf 10000343173) (lf 16644595832) (lf 10000343173) (lf 10000343173)) (lf 7449485359) (lf 972894631594852500) (lf 3187075)) (node (lf 10109185075051814354963) (lf 20804255782) (lf 140202699579599) (lf 3359035)) (node (lf 103914386137229) (lf 1728707) (lf 1925227) (lf 3457381)) (node (lf 6912532487) (lf 7315628109) (lf 2039929) (lf 139647641436176))) (node (node (node (lf 10134610055) (lf 138552827412566) (lf 10134610055) (lf 10134610055)) (lf 1450033) (lf 999917328870719638) (lf 3358995)) (node (lf 3557007381) (lf 16845856923) (lf 1153043564894748832) (lf 3342663)) (node (lf 999903581619568790) (lf 125908377182341) (lf 68726792429613) (lf 3342703)) (node (lf 101716705222823) (lf 5302181903) (lf 8389615707) (lf 11275624488))) (node (node (node (lf 335881) (lf 16913358972) (lf 335881) (lf 335881)) (lf 1466419) (lf 1126021967331868826) (lf 3309861)) (node (lf 810733704834072708) (lf 68723570745373) (lf 130307766132933) (lf 3227987)) (node (lf 1859747) (lf 127007486173319) (lf 69826438291503) (lf 3473785)) (node (lf 876591) (lf 5436465169) (lf 1711436586065690716) (lf 16644333688)))) (node (node (node (node (lf 1597587) (lf 126455917625396) (lf 1597587) (lf 1597587)) (lf 11879686309) (lf 8043744303020015894674) (lf 141304358887615)) (node (lf 11745222791) (lf 103916265447589) (lf 14967070935) (lf 3375413)) (node (lf 1286173) (lf 17114325179) (lf 1071984270166999238) (lf 3244383)) (node (lf 125906229436549) (lf 1925325) (lf 1007667) (lf 10939924496))) (node (node (node (lf 13221601413) (lf 125358553464916) (lf 13221601413) (lf 13221601413)) (lf 4228243471) (lf 52232641470535) (lf 3260675)) (node (lf 14161191059) (lf 16644513960) (lf 14967054545) (lf 3408193)) (node (lf 846764701413228684) (lf 6778626117) (lf 1007723) (lf 3408231)) (node (lf 127005338427527) (lf 15906513101) (lf 3080313) (lf 98966515908636))) (node (node (node (lf 13356032135) (lf 15772450916) (lf 13356032135) (lf 13356032135)) (lf 3288703017) (lf 16711885013) (lf 3293461)) (node (lf 5704687637) (lf 4094124061) (lf 13060772241828668530722) (lf 3457353)) (node (lf 10805813393) (lf 1026937276495052932) (lf 130307497500845) (lf 3457393)) (node (lf 101716168319113) (lf 14027448519) (lf 8255135803) (lf 14227767331))) (node (node (node (lf 92368641532038) (lf 139654620758136) (lf 92368641532038) (lf 92368641532038)) (lf 483379) (lf 68725718556749) (lf 3309863)) (node (lf 14429642887) (lf 139100906021021) (lf 1062977070778040516) (lf 3424597)) (node (lf 29139809902597) (lf 5436399685) (lf 131407143362735) (lf 3219847)) (node (lf 1532077) (lf 14027448465) (lf 1711436585126035516) (lf 17046986878)))) (node (node (node (node (lf 2483101701) (lf 138550545711156) (lf 2483101701) (lf 2483101701)) (lf 11611185293) (lf 1531274456545771540) (lf 1153061708313116862)) (node (lf 114908697043081) (lf 846777897163571348) (lf 17114587351) (lf 3506485)) (node (lf 10478020865789331144716) (lf 175926021685296) (lf 1071983720075411622) (lf 3342687)) (node (lf 1368103) (lf 1794243) (lf 1666398938913718322) (lf 116557896908816))) (node (node (node (lf 7231862348606289805445) (lf 136353669906516) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12819243183) (lf 188022797295686) (lf 3416479)) (node (lf 14161240211) (lf 94905178124558541550665754) (lf 17248805025) (lf 3522881)) (node (lf 10403111055) (lf 6778560517) (lf 2056427) (lf 3539303)) (node (lf 26940786663461) (lf 15906480269) (lf 141303956054201) (lf 125354795368476))) (node (node (node (lf 73735) (lf 15435915366) (lf 73735) (lf 73735)) (lf 401449) (lf 8255152219) (lf 3473689)) (node (lf 83418980840616371454885892) (lf 4094074925) (lf 55531981545509) (lf 3195211)) (node (lf 1335331) (lf 6912925767) (lf 1957999) (lf 3359091)) (node (lf 6789194545579406164104) (lf 14966972615) (lf 17114816731) (lf 15301640227))) (node (node (lf 86321394720901) (lf 837768498751226002) (lf 12839492372788973043788) (lf 3424553)) (node (lf 18790645768) (lf 139100905906333) (lf 1062977070777794724) (lf 3359063)) (node (lf 55528894275589) (lf 180325276237892) (lf 1144045712696787118) (lf 3441021)) (node (lf 1925295) (lf 5839167571) (lf 139105000063164) (lf 117659019165736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa9243dc35f0871 0x64e073819305f2 0x21f6073818d0549 0x10ea43fc5cd0c1d) (w 0x165420e488187fe 0x1dfc37c88838bde 0x1cb439786410c86 0x190e2a1833b09d6)) (q (w 0xfa2442c5950c1d 0x90c252815300aa 0x1df43954887847e 0x10fa445c7531113) (w 0x223632c86490dfe 0x35c145488f8202 0x111a449c2711123 0x1e2437f4895895e))) (q (q (w 0xab244cc6d1112f 0x1a8a44dc50b0b36 0x227e32c889d8f12 0x228613880fd0556) (w 0x1df43bd48a381ae 0x229e2d48518914b 0x156a454c5610c19 0xeec151818f0312)) (q (w 0x29a455c5ab084e 0x22b61d08089011e 0x1962457c5a30c31 0x40421d88b1912e) (w 0x165c15548b380d6 0x1e3435588b58c1e 0x1c0c38386410c8a 0x129424d83a0916f)))) (q (q (q (w 0x22ee2ce843a9173 0x10b401d80e30031 0x168c21648bd8856 0x9c415548bf8bf2) (w 0x230e2ec85f89183 0x1e1a462c3ff083d 0x23263bc88c78f12 0x17bc465c8a50ea5)) (q (w 0x33c14548cd8b12 0x1674468c2e1119f 0x235631188c291a7 0x235e40e881f1042) (w 0x19a246cc4d50a0d 0x1e243b346698efa 0x1bca46dc5b50f0e 0x1ada46ec6ff0f12))) (q (q (w 0x1ddc36f48df8efa 0x238e2ec85fc91c3 0x167a472c8dd0841 0x170a3afc6490ebe) (w 0x1db434d48e78c46 0x23ae259844891d3 0x23b639d87590e09 0x139a477c89d0d2d)) (q (w 0x1df437a48f18b32 0x19043b585b491e7 0x23de46f869891eb 0x1a6414648f9863e) (w 0x1db437b48fb8c7e 0x23fe250844891fb 0x10e4480c5950c15 0x24162ec85fa9207))))) (q (q (q (q (w 0x6240c788570409 0xc3c307490782d2 0x242e0da80589213 0x238a486c7890d69) (w 0x227435a490f8c4a 0x244e19382a91223 0x8ce11b82330551 0xa3211bc3bf0bfd)) (q (w 0x1e243a8491584e2 0x1b9248cc735122f 0x7c41c7868f0e3a 0x247613e829e9237) (w 0x240a48fc0e50031 0x17f21e7c3cf07a6 0x18f434843d385a6 0x1df43b4469183e2))) (q (q (w 0x24862da89038d32 0x102c2164923922a 0x249e17e85fc924b 0x1a62494c2170409) (w 0x20bc00c492b8efa 0x1c8434f482f8fde 0xa34497c6fb125b 0x1d6437c49318842)) (q (w 0x139c21089338e5e 0x24de0858018926b 0x1bea486c90d0f0d 0xacc2e249398e42) (w 0x24f62a086009277 0x1ae449fc76d0ed5 0xc9c4a1c5b31283 0x251e4798768928b)))) (q (q (q (w 0x1ca44a4c7890e69 0x25362ed846e9297 0x7c24a7c59d0841 0x245c3c3468f8d1e) (w 0x2546308858f122f 0x11ba4a9c9170c19 0x16c2089c4150226 0x24344544947928e)) (q (w 0x255e442843a92ab 0xab2488c9110645 0x1dfa4acc6490d46 0x256e14588e991d2) (w 0x17ca4aec76d0efd 0x3b448f495f91d2 0x258612f8328923f 0x17924b1c24f0651))) (q (q (w 0x7fc0fe846b0c2a 0x259644e87788c2b 0x1ad432486a3055d 0xaa24b4c32712cf) (w 0x2444154496b861e 0x237c3bd496d861e 0x1ae24b7c32311bf 0xca44b8c67f0eda)) (q (w 0x25d61dd855c92e7 0xa224bbc5e30b59 0x1674145497992be 0xdcc20588bc92f7) (w 0x22f602b816b065a 0x1e34381c76d0e05 0x1b524bfc43912fb 0x176430c49818eda)))))) (q (q (q (q (q (w 0x1a9e3b686a69307 0x1d9431949858f1a 0x2626002868b130f 0x13dc27d82210ab9) (w 0x86c11081e69317 0xbec102498d8aba 0x263e3b6867e85f7 0x1b8217dc2f505f5)) (q (w 0x261e1c78005130e 0x138a4c8c2710511 0xb4c2f849938b26 0x1bd43be86d2932b) (w 0x244e1878912932f 0xc9a4ccc10f08dd 0x154c27c499b861e 0x267e2cd82a8933b))) (q (q (w 0x8124d0c2710551 0xc6a17bc2f705fe 0xbfe0a9814d0592 0x25d231dc63d0c75) (w 0x13e40f384fb0436 0x138231ec2b3031e 0x1cac20e89758b32 0x1de237ac63f0dea)) (q (w 0x1c8438349a3912e 0x24724d3c6ab134b 0x21f400c891d81c2 0x26ae0bc81c49353) (w 0x26824d6c5cd0bdd 0x176c2d649af861e 0x26ce171828a9363 0x17ca4dac3ff0871)))) (q (q (q (w 0x23dc191496f92de 0xb8c4dcc28b136f 0x170a4ddc0d704e2 0x170a4dec61f0886) (w 0x1a8c4d049bf88a6 0xb8c19186b50c92 0x1edc04180a69383 0xc8c03582e90f36)) (q (w 0x192432c86b50202 0x27064e082af0d46 0x6e24e1c3df06e5 0x187a0e7c23d039e) (w 0x1784102423d9386 0x271646f85f09387 0x7224e3c2e30652 0x97c0e4497392e6))) (q (q (w 0x272e4d382ac9393 0x17c24e6c6470db5 0x274617189cf8a96 0x1a0c4e9c7210db1) (w 0x275e2c185f093ab 0x40c331c6470cc5 0x97c2a189c693b3 0x2776037838293b7)) (q (w 0x10724efc33b0849 0x3443db49e18676 0x279647e877e93c7 0x150419985ef084a) (w 0x107a4f3c4f909f6 0x1bec4f4c5f30b2a 0x1a7c32086450efe 0x18cc00246458d36))))) (q (q (q (q (w 0x1bdc20f46338c6a 0xa2c3bf859d0c82 0x40a31ac6450be6 0xb8c31a46418cb6) (w 0x1a6e2a185ee8c6b 0x138237bc06f0205 0x4340a749eb8a86 0x27be16985f293db)) (q (w 0xe024bbc41112ed 0xcec40a49f180de 0x18d606b863493e7 0x10924fac3ad0bdd) (w 0x191c34249f78186 0x1ab632386ac93f3 0x24524fdc1b30409 0x191c35049fd81ae))) (q (q (w 0x26264c481f08d43 0xa2a4ffc0d10205 0x35c2cb86458c8a 0xab231ac63505c6) (w 0x1a2c0f84a018b3a 0x280e4f2841e8d17 0x164c2704a058bde 0x1b86370838e940f)) (q (w 0x282617c82f30409 0x1d5a505c8df0bed 0xcec1bf47578eb2 0x283e2d282a2941b) (w 0x28462ef84ad1331 0x196a509c05b0205 0x1b4a50ac6990efa 0x97c4d54a179112)))) (q (q (q (w 0x2866444867c9357 0x1afc2c886470eb9 0x286e01880748c8f 0xa3250ec21d053d) (w 0x1d6436b4a1f81ae 0x278a510c65f0daf 0x2f413f49e381ae 0x288e5108102817b)) (q (w 0x2422512c30f1145 0x1a8c3c3896b0b2e 0x1fc09c4a278c92 0x28ae35c83269453) (w 0x1e62168c10d05a1 0x13e2516c06f00d6 0x165c3074a2f8aaa 0xabc44f81009463))) (q (q (w 0x28ce479865a913f 0x18b6317862d0009 0x402317c2b31351 0x1bfc32489a98cb2) (w 0x28d644b86968c93 0x197c51bc7590d01 0x28ee458843c9473 0x28fe1ff8a3d81fa)) (q (w 0x9c4520c9cb0879 0x29163508a1e9487 0x3f24e1c53f1385 0x292620f8a479466) (w 0x287a525c9ef053d 0xc8a526c16102ca 0x43c1d04a4f85d2 0x19763b6865c94a3))))))) (q (q (q (q (q (q (w 0x295607e8a538d72 0x30c07e4a57864e 0x296e02d810094b3 0x186a52ec0d1147d) (w 0x5ac0e74a5f8bb2 0x298618382ae839f 0xc02531c32d06e5 0xa32532c2c50446)) (q (w 0x19c0814a67942a 0x29ae13882ac94d3 0x1122536c0c30859 0x5ac0dc4a6f8816) (w 0x10f2539c05714e3 0xd3c27d4a759402 0x1a8c37f8a7494ef 0x29ee037810094f3))) (q (q (w 0x103c151803d0031 0x247c21684330b56 0xca4529810094fb 0x1734187896e94ff) (w 0x6cc504862e92df 0x1dec2f7462f82d6 0xb8c2f84a818c7e 0x2a1606981029507)) (q (w 0x298a543c10b0269 0x98c53f4a8980ae 0x20c0544a8b80d6 0xa2c2cb85f2951b) (w 0x18fe31f86990ef6 0x1dee54484531179 0xa2a45ec9590d2d 0x24b607e8661125a)))) (q (q (q (w 0x2a3e1708a89819e 0x4e409a807f126d 0x288408049378852 0x2a4e1a784329523) (w 0x3f254ac1570f5d 0xc5c3104a978cb6 0x1c8439884ea9533 0x2a763c4867a9537)) (q (w 0x43c09a46a38d46 0xbb406d8644953f 0x2a86059814c8c8b 0x16b24dbc9b70511) (w 0x1c52167c2cf059a 0xc0a470c38f11c2 0x178454c42c5858a 0x2a8e12e83289533))) (q (q (w 0xac4552c9a70879 0x2a9e48b858a8563 0x17344844aa98c16 0x9144de823c9557) (w 0x15c196816b0372 0x26f61ff8a42847b 0xf8c30f83071381 0xcb41b983df07ae)) (q (w 0x290c1ff88409383 0x270440f884f08ae 0x67c2ec89c30b86 0x270602b835902d6) (w 0x2704556c4a70c31 0x8f449d81b303a2 0x15c28a8511039e 0x7464ad85f0839f))))) (q (q (q (q (w 0x14440e784550b85 0x210a0e7c5110b8a 0x115422b8851137a 0x14561ac85c3047b) (w 0x29e43c4867b1391 0x170c037845510a2 0x1454410893b101a 0x14440e7819f06b2)) (q (w 0x1d6432f8102839f 0x262a28ac1c90d02 0xe041b983330722 0xdce196835908aa) (w 0x54c0a783e314a1 0x1322340c32d1172 0x1bc4b9495b8942 0xff4521885092e7))) (q (q (w 0x1f2c3bd842d06d6 0x224c06180cf1086 0xb8c1ac819f0516 0x9c40e7862910f2) (w 0x8f4138819f117a 0x13e211ec359033e 0x22f627d877b8776 0xcec0e489d50701)) (q (w 0x27061ac89bd80de 0x13844eac3330865 0x1dfc39585f10b26 0x19fc33e876d0efa) (w 0x67c48f806f0392 0x97c02b832d02d6 0x73c31488790a86 0x14442e482b3101a)))) (q (q (q (w 0x210a395c23d1042 0x97c0cf872b1382 0x14442e482b3101a 0x210a395c23d1042) (w 0x1cac16989c114fa 0x15c0b5832d033e 0x1724159880d04be 0x1cae11e88210a22)) (q (w 0x162a48fc25f12e5 0xfb427b85710a82 0x1b641c083830666 0x1a0c3b687210eaa) (w 0x1d2403781c90cfe 0xb9c0f886890eee 0x1cac42e891f05b2 0x6e4406822904be))) (q (q (w 0x5ac0cf85c90566 0x144c02b83590a02 0x18a443c87f510e2 0x144411e8821039e) (w 0x1a144e683728cff 0x1bc4de81c910ba 0x210c439835904be 0x29743e5437388ae)) (q (w 0x210c1b9880d0c5e 0x19fc22a845710a2 0xd640cf823d1042 0x144c2888057065a) (w 0x8f60e7862910e6 0xcec2fb89e50839 0x144652a832886e7 0xca2289c40b085d)))))) (q (q (q (q (q (w 0x11ec322462f85d2 0x1a643be8a968c8b 0x73c313823c8cff 0x8f63c48728839f) (w 0xa34342c59b09c5 0x23144f285f28d33 0x1b6617680db08f6 0x1452395c4530b91)) (q (w 0x1bc0e4451580de 0x247e4a9858a8e93 0x254e21e85990a0d 0x25ce068847b1189) (w 0x171a4dec4570b8d 0xfd41c149c188aa 0x290e04880aa939b 0x107a528c5610c15))) (q (q (w 0x8f43c34a7988f6 0x29f63b6878c8f0f 0x2abe29084d90a35 0x812558c0830271) (w 0x265c1c24ab38aea 0x2ade4ae872c956b 0x111a55cc49d088d 0x108255dc411092e)) (q (w 0x21da55ec33b11e2 0x237420f4abf8b9a 0x129c30e4ac19102 0x2b1619984fc9587) (w 0x280e23d8a030be5 0x23b421e4ac78b9a 0x2b1a565c50d1593 0x5c41524acd81a2)))) (q (q (q (w 0x2b461f0857e959f 0x4e250bca170701 0x15bc48d4ad3843e 0x1664285456d8ada) (w 0x2b5e44c838095ab 0x162c56cc76d0ea9 0x1d442c74adb8e72 0x2b6e56d850895bb)) (q (w 0x231456fc8dd0879 0x2b6a570c3ff06be 0x2b8e26a85610a86 0x166c390873d0a15) (w 0x164c28347078e0e 0x10f438382b095cb 0x108c4f285f48563 0x1cb63b6872c8e0f))) (q (q (w 0x17ea573c93309c1 0x29f439c45fb8a82 0x203c40d88b894fb 0x1cee3ac873a9173) (w 0x2ba61ff89f30841 0x1cd2575c4970995 0x150c2f84735953a 0x2bb61ac851e953b)) (q (w 0x1bea577c37d09d5 0x1cba37dc5431536 0x14842e4472f8eb2 0x1b5656c86d49537) (w 0x1b41fa83850b22 0x2bce2d2829e95e3 0x2bd621080c30bfa 0x5c42d285fb09d5))))) (q (q (q (q (w 0x1daa2fdc2a5053e 0x16c42f9895d92ba 0x10f257cc5cd15ef 0x225c3b34ad595aa) (w 0xd7c2d8843f15f7 0x16c457d843a95fb 0x236c43f4aff87fe 0x29be2288a6e9603)) (q (w 0x145a581c33309cd 0x30c5674b058abe 0x2c1e0868134959f 0x6e612280530371) (w 0x211a584c5611071 0x1bfa585c83907fe 0xcec21e84e7047a 0x24a211ec4d506be))) (q (q (w 0x13428d46ff847e 0x17bc46585909253 0x2c3e2d4829c961b 0xa82588c3f50709) (w 0xedc2684b138b52 0x18ee31d8004962b 0x1132586c5cd1619 0x86c27e4b17893e)) (q (w 0x2c6e03683849633 0x1f2a58ec2610f5d 0xd7c1584b1f88f6 0x2c8e23d85f29643) (w 0xa82592c1fd0609 0x24343084b27832e 0x163c36a83829653 0x1422595c3f50ac2)))) (q (q (q (w 0x251c53c4b2d89aa 0x287650e82a0965f 0x162a3b5cad90ed5 0x150c4e24ad98ac2) (w 0x1afe36086be9663 0x2cce3c98325864a 0x4e259ac3f50b21 0x13542854b37806a)) (q (w 0x172c2ff4b3986be 0x2cf62e685f29677 0x2b2e2b0835f1595 0x1842566c3ff1599) (w 0x1bec2104b3f94fa 0x1ce63b687388df7 0xe0a3b6c3ff1581 0x86c27c4ac19132))) (q (q (w 0x2d0e27785f89683 0xc9a5a2c5cd0c19 0xba43e04b479282 0xc1c30e4b4990ca) (w 0x2d2e2cb85cb0556 0x18725a6c5a109f9 0x2d3e4e18205062e 0x66a5a8c33b10b5)) (q (w 0x6e25a9c035043e 0x5a45a941b982d6 0x9fe0b6827e96a7 0x15f22f2c53f0bc9) (w 0x14ec2bd457d8a76 0xdd619683748af7 0xd4226dc33109b5 0xcbc20b43518656)))))))) (q (q (q (q (q (q (q (w 0xd4e1958352882f 0xd5a1aac32b06a9 0x5ac0dd43578656 0x15fe29d857e8377) (w 0x15722adc5390ab5 0x5a40cd455d8a72 0x6660b481988337 0x2f20cec1690339)) (q (w 0x5a437f40bd859a 0x1bfe29d8ad0859b 0x6c22a8c5310aa1 0x5840c041b182c6) (w 0x15c629985708303 0x60a26bc53509ad 0x5840c3418382c2 0x6160b08184830f))) (q (q (w 0x2632568c6291379 0x564340498d8a72 0x22ae29c88aa8d03 0x2bc21e7c48f079d) (w 0x14cc2b64af184c2 0x221e12088868adb 0x22b249bc32b126d 0x18e400248ad8026)) (q (w 0x18c631880048c73 0x2ba002c6370009 0x194405746378c9e 0x2be32980ae8c9f) (w 0x7c2328c68703e1 0x1a340f846538d12 0x856349821483e3 0xafa11dc6950475)))) (q (q (q (w 0x1b741c742bf8d5e 0x1a2636f838e8d0f 0xe3a346c6e3071d 0x1b9c1c746938dca) (w 0x1a5637583b2871f 0xf521d9c6e90765 0x1bbc20443d58dda 0x102637884088d5f)) (q (w 0x135a36ec72709ad 0x1c8c26b46df8e4a 0x1b8e3b0859e89af 0x18da2cfc7630b3d) (w 0x1e2415f46378f12 0xf563c483d4857f 0x852327c77d0c9d 0x1df437142158efa))) (q (q (w 0x8ee3ac823a8dc7 0x1a52330c7210cc1 0x1b0432646958e42 0x2be36080ae8c9b) (w 0x1942360c7750e8d 0x1dd434346518eea 0x135e3ba84d68d0f 0x194a318c7770c61)) (q (w 0x1ddc34446538eee 0x19b63b2866c8d13 0x1b1233ac7650ce9 0x1d9435746c58eca) (w 0x1b963a6874a8d5f 0x12366c74d0d99 0x1d340f840058e9a 0x1a363a6868c83e3))))) (q (q (q (q (w 0x199232bc71d0cad 0x1c7436346658e3a 0x1b9e38e87108d8f 0x18e2374c71d0e35) (w 0x1c7434946398e3a 0x19c635986708d27 0x19e2333c6b30ccd 0x20b400c46798d66)) (q (w 0xe661cc80188d67 0x62197c32f0031 0x20ac00c432b8656 0xcb619680188dd7) (w 0x62198c3310031 0xe7c00c43938726 0x1bb63fd8018873f 0x62377c8270031))) (q (q (w 0x20c400c46f19046 0x1c6e41980188e23 0x6238ec8250031 0x203c00c47219052) (w 0x1c963ce80188e47 0xe8200cc7b90031 0x1f541d04017802e 0x3600683a08e4f)) (q (w 0x1c9a009c0130741 0x1fac35943a18fd6 0x136e0b784da8d67 0x1baa05ec16d0179) (w 0x5bc19846eb8fd2 0x1b760b386dc8663 0x135a36fc1670dbd 0x1f3c37644d782ce)))) (q (q (q (w 0x1bbe3f086ee8ddb 0x1c42378c7d90de1 0x1fdc38d47118fe6 0x1c763ee871c8e37) (w 0x1c8a390c7e50e41 0x1e5c39247238fa6 0x663d980188e4b 0x24da31ec5270c79)) (q (w 0x1c456472782ae 0x1a660bc86988e8f 0xca23a5c54109f9 0xb8c3e4474d9286) (w 0x9cc4c4475985c2 0x5c417476184ea 0x1d8e435800d0026 0x164c35b888909c5))) (q (q (w 0x5e42a189db0652 0x1dd635682aa8ecb 0x128c00947778f26 0x88c2fe477d8932) (w 0x168c3cbc55b0f13 0x22fc21684330776 0x16cc481828a8f3b 0xa823eac2710f73)) (q (w 0xc8a3f5c18f04fa 0x2cd23fdc5b51282 0x205a407c2630a86 0xd84319482386be) (w 0x209621d843f080e 0x2172413c561102d 0x98c4a248298676 0xb8c17487b69057)))))) (q (q (q (q (q (w 0x1e5e3cb85f8905b 0x230c2ec842b0776 0x20ce45b88809063 0xfd42d8876b0b21) (w 0x97c17187648ed7 0x147c2af860c8ecb 0xaaa456c5a10b96 0xfac056490384de)) (q (w 0x250e5a98138926f 0x164c2f749db854a 0x2cd644488a509c6 0x261e2018401130d) (w 0x10925aac0d10849 0x2d660818b579466 0x1664152817109cd 0x2d6e212841d0186))) (q (q (w 0x24ac479894f0515 0x2d7e22985c696bb 0x66a5b0c5d90c39 0xa7414f80390442) (w 0x88630085fd0b4a 0x2cb25b1c5a50bfd 0x9ec1684b65834e 0x157c245861885a3)) (q (w 0x2da613b898896cf 0x162a5b5c1bd056d 0x7125b6c5310a66 0x26625b7c16302c2) (w 0x176c5b8c4ab0822 0x2dd6331875c96e7 0x9f420980f50181 0x4025bbc0e10216)))) (q (q (q (w 0x1d0c2a84b798cc6 0x9e415547438d26 0x2df651b876e96f7 0x30c2104b7f8b72) (w 0x12cc5b04b8191e6 0x2e162ce82aa9707 0x2de25c3c4b30c41 0x17742fe4b8980de)) (q (w 0xbc40f886b09717 0x1ac6045815285e3 0x19525c6c08b0655 0xef40444005800a) (w 0xeec01e8354971f 0x2e4e0d3850a9723 0xe125cac0eb0859 0x3b42164b978daa))) (q (q (w 0x2e6e06286389733 0x2e7626a85610a0d 0x2b25cfc6bf0651 0x165c1544ba180fe) (w 0x1bc19d83849747 0x2e9e0d282ac974b 0x21cc00680130e35 0x2eae2a085889753)) (q (w 0x2172358c0f70d61 0x14cc2c44bad89c6 0x138c3ef4baf8a62 0x2ece0b081671763) (w 0x21b245ac8c71169 0x2ed629885370be2 0x20dc5dbc5cd1539 0xdc1aa4bb99082))))) (q (q (q (q (w 0x3ac09c8431077a 0x2ef629b85ee9777 0x19ba5dfc5d10be5 0x20ba5e0c1870c72) (w 0x18325e1c0f501ee 0xa925e2c22d045e 0x2e8c5e24bc7856e 0x13aa5e4c22d0456)) (q (w 0x14d42714bcb8052 0x14ec12382fa979b 0x8ac1574bcf82d6 0x14c45de4bd1845a) (w 0x58c0b081c6977b 0x2f5610585f697a7 0x2f5e2a683410de9 0x2f4a5dfc2d9177d))) (q (q (w 0x281c2f74bd980de 0x2f762a683a517b7 0x2cb2002c00501bd 0x40a5efc22f0456) (w 0x1dba5f0c06501aa 0xf442834be38e5e 0x198c3b94be58796 0x16dc5f4c10117cf)) (q (w 0x2fb62cd82aa97d7 0x2f2a5f7c4d509c1 0xebc2754bcb82f6 0x3142434bf18756) (w 0x1a34319870f0192 0x16942fe44878dc2 0x166c2704bf38546 0x2fde1d784e097eb)))) (q (q (q (w 0x10c25fccbe70b71 0x2e243b94bfb8816 0xb4c1914b898b72 0x2f362988bcc97fb) (w 0x2ffe2a7820b0be1 0x17c2600c30b0645 0xf41954a07940e 0x153c4c98bfe9807)) (q (w 0x301606182a297ff 0x1bba603c05d0201 0x302600680170026 0x72a5eac20d17a9) (w 0x72a032c17b00ca 0x1dc2605c1031472 0x16e41c28c0d93a6 0x2dfe5bf81ca981f))) (q (q (w 0x300a4a1c943178d 0x5c42754c0382d2 0xe941d486f49823 0x14c429a84e09827) (w 0x305e2ea860c982b 0x3066155826f053d 0x220a60dc36b07d1 0x262260ec3a50752)) (q (w 0xb64600498985ce 0x94412b868e9803 0x34009871c983f 0x183a610c84b002e) (w 0x722611c6b5118e 0xc34612c32712e2 0x16843104c278342 0x30ae35f83229853))))))) (q (q (q (q (q (q (w 0x1072611cc230645 0x1ae41914c2d8802 0x294c0814c2f8cba 0x2ca659483269863) (w 0x1ad445ac89d1169 0x1cd40e44c33864e 0x197c36b8384986b 0x30e619f8380986f)) (q (w 0xe0261dcc31064d 0x23c420e4c3d8666 0x30fe006835491e3 0xc8a620c6ad0e7d) (w 0x9446134c43938a 0x21cc00b8ba8984f 0x102c229842c9753 0x311e3c98610988b))) (q (q (w 0x2412624c8891829 0x28e40804c4b8c46 0x2d82626c1c91473 0x18644394c4f8c46) (w 0x5a414e4c518a7e 0x14ec6284c5382da 0x31562d282a098a3 0x6262bc6cb06d1)) (q (w 0x138262cc0eb01da 0x2d4c0984c5b9112 0x22741554c5d8546 0xc8c2cb8c5f8d6a) (w 0x318e072832c98c3 0xb9c2a58a0b0651 0x319646f83289417 0xe8262cc0e518b1)))) (q (q (q (w 0xcc4196816d1362 0x22d618788b498cf 0x146c28b824714e1 0x28ae32e8a2a98d3) (w 0x30ca26dc53d09b5 0x69c6124c33861e 0x31b6124857c98d7 0xc9a637cb611306)) (q (w 0x162a4aac5cd12aa 0x1d5c2718b2d037e 0x31ce209832e98e3 0x4e263ac5cd0c15) (w 0x2de43ae4c77810a 0x31ee04880a898f3 0x31f60758a09053d 0xa8a63fc08b0145))) (q (q (w 0x71a640cb530b56 0xf6c2bf4c838d46 0x321e3678368990b 0x402644c6710301) (w 0x34453c4c8b80be 0x2f7e5ef8326991b 0x323e19b854d09c1 0xda2648c3bb06a9)) (q (w 0x324e1c2837f00be 0x325618681ad0551 0x18e464bc1af0559 0xf142834c998d1e) (w 0xdf40814c9b8792 0x2ac01680a8993b 0x327e2548446805b 0x2bda650c2110301))))) (q (q (q (q (w 0x73c28c4ca38b2a 0x180c652c517039f 0x32a61f08374994f 0xc3c1914cab8a1e) (w 0x15842e688cc995b 0x32be371878a919b 0x2aa62b085cd1551 0x2a72658c6290b8d)) (q (w 0x189c2e34cb3914a 0x150c2e6891e996b 0x32de20b85ac923f 0x1c1465cc7570b11) (w 0xfd45cb880e9977 0x32f62a18a06972f 0x1c1e2c985990e0d 0x165439889390845))) (q (q (w 0x108e38385f509c2 0xe022fac35f1655 0x150427f47078676 0x24a602589289657) (w 0x138265fc2e31979 0x143c2be4cc18a82 0xf7c1ba4cc387c2 0xd742834cc58892)) (q (w 0x15843084cc78ac6 0xf4279819a9993 0xa8450e819a89e7 0x332e2068430943b) (w 0x13da666c7670b61 0x112a667c52109b2 0xcec5aa4cd18816 0x334e1af843e96ab)))) (q (q (q (w 0x182a66ac5210b89 0xf3c1ea4cd78ace 0x231c44b856706b6 0xf564768506879f) (w 0x13544f54cd9887e 0x3376476850a99b7 0x17d248bc9170b11 0x114449245f580d6)) (q (w 0x2c460358b1099bf 0x254e44b894912a5 0x1832670c6d10705 0x2b9c2104a7d94fa) (w 0x339603589cc99c7 0x2c9a565c3ff1595 0x25d42104b2781ce 0x339e26a84e292eb))) (q (q (w 0x33a62e688db0c19 0xaac5bd81ad16d1 0x118c20f4b69855e 0x2bec2da4ceb88ba) (w 0x33b65f185b095f7 0x16d4677c89d0ecd 0x16b2679c2ab19e3 0x9c41454cf589b2)) (q (w 0x10ac01d842c99ef 0x2d5e5ab80fc99f3 0xba467dc47b12dd 0x33fe479841c99fb) (w 0xa9414f827d1805 0x340606780fc9807 0x1832601cc030861 0x24bc1454d0393ae)))))) (q (q (q (q (q (w 0x187c1258152925f 0x27be4f782a29a0b 0x341e2da8c5b0ed1 0x1322684c18f0545) (w 0x2bec21e4d0b82b6 0x303660685b495f7 0x33fe2da8cff0ed1 0xa2a686c3dd02a5)) (q (w 0x2f8c2734d0f81b6 0x13d42184be38b6e 0x344e253861e9a23 0xaaa68ac8970879) (w 0x17644934d17860e 0x2e7e5cf86da9a33 0x18a42ec83191585 0x347631489269a37))) (q (q (w 0x1cca68fc3f7099d 0x22c407e4d218d42 0x349622984489a47 0x138262dcc5b0e01) (w 0x115447f4d278f0e 0x1a7439784e69a53 0x34b662f83229a57 0x25ba697c55f0a0d)) (q (w 0xc3c3064d3185d2 0x34d629085c29a67 0x1d2269bc3eb0991 0x34e619386b9131e) (w 0x30d269dc6270b85 0x56c2674c3580de 0x111c02a84489a7b 0x350620584531a7f)))) (q (q (q (w 0x15fa2f5c5eb09c1 0x145c0db8d4387ca 0x3dc2274d458a36 0x2c5c6a2844c9a8f) (w 0xdc428d805308aa 0x352e029844a9a93 0x3536270888b0b11 0xe0444cc8990879)) (q (w 0x35460ac84ca9a9f 0x9c46a9c30f0555 0x355e24584c69aab 0x22fc21984ef0b85) (w 0x35660358100917f 0x31b630c8c6d0c39 0x1cfc6adc6ad12d5 0x33ce2cb8cf29abb))) (q (q (w 0xa8a6afc26f0b59 0x2aa6b0c29f03b2 0x168c69f4d63910e 0x2c5658a86009acb) (w 0x13326b3c2710dc5 0x103c2164d69894e 0x35b6112855c9ad7 0x25326b7c4d909f5)) (q (w 0x24bc2104d71892e 0x35ce1878320925f 0x35d624c85df08dd 0x233a468c27111a1) (w 0x168c2fc48cf85da 0xed41db8d778856 0x273e17389ce9af3 0x34f26bdc1590991))))) (q (q (q (q (w 0xfd42c74d7d894e 0x88c2ae4d7f84c6 0x360e2088d3e9b03 0x1ae26c2c5250b91) (w 0x97c2c74d879302 0x362e17185f69b13 0x311a6c6c2e30511 0x28cc07f4c478d5a)) (q (w 0x36461ba84469b1f 0x7226c9c1b503c9 0x10442244d95833e 0xa1614286e29b2f) (w 0x18626ccc6251185 0x122c2664d9b893e 0x367e17e82a29b3b 0xc8a6d0c42909f5))) (q (q (w 0x35c07e4da385c6 0x369e45d82ac9b4b 0x4c00680170de1 0xc5c1684da9907a) (w 0x11241b88c7285a3 0x22c4854c73889a 0x214099490b86e2 0x36b6121857e9b57)) (q (w 0xe026d7c3ff15f5 0x36c659c835f0382 0x36ce1d7845d071d 0x36d618983151235) (w 0x6626dbc4570b85 0x150c6834db9807a 0x17bc1d5837e9a0f 0x2a826ddc54907e2)))) (q (q (q (w 0x10446b84aa18162 0x36f63128ac29ae3 0x22ec1554dbf8b46 0x8126e0c897113a) (w 0x17f42fc82230582 0x371635686fc9b87 0x327a3b0c7610515 0x2e9c0c14c9f8822)) (q (w 0x1a3c34586390cda 0x372610885f69b8f 0x372e12583e70af9 0x24ac1758dc90511) (w 0x11c21e4dc9914a 0x1d9c3568897055a 0x1a8c5b74dcd8ee6 0x1cd45b74dcf92d6))) (q (q (w 0x1f8c1af825f0a16 0x37460b381630a42 0x1fc43fa85cd0b3d 0xab431486270d5a) (w 0xffc0b3816502c6 0x375619d84e69ba7 0x36360b081651b19 0x1f26e7c25f1b9d)) (q (w 0x2fe407e407d8762 0x8f61ff823c8763 0x3f25fcc5610fc5 0x28e45e94c2f985e) (w 0x97461d4bd380de 0x4ac0534c3b80d2 0xd7c285412b8156 0x2eca6ebc16702c6))))))))) (q (q (q (q (q (q (q (q (w 0x97c2a18b6f1432 0x149429087cd0fbe 0x1f7c2a18bb29bb3 0x59c0b08dd49bb7) (w 0x16e43f64ddd8fbe 0x378617487fa9bbf 0x2f9e2da8be70205 0x1f8a581cb030861)) (q (w 0x240421d4dd79bae 0x1fd4678896a9203 0x37962d582a09bc7 0x33be2db8cef0559) (w 0x1fd26f3c16502c6 0x378c3f64dcf9b9e 0x5940b186290c4a 0x5940b182ac9bc7))) (q (q (w 0x1ec44ff87d69bd3 0x1fd42ec8d1d1b6e 0x1a0c44e866112d6 0x5940b181c70cf6) (w 0x171415987cd02c2 0x1bc6f387ed1bc6 0x378c2e282b30f9a 0x2ec23d8cde70fda)) (q (w 0x2d3c62585410aaa 0x1fd42538d1b05f6 0x1f9c0af816512d6 0x379c3f68de302ce) (w 0x19ec44e867d1112 0x5840b1806f038e 0xffc56887d682bf 0xd7c39e89a5087a)))) (q (q (q (w 0x1f7c3f187db1672 0xacc29385251382 0x1fb43d8815f0f9a 0x57e0b18de31bce) (w 0x28ba3d8c5270b89 0x2f4c3e647e7832a 0x1fb66f387ec9383 0x373a485c0711215)) (q (w 0x27fe0b281630c46 0x270259fcb3f0a11 0x256433d49c18566 0x18325b7c25f16de) (w 0x17344b5830f130a 0x57c3f8816502c6 0x2f4e1dd83529763 0x1ab41564c4b8066))) (q (q (w 0x2dbe5b787cc9b9f 0x27046f1c4551969 0x17246ec8bf89bcf 0x379c3fa8bb108aa) (w 0x27064e0815f0fe2 0x17125d8cdd91bad 0x374c3eb4bf98c4e 0x2ec42e285c908ae)) (q (w 0x1fc46f486a90e76 0x57e4e087db02be 0x2f624e0c25f0e91 0xacc5b74bb1946e) (w 0x1fb40b2816302be 0x2dbe1f08a6282bf 0x24ac6c64bd98a32 0x376a6e9c15f0fa2))))) (q (q (q (q (w 0x36343e84dd78a4e 0x1a946f44d8d82be 0x23bc6f44dd39ba6 0x1f440b089fd11df) (w 0xb4c49e4dd982be 0xefc112855a9bb7 0x2ec65d8869c9bcf 0x37ae0af8a4d0fa1)) (q (w 0x1f5c6f6c6291b6d 0x37be6e987f11bb2 0x1a9449583d30511 0x17fc2d184309be3) (w 0xccc2a082d30186 0x25ac47d86a49be7 0x1f440b0816502c6 0x37446f748fb82be))) (q (q (w 0x2ecc6f984e69ba3 0x1a84444828d0512 0x1f8c59c873f0e6e 0x58c29385250fbe) (w 0x1f440b3816102ca 0x1fc46ec87d702be 0x180259ccdef1ba6 0x376c1444bb385a6)) (q (w 0x1a94495888909c6 0x59c0b081651bd2 0x1f344ff815f0fa2 0x27fe6e987f11672) (w 0x1f344ff8dd10fbd 0x248414449ff9672 0x37461328a429673 0x1fb26e9c3d909a1)))) (q (q (q (w 0xe9c2c847ed93fe 0x102c53649ff875e 0x1fb43ed8def88a6 0x1f440b08165051a) (w 0x23ea6f9cbb102be 0x1fb43ed8c450186 0x37d631387f491f7 0x1fb43ed89bf11f6)) (q (w 0x36346908dd691f7 0x363631187f11a43 0x1fc46f485d91be1 0x5840b28d8d1a42) (w 0x1f446f987cd11f6 0xccc21547f182be 0x1cdc44484e71a43 0x1fc43fa85610a12))) (q (q (w 0x149c29287df0fc6 0x58c6f987cd11f6 0x114c205816702c2 0x37d20b3c7ed0fb6) (w 0x1f440b185c3135e 0x58e34b889d02be 0x59c3eb85271bb9 0x1f6c22a81628fbf)) (q (w 0x2ec43e687df0fda 0x1f5a0b1c69d0e5e 0x377c0b181671bd6 0x59e67889a082c7) (w 0x16b23e6c03d06a5 0xb3c05e810f0bca 0x293422887d6859f 0x1f6c0b187730d42)))))) (q (q (q (q (q (w 0x58e0af87d10fda 0x5840b28a6d0519 0x102c0af87d102c6 0x1fb43ed8dd90fae) (w 0xefc6b6415f91de 0x58e2058d2482c3 0x36aa0b2c0f71215 0x14c46d947d182ba)) (q (w 0x1f6e23b8bd68faf 0x1d0a3efc6251061 0x8245ff47438a62 0x1fb612d8a0a8fc7) (w 0x1e21e7c48f079d 0x9b203bc077000e 0x238a03cc26b03e6 0xe9c609426b8c46))) (q (q (w 0x1fc61d38bdc84db 0xf3a3fac4771839 0x3345cd43cf87da 0x168c68848ef82be) (w 0xbf42fe860117e6 0x2e4421848fb81d6 0x249c5f986010b46 0x4e2485c0eb05fa)) (q (w 0x29363008a0b9bce 0x1d7a5c8c2711b9d 0x5fc1464b9b8dba 0x2ad655a841c9763) (w 0x4e25eec6251305 0x249a5ffcb5302b2 0xeec3004c138bb6 0x227444b8da6983b)))) (q (q (q (w 0xd7c51d80fe99e3 0x101c21e4a3b80de 0xa326b6c35f1a4b 0x1164265428d9a56) (w 0x3f445888809a57 0x267e4cf85089163 0x141a116c22f045a 0x369e26a8d8d86be)) (q (w 0x1252604c8571811 0x21c46d5c6890e2a 0x373e1af843c9b67 0xcdc6ebc54509c1) (w 0x3b46314dd98b32 0x2cc6598832898c7 0x10726eec2790559 0x2294479847713ea))) (q (q (w 0x17cc014898893eb 0x2294479841f083a 0x8240c3498982be 0x35c0648bc09bbf) (w 0x71c07f820901aa 0x2f060af806f0392 0x1882309c6130b59 0x264c54e4de78aea)) (q (w 0x147c29d8ab29bd3 0x374e6e984ca9567 0x113a6f5c6231305 0x8d42c74df1893e) (w 0x165466b422b8456 0x37ce228842a99af 0x16242c7820d0e85 0x102623184089beb))))) (q (q (q (q (w 0xc826fbc2e70be5 0x317e187827118be 0x2425080f518e5 0x151c48d4df9802a) (w 0x57c27384e3075a 0x174c246860a875b 0x37f60ad814c9bf7 0x246a6ffccf30c19)) (q (w 0x38060af848d091e 0x2242192c3250f09 0xfdc006489184e6 0x15542fc4e0387f2) (w 0x169c2184e058f2e 0x16d437a87689c0f 0x15b60af856c9c13 0x18c2316c15f0c59))) (q (q (w 0x57c4c3463182be 0x18ee0af863a930f 0x18e2319c15f0c65 0x57c347463982be) (w 0x1a460af86908d1f 0x1942345c15f0d15 0x57c329465182be 0x7c60af81f08ca7)) (q (w 0x246a412c15f1049 0x57c60f491b82be 0xbc60af82f0983f 0x12243c15f090d) (w 0x57c64c400582be 0x2da60af8b689933 0x1d826dac15f1b69 0x57c6e3476182be)))) (q (q (q (w 0x1494293885282bf 0x246c19b84e09b8f 0x18e433b81b09c17 0x383e346870e9c1b) (w 0x26e2708c6390d1d 0x30ac3c94e1381ae 0x60c31c866e9857 0x385e24786109c2b)) (q (w 0x22c270cc4551961 0x18ec1c74e1b81a2 0xca41848c1e9c3b 0x166c2844e1f8646) (w 0x388e4a482ad1c43 0x38963b987670d5a 0x1eea713c5a50bf1 0x4e2714c0d7019e))) (q (q (w 0x27ea112c2250446 0x285c27049fb82d6 0x1a1c3858480942f 0x31cc1ba844c9c57) (w 0xa2c0138e149c5b 0xf1c2c44e2f8512 0x1d9c46385670c16 0xc02718c76f0eae)) (q (w 0x343a719c1f303fa 0xcd470e4d0f85c2 0x38de07684309c6b 0x71471cc98f0f19) (w 0x17342b081a70c1a 0x2bb60cf8aec838b 0xe5c27b87cd09f1 0x147a3e6c53d0a72))))))) (q (q (q (q (q (q (w 0x2bb43a44e3b833e 0x38f629e853b13ba 0x245271fc19f0a31 0x5e40e54e418186) (w 0x240e481829c9c87 0x391628c80570a2d 0x351a723c53d0a76 0x2df40e44d4786e2)) (q (w 0x17344544b7d8b6e 0x392e2b0891e9c93 0x3642726c0d701fd 0x246a727cd410816) (w 0x30d42864e518a96 0x166c6c64c358ac2 0x395630d88729ca7 0x18ca72bc1a70391))) (q (q (w 0xd7c1bf4e59808e 0x27e44c08e3c9cb7 0x38f62c8875d0eaa 0xd4a72ec3590a39) (w 0x150c2c54e5f8076 0x14e429f85f89cc3 0x13e46dc84f69cc7 0x14f429c81f91b73)) (q (w 0x399616982a283f3 0xbfa733c30f1289 0x1d22734c05500a2 0x128469e4e6b93f2) (w 0x39b619d89f09a7b 0x13e2737ce6710d5 0x80c0ff8857120e 0x10f2738c53d0a72)))) (q (q (q (w 0x1dcc3568b85970a 0x21ca739c767112e 0xc1c1878e758c42 0x298a73bc53b0a7e) (w 0x102c6f94e7988aa 0x39ee2058cf89be7 0x39f645485931b19 0x246a73fc2870849)) (q (w 0x2e1c4394e81861a 0x129c3104b87861e 0x3a1601381809d07 0x14ec29f8307170d) (w 0x83c10984e2970f 0x14ec29f8d9a9d0f 0x14fc3138aac9b37 0xd9c56a4e898a76))) (q (q (w 0x3a2e075843295ab 0x17ba746c66d0d15 0x1d32747c5cf08e2 0xc1c6894e9185c6) (w 0x1bc0e54e938a76 0x3a5e03f80a49d2b 0x1d9c74cc8971b9d 0x39cc2da4e9b8b72)) (q (w 0x352e02b8d4a9d3b 0x246a3a7c6910e9d 0xa1c1944e9f8aca 0x14f429c84f89d43) (w 0x14647238a709d47 0x3a9e06880fc9d4b 0x3a92754ce6310dd 0x3a9629e81ff0a76))))) (q (q (q (q (w 0x3952488c9111181 0x14ec29f8307061e 0x206c17189111cab 0x34e2754cea90566) (w 0x14fc5564eab84be 0x69c7554aad8a76 0x201c75288611d5b 0x17c272ace551d52)) (q (w 0x39542e24ea98b9a 0x246a757c6291cab 0x97c4034eb184b6 0x1e4c35688c09d67) (w 0x3aca75ac30f1c92 0x3ace54e83211ce2 0x14ec28c819f135d 0x189c72a4eb78a7a))) (q (q (w 0x391c73c85169cab 0x391e29e839d0a76 0x13546d3894b09c1 0xcec72388610ac2) (w 0x20f422a884b0a86 0x21cc757886f08ae 0x1f324a5c5c91caa 0x17244a5885708ae)) (q (w 0x218412f8e4a8f9b 0xacc7528807061e 0x21cc3e68eaf10de 0x3ad4430494b9caa) (w 0x1e143568eb71c8f 0x252c40d82e3153a 0x21bc72a88730b9a 0x97c0e2494b9d5e)))) (q (q (q (w 0x3a94403830f10c2 0x1f34757886f0566 0x3a8c0b88e5510e6 0x391a0e2c94b10ae) (w 0x206c0fc81cd0a32 0x252c42b8ea3038a 0x21bc3e68e5510e6 0x71629e853b1d5e)) (q (w 0x1e044a4872d18e1 0x7e626a87790efe 0x2a742c5831d1151 0x1cec45287510f1e) (w 0x15842a187371292 0x35c5ae47cd8b9a 0x392419d8d269297 0x212c5af830f107a))) (q (q (w 0x21cc2b087cd1b4e 0x398c4378543155a 0x2184293885709aa 0x3632638c1c50a4a) (w 0x173c48d4d279232 0x201c3138c709c8f 0x201c3148c709cab 0x13841bb858898e3)) (q (w 0x1e2c3c788890eae 0x1f345ce830f1c92 0x1584638886f0a86 0x215c26a8e5510e6) (w 0x201c292852710c2 0x9bc1544c71838a 0x14a42a18e3c9cab 0x246a71ec1bd09ba)))))) (q (q (q (q (q (w 0x21ca751c5470a8a 0x97c65a8c339866 0x16ec7314ea598e2 0x2ab46194eaf838a) (w 0x71412f8ea50b76 0x309c7004aad98e2 0xfc459882d905ce 0x1bc613ce3d0b9a)) (q (w 0x7142978cb110de 0x21cc5568c7104be 0x18e2619c857196a 0x1a3c5bd8065180e) (w 0x15a444e898f0cba 0xc9c48f86b50d72 0x2cc416c82e7170e 0x212c70c886f0b9a))) (q (q (w 0x14bc65a88731866 0x2cc642b8c7104be 0x1bc7578c2710dd 0x16ec22a8c511096) (w 0x97c0e2852f1662 0x215c556848b18e2 0x14fc3138c6c8b77 0x69c61a439d873a)) (q (w 0x21cc638825f06be 0x16ec2908861073a 0x2cc60e28aad0916 0x3864437830f12a9) (w 0x31c412f8b311096 0x14841ce887310c2 0x2ab424581c50b76 0x16ee6188328873b)))) (q (q (q (w 0x2aac45b88bb0eed 0x27944f048b7861e 0x2942598c5ef155b 0x1b544ee497f92fe) (w 0x30ce3e68b9c984f 0x1e342cc87391b19 0xd7c2b08a5112fe 0x31467448872986b)) (q (w 0x398a638c1790511 0x38f60e2839d0b7a 0x206a635c30f18d5 0x149415988611d6a) (w 0x21bc628839d038a 0xc9454e439d9c7a 0x2dec03286329d13 0x1ae40d2889d131e))) (q (q (w 0x1a2c1938c250d6a 0x15a474482d905ce 0x215c037830f123e 0x17340e2852f0a42) (w 0x97c6288e3d10de 0x1d220e2c39d100e 0xc3c0d38e491c72 0x2ccc7244e3984be)) (q (w 0x71471c88609667 0x38f4437839d100e 0x1441ba41c598a2 0x314619d8420873b) (w 0x138271ec17109f9 0xa22650c4e71942 0x1b241a34ea584e6 0xcec5ae4eaf8c76))))) (q (q (q (q (w 0x11442644eb781ae 0x11c46164eb98942 0x95c0e54ebb8676 0x32407f4ebd82ea) (w 0x5ec1a284e69d7f 0x3b0e1858c169d83 0x201c12f81c51cdd 0x3b1612f899a9cdf)) (q (w 0x3b1e2dc87730d7e 0x163a764c2790ebd 0x1bc1c24ecb8ace 0x1a2c0d286329d9b) (w 0x3b4612f85909d9f 0x3a0a769c25f0641 0x21cc183853b0a7e 0x1afc1938e6f1d07))) (q (q (w 0x71443585b90ee6 0x17ba403c80704be 0x17c2737c5cf08ba 0x3a4a76ac5d105b6) (w 0x3a4e18788730c4a 0x21ac2da8dc10ecd 0x3a4e4378e93038a 0x183a6cdc6251b35)) (q (w 0x16d43b388c719e6 0x21cc5c381c510d6 0x21bc749884b1b36 0x366c45b8e829b37) (w 0x21ac2da87671b82 0x17345284e83838a 0x3a0c5c3884a9d27 0x215c2918eb29daf)))) (q (q (q (w 0x201c4498a9d1036 0x1acc0618a289d67 0x1ea42cc81650842 0x201c19d880f1a0e) (w 0x39c20b2c1c510d6 0x2ddc0b288570a46 0xba440d87c502b2 0x201c75982d305c6)) (q (w 0x23cc3b986a10d7e 0x1dbc3ab8769114a 0x5960e2886b0b6a 0x215c359c33b1a0d) (w 0xaa40cf85190a46 0x14ec0b285970b26 0x16d43b986ad0a7a 0x59640381c510d6))) (q (q (w 0x14fc2058d5f0555 0xec09c42a98a7a 0x5641cb8353006e 0x1ace26a86b2872f) (w 0x1ea642b890709f9 0x206c3e283970d66 0xc8c16982e305d2 0x1afc403853d0a72)) (q (w 0xaa441e816510c2 0x21ac2da87730d5a 0x5960ff8203038a 0xaa6173825b0641) (w 0x3a0c42581651b35 0xebc2c443979dae 0xca412d8e01074e 0x14bc30483110616)))))))) (q (q (q (q (q (q (q (w 0x1dbc3ab87730d7e 0xe5c0e2886b0b72 0x1f161b086328d67 0x18941698cad10e5) (w 0x1dcc35f8e630bfe 0x21ac29c853f0b72 0x1fea41ec86f038a 0x95448d4857861e)) (q (w 0x1140218a7490c3 0x150c19987a890df 0x7fc22e8e6f185a 0x201c29e85390406) (w 0x13aa0ffc83d072e 0x2f5434742038302 0x16442e88cf30472 0x15244fa84770b12))) (q (q (w 0x18e431986e10fea 0x10f408083cb10de 0xe5c29780c901aa 0x225c3b986630d5a) (w 0xffc3b787570ece 0x23cc452881b03fe 0x21ac41e85b90ed2 0x1dcc33180fd038a)) (q (w 0x714435884b0b72 0x14be329867283ff 0xc8a29cc1b104ee 0x122c73b453d860e) (w 0x2dec17480048f53 0x7443787a90646 0x1afc1cb80fd0202 0x225c3b986630d5a)))) (q (q (q (w 0x21ac41e85b90ece 0x7fe42581ff038a 0x15242f783a70b11 0x1dbc3ab8769114a) (w 0x20f43598af88f53 0xc1c73a81c510d6 0x14ec29f82e30646 0x1dcc35f83970916)) (q (w 0x21ac41e884b0b72 0x33a20e2c1ff038a 0x2e1c0b241ff8ac2 0x6c20b2c1c5107a) (w 0xc2c34741c58a5e 0x2b9445443978622 0x27d229fc5610a77 0x3a454946b387fe))) (q (q (w 0x201e0cf82ae8feb 0x268240dc5930a11 0x2b5241ec321037e 0x8e4284484b835e) (w 0x69431c486b8462 0x241e19e842490e7 0x1a3a514c3790839 0x3fa549c69302ea)) (q (w 0x11c0e44ad580ba 0xf441e3858e95cb 0x39c07086ee970f 0x2c8e1748b2297ab) (w 0x10f2656c62516c1 0x30b26afc63b06ce 0x34644334d9b88ba 0x31d268cc7c110ca))))) (q (q (q (q (w 0x1c3c2424e63879a 0xffc628470f8d1a 0x16dc3b488f31ce3 0x10f402e8ae49ceb) (w 0x11742434ae58c76 0x27841b0826d182a 0x23cc1ff8ba50676 0x1dc44e987691112)) (q (w 0x250a243c3cb01aa 0x3aec1c7494385fa 0x250a741c35b1cef 0x39da4a1c5af02b2) (w 0x153c2f84e778c76 0x3b5e4798c509d67 0x121c1368c151ced 0x22244798ba50676))) (q (q (w 0xf2c3b889d30ed2 0x39d460380c901aa 0xffc21e87730cc6 0x16dc3b388971102) (w 0x1f6c4a1880a890f 0x18ec4f0845d071e 0xffc21e83cb09ba 0x32406a80c31102)) (q (w 0x201473880d10f6a 0x1da44798767112e 0x10f41b084870b6e 0xffc2db8767112e) (w 0x10f402381c69287 0x17442f841c780ba 0x39de33186f69ceb 0x2b9431d8ddf038d)))) (q (q (q (w 0xaf43af4ae58ce2 0x3b661d38ecc9bbf 0x37fc2998335071d 0xf2c463848d061e) (w 0x16dc3b38897087a 0xde407f4edb87fe 0x1dcc3318edd887a 0xffc2108767112e)) (q (w 0x3b7e2db876911e6 0x3b761ff8edd0841 0x282440582291311 0x9bc13b829f05fa) (w 0x1b7c1c784650ebe 0xd7c1b086390c76 0x20141ff85af056e 0x3b860b283cb0f9e))) (q (q (w 0x37fc771c505055d 0x220419a8ee09dcb 0x3b861ff8897087a 0x3b82773c2630b21) (w 0x30c3b489430836 0x3443da80c901aa 0x2e242db87671dbe 0xe3c1b0863a9dc3)) (q (w 0x225c21e83cb100a 0xfdc1f44ee988ba 0x8142af80970026 0x43404385890dda) (w 0x4d409c810f0216 0x2f1c0cb819502b2 0xe9c1d7880b05fa 0x107477483a308ee)))))) (q (q (q (q (q (w 0x20043e785af1dc2 0x1d5c3b488f31286 0x32406a80c30ede 0x122c76f80d10f6a) (w 0x225c21e83591102 0x2e241ff85b70ece 0x14dc541494382ca 0x39dc3b94edf8a62)) (q (w 0x3b6420e4ee18b6e 0x23cc2468edb071e 0xf2c3b889d30ed2 0x16dc3b38897087a) (w 0x5646954ed987fe 0x189424584191db7 0x16bc40f8ed91042 0x2b9440c89e3086a))) (q (q (w 0x1d9c44b80d7090e 0x3242db877313f2 0x1acc1c74ed987fe 0x3ba6246848f0b9a) (w 0xd844c481a11781 0x125422e8465177e 0x3b64774843d0796 0x20643b488a50cc6)) (q (w 0x2bfc2438ae50e3e 0x27e43b3889701ae 0x3244a185b70ee6 0x198c5f083ff1dc2) (w 0xe3a243c5b70ee6 0x5f4147494386b6 0x35c628498985be 0x2f061738eb295cb)))) (q (q (q (w 0x3ace2ba831914bd 0x39d20dfc1bf1659 0xd6c70e4b2d85b2 0x97c5b64ed9867a) (w 0x2fcc2a08c109dd7 0x11e470e4c118c02 0x72a06cc0d908e6 0x1d7a776c01d004e)) (q (w 0x1622777c5370a6a 0xa3a778c3c5079a 0x162779c17305be 0x8d42c64ef58116) (w 0x1a1a77bc2530392 0xeac242870b06b6 0x3bee1d785509df3 0x3bf623b84710dc1))) (q (q (w 0x17ba752c2db1d49 0xd8476c4eff8b2e 0x27fc3874ed9866a 0x1d7a4ffcb8708ba) (w 0x181c5cd42838506 0x2e6e15682ab034e 0xe02780c45d0909 0x362781c36100c2)) (q (w 0x15d45ee40cb8196 0x3c162aa819881b3 0xdfa71ec5411c79 0x5941024f07878e) (w 0x1d1e0b28746840b 0xbda31ec1650c79 0x59450442f782ca 0x262e0b2898a9413))))) (q (q (q (q (w 0xb32340c1650d01 0x59417d42cd82ca 0x2d3e0b28b4e85f7 0x4a006c1650019) (w 0x59400b401382ca 0x1df60b2877c802f 0x31f261fc165187d 0x5946e14c7d82ca)) (q (w 0x380e0b28e029b87 0x1d7a0b2c16513f5 0x8bc2b849fb84ee 0x3c26153875e845f) (w 0x27ea785c211030d 0x3439149fb8ba2 0x3c3e1e58daa9e1b 0x121a788c30d0d1d))) (q (q (w 0xdec2c84487837a 0x3c566da8daa9e27 0x108278bc33b1829 0x8942ad40cb8196) (w 0x4e42ff83bf1e33 0x3c762ec82fd1e37 0x1c6278fc0170e21 0x4c3904f2183e2)) (q (w 0x3732791c00d002e 0xf2c7834dcd84e2 0x3c9646e8dce9e0f 0x3c3600b80131e19) (w 0x3c9e0b681690541 0x3ca61c383890929 0x1bb2795c7570b15 0x812796c00d002e)))) (q (q (q (w 0x1fc01f4f2f8632 0x3cce022843c9e63 0x28a279ac5970511 0x4041ff843d11e6) (w 0x1d9c44b87730cc6 0x35ba514c5b10ed2 0x4c78f4f378a46 0x8241904f1f801a)) (q (w 0x1a3a79cc2891c5e 0x207a79dc2d505be 0xba43da4f3d81ae 0x3d061b0843c9e7f) (w 0x34127a1c4d509cd 0x373c4294d058632 0x3d1e0ac84cc9e8b 0x156a7a4c0d71029))) (q (q (w 0x4e42ff8083010a 0x379e18c8de68ab7 0x16227a5c55f0c3d 0x34145a7422f845e) (w 0x3d3617b88e29a0b 0xffc6d583cb15f5 0x28a423b845d15f7 0x357c11789fe9e9f)) (q (w 0x125438c871f0dca 0x117438783a7075e 0x1d5c21080d50192 0x1dbc1d588f3112e) (w 0x16dc38787690ece 0xffc7a78daf0796 0x2bea117ca2908ba 0x28a422e822f08f2))))))) (q (q (q (q (q (q (w 0x150465c876e845f 0x150c27546e58b6e 0x2bee0c78f369453 0x3d3265cc0910145) (w 0x4341024d5f8c4a 0xbdc09c81350106 0x3d3633581829b5f 0xa942d2818f0ab5)) (q (w 0x18027a7c2fd053e 0xc645044f51843a 0x3d5629185169ea7 0xffc1ad8ed90195) (w 0x5f414440cb88e6 0x1240ef4f5785be 0x8be1178afe9eb3 0x3c7a7adc0d91abd))) (q (q (w 0x3cb27aec3f707f2 0xb7c70a4f2d8026 0x9544a24e158056 0x8127b0c30d1ebf) (w 0x3d8e17b8b07960e 0x2dec7b2c2310361 0x169411b4ddd9bba 0xa7c7a78189010e)) (q (w 0x8de43e82a50272 0x3d3e0a8804f029d 0x27fa7b3c0b10e45 0xd0c20e80cb04b6) (w 0x1a2431886531dd2 0x11c0d886730cf2 0xabc282823504ee 0xffc21e8dff0556)))) (q (q (q (w 0xd0e19e8e348197 0x19e606480d50c75 0x32a71ac24902a5 0x225c3b488f3090e) (w 0x1dbc3ab8767118e 0xc3c5bd848f091a 0x8bc2d887730d5a 0x8be1d3837e8197)) (q (w 0x35ba7b4c5690c19 0x32c57f4d6f831e 0x2bfe10882888197 0xe5c30685830641) (w 0x173417185f113a2 0x3db65e283209ed7 0x3bf27b7c5690b15 0x19d43704f718c66))) (q (q (w 0x3dd616987b89ee7 0x34ca7bbc20f0305 0x2bec42a4f79918e 0x14cc6c6885f0676) (w 0x121c06588050a6a 0x342442a4f7b8666 0x3426061841b182a 0x34247bdcf7b0841)) (q (w 0x14c42f885ef05a6 0x23cc24388051032 0x1d9c4a488a51112 0x16dc3b486e304de) (w 0x32c29a83ff0a6e 0x63c5e688549a13 0xbf43e14f7d82e2 0x3dec06180d10546))))) (q (q (q (q (w 0x25244798d0910da 0x14dc371826f0ece 0x22247be853507fe 0x201440c85b70ed2) (w 0x1da2243c0cb090e 0x14dc1ff85b11ace 0x32e24380cb0a6a 0x1494243cbd90a35)) (q (w 0x342637f851897b3 0x3dee2928d678a36 0x373a7bec0d10f8d 0x205c41188d911da) (w 0x135462d8dce91db 0x149c5fc4c5b8a86 0x3e0629385c89eff 0x139a7c1c0d10f95))) (q (q (w 0x1c3a7c2c85b16a2 0xba45014f878756 0x1ac5cb4a038b9a 0x372c0a84b978676) (w 0x3e2e31485fc9f13 0x28ba7c6c5250b89 0x232c54e4f8f8316 0x3e4e03587aa9f23)) (q (w 0xba423d8aad1679 0x3e5602480f8955b 0x10847cbcf410cf1 0x1aac4798ee9134a) (w 0x132a7ccc3ff0d4a 0x3e6e30185e70c56 0x16c7cecd8f0841 0x3e7e15281e50186)))) (q (q (q (w 0x116445b848b1f35 0x3e6e0ac84350832 0xffc7cd8aad0f8d 0xfe43b14aad8196) (w 0x13240878f9b87ee 0x282418c809102a2 0x3e860ac84a70fde 0x274c4408f071b55)) (q (w 0x1cc423b8471112e 0xcec51486430e52 0x10f41278f129f47 0x225c3ab81df01fe) (w 0x1be402980490cc6 0x108407c86fd0de6 0x5c415280c30162 0x2e5c3d58fa11f46))) (q (q (w 0xffc20c84590a86 0x32c19d8877086a 0x8144e182d09e27 0x3c4e5568f1285a3) (w 0x2fb2088c1110409 0x1cbc0a984e1060e 0x1bf437c808b0d5a 0x30c0708421105e)) (q (w 0x5c47d0887d054a 0x150c5cb8fa30f56 0xcec1ff8159094e 0x21dc20c843508b2) (w 0x291c2104fa38196 0x1c127d3c3ff1f4b 0x32ec21e4fa98eae 0x36ac1e583c707a2)))))) (q (q (q (q (q (w 0x2ab47898fa29977 0x337666e843c955b 0x3c4e1ff854306e5 0xffc7be8a4714f1) (w 0x11ec7894a798f8e 0x2ab406587c705d2 0x3c4e2528762955b 0x123424783410e1d)) (q (w 0x8dc06188b11f4e 0xbf40ac890f10ee 0x13327d1c875022e 0x129c3cb85f9076e) (w 0xaba7d5c5d90c4a 0x22741878b7b1cb2 0xd1432c8dab0dc2 0x386c7d380fd0796))) (q (q (w 0x11e42398f7d14ba 0x39660658fa30f8e 0x29227d1cf7d1491 0x56411b8fad8186) (w 0xffc72c8fa305fa 0x3e9a11bc0cb10ea 0x3df46174e598676 0x27827d7c2d305fa)) (q (w 0x8da792c3ff1e4a 0x122c76d4237955a 0x106443b862b116e 0x77a556c5e7086a) (w 0x91c12181531f2a 0x16946f386211b96 0xc640c787eb0542 0x49c7a7882e8fd7)))) (q (q (q (w 0x129c3f580e101ce 0x1fbc50481590632 0x3b723f5c435155a 0x23cc3308aad934a) (w 0x6c27a7c6a50d56 0xf0c33a857d0a02 0xb44103891b0d16 0x90c7ac81529f2b)) (q (w 0x129c3108f95012e 0xc340cf815910ee 0xab4183830f0612 0x20bc0208f4f0556) (w 0x30c070826f0b4a 0x1fac152829d10fa 0x11ec23b84710f8e 0x21640c787ef037a))) (q (q (w 0x1fac53c487d8196 0x1fac7d682a48fd7 0x21640c783ff10fa 0x33823f5c2370196) (w 0xaaa43ec3cf06b6 0x21dc1878ce19e9e 0xa7448780c304de 0x240a7acc2fd054a)) (q (w 0xc3c24a49039f5e 0x11cc34687191206 0x3d3c70d83cb08f2 0x1f1c1ff8a5d1f46) (w 0x21640c78f591efa 0x812346c0cb10ea 0x8fc0a949038aaa 0x8dc3f5868c9eb3))))) (q (q (q (q (w 0x1a361878c2e846f 0x1fae16982fd1efa 0x3e562928575194d 0x2f6a168ca0905a1) (w 0x1be449c872f0f06 0x1b425edc9e10a86 0xffc1af837f1d32 0x3eb61dd855c9d33)) (q (w 0xdfa7d7cbd309f1 0x369c7d8c4e10b02 0x3ed635f875c9f67 0x364e6e38d9310a5) (w 0x17ee2fd893315e9 0x1834499c55f0a31 0xc3c3ba878495eb 0x21947dbc5cd153a))) (q (q (w 0xd7c5648b9c9f73 0xa84169826f1f72 0x2fd41554ac9854a 0x1be47cc872f17eb) (w 0x150c1878421116e 0x3ee61ff88650676 0x2b7e1af8adf0841 0x3ee67dc83ff0676)) (q (w 0x3ee2564c3ff1591 0x3922564cac90186 0x10f44d28791061e 0x2b2442d885306be) (w 0x9940f04ac987fe 0xc3c6964fb98366 0xa84169826f1f77 0x67c0f24fbd854a)))) (q (q (q (w 0xc3c07f82af00b6 0x108437e86630d5a 0x8dc29283ff0676 0x3ef65648fbd0186) (w 0x3e64452841b0be5 0x9bc15586a51e9e 0x173415282a105a6 0x2824121851c9f7f)) (q (w 0x364c14e81e1009a 0xabc5ea826f033e 0x280c7a787bf0556 0xc3c45b8fbf0186) (w 0x14947de885b0fc2 0x8dc1ff8ac90a02 0x20a462d88669407 0x1f02564c3ff10f2))) (q (q (w 0xdcc23d8ac31ea6 0x364e16983ff0a86 0x1c2456186ad1a2d 0x364c1af83ff087a) (w 0xa94150826f0b4a 0x198c07e4d939e4e 0x364c0618fa49ea7 0x3eca6c9c33b07fe)) (q (w 0x1c1444486d70e76 0x13541af8dcf0e02 0xffc19d8d9310ca 0xdca564cac90c4e) (w 0x1fdc1698a09163e 0x10846e282ac86e7 0x3e7c061826f033e 0x3ee41b982a5053a)))))))))) (q (q (q (q (q (q (w 0x20a42a18b970f5e 0x2b242928bf910f2 0xc1c561437387fe 0x9bc2d282ab1593) (w 0x30c51f4b1f8542 0xd7c38486ad163e 0x189c5fc8dc71b9e 0xffc501837310ba)) (q (w 0x1cbc65e4373846e 0x108449c87830df2 0x2f147b74a038676 0x32f633c838e963f) (w 0x11c444b83cf1e82 0x28a4321872908ee 0x1bee37d833b07fe 0x10f421086791d05))) (q (q (w 0x11dc44b89391e82 0x28a432187290e62 0x6c2321c33b07fe 0x1ab43a982af0456) (w 0xfc427587331112 0x123433b838f0a8a 0x220433c863906b6 0xcec1ff8f41087a)) (q (w 0x364e06a80c9047a 0x2224155859b1f09 0x371638487010d5a 0x1dd637e859b0ee9) (w 0x37146c98421126a 0x14945fc8879061e 0xcec321823d10ca 0x5c411b81bd07fe)))) (q (q (q (w 0x25f4454464386e6 0x17c56b4d939b9e 0x8a47068f4106c2 0xaac137829f1412) (w 0x37161ff8f99055e 0xabc5df81ab1c01 0x1afc35688a50552 0xd0c21e87090e02)) (q (w 0x371420d83351db2 0x22dc247848d1b26 0x32406a87bf061e 0x6f41ff80c301a2) (w 0x15a470641ab8b9a 0x3fc7a0860d00ce 0x1bcc3318897118e 0x27643844dc58dfa))) (q (q (w 0xd0c21e805f13b3 0x2dec6e284211db2 0x3d3c247848d055e 0x6f41ff830f116e) (w 0x41c0574e838b9a 0x39241a1859b0626 0x1e4421086671b1a 0x6bc4798ee90e76)) (q (w 0x269423d8471091e 0x2b2c38487010e0a 0x373c5708561186a 0xffc2e681ab1d06) (w 0xfb402f8cbc8357 0xdfc1c0847708e2 0x6bc5b44acb883a 0x292a741c2b10552))))) (q (q (q (q (w 0x129c5618b4b0b4a 0x2b2c20d8e83060e 0x1afc1af80c301aa 0x229447987090d5a) (w 0x373c38286d70e02 0x371c1af8a3f07fe 0x6ac42e862717f2 0x5a411b864310b6)) (q (w 0x3447d341ab86e6 0x17ec17e87c086e7 0x37122fdc0c301a2 0x2dec15582af0b2e) (w 0x190e37e86ad061e 0xdcc68c4a4b837a 0xffc2fd84211496 0x18a47c6833b0bce))) (q (q (w 0x150471382a08bf7 0x222421084e10186 0x8f4380817111e6 0x17ec26a835f087a) (w 0xcec11b83ff0c52 0xbf4579423d8356 0x11cc6d545fb9a3a 0x22c451f8a4906ca)) (q (w 0x8242c54a4b87fe 0x3442fd87be95e7 0xb4c34645fb8186 0x37d2346c6290bfa) (w 0x30d46fd848f193a 0x179c34685cb0ac2 0x1c143ab87090cc6 0x214c6e789a50f22)))) (q (q (q (w 0x1efa346c6291f1a 0x21742ec8d1d1496 0x2b8421083ab0d1a 0x214c6e7870111e6) (w 0x17ec1ff86291f1a 0x30d42c98cd88bf7 0x17ea346c56106be 0x6ae11b81ab047a)) (q (w 0x35bc31e8c4b09f1 0x8f60c7852709b2 0x13e42fdc2231f59 0x149c58982a509f6) (w 0xec5e9463d831e 0x1c82525c4fb09f2 0x123c24683430082 0x2dec2108b2701c2))) (q (q (w 0x190c3e088b71e9e 0x21944338ac7061e 0x792563c0c307fe 0x1cec285819f1426) (w 0x10f438487050cc6 0x6f41ff8ac706be 0x2c3c16980c3031e 0x18f452585a909a6)) (q (w 0x8f40c785271efe 0x149c49d86290832 0xac20d5c2370356 0x305a11bc367035e) (w 0x8f62ea8277195e 0xac615585970c19 0x81231ec6ad118e 0xa7c152827b0312)))))) (q (q (q (q (w 0x21bc0804ac79412 0x312e1ac843c97a7 0x32761a083af19c5 0x14262b281ad0a11) (w 0x205a657c5491ca1 0xaba62dc52518b6 0x336618788b71f32 0x373a0f2c1e5033e)) (q (w 0x35be40b882315ae 0x20840f281710df5 0x207440f8c5b17f2 0x7960d583ff0196) (w 0x30c3c089950269 0x42c2708ce30e5e 0x1cc15587230b36 0x1edc3cd8f9900e2))) (q (q (w 0xdcc1878b97116e 0x3e346c284c50a86 0x17340f2805b1ade 0x27cc62d8bf91042) (w 0x32c40e881f102a 0x3ba20f2c3ff0356 0x8dc03387010c76 0xffc40b8d6f1b9e)) (q (w 0xc3c45b8f9916f6 0x1540288e348df7 0x2abc7bd8bd90a32 0x67c0ac86fb09b2) (w 0x10d41b98cd90f6e 0x208445b848b0a4e 0x6ac065881d1efe 0xd0c3568b7a932b)))) (q (q (q (w 0xffc6e782370e12 0x6cc2bf8516846f 0x377262dcbd914c6 0x1041a186791e9e) (w 0x13644c5839118b6 0xe3c33a8237102e 0x265419983350dc2 0xc3c45b848f091a)) (q (w 0x149c40f81bd086a 0x32c40e8f7f1042 0x10720f2c1ab03ca 0x3ec4476499595ce) (w 0xffc40a89f309aa 0x1b5c3d88823102e 0x10f438087051112 0xffc3148f8d1046))) (w 0x32c0d5881d03ca 0x357 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,25389360799403214108672004),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(22,7674638256168252850309),(50,1333121018260430853),(59,11275468937),(60,11879645328),(62,9887945740058838016004),(87,15975249690491451768851),(94,12081062043),(101,8120885333),(108,1148557008704356527),(136,6420241645857810899091),(137,1126021967331434643),(149,62870636581021727692275848),(175,51509735019689016278429526242910945284),(176,16913375373),(177,1121518367436087446),(178,1040433780048076967),(179,66524614664230),(192,10773132750418941878276),(193,10773348923201055662084),(194,10773348927599102173188),(195,10773348927599370608644),(201,828761848849604741),(204,810742502202318980),(205,1026915284316102788),(206,1026919682631049348),(213,6789162985742096048180),(216,10847144907794660253702),(220,105014636109975),(221,126455515504774),(223,108202919603131817482592293),(226,262474118076930293647676858374),(227,103374078441400680801665031),(231,75264413966151874183225470),(232,37783433354932895502188564),(248,1806001728584532012),(252,14056914439506230026281),(255,572025880273805374),(257,7221260808527661011177004509495300),(258,102266259734690),(266,126034501461787381667758092),(272,77380587534761645697310888),(274,1067448230181314708),(277,202315508604967),(278,13209264929288661360678),(279,1477231810236170308),(281,170427658133519),(283,262474421489161488149642780734),(285,128452426897000134244352014),(286,4685968444562810060859),(309,140204713124028),(310,1878056575655616589),(319,102266662445202),(321,124826092322162294972129317),(322,126035018141776923609833493),(326,30528992813381748808515604),(340,175930249560109),(344,1720545490481561662),(351,124826092160020613624643610),(354,1135011022027194523),(358,105015844151461),(359,76776087722471078795387035),(360,9408654724793481052317),(376,307041168527758110209454997532),(379,1139514621251829917),(381,1139514621721690274),(383,9371945884229978734734),(402,209461126332464),(405,887298196832829572),(406,896305396087570564),(407,950348591616016516),(408,124804368744580),(417,32039855016569794759639046),(424,125358554316997),(425,116561924366468),(426,125358017388676),(427,125358554259588),(441,47834460618781),(442,126457663250566),(455,1837526928123871308),(457,923326993851793540),(459,1819524075560099884),(460,932334193106534532),(462,126457663250575),(463,986377388634980484),(464,119860593524899),(470,7220800292717316084018185115123748),(472,991252),(473,126941195970631135958433804),(487,227057674674255),(489,140754468945981),(490,1544795152240623686),(516,14757823148216879308818),(523,981902380739747986),(529,7707625167042179892444456842395668),(579,8560329705974331129990),(619,213861857525859),(621,15436906723),(633,1049447026616762533),(644,196819494387759),(648,4026925076),(649,972895731307806868),(650,26391030841364),(663,1328620168083259436),(668,262474117818675876615743135750),(669,115465624213971494951764030),(670,21476401212),(671,14094924830806597222462),(680,13429788191944442740780),(685,626473226154690395735344709777),(686,138554371571884),(694,38387490413869084560539692),(696,13503584176538181550126),(701,139654017630382),(702,131407076245678),(703,139654017433774),(719,1945622115810689074),(733,32988570222600),(754,1144052860663316666),(757,107599010185718710017753149),(762,572013783363747857),(765,138554371514557),(777,9482775003198496850098),(778,1157563659545469103),(790,213856219611140),(791,175930249445405),(792,216055242866692),(793,218254266122244),(794,68725651447861),(795,15237379927543069704211),(796,222652312633348),(797,224851335888900),(798,1950285696326287422),(799,15385147558008749203476),(800,27917451272),(801,103065612054556855620665364),(802,562996686222671901),(803,176478864670768),(804,2809864),(806,3547409),(807,15384953880132746117139),(808,1751958533056086060),(809,1769972931565568044),(811,3318037),(814,3449113),(816,3514649),(817,3547417),(818,3318043),(819,3350811),(820,3416349),(822,3252517),(824,3350821),(826,3252519),(828,224855832305670),(831,2531348),(832,918843738142515350),(834,1603340847750209572),(835,1751958535203831884),(836,1769972933713313868),(837,1783483730447679532),(838,69825901346903),(839,1819512527466643500),(840,1842030525603495980),(841,1824016129241759820),(842,129661279064764051601522700),(844,107605761626495690282967060),(845,1711436586065633372),(848,3547445),(849,2548009),(851,3449143),(854,3547447),(855,14647120165776485146642),(856,8191322747111268819079),(857,15385147574503235821645),(863,3547457),(864,3187055),(866,3252549),(867,3318085),(870,3285319),(874,3023177),(875,3481929),(876,4612235505416387600413),(878,224307217989731),(879,222108194734179),(880,1783483732595425356),(881,1878068121400131634),(882,130300248965200),(883,3318109),(884,3318111),(885,80273342496875),(886,756685010740740136),(887,1026900988382969956),(888,954843394345042004),(890,15385071001765033975876),(891,18790817812),(893,4665399905642033870619130127220788),(895,139654017376430),(897,3449175),(899,1477236208819552264),(903,37480611536681379444654108),(904,1134987379439861884),(909,1143994578694602878),(910,963850593599782998),(912,1035908187637710950),(913,810728206269186100),(914,657604719426961424),(915,537330359618613449152261136518),(917,1121523864994226360),(918,3449189),(919,3481957),(922,2941225),(924,3449191),(925,3481959),(929,37480722248671019093557292),(931,4422080338314117699579800034803847),(932,162730942472230),(933,1031448572636463213),(934,8120664112),(935,1652879341253935148),(939,3481969),(940,138548934582325),(943,1860053722890649650),(944,6247244619348885847475056300572676),(945,1117012568181407864),(946,68726255165481),(949,66527701630993),(950,423388948346871828),(954,22884933694),(955,25703202866),(957,8560320698774472663204),(958,140202699489415),(963,3137893),(964,1153060609606918317),(971,1153060609606844620),(974,9445872501803837989012),(980,1697925787183595597),(984,1153058409173942441),(988,544968543817842708),(994,1787976885586771972),(998,1616862093603823717),(1000,923324245609709713),(1002,66524480446484),(1003,1837528577726980174),(1005,1878069770868924493),(1007,9408979013656418885842),(1009,14021128846212858257453),(1011,9335097462319832539309),(1013,76473708526965699136913493),(1014,8389361709),(1016,14021128846212858519629),(1018,1031443076219117701),(1021,8120680508),(1027,20805115966),(1031,202318528946193),(1037,1612356293946564646),(1041,1035926876180766772),(1042,1788117074863382532),(1043,1035926878865449012),(1044,1144039658134085701),(1045,8120680465),(1046,98966516506685),(1047,1116972980930379896),(1048,77380661434349923600081106),(1049,572008835561726014),(1054,96725502829752199701405733),(1061,1612476689999912967),(1067,8523817020),(1072,32039854985043497118474284),(1077,1612345298024652847),(1079,1540401502701559815),(1081,1823980391690813444),(1085,1540287703718486098),(1086,572004986801217544),(1087,1720444885033271358),(1088,188022797295701),(1089,114860497212369227316109380),(1090,1720444882952806462),(1091,7674777877104563585159),(1092,3416421),(1093,3023205),(1094,154487692648518),(1095,51682885550088),(1096,1387155418501308469),(1097,169330495422517),(1098,9408812373322977894598),(1099,3383639),(1100,180875501912134),(1101,1612459097813729318),(1102,3383607),(1103,4161060872),(1104,4161183764),(1105,5704761397),(1106,3416445),(1107,1071984270166614182),(1108,1720444884832018494),(1109,71636714075510014758789289),(1110,115461677079162465094197310),(1111,1153061708313116883),(1112,51682885672980),(1113,51682885648401),(1114,27717001310),(1115,69827377741911),(1116,122609238179892),(1117,188022797295667),(1118,1044961022799618212),(1119,77380587629359780008206484),(1120,20804255797),(1121,140754603188460),(1122,1531274456680013844),(1123,3383679),(1124,3137917),(1125,3121521),(1126,4686036004056188289104),(1127,1387177408264028189),(1128,20669964317),(1129,169330361147421),(1130,140204713124076),(1131,8707673920001390084148),(1132,1612349146651205702),(1133,3137657),(1134,2810197),(1135,3121473),(1136,1580821749363753036),(1137,140754603188412),(1138,1544781406935744532),(1139,1148557009912398040),(1140,3121461),(1141,1148536666665402518),(1143,222653050953734),(1144,107606942186586264648056868),(1145,3416405),(1146,3448953),(1147,2629941),(1148,169878707732528),(1149,9445872502353392214173),(1150,3449173),(1151,118761685926038),(1152,14094852773213029253207),(1153,9335119980315284979874),(1154,1153061709319864508),(1155,1531274456545263621),(1156,210015244730462),(1157,9445872501803636400285),(1158,3137857),(1159,17114833084),(1160,4161241141),(1161,69822344200230),(1162,169328347742228),(1163,210563859578960),(1164,3023207),(1165,32039854985043497118449708),(1166,846777897163399315),(1167,4686036005155565453360),(1168,2531449),(1169,66524010545172),(1170,118761685950612),(1171,1153060609606459549),(1172,1044962122310688903),(1173,3416373),(1174,32988906012692),(1175,25692699239116721896177684),(1176,25692699239112873404039188),(1177,1044962122310926447),(1178,30528992889958886600376340),(1179,6493974569610130817105),(1180,3514709),(1181,1153058409375244457),(1182,140754468438125),(1183,3449209),(1184,3088705),(1185,15053020595191357734983),(1186,8120680496),(1187,2793593),(1188,3383655),(1189,1878047778421571637),(1190,1139532766213980314),(1191,1531270607113969684),(1192,4685968442363652587568),(1193,1860047126156468294),(1194,572025879065509936),(1195,14094852773211955454014),(1196,27716370470),(1197,118761685909664),(1198,3121529),(1199,1391681012522254396),(1200,21475328041),(1201,21476286524),(1202,3121463),(1203,21542453286),(1204,4161142822),(1205,170432825540646),(1206,69823015305254),(1207,69827377725500),(1208,2629929),(1209,1531292598621872157),(1210,107606942218116409841975316),(1211,1017933926738911410),(1212,37783433282875301464260644),(1213,1387154318989631508),(1214,3137879),(1215,38387896242240905932324934),(1216,3449161),(1217,1153061709319880926),(1218,3137847),(1219,32039670540121858879045636),(1220,1387164214124453908),(1221,9298203974172413624516),(1222,76171071437359852419358856),(1223,3449129),(1224,169328817643556),(1225,1603349094557589540),(1226,32644723813301223768604740),(1227,2793801),(1228,1126021967331868829),(1229,21475876912),(1230,9335097462319832735908),(1231,13209264933140576059430),(1232,170428463489062),(1233,3121495),(1234,3514711),(1235,2810167),(1236,3375112),(1237,1333121018595975206),(1238,1711437685778645084),(1239,170432825565222),(1240,1139534965237235890),(1241,1387177408264028180),(1242,1540282755446382662),(1243,279256165802983460),(1244,279256165802983444),(1245,68725181497397),(1246,140754200207544),(1247,1153058409375523029),(1248,19864559654),(1249,1148555905367113890),(1250,1445724208050831420),(1251,563017030878797872),(1252,162730472685576),(1253,23018749990),(1254,180324604715016),(1255,208915598884909),(1256,1711436586065240109),(1257,3514697),(1258,118761551200325),(1259,14020088513050339409969),(1260,23018504200),(1261,564557484216872355952596328596),(1262,180325276237865),(1263,1531279404817883156),(1264,1531279404817883218),(1265,98966516178965),(1266,3121493),(1267,4706086072895540145821421006397460),(1268,114860497212360430753120276),(1269,1603350193599430724),(1270,8191210155471317213334),(1271,940889140318006132845229064284),(1272,180324605132841),(1273,1026919676791791668),(1274,15385147574503101579341),(1275,1531305793096949828),(1276,3547433),(1277,1860055372158091323),(1278,169330495365156),(1279,111225750674509957586878492),(1280,20804427814),(1281,4612140928724499922964),(1282,37783433354950489835978772),(1283,114861087508179586625601596),(1284,851279847053607069),(1285,8744783615018199654548),(1286,1477236208819634246),(1287,1130506872711053460),(1288,140202431103133),(1289,18791604244),(1290,2531609),(1291,3984951637364395507720),(1292,2924841),(1293,92370050818182),(1294,68915560935102388437680260),(1295,1387155418031472676),(1296,2695449),(1297,22078980104),(1298,8523522101),(1299,227057674731558),(1300,1603350193599184932),(1301,18858098736),(1302,11275468809),(1303,9335097462319832473764),(1304,1720444882952634419),(1305,2793753),(1306,2810165),(1307,3481897),(1308,2433032),(1309,463918595878232084),(1310,47834259308564),(1311,47834460635156),(1312,391858252256002086),(1313,7674638264415596716168),(1314,1950105371452784676),(1315,2793492),(1316,50583239802900),(1317,8560320698774942154901),(1318,77380587534761644086501524),(1319,175930249560093),(1320,1720444884832018526),(1321,2629913),(1322,2629652),(1323,4161142804),(1324,2293909),(1325,2293897),(1326,47834460635165),(1327,1153061709319880894),(1328,20805312550),(1329,117661570228358),(1330,1067457027616506011),(1331,1265540635704983572),(1332,18790645765),(1333,20804182054),(1334,118761551708181),(1335,122060220833942),(1336,95668787273862),(1337,109413085282471),(1338,1540401502702059558),(1339,8560320698775009263749),(1340,9150287690829337911381),(1341,2293801),(1342,1616862093402554430),(1343,4026925064),(1344,1878069772278399068),(1345,1711436586065690677),(1346,153935184723973),(1347,846764701413179539),(1348,32988906012701),(1349,491537),(1350,62870636653085369849487502),(1351,3557179421),(1352,2695176),(1353,2150185509078721687464053985058853),(1354,1144002826575265808),(1355,3407892),(1356,140203706269883),(1357,1121523316177961144),(1358,1711436586065633340),(1359,986391683225854100),(1360,999887088206897294),(1361,175925887311889),(1362,170979897262150),(1363,210563859578928),(1364,4686036004056188305456),(1365,210015244755038),(1366,15828837793053568311316),(1367,1121523316177813670),(1368,6936754982421794029713),(1369,631419243840446821342454792354),(1370,3394583760616229994504),(1371,3121509),(1372,972895731106570438),(1373,120411020517574),(1374,13135613059885548470292),(1375,1144050653183565944),(1376,188571613446152),(1377,140754603163838),(1378,1062975421308764229),(1379,55617266207346879662104724),(1380,140754603163711),(1381,6896831391690182109154240398655509),(1382,4686035992510107975709),(1383,846777897162416149),(1384,139104932765880),(1385,6936754985170774499476),(1386,153934379515911),(1387,188570942341128),(1388,1657394489109307440),(1389,4058770141607283261478),(1390,226506777952304),(1391,3800421139086496530452),(1392,463921344993206292),(1393,4686036001307274641446),(1394,1531279404348096565),(1396,102767107193236858792738836),(1397,1153041915627364512),(1398,1071983720074371111),(1399,13134568224771730079753),(1400,59378191638545),(1401,1657385143259996197),(1402,945856316234981845352651374654),(1403,563017031751532604),(1404,572025880273715260),(1405,1040457421158785193),(1406,66527366463575),(1407,11363685274753373192237),(1408,572025880273731646),(1409,107602257204514689204895780),(1410,1044962122311188591),(1411,56825933763533429223432340),(1412,1035944471051493460),(1413,1035945576267300947),(1414,4686036004055449993264),(1415,1022420481855627428),(1416,22012264465),(1417,1022418282630906004),(1418,9445872495206029820064),(1419,1148536666665304214),(1420,8449626707038779580580),(1421,1477224662806372369),(1422,1143993478645424169),(1423,14094969866804146307119),(1424,463918595878404134),(1425,1711436586065502237),(1426,1135011021691650204),(1427,8449437547608159789189),(1428,572017632124321840),(1429,1044961020786016365),(1430,208915598770235),(1431,4612231000717047078932),(1432,37783433354955438108090450),(1433,4686036001304657494064),(1434,15385147566807594008612),(1435,6936718953624775065733),(1436,544968543817842724),(1437,139104060145787),(1438,1711437685778513980),(1439,38387453520385336395939878),(1440,8560320698772593418404),(1441,9445872513899606876357),(1442,1720444885033402430),(1443,25300549680),(1444,1135033560404377661),(1445,1396256639087788155),(1446,1130533264211607716),(1447,9445881505701738938530),(1448,1135032458745126981),(1449,125355601207437),(1450,1531279404817883165),(1451,50583239688212),(1452,414377899525832712),(1453,7221379674953011468425913254453316),(1454,15384967400829514850324),(1455,1153058408234655928),(1456,1153061709319749822),(1457,139104060145843),(1458,1612349146651205673),(1459,1153061709117513823),(1460,93695662193782236897132548),(1461,16644513833),(1462,24696938544),(1463,131406002446470),(1464,137453652074653),(1465,139102919516317),(1466,3023129),(1467,118209647976595),(1468,3547144),(1469,20804255763),(1470,544961945942671368),(1471,544961945942654984),(1472,1878082963934691396),(1473,1153061709319692478),(1474,1540401502702059582),(1475,202316515500080),(1476,991273),(1477,140754468438203),(1478,7268746828455278141572),(1479,887303695062114436),(1480,29058572326),(1481,1612345298024710185),(1482,972894631594729629),(1483,68726255427601),(1484,972894631594729605),(1485,8377645419076633698935210775035945),(1486,1612358492500041798),(1487,22079307824),(1488,62870636594536924620849285),(1489,170432557203494),(1490,1477236208819634217),(1491,170427658084359),(1492,1144034165945630846),(1493,202326045212752),(1494,107603769918581432522653732),(1495,24696938576),(1496,11363649242107861958661),(1497,140754468831293),(1498,208924121587772),(1499,1711437685778587708),(1500,114857251049340193007632444),(1501,68916630976868551216070813),(1502,208915598762076),(1503,208915598639163),(1504,1711436586065633325),(1505,1117010915222388856),(1506,1720444884831576111),(1507,9150431836806961201300),(1508,1720545490481061935),(1509,13134568224769045602309),(1510,195720251220004),(1511,1139542110049312935),(1512,20804149295),(1513,1540401515654209543),(1514,8412530535465772695652),(1515,15385147562958699274317),(1516,75264155684703894810968198),(1517,4612140932572992127044),(1518,140204713033950),(1519,13209309965288424849455),(1520,153937332477957),(1521,544991086826258468),(1522,1612345298024915023),(1523,8120336392),(1524,3088392),(1525,991240),(1526,20804558910),(1527,1603340847884836932),(1528,1603336998922854436),(1529,9445872479811256221844),(1530,13135477955746092056638),(1531,13134536697925876686916),(1532,140204444549304),(1533,118211795779732),(1534,21476384830),(1535,8412562066711552172180),(1536,175930384293947),(1537,64383048373767858728108166),(1538,846776247694688277),(1539,18790817799),(1540,1026940575633997924),(1541,216195324518236168),(1542,2695289),(1543,66525822746632),(1544,881490688558545369538071666756),(1545,1153060607526084765),(1546,195720251220036),(1547,1720444884026376251),(1548,11437828103597085327422),(1549,71939609662749818444439694),(1550,1153060606586691772),(1551,1819512527466668073),(1552,981902380337037398),(1553,572024229194088508),(1554,279249567927812104),(1555,202865264607273),(1556,1148548762098712766),(1557,25703202876),(1558,1531274456948449348),(1559,4161241108),(1560,21542109192),(1561,572025879065829446),(1562,572024229798330455),(1563,154486752968712),(1564,1477236207812411397),(1565,34087612088337),(1566,180333127974920),(1567,1026940575633998021),(1568,2941239),(1569,563017030878871612),(1570,136903627808916),(1571,1400689310483333182),(1572,229255355867204),(1573,188029843726418),(1574,26391030841352),(1575,1148557009912316094),(1576,1531279404348096532),(1577,103366442524835),(1578,1130504673687797908),(1579,14462706768234515324934),(1580,959366236432547868),(1581,5152348603593309358401224892031110),(1582,4624854909797813294788254985568404),(1583,69823015329840),(1584,8254898236),(1585,7859209291242790887558),(1586,25568968752),(1587,626461136084909589234153734276),(1588,8560329705973257404550),(1589,572013780746444808),(1590,9445881521098660233422),(1591,9445881522747927675086),(1592,11363649245956354228265),(1593,69823657410009289765077124),(1594,1720444885033402462),(1595,7564011834922329342097),(1596,3022856),(1597,7674638264415596716172),(1598,64382089111547529435299997),(1599,6493974569610130817159),(1600,68916557090809215412502669),(1601,1400642026651025416),(1602,139654017458350),(1603,15053002578593220976646),(1604,15089670863666976956420),(1605,2293767),(1606,1531292598487629853),(1607,1603350193599430733),(1608,130307430326404),(1609,99143944944950097314693188),(1610,170431214927919),(1611,170431214927879),(1612,6287809451552326234636451158573060),(1613,1612345298024800335),(1614,30528992925989333826641940),(1615,1148538315999994054),(1616,881501563282706316697627066372),(1617,563016480049487932),(1618,9187550532977523703934),(1619,9408961004756541432034),(1620,131407076188294),(1621,131407277514886),(1622,140204712902846),(1623,37782953730596274151309358),(1624,139104932790456),(1625,1878069772278341692),(1626,140204444418232),(1627,75566202636138020875944082),(1628,6494042131851214160008),(1629,311993534808183059337183903820),(1630,32039855016569795229425670),(1631,14021128846212858413109),(1632,1603411766250586180),(1633,131407277514926),(1634,69521204589670402033369222),(1635,196819494387791),(1636,1720444883556876350),(1637,120410819035284),(1638,3375225),(1639,1121526065091354820),(1640,972895731307823254),(1641,188023401332823),(1642,1153058409308528824),(1643,1720444882952806479),(1644,38388006936212298646716454),(1645,1603350193733673028),(1646,3800470679781909250086),(1647,14430150804),(1648,391859900986572820),(1650,22012280849),(1651,1603340847884836900),(1652,572025880273862718),(1653,1531276106215890964),(1654,2924665),(1655,8120582182),(1656,227055460081702),(1657,8255381566),(1658,1126026915805282482),(1659,169328817643540),(1660,118761551708293),(1661,572025877857533981),(1662,69827377668125),(1663,544986138151632964),(1664,18790916125),(1665,945901042652929931544545951793),(1666,77380661294707545201705110),(1667,563016480653590596),(1668,76775349875234925918404774),(1669,122060287901841),(1670,8191295734861366821014),(1671,1387155418031472669),(1672,8744788132365077880980),(1673,140754603065534),(1674,227054990278726),(1675,20805312562),(1676,77379738772830983683883036),(1677,140204713124015),(1678,1139548161389797533),(1679,9445732883617715323025),(1680,118761551708229),(1681,2809876),(1682,188022327394323),(1683,1661888742552256599),(1684,136903627784342),(1685,9445849980507032027296),(1686,4161241138),(1687,1612420065151172678),(1688,69827377725469),(1689,210015244730478),(1690,1153058409308528856),(1691,122060287508561),(1692,34088082022438),(1693,140204444549336),(1694,1153040266292756625),(1695,999917878962176135),(1696,1121518367436087431),(1697,139654017573038),(1698,76775349875234927529214087),(1699,1040453574143393927),(1700,9187523510829668032647),(1701,972895731106242695),(1702,4058770140507771895876),(1703,391858252256149512),(1704,140752388292765),(1705,20804788274),(1706,20804788277),(1707,140751985573983),(1708,2293777),(1709,238052790648870),(1710,197370860421158),(1711,1148557004878659741),(1712,8597029514596345782420),(1713,515045624710964332880672653447),(1714,1130525566757953671),(1715,9371990951566763212966),(1716,140754602819744),(1717,118761551200403),(1718,188023401275411),(1720,139102919516314),(1721,175930383761456),(1722,140202431103130),(1723,9445872506201884500164),(1724,9445872495206566863053),(1725,122060287901853),(1726,1153061706836607121),(1727,24696963089),(1728,138554371571901),(1729,999919528296767623),(1730,1121523315305283753),(1731,2695489),(1732,202317522141225),(1733,1711436585126035509),(1734,1612349146651181143),(1735,22884286472),(1736,69521425955105635693084806),(1737,4686022490507453284414),(1738,1333157302144147464),(1739,999919528296767638),(1740,17114833132),(1741,1531276106215891012),(1742,140751448309855),(1743,9334867750697129189524),(1744,70126147164367078200475797),(1745,175930249560117),(1746,18791178293),(1747,1612349146651205719),(1748,981901280825409620),(1749,4649056940368151035980),(1750,139654017433777),(1751,76470978287234057325674641),(1752,886464203846024866999950450725),(1753,9371513495230343659596),(1754,38387305887874955239481388),(1755,140754200363221),(1756,71335183677961894102401192),(1757,14021002745424701399110),(1758,140204713132222),(1759,140204712812734),(1760,227055460081726),(1761,9445872513896787853474),(1764,15385147558008279416877),(1765,16040902799),(1766,1697904893777846279),(1767,188023401275474),(1768,7674633757517434462344),(1769,140751985565856),(1770,1603336999258464292),(1771,1603336999258398788),(1772,195719848419405),(1773,140754467790909),(1774,11438305440068146454534),(1775,15237560097920202022971),(1776,68727597416477),(1777,140204444410040),(1778,950360688592978068),(1779,1148555359436914863),(1780,114861087508179586625536036),(1781,1148557009912447198),(1782,139104932921557),(1783,136903627808789),(1784,1148536116573946006),(1785,14430150852),(1787,1711436586065559597),(1788,127008090284179),(1789,1720444884026613847),(1790,999883789739106446),(1791,1720444884764966974),(1792,314468810017979606455237853228),(1793,119860794368133),(1794,1153060609606647981),(1795,124808865546388),(1796,4464598510128979419204),(1797,59152836575139768046038293449271525420),(1798,30829305680793252013326340),(1799,1571814550109012044),(1800,32038674249289996760563716),(1801,382840057213919282),(1802,247608864078205897098620190726),(1803,14093884489945752133694),(1804,139104932782264),(1805,51682885672989),(1806,32039854985043494433767428),(1807,1819630178432155689),(1808,1612349146650796070),(1809,1860157077789138982),(1810,207265324654630),(1812,116558701961237),(1813,32039965719555534293139484),(1814,549710667369995814319500083332),(1815,6247229764068414440926157362839558),(1816,1697926886695206991),(1817,103915929854108),(1819,959382182505652357),(1820,69827377815593),(1821,1071983720075411495),(1822,1031448572636012581),(1823,1071984270166999079),(1824,169334790332452),(1825,10920927384338698674184),(1826,1071984270166999175),(1827,309522188201359284754597658668),(1828,1720444885033345086),(1829,4686036001307274756144),(1830,153937332576264),(1831,75264118773202451481403598),(1833,1612349146651090995),(1834,170436315299878),(1835,1333122117772058632),(1836,55531176370196),(1837,1477237308465479748),(1838,1071984270166507591),(1839,116561924366485),(1840,1657393389731881008),(1841,14093884498192559104071),(1842,815249400095998013),(1843,8523817008),(1844,9371945897974813687943),(1845,238047488974886),(1846,1477236208819552297),(1847,1711436585126060123),(1848,1531279404482338836),(1849,207263780880446),(1850,1711436585125773371),(1851,29058474004),(1852,1121515618052923526),(1853,118761685950597),(1854,115465624213971494951903294),(1855,102762089250996398223433765),(1856,32039854985043497454092332),(1858,10773132750418941878293),(1859,1603336999258267693),(1860,4612235513111425548336),(1861,972894630655205533),(1862,1319612968828518444),(1863,1711436585126027349),(1864,68727597342768),(1865,1720444885033345118),(1866,162730942472228),(1867,62870046285209169761992837),(1868,463918596079878212),(1869,66527366406226),(1870,66526292525118),(1871,274854729056008854737420501036),(1872,1441181021038223381),(1873,32947139749155317058322478),(1874,1387177408666705956),(1875,18791178269),(1876,1711437685778645052),(1877,4161085478),(1878,6912720937),(1879,30226244885681618611650564),(1880,32039854985043497118474286),(1881,1153061709319823535),(1882,69827377815605),(1883,1878056575655444533),(1884,118211795878048),(1885,1531292599561445461),(1886,1333121018059104264),(1887,153937332297736),(1888,13134536697925339521029),(1889,210015244632123),(1890,21475876905),(1891,8523817001),(1892,1860053722890649619),(1893,1657394487230062640),(1894,180325276221481),(1895,262460819450183666109136388100),(1896,202317387923497),(1897,175926021685289),(1898,1711436585125765173),(1899,1878056575655624724),(1900,32039855025580842439712786),(1901,9445849980507032027293),(1902,12619104324228106330132),(1903,208915598762037),(1904,8120508436),(1905,1396176914292990014),(1906,115463853326546466148769854),(1907,202317387923473),(1909,24696938537),(1910,1333091880732368901),(1911,227056332455986),(1912,202317387915335),(1913,1387137825308483604),(1914,7305658333200229924999),(1915,111232096363470263503101960),(1916,307041169708493865358073569308),(1917,13429788191944442880044),(1918,14610384314611744284750),(1919,1711436585126035507),(1920,12839492373888685932572),(1921,1477228511097069575),(1922,76473302878739515617616004),(1923,180326282944580),(1924,15237560097920202039335),(1925,10773389486384832880644),(1926,981897982156111924),(1927,4649056940368151019591),(1928,1819512527802286124),(1929,1117015317765783672),(1930,32040039506528530462138412),(1931,195720251220053),(1932,8744783623814292676756),(1933,76473782489586229948162196),(1934,77078356079854138502127764),(1935,1135026966690889852),(1936,1580821747216007212),(1937,1035947774888738918),(1938,463926293131092053),(1939,101167217795220),(1940,192422991355981),(1941,233653603762224),(1942,981897982156013608),(1943,1148522920823586978),(1944,59243416400319521383055493),(1945,1540278906819518471),(1946,1387176309222187044),(1947,1040457421158686884),(1948,53175367061161308051770947012514693126),(1949,1819512527668027438),(1950,1135006070466060309),(1951,756690507694317608),(1952,188022327492615),(1953,1603338098971279396),(1954,12618608899682665685074),(1955,140752388227229),(1956,1026919677798555669),(1957,1153061707239112815),(1958,14315123785353289572356),(1959,170979897286676),(1960,1153060608666869925),(1961,3547156),(1962,8781690636508918759593),(1963,1387164214124494893),(1964,8191151602079091572878),(1965,9408979015306088562845),(1966,1135026966891733116),(1967,8120680495),(1968,991279),(1969,76470978332271153312407700),(1970,10847144917140509089798),(1971,6641507992001781465140),(1972,1720444884831682607),(1973,1000371018179327176932072439861),(1974,115464222261428487344062511),(1975,1657394489108856879),(1976,309517049787042102958375354372),(1977,1328620170231005260),(1978,851246853583683604),(1979,10773348932546904498180),(1980,227057674961006),(1982,1116978477548609557),(1984,1121522215793655977),(1985,1144000075715485717),(1987,37480611536681379444596764),(1988,8818579617206003564698),(1989,139105000169660),(1990,1153058409308160169),(1991,9335097462319832473769),(1992,1661896990164557884),(1993,136349106503689),(1994,9408961000907847622825),(1995,15090976931201434664981),(1997,1117012568382251128),(1998,382851052866797576),(2000,631424381406204766895824052344),(2001,9150287688078679777362),(2003,47834460618772),(2004,3023191),(2005,140204712951968),(2006,138554371514540),(2007,70126147164364328347664516),(2010,3023169),(2011,572025878931275826),(2013,8523317298)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752834,get4 s2752834 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752834 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x116419d8d371d31 0x80a0f2c4350832 0x3b6a101c2e70bda 0x10642f38a790c56) (w 0x17fa476c0cb086a 0x2b9e15185a51e32 0x338e1ff86430841 0x6243b183f7010d)) (q (w 0x4e4573810f006a 0x132467180c3026a 0x1c3c0ac83a303ca 0x116419d83730f8e) (w 0x1fac246848f0832 0x20cc24588ed10ea 0x2164301830f086a 0x32c0d582b3037a))) (q (q (w 0x1fae1158e0c810f 0x225c3ab82af1e82 0xfac06480d50d5a 0x338c37e86f30df2) (w 0x79419d89e10992 0x122c21a841908b2 0xffc7d181591066 0x6f404380cb061e)) (q (w 0x32c0d582b310b2 0xfdc0878762810f 0x132409a81390772 0x7960ae84a71f42) (w 0x79444080c311c9 0xcec5cb87ab1976 0xffc21a841908b2 0x150c0658a7910ee)))) (q (q (q (w 0x2f6a0f2c47108ee 0x23b61ff88e58676 0x7960d582b303ca 0x2b9e2c883c90b15) (w 0x11e452e8f0f1c35 0x249c3e38fa308e6 0x79443a85d90c4a 0x21641ff808710ee)) (q (w 0x21e0d582b30196 0xffc4f088dd1e81 0x10743ba84e683cb 0x3d0402f86488eeb) (w 0x180c3158d508c93 0x226478348dd8bce 0x338e6d58bdb86b6 0x10d420c845911ba))) (q (q (w 0x11dc0658a7907fe 0xacc20d848b08e2 0x3e9c76c8a3e9a6f 0x338a6e2c4711adf) (w 0x2dec6e24ce387fe 0x2f6a69bcd371e9e 0x1c2433180fd0836 0xc3c6d583cb087a)) (q (w 0x11c423b83ff1a6e 0xd841ad8f709a6f 0x32406a841b1596 0x1c0447988b107fe) (w 0x34dc44087050dae 0x371644b8f969a6f 0x284465d85a70e95 0xaba6e3c76308b6))))) (q (q (q (q (w 0x1ab43ab8b690fd6 0x2ad437e86f900be 0x2da606a80c9083a 0x98c515ca2b0201) (w 0xfe46e34df580d6 0xcd46fa87ab07ee 0xfac3f68b690666 0x122c1ff81590992)) (q (w 0x6f446e80cb10ee 0x2376159848b031e 0x165c29184d913cd 0x3d3c57082ab10c6) (w 0x32c53c818f11ba 0x1064159843508b2 0x1a3c324863891bb 0x32406a86498fda))) (q (q (w 0xc241868a4907fe 0x237669b83ff11ba 0x27be137859713dd 0x27bc155830d0c91) (w 0x35435688a5177e 0x1c2438080c30192 0xffc46e88810eda 0x3d523b6cd37031e)) (q (w 0x16241ac88630abe 0xfac1bf88dd9b9e 0x132436b8757134a 0x1aa4355854102b2) (w 0x20cc15585ff0916 0x21dc13785a50b52 0x106c17e890f0546 0x32c1ff80c31efa)))) (q (q (q (w 0x106421a8459031e 0x3d3c5bd8d6e93df 0x27bc458845d14f3 0x10f24f7c0cb10ea) (w 0x1d5c4d283eb11ba 0x1aac2a081590992 0xaac2ff848b0d52 0x9bc2d285a91066)) (q (w 0xbf448782a310ee 0x32c1ff80c31efa 0x106421a8459031e 0x136452582a291bb) (w 0xbf4431826f0a46 0x3d3c7d18ae10556 0x23740c783ff0832 0x2376065887513de))) (q (q (w 0x21dc4f7c5d91b79 0x21d446e8307061e 0x95419348dd8196 0x2c1626c8b0496d3) (w 0x1d8c25a85790c41 0x237225ac5ab1422 0x6ac15980870eda 0x3d041b08ad6810f)) (q (w 0xe3c1ad8d4e8edb 0x23761ff876d0cf2 0x1ad439482030645 0xe3c3378bdb1b82) (w 0x237402f86790c72 0x324238847707fe 0x80e0de841b01aa 0x3d045ed80671ee1)))))) (q (q (q (q (q (w 0x225c6e08b7b01fe 0x1bf437986ad0cc6 0x20541ff833b15d2 0x80e04388150406) (w 0x1dd40d881e90301 0x1cbc3378677055e 0x1bf437c86390d5a 0xcec79289e103ca)) (q (w 0x32406a81e587fe 0x19c0f24775837a 0x1ab43318b7b01fe 0x80c3ba841f0dfa) (w 0x21c40a81bd07fe 0x176c0098c5a83cb 0x80e1fb87970b42 0x80a56bcc370201))) (q (q (w 0x1e6c0ae84cd1eb6 0x205c2928ad700d6 0x1c3c1d183a71d32 0xffc245845d17b6) (w 0x207c31484350fa6 0x21c06889e3103a 0x2fd2101c41b0196 0x235c39486ad0a82)) (q (w 0x22044198dc10e12 0x106c1018bf58196 0x80e04381e5102a 0x1c3c155859b1939) (w 0x1bf422e8bdb0d5a 0xcec574837317ea 0x794101881507fe 0x1dd452441e5810e)))) (q (q (q (w 0x21c40a83ff03ca 0x16247d4888083cb 0x13341f585431976 0x11ec23887b702b2) (w 0x207431383ff08ee 0x157c41084a70196 0x313c30f881f11da 0xc3c4108627094e)) (q (w 0x207440a81e5060e 0x2b2a0f2c0870196 0x2f6c6e086d10de6 0x17c33c838f06b6) (w 0x11dc1ff841b11ba 0x225c625420388e2 0x1bec3798775955e 0x20741ff8ce30842))) (q (q (w 0x2f943f548ed8196 0x3fc02f837d0686 0x1c14331873b0eae 0xcf476c843d0e12) (w 0x22c40cf83ff11da 0x2dec15782ab0b36 0x11c423b82031e9e 0x1fae1a9898a8407)) (q (w 0x28fa476c3f91c06 0x2b5c6d5841b06b6 0x23b43cd806b1166 0x13342d085df07d6) (w 0x189c56184a702b2 0x80c183830f1042 0x11dc23d84710f6e 0x20741ff84190bce))))) (q (q (q (q (w 0x8a468442038196 0x205c0d884d9155e 0xaac0cf85971b26 0x208a459c603055e) (w 0xdfc2c48359160a 0x22cc35486d70eae 0x2b5c02f86390cee 0x32440e852707fe)) (q (w 0x22ce0de80cb01aa 0x37ac476c24905ed 0x22cc410890f189e 0x2f6c38783af074e) (w 0x1f4c1ff848b08ba 0x7942938203103e 0x21c06889e3103a 0x2b2e20d81bd0196))) (q (q (w 0x2c164878d1b05ed 0x278c56588331042 0x149c101881f0fa6 0x6f4065881d03ca) (w 0x2dec76c4acb810e 0xcd43878f4f14ba 0x1174101848f1f4e 0x37ac1248dc297b7)) (q (w 0x20842ec8c37989e 0x18a43e9848b17b6 0x32c40e8203103e 0x129c68d8b4e97b7) (w 0x20cc41088d70aaa 0x18a43e98acb17b6 0x7942938203103e 0x32c043881d037a)))) (q (q (q (w 0x2f6e2ec8ac29597 0x2b2c183830f1042 0x6f4101881f0c52 0x21c40e81e50a4e) (w 0x67c3ba42038196 0x107466c86fb0de6 0x1bee065881d07fe 0x28145ec80410cf1)) (q (w 0x333c27d8541039a 0x8dc1c7881709b2 0x173437d8333066a 0x20740f2852707fe) (w 0x20cc246848f0406 0x10d406581ab010e 0xed40c883528357 0x17e42d084f709f2))) (q (q (w 0x1b5c1c146fb8a4e 0x10f402f8ac08eeb 0x15044598ed90686 0x56426683eb0df6) (w 0x7941ff89e30192 0x20cc245848d091e 0x6ac40f86290832 0x6ae0658087103a)) (q (w 0xffc11b8643083d 0x20cc246848f0406 0x6ac5ab81ab037a 0x2abc41141ab8406) (w 0xabc21e819f06b2 0x1bf437986ad112e 0x168426c8c6c846f 0x189c1fc83f71316))))))) (q (q (q (q (q (q (w 0x1bec6fa879a8df7 0x208431384cd1042 0x8dc2f3841d0666 0x149c1ff8159094e) (w 0x9246af46fb9042 0x1bec40f8b6117ba 0x189c3e989e3094e 0x107c065881d1042)) (q (w 0x20741ff81ab046e 0x80c0f280870196 0x80c1ff86488357 0x176440f830d0612) (w 0x208418386271586 0x6ac06a80c9061e 0x8de04380cb103a 0x205c0c58f95169d))) (q (q (w 0x207c11b8ae113ce 0x129c2d085cb0bb2 0xc3c41086271586 0x149c10181ab060e) (w 0x32c40e87d303ca 0x149c49d4087810e 0x7962b98bdc8357 0x80e24c84a30ec5)) (q (w 0xaaa11bc33b1329 0x1c14356873b1ca6 0x26d2324cdcf0e12 0x123c1ad8aab12fa) (w 0x22ce1888f6c8df7 0xa3c4c4817f0ec2 0x1adc3c586fd0d42 0x3dba4beceb70842)))) (q (q (q (w 0x17c07f499584aa 0x3adc4be865b13cf 0x1472502c3ff0676 0xd7c5ce4ac18abe) (w 0x24d414186f29597 0x160c54142838842 0x1adc3c2860d0642 0x1a5c49586a1118e)) (q (w 0x298a62dc28b1897 0x372c3104c9d8ae6 0x2d040f14cbb82a6 0x22ec1454b418316) (w 0x1afc3508f389177 0x198449c8edc99b3 0x338e34b869f112e 0x8942ae4d379126))) (q (q (w 0x292c27d84f90776 0x364e0158b5c9adf 0xb8c69bc0d71a6d 0x3a026e3c0871b7b) (w 0x86c2ae4e278612 0x336666c87929c6b 0x4e2728c19f0559 0x11c448d4e8182c2)) (q (w 0x137c2104e8388ee 0x21ec2c983d49d33 0x35fa1eacc3506be 0xc5c4f64c358eae) (w 0x1ac13185ba93db 0x3b762538d509db7 0xffc49785971409 0x35c72c492f81ae))))) (q (q (q (q (w 0x1c4c1d58f00940b 0x1a445248fa71162 0xb547a788c1061a 0x371c69b82e105be) (w 0x1c4e04383ff01ae 0x2b026e3c7cd1595 0x1b542c44ac186b2 0x107c19a870e9dd3)) (q (w 0x19cc7b24f018842 0x10f2787c2ab055a 0x343c210841f1df2 0x1aac49588f3134a) (w 0x9c41ff82ab0d4a 0x3c6604882049df3 0x3ce613382650409 0x166c2cb828312f9))) (q (q (w 0x1c0479980fe8507 0x385450f497d8cb6 0x164270ac0d70516 0x35c4584f3384aa) (w 0x3cce799868e9eab 0x3d6e184830d1c21 0x3be2788c3091e21 0x241277cc48d061e)) (q (w 0x28546d249058aaa 0x35527b6c2711a1e 0xfc43874f7b8d5a 0xf562b083d49eff) (w 0x348e1ff8d231b9d 0x3e9a7c2c2f70bf9 0x5c42d084fb0666 0xb4c29389fd0bfa)))) (q (q (q (w 0x281469b885d19c6 0x272c21d4a0581ae 0x5e419d89309397 0x67c1ac8a409263) (w 0x133269bc5190a2e 0xbfa7cac3df07ae 0xf9e2bb83e507ce 0x2d827cbc59b0a0d)) (q (w 0x186e2ec861b07ca 0x24d25b7cb6f18d1 0x3fa498c9310b36 0x1c244fe86630382) (w 0x9c44408ce31396 0x22027ccc0d707fe 0x2e6c32c49d993b2 0x5cc0e0869101fe))) (q (q (w 0xc4c18a82ad13fa 0x9c44518f4f19c6 0x24c20e0c0d707fe 0x3e62498c1790676) (w 0x363c57441c18382 0x205a574c4dd00de 0x3d3c1564b9b9476 0x376c34c4ce384e2)) (q (w 0x24145a74699851e 0x24165b0831905f6 0x338a507cb53141d 0x25c1024b5381ae) (w 0x376e2b4891a99c7 0x3c1627b8f0509f5 0x14627ccc0530a35 0x69c5a94f9f8aea)))))) (q (q (q (q (q (w 0x27f47bb889296a7 0xcec4448c109eef 0x8140b28f9e9823 0xc8c4868a309f3f) (w 0x2b02518c30f12da 0xc2c2b64ac1833e 0x3cba2b6c60f0c16 0x5bc65b460b862e)) (q (w 0x134265bc01502da 0x15f452f4f2f82b2 0x3e862948d3a94bf 0x2b4052824104d1) (w 0x68431c8f3a8483 0x26ac35189a09f47 0x240a351c30d0342 0x154c2fc49038bba))) (q (q (w 0x3cae2b08f2a9343 0x162c1d4c3a90e85 0xd6463447439b12 0x1e4c2cd8d5a9f4b) (w 0x1c5b74b3f967e 0x3ea61db87969f4f 0x3ec629082b50b89 0x35c1ff893110ba)) (q (w 0x2b0c68d8dc29f67 0xffc49885d90fc2 0x3ece7d980d71f62 0xbdc2fe89030c01) (w 0x3ecc5a988669207 0xe6c65b8d5e96a7 0x37ac6278c6d0492 0x10d420c8f550916)))) (q (q (q (w 0x186c52f4cb78bb2 0xc0616083008c37 0xe442ec890f1c0a 0x3d542458c4f18da) (w 0x3ecc5a985d9196e 0x2d4e3e78b0494bf 0x2d4c65bcf6d0f69 0x17e252fca5f101a)) (q (w 0x3bcc3a14b539f52 0x1bf437c86a10eae 0x1564300474384be 0x702702c2f7040a) (w 0x7061ff893110aa 0x1c779c3531e09 0x297c7d881c09e0b 0x3ea603785ba8383))) (q (q (w 0x3d445174fb384be 0x1d0c7804a2f8aaa 0x217a3a1c48f091a 0x14cc29a8b6d1a4e) (w 0xffc6c78f009a4f 0x1bc7aa848f091a 0x97c69381170bce 0x1f041708fa89a4f)) (q (w 0x343a6c7c25f1a46 0x349c6c74f5184e2 0x70606b8a5f0382 0x2204083c467020d) (w 0x3cec3328639015e 0xa0c2a08bb1132a 0x225c3ab897d0c02 0x23cc16982d50d42))))) (q (q (q (q (w 0x24bc37e86f30df2 0xa0e1ff833b0842 0x45c1418fb11001 0x32dc52f81c1100a) (w 0x348c40142838382 0x35c0e08283125f 0xf3c2b38adc8383 0x18a40e0428387da)) (q (w 0x25f612a8f3a8383 0x313c557877d14c5 0x235c6e1819f0aa6 0x329c2b985750a2a) (w 0x2ba440a852109b2 0x179c1ff84351736 0x17643fc825f0fa6 0x1df60e088210c46))) (q (q (w 0x1df43e98b0513c5 0x3e723bec1c11042 0xcec1ff88d780de 0x2b767d8881494bf) (w 0x7043fc862914be 0x97c5cf8ba495d3 0x122c1878bf49737 0xb4c5cd83eb099a)) (q (w 0x30c2f38159149a 0x18a44f1833b09ba 0x1fe43148ae915ba 0x309c6c44add8382) (w 0x1e6c0ad84cd07d6 0x208c1ea848b0bea 0x18a456e8827102e 0x7043fc825f0efa)))) (q (q (q (w 0x158c74f41c187fe 0x1df60b9828887ab 0x1d0e2f383ff0e85 0x70443b82d3121d) (w 0x7047d9880895bb 0x15cc4574add95ba 0x2fc236841695d3 0xcd41f88ecc817f)) (q (w 0x15a437c8e010dae 0x179c24687431e02 0xb5416f82e10506 0x11b612f83ff1262) (w 0x11b43a1c30f1065 0x21a440e880915ba 0x1840e4446d8382 0x20242368fb29263))) (q (q (w 0x23e4145446d8382 0x11b247cc271061e 0x2b760e0881d01ae 0x39ea5c7c037171d) (w 0x56475c4b9f88a2 0x309e2298e4e97eb 0xf9a563cf27158d 0x14c465743e78ae6)) (q (w 0x32de2988ea2995f 0x8b21eac53307a9 0xc6ee422d835a 0x21f61f6887c9a47) (w 0x12d211ec3130479 0x2db44ff43138b4a 0xeb65e683ac896b 0x13d460180071921)))))))) (q (q (q (q (q (q (q (w 0x16942ff85ab0862 0xbf407582a5053e 0x23ee47d890a93ff 0x1442189c3190625) (w 0x3646e1490b85a6 0x386c2458bcd96c2 0x20a446b4c038bb2 0x67c4e04d2787fe)) (q (w 0x28dc21e8359155e 0x1bdc32c865f112e 0x9aa693c3ff1a4e 0x242e693825f1216) (w 0x329c2ba82fb121d 0x3964400852109b2 0x704485880d0f9e 0x219c51d880c9217))) (q (q (w 0x122c61b4ca787fe 0x188c2ec87e51162 0x2d8444e8a60986f 0x22c407e848b0cb2) (w 0x22c661b8623034e 0x329a482c4a71209 0x22c6485892f1162 0x3322485c45d0e1d)) (q (w 0x1b6a530c561167e 0x2abc42f4b3f9cd6 0x10841ac8ed910aa 0xabc5bd843d033e) (w 0x23cc44e889718a2 0x276432d8659091a 0x1bc18786f71476 0x71c1a149d987fe)))) (q (q (q (w 0x1ab44fc889716f6 0x71e1ff875d0ea2 0x225c5bd8f410685 0xdf40e5867b113a) (w 0x15040b881c71da2 0xffc19984f709f6 0xfdc79641c784be 0x304c30084cd0aa6)) (q (w 0x22744034c3785fa 0x3f41ac8659155e 0x56c61b87b514ba 0x37d4400848b0f32) (w 0xffc3218c511066 0x27643148501061e 0x70445889d9125e 0x22c650288208c87))) (q (q (w 0x167a497c819010d 0x3be435685370a6a 0xffc1388f551182 0x21c4389459f861e) (w 0x1cbc60a871293b3 0xffc19d8c510df2 0x3db458287c2940b 0x22c438987e91032)) (q (w 0x215438948b18c52 0x22c6458864294bb 0x54a582c06b0205 0x1541248dd1096e) (w 0x2f6455785191252 0x56c26c81b30122 0x179c2cf892e994f 0x6aa2cfc6431162))))) (q (q (q (q (w 0x281452e48b18c52 0x167e321859f1162 0x3c4a321c5790ec5 0x1c4c23648b18936) (w 0x21da236c59f10d2 0x29e23a1c59f0e86 0xc3c4348743091a 0x142a3a1c59f10ee)) (q (w 0x256432c4a059882 0x1d3e3a7857094bb 0xffc51d8c0310c5 0x249c3e388090fde) (w 0x11b43a186250bb2 0x167c43487130b3e 0x167e2e9891a88db 0x1d0e66e859b1481))) (q (q (w 0x1072034c0691455 0x274c479875b096a 0x23741f88ecd0da6 0x21cc79d41c7838e) (w 0x1eca25ac6a31356 0x2ffc5f946a381a2 0x1a2a439c62905fa 0xaac75e81a104ee)) (q (w 0x2376352867d055e 0x2e6a030c0610ed9 0x23741f88c1105a6 0x19e4319848d071e) (w 0xcec43e80611066 0x32403787c30f7e 0x30c1ff80d501a2 0x30c4398629061e)))) (q (q (q (w 0x1db606887b480c3 0x3e0c061887300c2 0x70423680c310e6 0x2ea42bb8ca480c3) (w 0x14640cf889e90e7 0x319c63448dd8aee 0x1bc46e8013002e 0x1d0a439c873061e)) (q (w 0x237668c81a706be 0x13324d5cc83055d 0x122c0ad8a3b87ee 0x3c8c6fa88330f4a) (w 0xc3c03789ab034e 0xffc2f3887311ba 0x168c2d08c13022e 0x30da439c6291a3a))) (q (q (w 0x20cc3cc848b02b6 0x21cc406830f1bea 0x65c2a984f11206 0x2fcc300816902e2) (w 0x2c82278c62905fa 0x12340e34873834e 0x148412f883310fa 0x1bc43987c109b2)) (q (w 0xffc2f380d10f86 0x13c47c1876d061e 0x1840e0846d0186 0x346c17d85fc80c3) (w 0x347435185d90c52 0x11b40e080610bb2 0x4e450785fe80c3 0x5640e0c2fd1416)))))) (q (q (q (q (q (w 0x13c67ac82fe838f 0x20ce0ac88b10999 0x249c2d282b7053d 0x3df406b881d05fa) (w 0x21ce030846d0186 0x227415b830f1831 0x5c403781cb0cf6 0x30c7be82fd178e)) (q (w 0x97c312887708da 0x2b7403088731012 0x21ce40d88a880c3 0x227444b865d17a5) (w 0x325246ec6b50d72 0x26ae187856f188e 0x11b406b892f00c1 0xcec624873688db))) (q (q (w 0x14cc42f88551b4e 0x18a40d58f8d0e26 0x6ae030846d0566 0x11b612d82550d21) (w 0x6ac434871300c1 0x6ae24c8f2c80c3 0x3832030c0cb00c1 0x2e2c102492f846a)) (q (w 0xb547174a0b85f6 0x9bc6a94a0f83d6 0x24ac444869894f3 0x223407e469982f2) (w 0xa3c0bf8760911b 0x5e460547619312 0x37b43fe498980de 0xd6461e4add9012)))) (q (q (q (w 0x2e2e1fb84c89643 0x10ca5cdc0e31ad5 0x1e244614bff8072 0x25f419347898bb2) (w 0x300e1cb897d8646 0x1fe2608c0670c71 0x3a409c4c199dc2 0x380c0524c3780fe)) (q (w 0x54a09fc10f027e 0x13f261ec4a50126 0x1642623c5530692 0x812624c2110412) (w 0xf5c28f4c83847e 0xfc42c44ca5990a 0xfd43ba865e99bb 0x37b23bacb0500d6))) (q (q (w 0x96c1cb4d1b8a4a 0x13640c88a769a3b 0x168468488ac9a4f 0x1fc0ac813e915b) (w 0x1d8679d8760827f 0x1a3a684c2750515 0xca26b5c2d705ca 0x1a5268ec3231a3a)) (q (w 0x1a562a2833707e2 0x37ec1c7854519b9 0x10146ec86e099bb 0xd526c7c43b104a) (w 0x129c5e64ddd876a 0x3cea5e6c5d90c4a 0x7a66018d1d03d2 0x9cc1454c038c72))))) (q (q (q (q (w 0x393e7bd87729c37 0x39747394e598b6a 0x231c6ff85b50abe 0x3334403c89d100e) (w 0x101c77786529cbb 0xaec0d88e0d0ce6 0x8c400f886f041e 0x230415680ff19ee)) (q (w 0x1ab433186a1112e 0x248c2da87730ece 0x2b044804e6b84e2 0x2a1e0718a869203) (w 0x3552560c3f71b51 0x3f432c8e7b913a 0x1fbc5e688769d3f 0x2f6a77ccd1b1d47))) (q (q (w 0x3be441f88430c52 0x196444e88c1060e 0xec474f806101fa 0x207468d88109d3f) (w 0x346e03083b11d3e 0x202435586610ded 0x3a7c6aa8ea29d3f 0x97c4c488369d3f)) (q (w 0x2b442e287fd0a42 0x346c15a8e9f0c52 0x2b424c4c0610762 0x20441d8881d056a) (w 0x262668d898900c2 0x346e16f825b11f1 0x15fa74fc5250569 0x103c2154ea387ce)))) (q (q (q (w 0x16842e58af49df3 0xf840098a6295eb 0x5941a4851b0a32 0x168c2ee85db0862) (w 0x72a789c52309b2 0x5c1954ea19d42 0xd3c1a483a10026 0x34c02e8c029eab)) (q (w 0xd84447405d818e 0x1b0c1a34c0380be 0x1fc08586f09eb3 0x26627b6c1350272) (w 0x3e762ed8f8d881a 0x3e747cd8a5b1ba1 0x5646d786610916 0x1aac1878df50f56))) (q (q (w 0x1f1c030883f1aaa 0x269418789570fde 0x355435687930d56 0x6947d14a5b9cb2) (w 0x1ad4143805d0386 0x1aa444e8c5f146e 0x21a44048d5504be 0x33c0618a5b1cb2)) (q (w 0x139202ec0c701a6 0x205465b8029004e 0x148c2cd82771c1a 0xabc5bd8f69091a) (w 0x201c1e783610556 0x1ab444488c7116a 0x1dcc3b487671ce6 0xc3c67985010b62))))))) (q (q (q (q (q (q (w 0x97c5a341c3837a 0x70c3fc84e58b6a 0x262402e881d061e 0x5e40b9815e80bb) (w 0x115c69a879c82bf 0x198408041c38c52 0x28e651c81ca94b7 0x198451b86bd1d41)) (q (w 0x97c03781010cbe 0x30c0e1805c968f 0x26144ab4ea19312 0x329c57a8b52930b) (w 0x122c6d784cd0366 0x26943c9815d12ae 0x37d435586ad0f3e 0x14942e1830f1aaa))) (q (q (w 0x18431487d9086a 0x28dc25a8836994f 0x17143548c5f0a42 0x20ec15a8d5504be) (w 0x30c3148ca70ffa 0x1eec06380d300ba 0x3a840308989019e 0x1840e18810896b)) (q (w 0x12d44c4805d0186 0x57e138815e80bb 0x404037805f1c19 0x198c46082ad061a) (w 0x21dc2d887730d5a 0x12d613880c701a6 0x18941698ac91221 0x140425a85d9121e)))) (q (q (q (w 0x5a25ac98900ba 0x70c25a4ca78226 0x3e12750c9890186 0x188c2ec87d91d66) (w 0x18475088430f76 0x12d44c480cf00ba 0x1745e68820896b 0x10ea02ec4b50fa6)) (q (w 0x55c6d74989880e 0x97c13187989b5f 0x3ace04580a49d43 0x10aa342c68518e1) (w 0x15045624c7186aa 0x2c546e98da8958b 0x10342154b1585a6 0x3f450a8cf69f0b))) (q (q (w 0x2a261388a889f47 0x196449588971175 0x2c0a45dc0fd0cb6 0x16da581c3fd0b32) (w 0x10342d64e259c4a 0x3ec60b6816f0742 0x10c245dc2e11175 0x34009832f01de)) (q (w 0x154c7aa83a1002e 0x176418c8dc29f67 0x3ef632d81009f73 0x2a3a548ca910705) (w 0x16645024a8f84e2 0x146a502ca41055a 0x16745024e519ca2 0x168c21547438e86))))) (q (q (q (q (w 0x5ec19f84e6940b 0x3f060678cf69f7f 0x166c26a8e0d0559 0x21bc218833309c2) (w 0x40406180cd018a 0x1dcc33186ad0762 0x1d9c44b87691112 0x33e46384fc38b6e)) (q (w 0x3f1613b8e1098e3 0x3f1e0d3835f0e85 0x15dc0db836f0a3d 0x331c2028e1c9f93) (w 0x3d2a7e5cdcf1ada 0x39cc7a5c953060e 0x15f430f4fcd8ece 0x3ba2bece330602))) (q (q (w 0x299c37b4fcf8162 0x3f462d18c7094cf 0x18042fe8c911409 0x3f5614c80ed1fa7) (w 0x3f427ebc25f1d29 0x22fa5a9cb531af2 0x2d0c7c248bf88ae 0x13bc5024b438bb6)) (q (w 0x35da277c6010bfa 0xcba6bbcf551f66 0x26840098fb38742 0x10ac5cd87f50b46) (w 0x37b26bbcf551aee 0x7927ecc45709de 0xd645c241e58946 0x196428e889d112e)))) (q (q (q (w 0x3f6e44f8101033e 0x3f3444b848b087d 0x9441934fcd8ece 0xb4c2a0868484a3) (w 0x17640bc85fd1186 0x94618882508d0b 0x18ca461c35f13e1 0x28142fe4fdd818a)) (q (w 0x314e62987d2940b 0x3c427efc48b0d19 0x3f86194832304b6 0x32065dd8c810271) (w 0x3f8e2b1836511b1 0x13f427f84d90a55 0x72c199854102e2 0x9840368b1b0b22))) (q (q (w 0x98631686c280db 0x37ea361cd6b1fc1 0xc345b44b1b8ac2 0x363a5b4cfe11ad6) (w 0x841a34fe586b6 0x4e27f3c38306fe 0xd647284fe980f6 0x3fae2d0851e9ca3)) (q (w 0x16e43b986631a01 0x166421b85069a03 0x2eae5d584f69fdb 0x13da7f7c02b09c1) (w 0x16b27f8c3b7076a 0x3e7c17a827b1156 0xc3c73942f58bb2 0x35aa455c80306be)))))) (q (q (q (q (q (w 0x56c3cc4f9f8c72 0x3f34455880c9fe7 0x22ae2dc8fc706be 0x3f1c4008b9d1019) (w 0xd7c2dc87671292 0x22a27e6c8ab0c4a 0x15846c68593061e 0x3fd64638949101a)) (q (w 0xfc40d4802b1d5d 0x6a64ee87490396 0xd7c6b6806f1186 0x225c4e98ff504be) (w 0x1dcc3b3877113f2 0x137431280610b72 0x200a455c8ab1f9a 0x35aa455c8ab1712))) (q (q (w 0x3ee46df4eaf91de 0x10345084dbf8c4a 0x37fc3038f089f9b 0xe442be4607918e) (w 0x3eac253879702b2 0x1764312890f0f12 0xc3c7728e728afb 0x1d9c46387730d5a)) (q (w 0x30e60338c389dcb 0x1b0a784c0290701 0x1fea7fac0fd11de 0x39f279dc6391e76) (w 0x39f62b08949118e 0x225c4a98609087d 0x3fde2dc87671ce6 0xe02507c273141d)))) (q (q (q (w 0x2b6219cc33900ce 0x2b6612d82df15fe 0x36ac38a83390c61 0x101429983d1092a) (w 0x212c21e8953087e 0x225c6b6835f1292 0x1dc44e987670673 0x3b947fcc5b91097)) (q (w 0xa042be4ee58b72 0x3f0a7fdcee510ce 0x346417d82291b7e 0x243c2a08ffb102e) (w 0x179c4338d990c4a 0x214c3f288ab037a 0x16c47278fc39dca 0x47408c86949c9f))) (q (q (w 0x18cc2468d1d0dc2 0x31402f8d8f0c72 0x1a5607e8101003a 0x56478d85a31775) (w 0x1f0417e80eb1b1f 0x214c42f83cf0d2a 0x3f0c7278817112e 0x1dc435f86631112)) (q (w 0x16c43b987690ece 0xf6c79146959dca 0x564508861f099a 0x1f946df84a71f72) (w 0x154c68087c10c4a 0x393e77286951b32 0x8a47dccbd31fe9 0x393c40b8d1905f6))))) (q (q (q (q (w 0x179c4338625121e 0x1ab435f87e510be 0x1d9c44b87730cc6 0x396468ccee50b72) (w 0x3fd46798f689c9f 0x217c080805f061e 0x3ac53c82a29f87 0x63c7e187c105fa)) (q (w 0x231c68c8e4f102e 0x1d9c35f86ad0cc6 0x22ac34a85b90ee6 0x126c79146959dca) (w 0x29e674382f09157 0x1a5268ccfe5087d 0xc3c4034e4f80ba 0x3f0e5e6880c900f))) (q (q (w 0x387a7f2cbcd0f95 0x3140668c070c72 0x3f0c7758fe501fa 0x20340b88fd69c3f) (w 0x387c169890f054a 0x1dcc4fc86630d7e 0x27fc2dc876f0eae 0xadc4038e1f9e4e)) (q (w 0x16e43b38e4f0d2a 0x18e2775c5af0a5a 0x3d4a534c8ef14d2 0x16e43b98eeb0186) (w 0x21c47dc87ca9dd7 0xc1c18689ef1f73 0xb4c17e87fb1f87 0x1dcc33186ad0d7e)))) (q (q (q (w 0x3f962dc8767112e 0x363c7dc8fc31ebd 0x1afc7278fe5121e 0x225c3b986630d5a) (w 0x194a6c7c5b90ece 0xb4c3398d7304b6 0x14cc11a8d610362 0x37fc023826f04ee)) (q (w 0xc3c74e82af0556 0x1a542808d8f100e 0x1afc77581bd1c9e 0x1d9c46387730d5a) (w 0x30c1d84d618b72 0x17fa6b0cd611b1f 0x34462d285ab1a22 0x17fc27ac4f50545))) (q (q (w 0x2f1c688829e9d3b 0xadc42b8e1e9a23 0xb4c72786950b5e 0x393c2d782b71a22) (w 0x78a688cd8f1ac2 0x81449488a70486 0x225c7dc416582ca 0x1d9c35f86ad0cc6)) (q (w 0x3332453c5b10ee6 0xbf44538ccd900e 0x229e17d82290a46 0x9f413d81650655) (w 0x3c4c4538e9c82cb 0x59427c82f5086a 0x3e3c727818f15f6 0x136468885231a4e))))))))) (q (q (q (q (q (q (q (q (w 0x5966c786951ac2 0x1fdc2ec81e51f61 0x5942dc8767100e 0x13640c78c470a46) (w 0x1a546b08d111c9e 0xbd6346880c82cb 0x97c56587350395 0x21da34ac17900de)) (q (w 0x22244a48685173a 0x72c33e867b1256 0x59442c817904be 0x2b746db806f06be) (w 0x21da342c16500c2 0x189442c88090d2a 0x59429486850c52 0x1a562948dec8d0b))) (q (q (w 0x1a160b2868510c6 0x59434286951039 0x3fb462082aa8d0b 0x19647fa47358b3a) (w 0x3f1c43148a78d6a 0x31060b2880915bb 0x2b44688cfd50f39 0x1a163428c4108ae)) (q (w 0xc8430682d31675 0x15042a38693072e 0x162c6fd83f107da 0x1afc3a8878f1b12) (w 0x2b2c39f89490e76 0x218c43b825f0ac2 0x189443488591012 0x1a160b286850c52)))) (q (q (q (w 0xc8a565c28100b9 0xc3c5154b3b9ad6 0x2032515c25f00de 0x3f5402e4c41861e) (w 0x18a422b8ad10386 0x349e15b81c38d0a 0xb4c6b0c25f14fd 0x1740378d270442)) (q (w 0x70c0b288090d0a 0x59451588088443 0x8840b2862510ee 0x167449a42218386) (w 0x1a160bc833b051a 0x16ca49ac4551a75 0x1144223495d92ba 0x14cc2834d278816))) (q (q (w 0x25ec20f4e1f8a6a 0x9dc65785f092f7 0x3a760d08ece9c9f 0x316e2e6827118b5) (w 0x13225c5c4a51715 0x2e32686c4a51a1a 0x54c21683fb0166 0x126c20684c9029e)) (q (w 0xd3c1a48d0d1eaa 0x369c0be83d4971b 0x1c14444873b19ce 0x16542e7843d0e02) (w 0xd7c2a185f11cea 0x34363bc8729191e 0x31c0698e9d0559 0x29cc28b4ecf84e2))))) (q (q (q (q (w 0x24e45564a738a32 0x18946374aad8cc2 0x3bae1cd83fa98df 0x132c0ad84c7072a) (w 0x3e3e6768bee9e27 0x16bc0ac8b731a55 0x29942374fb99f3a 0x20d420685fd0bf2)) (q (w 0x1eea532cfb90bb6 0x29940b288111a02 0x59422c4a659f72 0x3fd27e1c5af1e26) (w 0x198c7f2c10100be 0x16c43b986bf1ff7 0x3ffe11488491ffb 0xbea800c2630651))) (q (q (w 0x176c2fe87dd1ffe 0x3ee45328fc30f7a 0x2d84187884294cb 0x11441e987fb060e) (w 0xf4e78985db14ca 0x29964f989751029 0xc6a5b0c15b1a55 0x5bc2d64d2b8492)) (q (w 0x1844094fb982da 0x1843784fc39022 0x3bc2164fff82ca 0x400e2058451173e) (w 0x2fba802c88917dd 0x1a6453250078676 0x2f9a34cc8f31112 0x1843ec5009945a)))) (q (q (q (w 0x36a2806c7dd2017 0xdd2807cc2100c2 0x37ca808c3d70026 0x4c00b83a10656) (w 0x404e1fc8e031b52 0x3c4a68fc49d1a3d 0xdac28b5015892e 0xbb47e050178ae6)) (q (w 0x40400e80fc9f83 0x6bc1b38742a033 0xb9c16c8e0086cf 0x2dec80c863aa037) (w 0x1ad435c889d0cba 0x32b624f8caca03b 0x407e26c85210a2d 0x222439c81bf09c5))) (q (q (w 0x1584554878b0f1a 0x6fe2a184d51d26 0x1df2554cf550855 0x318c216477d85d6) (w 0x10c022850aa043 0x3ac66f450b8202 0x9dc0218e10a047 0xaac15790190202)) (q (w 0x1ab45bd86631ebe 0x2f22812c5b50ee6 0xcbc22348db91b6 0x32b438d5027865a) (w 0x3a22814c307061e 0x281a815c30f0b9a 0x23d647a877f19da 0xf4a036c3f500d9)))))) (q (q (q (q (q (w 0x1d142a843d38936 0x148427d45518d22 0x17442e78cae8e8b 0x40b612f8b3299db) (w 0x10fa686c4d51a19 0x2d9e44b895316ce 0x26e24c6c0331319 0x234c6e7502f84e2)) (q (w 0x196c32c892b112e 0x2ce2469c0cf01fa 0x3b343fc4b3985c6 0x3142818c81113e6) (w 0x146a819c6850b32 0x3c3281ac16b02de 0x3f0a81bc4af0952 0x403281cc81302ca))) (q (q (w 0x3eb2806cad11c32 0x7d427d84f911ce 0x186a7d6c16f02d2 0x39d4723503b8c46) (w 0x40f62058fb89c8f 0x121a81fc3f91af5 0x121e0b7816b0022 0x4106202845d0871)) (q (w 0x2182117c3ab045d 0x1f3c29186ef0fc6 0x440058015183e 0x3f9a821c7e90d26) (w 0x38aa822c5430b0e 0x176481e5047875e 0x23864708492a07b 0x1322824c49f17b9)))) (q (q (q (w 0x148c3f0504b87f2 0x36242c487cf0a86 0x413e1878dfea09b 0x3d541a485df1f61) (w 0x97c2c5854109fa 0x2c00a85230dda 0x3ec60b781690022 0x162c73a85cf2085)) (q (w 0x3ec43778543153a 0x15cc82683f107da 0x157c008800b002a 0x410e12f902a9f63) (w 0x326e64d835d06fd 0x1432826c4110741 0xdd2286c1af06c6 0x328c20f505187ae))) (q (q (w 0xb4c1718c52a0a7 0x5bc0b488bca0ab 0xc9a45ec4f90aba 0x296415150579b0e) (w 0xdac8268c66a0b3 0x4400580150a3e 0x2302633c16f02d6 0x368e6d186b5113a)) (q (w 0x541598fc70dd9 0x402a826c0110016 0x7d445e41c38386 0xa8a45ec16f02d2) (w 0x40ca805c7d318b2 0x1524441503381ae 0x367c3e9505b866a 0x5b406180d70d46))))) (q (q (q (q (w 0x97c60546a382d2 0xc3c81d87f69b3f 0x10f281dc1fb060e 0x30c2194a35946a) (w 0x417e24f8a6ea0bb 0x1464830cd3b0dfd 0x146a831c521155e 0x5bc0b5851920c2)) (q (w 0x132a830c45503f6 0x187c4578449027a 0x419622a8627093e 0x285c36985991dad) (w 0x31643ec833b13e2 0xb4c17482a30186 0x1bc008816902da 0x1fdc18785cd1d12))) (q (q (w 0x150c3b287d320ca 0x415c4f84a1784be 0x1342744c25f0676 0x2d4c0778c1d025a) (w 0x1bc46228df31a22 0x41243fb830f1d12 0x1fcc806862918ce 0x1bb41ac8cab142e)) (q (w 0x418c37790610a4a 0x5ac0b781fb08aa 0x285e008800b002a 0x15fc642849d098d) (w 0x4f47d54e8983f6 0x18a47448cad162e 0x147c0fd845520c6 0x321258bc16b02de)))) (q (q (q (w 0x321626584d1093e 0xca417481590f65 0x11540fd8c851d13 0x157c730875d0d7e) (w 0x41546b94c8584be 0x321431385bd0fee 0x1fcc730875d0d7e 0x285c28f855f162e)) (q (w 0x418429286ed04be 0x5ac22a90630dde 0x2c00a81fb02de 0x232c7304a178022) (w 0x1bb482a825f153a 0x173481a85250b7a 0x18a43fb86ff0fe6 0x2c00a81fb0c4e))) (q (q (w 0x132a465c55f0022 0x1947448d190916 0x1afc4fc8889112e 0x39843ae87530ea2) (w 0x1f743f486ed04be 0x1bbc465855f142e 0x5ac0b781fb20c6 0x2f64008800b002a)) (q (w 0x440b5816f142e 0x1fcc5ec81c29197 0x5ac00890631196 0x285c3ee81fb02de) (w 0x1d4c5c082a09197 0x150c3b2858b0fa6 0x97c37787f30676 0x14842e0806107fe))))))) (q (q (q (q (q (q (w 0x2f6424387d90dda 0x5b42af88cb08ae 0x540b7816b02d2 0x285c3ee80110016) (w 0xc1409587249197 0x1f6462982a1172e 0x5a40b684570b82 0x298c1eb83e30402)) (q (w 0x7ec13480750a3e 0x1fcc3b287d303ea 0x1bbc50b87dd0386 0x146429286ed0a42) (w 0x2c0b5816f1196 0x353a2e0c0150022 0x2c5e3ee83ff0676 0x314c15080eb0609))) (q (q (w 0x8040b4816d03ea 0x16f42634b818fa6 0x170458b86f11702 0xf7c3f9806f0eca) (w 0xf5c37781c30dda 0x1484292835914c6 0x1f7446585190a3e 0x540b7816b142e)) (q (w 0x1fda0e1c0110016 0x97c0d38ae31f42 0x115c5c082b30dda 0x2c00a81c30e42) (w 0xa043f984dd0022 0x115482687dc87bf 0xc1407882a28b83 0x2c0b6801503ea)))) (q (q (q (w 0x3e82465c20102d2 0x69c57187f70b82 0x137415986ed04be 0x2c00a81c30e42) (w 0x3e442c545c18022 0x285e2a185610b9a 0x2fe43ee80870a51 0x2b8e14087e91bc6)) (q (w 0x2a743bf872d200d 0x415457187f70b9a 0x13741ef87d90b82 0x2c00a81c30e42) (w 0xf7e3f985430022 0x540e18eb50e41 0x401a2e0c0110016 0xb8c449869d0e5e))) (q (q (w 0x4400580150e42 0xd7c5b38d0c95c7 0xb8c7dc840b0fba 0x1c842a18ae30de2) (w 0x17043fb86270386 0x170600a80110016 0xa2c5f7833320b9 0x1e143bf86a10e5a)) (q (w 0x115c2e085cb153a 0x1c841388ae30de2 0x5417185430386 0xf7c39180110016) (w 0x4400580150fe6 0xb8c06b8fa887bf 0x1f6412f87f30e46 0x170600a80110016))))) (q (q (q (q (w 0xd4c1de83b50159 0x5841db80ac95c7 0x57457184fd0aba 0x2e060d38748962f) (w 0x2a8c642c6b9131e 0x1c9412f81c30e42 0x1bb42e088cb162e 0x22f4293826900ea)) (q (w 0x5bc1ef87e103f6 0x2c00a81f502d2 0x69c28a48cb8022 0x232c16982a30186) (w 0x1c840b4816d0b82 0x149c376825f0386 0x541ef87e1117a 0x402a2e0c0110016))) (q (q (w 0x5b416982e305d2 0xca2465c1690022 0x97c0e18721190a 0x232c45e85270dda) (w 0x1fcc1ef87e10b82 0xf7e008800b002a 0x344445f82991fb1 0x132a2e0c4570c52)) (q (w 0x4b43fb87dd1fbe 0x149c0778fad137e 0x70c39088bf1fb2 0x18a4008800b002a) (w 0xf7c80685c108ae 0x13440968fd29197 0x32163ce8b5301de 0x170464288cb0569)))) (q (q (q (w 0x18a4806800b002a 0x384a2e0c45707be 0x12846a8801905c2 0x11540e1903b04e2) (w 0x17043ec80610e3a 0x4439183df0c52 0x2a9a00cc0150016 0x1fdc45485410ac2)) (q (w 0xbf448785cb0c02 0x18a481d8721124e 0xacc376825f0386 0x541ef900d0032) (w 0xc7a465c0110016 0x3c415182d312ce 0x40ec0d3825f1196 0x170400c82b30dda))) (q (q (w 0x70c39083df201a 0x44005816d002a 0x40a43fd401982d2 0xec441740f185a6) (w 0x4400a800b0032 0x5a40b682a30186 0x20bc7ff871d01e2 0x2c00a80110032)) (q (w 0x3c60fa8201060a 0x198c0b4816d20b1 0x20bc07885b30ee6 0x4400a800b0032) (w 0x11ec6518b2e81e3 0x7740ed8b168387 0x13ec6298305856e 0x3b6c62887250fc2)))))) (q (q (q (q (q (w 0xa040b7816903ea 0x108419985e701e2 0x5400580190fb2 0x16e43b488f30022) (w 0x540058019105e 0xc14392431f8022 0x22f46298edb07bf 0xc7c2ca8a9d0fc2)) (q (w 0xa040b7816903ea 0x1da445285e701e2 0x2c00c882f0b72 0x5b46028011002a) (w 0xcec47a431f82d2 0x6441785c18a86 0x232e00880150016 0xa840938d17029d))) (q (q (w 0x110476d8725060a 0x3c40b681591af6 0x4400a800b0032 0x15741db849f117a) (w 0xccc27e85e703ea 0x1fdc7dc816f02d2 0x172c2ca85cd0842 0x1dcc35685f10b2e)) (q (w 0x232c3f0831f114a 0x1f642dc876911e6 0x540058019105e 0x3044788431f8022) (w 0x3fc15682ab0086 0x1dcc33186ad0fd2 0xccc21084030b3a 0x20bc2dc876911e6)))) (q (q (q (w 0x4400a800b0032 0xc7c2a0854b09fa 0x232c3f0816f02d2 0x40041ef431f8fb2) (w 0x22f418f80c31e4e 0x1dcc35f88cb0fc2 0x5bc0b481f50b72 0x20bc2f387d901e2)) (q (w 0x4400a800b0032 0xc145828724863f 0x30c2dc87730cc6 0x7d445e8c530546) (w 0xa040b7816902da 0x6441785e701e2 0xb4c00880150016 0x16646834305863e))) (q (q (w 0x1da4479833b18a2 0x2c00c882f0b72 0x5b46028011002a 0x5437782d302d2) (w 0xc7c18280110016 0x176c7dc43058fb2 0x117c7c3431f8822 0xe8439083c31152)) (q (w 0x1f8452585530a46 0xff4210841f18a2 0x5bc0b485ff1f72 0x2c3f987d90fd2) (w 0x2b21efc0150022 0x7740ed808507f2 0x1f942af88ad18ce 0x5ac2e588a90c1a))))) (q (q (q (q (w 0xf7c0ae87f703f6 0x243c3fb8117063e 0x40a441587250fe6 0x1da447986a3056e) (w 0x1fcc2da8767118e 0x5400c882f0fb2 0x314c15180110016 0x5b418287f305fa)) (q (w 0x408c078828102d2 0x3ec4751430581e2 0xd643f284870a3e 0x5bc0b5843d1b9e) (w 0x443ee80f903f6 0x1b9c240416b802a 0x273c2f88f110a92 0x16542028ca30556))) (q (q (w 0x1ab43f4816b0b3a 0x225c3b488a51112 0x5743b787570ece 0x1dcc35f90010e4a) (w 0xa8c16981170b62 0x5b406586f101d6 0x1f747ff87f302d2 0x5400c882f060a)) (q (w 0x3c607880110016 0x17341878d031ae5 0x4e404283a082d3 0x1ecc7e68159187a) (w 0x1fdc18380c30de2 0x230467b88931f82 0xb8c21a80f91aaa 0x540088fff0fe6)))) (q (q (q (w 0xb8c80087250016 0x1dcc35f86ad0d42 0x8040fa83030b6a 0x3c43918fff0fe6) (w 0x540058019105e 0x3e54531416b8022 0xb8c48787f282db 0x1dcc3508cf705a6)) (q (w 0x20bc3ec80d70b72 0x2c07887230032 0x33da0b7c011002a 0x1dcc35081f594da) (w 0x20bc20584510b72 0x40f43f982e30032 0x1c8c0b5871d02de 0x54005801101e2))) (q (q (w 0x5be2288c8482d7 0x1fda0fdc93d09c1 0x3c4391816b1cb2 0x540058019105e) (w 0x1154223400b8022 0x67c28f87208033 0x5ae23885f281e3 0x1c447f082e71e21)) (q (w 0x1afc3758307195a 0x198c080805f0c72 0x32406a85b10ee6 0xcbc00c882f0762) (w 0xcb424f8d270de2 0xb6438842018016 0x954169868b121e 0x804193832304b6)))))))) (q (q (q (q (q (q (w 0x198c080805f0c66 0x32406a87730d7e 0x20bc37883b10b62 0x1bac24f80191a4e) (w 0x806005832f065a 0x17ba181c5b5105d 0x35c1d843058a92 0x33242af80f0863f)) (q (w 0xcb41988b29144e 0xc9c35a88c70016 0x28ac38d40f1861e 0x17c7e243a18402) (w 0x40480c8b7b0556 0x621efc65d0d4e 0x2c197832d0916 0x1c8429285168883))) (q (q (w 0xcc43088cc90abe 0x1e3222fc00b065a 0x96c12a845f07be 0xe84376844101e2) (w 0x80438d86eb061e 0x4092181c30301e3 0x1dcc35f832704b6 0x1c6c375830f0606)) (q (w 0x3c6078882f0402 0x18e2181c47720b5 0x17ba1d0c0c901aa 0x91c2bf4441995e) (w 0x3932123c51b0a2e 0x1d2c604445f80de 0x1c9624f80188d47 0x3cd23a5c0830261)))) (q (q (q (w 0x1ece4e882eb02fa 0x3f2a3f2c6271db9 0x32d23f4c8971292 0x115c21548ad88ae) (w 0x21c465c6f1117b 0xcac19782810dd6 0xe4c1cc80f11842 0x22f249ec00b073e)) (q (w 0x259e005832b065e 0x3022553cfc70e41 0x2c5e2a08543199e 0xffc21d8f150555) (w 0x26d2594c47108ee 0x166c594835b1e0e 0x1cbc51484e102ea 0x1be435688970dae))) (q (q (w 0x26d619d86fd0de6 0xd6c1f688991419 0xffc6e2489987fe 0x1b4478186789653) (w 0x108444c838f1652 0x2cc423b8471136a 0x1bbc19d83ff0dd6 0xcb41988c690a42)) (q (w 0x1c4458b893d0dda 0x259c378832b201e 0xe4c1cc80f11842 0xe3a597c00b073e) (w 0x108423b88991652 0x1ca43988939083a 0x2cbc2c985cf09c2 0x31a429086ef0676))))) (q (q (q (q (w 0xcac3758331162e 0x30841ff893d065a 0xe7c078900f0e22 0x1bc400583990726) (w 0x24f43768aa712ce 0xe4c1cc80f11842 0x1bb244cc00b073e 0x874569493d8e26)) (q (w 0x24f210ec22509fa 0x18438886eb0eca 0xe4c1cc80f11842 0x262a49ec00b073e) (w 0x85c58c49678a42 0x1afc1718960954f 0x1c843768dcf0e12 0xcc44c585210a4e))) (q (q (w 0x226439183ff0656 0x3c461080610e22 0x2c1cf83930732 0x2b4c49e86ee95a7) (w 0xcbc46588990e46 0x2bda44cc00b0656 0x2a0a465c7b90b2e 0x165c0b88a9d0d46)) (q (w 0x1a8e17187b9051e 0x1a8a3dcc5611b19 0xcac19884310186 0x1a8406586f1065e) (w 0x16c43b488a50ee6 0x3c46108fff0e22 0x2c1cf83930732 0x3fda198c899105e)))) (q (q (q (w 0x226441786a386be 0xe4c1cc80f11842 0x246a49ec00b073e 0x11d416e82ef163e) (w 0x2a742188c5908fa 0x2bec377869b0a86 0x17341e7893d0e42 0x1bc4197832b0dd6)) (q (w 0x231c3b488a50196 0x16c43b787570ece 0x3c46108fff0e22 0x2c1cf83930732) (w 0x316249ec899105e 0xcbc54e843105d2 0x1da445280cb0de2 0x30847ff87110b62))) (q (q (w 0xe7c1c9839901e2 0x2bec3778899105e 0x6c2378c00b0656 0xab4118835b1ee6) (w 0x323c6798f41087a 0x165c2c985950b9e 0x1c8457d86ef0de2 0x1dcc356832b0dd6)) (q (w 0x1d9c44b87691112 0x30847ff87110b62 0xe7c1c9839901e2 0x1bb444c882f0016) (w 0xcc4391893d1096 0x3c461085b10dda 0x2c1cf83930732 0x20ba078c899105e)))))) (q (q (q (q (q (w 0x3c607888991712 0xcc62028e6f0871 0x34fa1ccc49d1a7d 0x165421e439f892e) (w 0x1afc3318ff48dd7 0x32bc17785f08de3 0x10144fd47118d22 0x16542c982369133)) (q (w 0x36c4a742378bde 0x36e479892b1a1e 0x1249ec0c70c61 0x2f7a4a7cb7b1182) (w 0x2082435c4d510d6 0x224a4fdc8431d16 0x258251ac3ff146a 0x2b4e17485f711be))) (q (q (w 0x2c5e1fb83f91751 0x115c58cc8bf0f39 0x23cc44488f0963f 0xd7c68a872891e3) (w 0x2cbe56888789653 0x214459484e30a86 0x10b426a83fd0816 0xacc6c2886710ba)) (q (w 0x11d423e891a9653 0x1a6c11787e897bf 0x13541af86eb1872 0xbbc5ef47e9912e) (w 0x172c2f8869b05ba 0x1fa4428840b0b5a 0x274c3c08509198e 0x1ca4398872f1292)))) (q (q (q (w 0x21c4597854309c6 0x361443384d502e2 0xa543e5871b0082 0x136c59480eb01ca) (w 0x63415981711b0a 0x210c22b818f10ba 0x28e214ac8771042 0x20340b8806f04be)) (q (w 0x136e7e3886685bb 0x132214ac29505b9 0x9c453342dd962e 0x5c45a38d9e8fd3) (w 0x2ffa533c80d00de 0x1d9443c4b29807a 0x2b41ee80a2965f 0x26f60ec89bc87bb))) (q (q (w 0x17c0d78a5d0201 0x26f64de8db6968f 0x374402a83f90d01 0x1364557906317b2) (w 0x1a0621a833910ce 0x2ac26488510292 0x21425efc4571d72 0x3f3c38d8681073e)) (q (w 0x10ac2168b8d0162 0x115c3fb8b17081a 0x3be438d468182b6 0x2b45ef808b171e) (w 0x115c0ce86810156 0x454237419d82b6 0x2c5c2e5871b081a 0x2b454e808b097a))))) (q (w 0x62c10f885d0146 0x40043d7815b033a 0xc1c36b86b70f0a 0x1a5c34e892b0d42) (w 0x74c1388991136e 0xa040b881cd03ae 0x26f4314887905c6 0x22b))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,25389360799403214108672004),(5,163),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,1121518367436062918),(22,7674638256168252850309),(46,139103724535895),(48,16979255381),(50,1333121018260430853),(52,34088082022417),(54,911223011752837792167079780369),(59,11275468937),(60,11879645328),(62,9887945740058838016004),(67,761166616981053492),(87,15975249690491451768851),(94,12081062043),(95,117661972979867),(101,8120885333),(108,1148557008704356527),(109,1878047778421514269),(120,9798992004),(131,1270067325613342747),(136,6420241645857810899091),(137,1126021967331434643),(138,5152348597849214358044833272021045),(149,62870636581021727692275848),(159,5792975780109901430917),(175,6287809437951726278513988089298948),(176,16913375373),(177,1121518367436087446),(178,139102516093015),(179,66524614664230),(180,14095024016102882517052),(181,14020088513048997437500),(182,1153039165706993798),(183,633901773084889014685161111684),(192,10773132750418941878276),(193,10773348923201055662084),(194,10773348927599102173188),(195,10773348927599370608644),(201,828761848849604741),(204,810742502202318980),(205,1026915284316102788),(212,446499648925451108525249122385554298781704),(213,9408843893572164190248),(216,10847144907794660253702),(220,105014636109975),(221,126455515504774),(223,4686036001307275018281),(224,76472970621166809125200020),(225,4612231000715570683924),(226,262474118076930293647676858374),(227,9335079421529151479956),(231,75264413966151874183225470),(232,37783433354932895502188564),(242,140204712976591),(244,1819630179841818677),(248,1806001728584532012),(250,11364167244036677533749),(252,14056914439506230026281),(253,107603843818181802435821636),(255,572025880273805374),(256,1148536112278454404),(257,1148554259388268664),(258,102266259734690),(266,126034501461787381667758092),(270,69219341984059482428383380),(272,1139536064345866327),(274,1067448230181314708),(277,202315508604967),(278,1612459097813557295),(279,180326148710470),(281,170427658133519),(283,14020088505353087189077),(285,128452426897000134244352014),(286,572017632392921147),(288,62870489056614781230874760),(291,9371990951566763475142),(296,175930383654953),(304,178671847522308),(309,140204713124028),(310,1878056575655616589),(319,102266662445202),(321,69824827482160),(322,126035018141776923609833493),(326,30528992813381748808515604),(330,9371689152660254654516),(340,175930249560109),(344,1720545490481561662),(351,124826092160020613624643610),(354,1135011022027194523),(358,105015844151461),(359,76776087722471078795387035),(360,9408654724793481052317),(366,76774980881801156395933822),(376,307041168527758110209454997532),(378,9371702650813008240680),(379,1139514621251829917),(381,1139514621721690274),(383,9371945884229978734734),(384,860291444757594268),(385,1711554783766814797),(386,1711436586065559629),(393,77078171504325911844724856),(399,8120868917),(402,209461126332464),(405,887298196832829572),(406,896305396087570564),(407,950348591616016516),(408,114860570999345522087223366),(412,1860166974467530839),(417,32039855016569794759639046),(424,125358554316997),(425,116561924366468),(426,125358017388676),(427,125358554259588),(435,6912925703),(441,47834460618781),(442,126457663250566),(455,1837526928123871308),(457,923326993851793540),(459,1819524075560099884),(460,972895731106570375),(462,126457663250575),(463,986407080080064647),(464,222656809050118),(468,37480722248671019294900268),(470,881443836964103230413219414052),(472,991252),(473,126941195970631135958433804),(487,227057674674255),(489,1153060607525593172),(490,4095641104608263618604),(494,7637744768020833730696),(495,1896073721400377388),(499,1076487318427402390),(516,14757823148216879308818),(523,981902380739747986),(529,7707625167042179892444456842395668),(544,940872213290171900719150874670),(559,153937332576297),(566,224857241894961),(579,127558852722851),(602,1139537711398051893),(619,213861857525859),(621,1144040757645729833),(626,8120680489),(631,77380587557302185970278588),(632,9371945885879246176398),(633,1049447026616762533),(634,71637304308265030409142420),(644,196819494387759),(645,1612442605139542023),(646,196819964190727),(648,4026925076),(649,972895731307806868),(650,26391030841364),(663,1328620168083259436),(668,262474117818675876615743135750),(669,115465624213971494951764030),(670,21476401212),(671,14094924830806597222462),(680,307042076882518952194490089516),(685,626473226154690395735344709777),(686,138554371571884),(694,945824577910272770929064509484),(696,13503584176538181550126),(701,139654017630382),(702,1148557008637296820),(703,139654017433774),(719,314473948358500805854194155564),(733,32988570222600),(736,563016480653484092),(754,1144052860663316666),(757,107599010185718710017753149),(762,572013783363747857),(765,138554371514557),(771,1022576860309104387222141550631),(773,140200551743650),(777,9482775003198496850098),(778,1157563659545469103),(781,9445881522747927412910),(790,213856219611140),(791,175930249445405),(792,216055242866692),(793,218254266122244),(794,68725651447861),(795,15237379927543069704211),(796,222652312633348),(797,224851335888900),(798,1950285696326287422),(799,15385147558008749203476),(800,27917451272),(801,77078171661973341225738360),(802,562996686222671901),(803,176478864670768),(804,495452589698727998),(806,3547409),(807,15384953880132746117139),(808,1751958533056086060),(809,1769972931565568044),(811,3318037),(814,3449113),(816,3514649),(817,3547417),(818,3318043),(819,3350811),(820,3416349),(822,3252517),(824,3350821),(826,3252519),(828,224855832305670),(831,2531348),(834,3726683702385613021204),(835,1751958535203831884),(836,1769972933713313868),(837,1783483730447679532),(838,69825901346903),(839,1819512527466643500),(840,1842030525603495980),(841,1824016129241759820),(842,9335174024063388131496),(844,69291202203613849994174237301593677844),(845,1711436586065633372),(848,3547445),(849,69827109380183),(851,3449143),(854,3547447),(855,14647120165776485146642),(856,8191322747111268819079),(857,15385147574503235821645),(863,3547457),(864,3187055),(865,1819630178432040989),(866,3252549),(867,3318085),(870,3285319),(874,3023177),(875,3481929),(876,4612235505416387600413),(878,224307217989731),(879,222108194734179),(880,1783483732595425356),(881,1878068121400131634),(882,130300248965200),(883,3318109),(884,3318111),(885,188024743452742),(886,756685010740740136),(887,1026900988382969956),(888,1950116915854942214),(890,15385071001765033975876),(891,18790817812),(893,572025877991956559),(895,139654017376430),(897,3449175),(899,1477236208819552264),(903,37480611536681379444654108),(904,67964488909675097606926661304665358365),(905,92915846799445),(909,1143994578694602878),(910,963850593599782998),(912,1035908187637710950),(913,810728206269186100),(914,1148554808607260870),(915,537330359618613449152261136518),(917,1121523864994226360),(918,3449189),(919,3481957),(922,4058747619210361987134),(924,3449191),(925,3481959),(929,56630687875110),(930,9187519006130528878756),(931,4422080338314117699579800034803847),(932,162730942472230),(933,56825896815999337094086801),(934,8120664112),(935,311994441502579288907440308268),(939,3481969),(940,138548934582325),(943,1860053722890649650),(944,1000348642941862224893879418886),(945,1117012568181407864),(946,68726255165481),(949,66527701630993),(950,756690505009790997),(954,4697784337),(955,25703202866),(957,8560320698774472663204),(958,11363757328498919055401),(963,3137893),(964,140754603188397),(971,1153060609606844620),(974,9445872501803837989012),(980,1697925787183595597),(984,1153058409173942441),(985,14020912673430744506413),(988,1612358492500017239),(994,1787976885586771972),(998,1616862093603823717),(1000,923324245609709713),(1002,66524480446484),(1003,1837528577726980174),(1005,1878069770868924493),(1007,9408979013656418885842),(1009,14021128846212858257453),(1010,140204444418205),(1011,9335097462319832539309),(1012,29139809894420),(1013,76170886956420412948971652),(1014,8389361709),(1016,14021128846212858519629),(1018,1031443076219117701),(1021,8120680508),(1027,15238055566999756415063),(1031,202318528946193),(1037,1612356293946564646),(1041,1035926876180766772),(1042,1788117074863382532),(1043,1035926878865449012),(1044,1144039658134085701),(1045,8120680465),(1046,98966516506685),(1047,1116972980930379896),(1048,77380661434349923600081106),(1049,9445849972809779093624),(1054,96725502829752199701405733),(1061,207266398396503),(1067,8523817020),(1072,32039854985043497118474284),(1077,1612464595372122159),(1079,1540401502701559815),(1081,115465624213971494951698470),(1085,1540287703718486098),(1086,69824827482120),(1087,1720444885033271358),(1088,188022797295701),(1089,114860497212369227316109380),(1090,1720444882952806462),(1091,7674777877104563585159),(1092,3416421),(1093,3023205),(1094,51682885550100),(1095,51682885550088),(1096,1387155418501308469),(1097,169330495422517),(1098,9408812373322977894598),(1099,3383639),(1100,15237573608719688327227),(1101,1612459097813729318),(1102,3383607),(1103,4161060872),(1104,4161183764),(1105,5704761397),(1106,3416445),(1107,1855541323680161798),(1108,1720444884832018494),(1109,1035950523667808358),(1110,140204444393656),(1111,1153061708313116883),(1112,136354408792184),(1113,14094753694022032130095),(1114,27717001310),(1115,69827377741911),(1116,122609238179892),(1117,423386197285642260),(1118,136903493566660),(1119,9445872513349582495892),(1120,20804255797),(1121,1477237308465381417),(1122,1531274456680013844),(1123,3383679),(1124,3137917),(1125,4612231004563861577748),(1126,4686036004056188289104),(1127,1387177408264028189),(1128,20669964317),(1129,56630687735837),(1130,140204713124076),(1131,382851052866969620),(1132,1612349146651205702),(1133,1396185711593791535),(1134,21542658055),(1135,3121473),(1136,3911137635074820390988),(1137,140754603188412),(1138,563005484933226578),(1139,1148557009912398040),(1140,3121461),(1141,1148536666665402518),(1142,9335128966624020021405),(1143,222653050953734),(1144,15385039471619370156068),(1145,3416405),(1146,4612231013362706186300),(1147,2629941),(1148,571990141582049300),(1149,1153060607123431581),(1150,3449173),(1151,118761685926038),(1152,7748727289708029807475262499643431),(1153,9445872502350774812829),(1154,9445881522747860230306),(1155,1531274456545263621),(1156,210015244730462),(1157,37480611545690227966836764),(1158,3137857),(1159,17114833084),(1160,4161241141),(1161,69822344200230),(1162,169328347742228),(1163,210563859578960),(1164,3023207),(1165,32039854985043497118449708),(1166,846777897163399315),(1167,4686036005155565453360),(1168,2531449),(1169,66524010545172),(1170,118761685950612),(1171,1153060609606459549),(1172,1044962122310688903),(1173,3416373),(1174,32988906012692),(1175,33551454810262423126196228),(1176,1333091880732508167),(1177,1044962122310926447),(1178,140204444549335),(1179,6493974569610130817105),(1180,3514709),(1181,1153058409375244457),(1182,1769943792024076292),(1183,3449209),(1184,3088705),(1185,15053020595191357734983),(1186,8120680496),(1187,2793593),(1188,3383655),(1189,1878047778421571637),(1190,1139532766213980314),(1191,93694850352376715713495044),(1192,4685968442363652587568),(1193,1860047126156468294),(1194,572025879065509936),(1195,14094852773211955454014),(1196,27716370470),(1197,118761685909664),(1198,3121273),(1199,1391681012522254396),(1200,21475328041),(1201,21476286524),(1202,3121463),(1203,76171514154727768535433412),(1204,4161142822),(1205,170432825540646),(1206,69823015305254),(1207,69827377725500),(1208,2629929),(1209,1531292598621872157),(1210,107606942218116409841975316),(1211,1017933926738911410),(1212,37783433282875301464260644),(1213,102770058275970783923052564),(1214,1819630178432172085),(1215,38387896242240905932324934),(1216,3449161),(1217,1153061709319880926),(1218,12618973635726742839358),(1219,32039670540121858879045636),(1220,188022797295635),(1221,9298203974172413624516),(1222,623993417214851918167220232325),(1223,3449129),(1224,169328817643556),(1225,1603349094557589540),(1226,202318663221295),(1227,2793801),(1228,1126021967331868829),(1229,21475876912),(1230,9335097462319832735908),(1231,13209264933140576059430),(1232,1153060609606852813),(1233,3121495),(1234,3514711),(1235,2810167),(1236,3375112),(1237,572013783833526319),(1238,1711437685778645084),(1239,170432825565222),(1240,1139534965237235890),(1241,1387177408264028180),(1242,6916611192499949253888047105876009),(1244,279256165802983444),(1245,68725181497397),(1246,1153058408100077733),(1247,1153058409375523029),(1248,19864559654),(1249,1148555905367113890),(1250,1445724208050831420),(1251,563017030878797872),(1252,162730472685576),(1253,423386199231971366),(1254,180324604715016),(1255,208915598884909),(1256,1711436586065240109),(1257,3514697),(1258,118761551200325),(1259,14020088513050339409969),(1260,1144007222541082709),(1261,564557484216872355952596328596),(1262,180325276237865),(1263,1531279404817883156),(1264,1531279404817883218),(1265,98966516178965),(1266,3121493),(1267,18790645767),(1268,114860497212360430753120276),(1269,1603350193599430724),(1270,9408839379524223475862),(1271,17114833086),(1272,180324605132841),(1273,1026919676791791668),(1274,15385147574503101579341),(1275,1531305793096949828),(1276,3547433),(1277,76774759421760642203942964),(1278,169330495365156),(1279,1139527816062607517),(1280,20804427814),(1281,4612140928724499922964),(1282,9445872495206566756540),(1283,114861087508179586625601596),(1284,851279847053607069),(1285,9445872475962495828130),(1286,1477236208819634246),(1287,93090977724882706120196102),(1288,140202431103133),(1289,18791604244),(1290,2531609),(1291,4686036001307274739760),(1292,2924841),(1293,92370050818182),(1294,68915560935102388437680260),(1295,1387155418031472676),(1296,2695449),(1297,22078980104),(1298,8523522101),(1299,227057674731558),(1300,1603350193599184932),(1301,1040425),(1302,11275468809),(1303,9445872504003733766317),(1304,69825297088550),(1305,2793753),(1306,391859901523525685),(1307,3481897),(1308,26391030824968),(1309,1153043564290375825),(1310,47834259308564),(1311,47834460635156),(1312,391858252256002086),(1313,7674638264415596716168),(1314,1950105371452784676),(1315,2793492),(1316,50583239802900),(1317,8560320698774942154901),(1318,77380587534761644086501524),(1319,175930249560093),(1320,1720444884832018526),(1321,2629913),(1322,2629652),(1323,4161142804),(1324,2293909),(1325,3514376),(1326,18858000422),(1327,454911396824817684),(1328,572013783833624614),(1329,117661570228358),(1330,881516075078384004131841277972),(1331,1144006675402833973),(1332,1824111782659244038),(1333,20804182054),(1334,118761551708181),(1335,122060220833942),(1336,95668787273862),(1337,8781695141208057561256),(1338,1540401502702059558),(1339,8560320698775009263749),(1340,59153161093693426472634461220579426332),(1341,2293801),(1342,1616862093402554430),(1343,4026925064),(1344,1878069772278399068),(1345,1711436586065690677),(1346,153935184723973),(1347,959370085461631123),(1348,4026966045),(1349,491537),(1350,62870636653085369849487502),(1351,434205),(1352,5369282568),(1353,2150185509078721687464053985058853),(1354,1144002826575265808),(1355,3407892),(1356,140203706269883),(1357,1121523316177961144),(1358,1711436586065633340),(1359,986391683225854100),(1360,999887088206897294),(1361,175925887311889),(1362,170979897262150),(1363,1031448572636569773),(1364,8449590689239293116622),(1365,210015244755038),(1366,235851083325460),(1367,1121523316177813670),(1368,6936754982421794029713),(1369,631419243840446821342454792354),(1370,3394583760616229994504),(1371,3121509),(1372,972895731106570438),(1373,120411020517574),(1374,13135613059885548470292),(1375,1144050653183565944),(1376,8043735294171023548500),(1377,140754603163838),(1378,1031448570488528965),(1379,6789217066326523355284),(1380,140754603163711),(1381,139103723774005),(1382,4686035992510107975709),(1383,846777897162416149),(1384,139104932765880),(1385,563009333223563293),(1386,153934379515911),(1387,5369266184),(1388,111232539170909070238826541),(1389,4058770141607283261478),(1390,1117019159478853673),(1391,3800421139086496530452),(1392,463921344993206292),(1393,64080337249461892902092932),(1394,1531279404348096565),(1395,202317387915312),(1396,9445881510652762808527),(1397,1153041915627364512),(1398,1071983720074371111),(1399,13134568224771730079753),(1400,59378191638545),(1401,1657385143259996197),(1402,115461677083684206663426110),(1403,563017031751532604),(1404,572025880273715260),(1405,1040457421158785193),(1406,66527366463575),(1407,11363685274753373192237),(1408,572025880273731646),(1409,13135041128572469796900),(1410,18790645777),(1411,56825933763533429223432340),(1412,1035944471051493460),(1413,1035945576267300947),(1414,4686036004055449993264),(1415,1022420481855627428),(1416,22012264465),(1417,1022418282630906004),(1418,633901772715958636259498950717),(1419,1144034166146474110),(1420,9445872513348710080660),(1421,1720444883556851799),(1422,1143993478645424169),(1423,1153060609539612820),(1424,180333263233032),(1425,1711436586065502237),(1426,1135011021691650204),(1427,8449437547608159789189),(1428,118761551339653),(1429,1044961020786016365),(1430,208915598770235),(1431,9372080965826560565289),(1432,37783433354955438108090450),(1433,4686036001304657494064),(1434,15385147566807594008612),(1435,6936718953624775065733),(1436,563016477431971876),(1437,14906410421716353663005),(1438,1711437685778513980),(1439,180872884330534),(1440,70126147164342885991891080),(1441,77380587557302186171629781),(1442,1720444885033402430),(1443,6912622599),(1444,1135033560404377661),(1445,1396256639087788155),(1446,1130533264211607716),(1447,9445881505701738938530),(1448,1135032458745126981),(1449,9445872501803837989073),(1450,1531279404817883165),(1451,50583239688212),(1452,414377899525832712),(1453,7221379674953011468425913254453316),(1454,15384967400829514850324),(1455,1153058408234655928),(1456,9445849980507032027281),(1457,139104060145843),(1458,1612349146651205673),(1459,124831036756731552424714310),(1460,222122824515613),(1461,16644513833),(1462,24696938544),(1463,72241878051680067519840390),(1464,137453652074653),(1465,139102919516317),(1466,3023129),(1467,118209647976595),(1468,3547144),(1469,20804255763),(1470,544961945942671368),(1471,544961945942654984),(1472,162734633517097),(1473,1153061709319692478),(1474,1540401502702059582),(1475,202316515500080),(1476,991273),(1477,118761148645521),(1479,108313439338637),(1480,29058572326),(1481,1612345298024710185),(1482,972894631594729629),(1483,68726255427601),(1484,972894631594729605),(1485,118761551274131),(1486,1612358492500041798),(1487,14430150789),(1488,62870636594536924620849285),(1489,170432557203494),(1490,1477236208819634217),(1491,170427658084359),(1492,1144034165945630846),(1493,111229735725244657940938832),(1494,107603769918581432522653732),(1495,24696938576),(1496,11363649242107861958661),(1497,140754468831293),(1498,208924121587772),(1499,1711437685778587708),(1500,114857251049340193007632444),(1501,68916630976868551216070813),(1502,208915598762076),(1503,208915598639163),(1504,1711436586065633325),(1505,1117010915222388856),(1506,1720444884831576111),(1507,9150431836806961201300),(1508,1720545490481061935),(1509,13134568224769045602309),(1510,140204712976546),(1511,1139542110049312935),(1512,20804149295),(1513,1540401515654209543),(1514,8412530535465772695652),(1515,15385147562958699274317),(1516,75264155684703894810968198),(1517,140754603188414),(1518,140204713033950),(1520,153937332477957),(1521,544991086826258468),(1522,1612345298024915023),(1523,8120336392),(1524,3088392),(1525,991240),(1526,20804558910),(1527,1603340847884836932),(1528,1603336998922854436),(1529,9445872479811256221844),(1530,118211795878045),(1531,13134536697925876686916),(1532,140204444549304),(1533,118211795779732),(1534,21476384830),(1536,175930384293947),(1537,6308945927),(1539,18790817799),(1540,1026940575633997924),(1541,216195324518236168),(1542,2695289),(1543,66525822746632),(1545,1153060607526084765),(1546,195720251220036),(1547,1720444884026376251),(1548,810740300024021012),(1549,71939609662749818444439694),(1550,1153060606586691772),(1551,1819512527466668073),(1552,981902380337037398),(1553,572024229194088508),(1554,279249567927812104),(1555,9187514498681872752846),(1556,1148548762098712766),(1557,25703202876),(1558,1531274456948449348),(1559,4161241108),(1560,21542109192),(1561,572025879065829446),(1562,28522168337),(1563,7859159740101682143365),(1564,180326685523973),(1565,34087612088337),(1566,932349587208978577),(1567,1026940575633998021),(1568,139649251532840),(1569,563017030878871612),(1570,136903627808916),(1571,9335083949870810767524),(1572,202315508588581),(1573,93394205601241853764010037),(1574,26391030841352),(1575,1148557009912316094),(1576,1531279404348096532),(1578,1130504673687797908),(1579,14462706768234515324934),(1581,4686035978764534849556),(1582,4624854909797813294788254985568404),(1583,69823015329840),(1584,8254898236),(1585,7859209291242790887558),(1586,25568968752),(1588,8560329705973257404550),(1589,572013780746444808),(1590,9445881521098660233422),(1591,1148557008637247694),(1592,1026939476592181452),(1593,69823657410009289765077124),(1594,1720444885033402462),(1595,7564011834922329342097),(1596,3022856),(1597,7674638264415596716172),(1598,64382089111547529435299997),(1599,6493974569610130817159),(1600,564565040150818899974614655124),(1601,860289795288826018),(1602,633901773084893518284788482180),(1603,15053002578593220976646),(1604,15089670863666976956420),(1605,2293767),(1606,1531292598487629853),(1607,1603350193599430733),(1608,130307430326404),(1609,99143944944950097314693188),(1610,170431214927919),(1611,170431214927879),(1612,6287809451552326234636451158573060),(1613,13209345994085242626116),(1614,9408915964910768808070),(1615,1148538315999994054),(1616,881501563282706316697627066372),(1617,563016480049487932),(1618,76775312959219435050483878),(1619,9224371949235441213587),(1620,131407076188294),(1621,131407277514886),(1622,140204712845502),(1623,4612176960270029504558),(1624,139104932790456),(1625,1878069772278341692),(1626,140204444418232),(1627,4021845121114304888878),(1628,6494042131851214160008),(1629,77078245408419437501218966),(1630,32039855016569795229425670),(1631,14021128846212858413109),(1632,1603411766250586180),(1633,131407277514926),(1634,69521204589670402033369222),(1635,196819494387791),(1636,1720444883556876350),(1637,120410819035284),(1638,1044962115666780247),(1639,1121526065091354820),(1640,972895731307823254),(1641,188023401332823),(1642,1153058409308528824),(1643,1720444882952806479),(1644,7768410484947010900460645147361286),(1645,1603350193733673028),(1646,8276169015705756936495347660415054),(1647,14430150804),(1648,391859900986572820),(1649,837764099563708551),(1650,22012280849),(1651,1603340847884836900),(1652,572025880273862718),(1653,1531276106215890964),(1654,563017580701925422),(1655,8120582182),(1656,227055460081702),(1657,8255381566),(1658,1126026915805282482),(1659,169328817643540),(1660,118761551708293),(1661,572025877857533981),(1662,69827377668125),(1663,544986138151632964),(1664,8120606749),(1666,77380661294707545201705110),(1668,1387141674135879699),(1669,122060287901841),(1671,1387155418031472669),(1673,140754603065534),(1674,227054990278726),(1676,107607015996085506029576196),(1677,69822545502228),(1678,1819630179841818684),(1679,9445705861470195286161),(1680,118761551708229),(1681,1396277519539568659),(1682,188022327394323),(1683,122060220833990),(1684,136903627784342),(1685,139654017310906),(1686,4161241138),(1687,1612420065151172678),(1688,69827377725469),(1689,210015244730478),(1690,1153058409308528856),(1691,71939646596776401702633522),(1692,34088082022438),(1693,140204444549336),(1694,1153040266292756625),(1695,999917878962176135),(1696,1121518367436087431),(1697,139654017573038),(1698,76775349875234927529214087),(1699,1040453574143393927),(1700,9187523510829668032647),(1701,972895731106242695),(1702,4058770140507771895876),(1703,391858252256149512),(1704,140752388292765),(1705,20804788274),(1706,20804788277),(1707,140751985573983),(1708,2293777),(1709,238052790648870),(1710,197370860421158),(1711,1148557004878659741),(1712,4026867720),(1713,515045624710964332880672653447),(1714,1130525566757953671),(1715,9371990951566763212966),(1716,140754602819744),(1717,1819512527667970077),(1718,188023401275411),(1719,623991905946996022875291648157),(1720,139102919516314),(1722,140202431103130),(1723,633901773121796015282944852148),(1724,9445872495206566863053),(1726,1153061706836607121),(1727,24696963089),(1728,138554371571901),(1729,999919528296767623),(1730,1121523315305283753),(1731,2695489),(1732,202317522141225),(1733,1711436585126035509),(1735,1220729),(1736,69521425955105635693084806),(1737,126033652911562739270451205),(1738,1333157302144147464),(1739,999919528296767638),(1740,17114833132),(1741,1531276106215891012),(1742,140751448309855),(1744,70126147164367078200475797),(1745,8389115957),(1746,18791178293),(1747,1612349146651205719),(1748,981901280825409620),(1749,4649056940368151035980),(1750,139654017433777),(1751,9334836216703174738065),(1752,886464203846024866999950450725),(1753,9371513495230343659596),(1754,38387305887874955239481388),(1755,140754200363221),(1756,71335183677961894102401192),(1757,14021002745424701399110),(1758,68725315903541),(1759,140204712812706),(1760,227055460081726),(1761,9445872513896787853474),(1763,572025879065829463),(1764,15385147558008279416877),(1765,16040902799),(1766,1697904893777846279),(1767,188023401275474),(1768,7674633757517434462344),(1769,140751985565856),(1770,1603336999258464292),(1771,1603336999258398788),(1772,195719848419405),(1773,314470321581096006262918168620),(1774,125358352932996),(1775,15237560097920202022971),(1776,68727597416477),(1777,140204444410040),(1778,950360688592978068),(1779,1148555359436914863),(1780,114861087508179586625536036),(1781,1148557009912447198),(1782,139104932921557),(1783,136903627808789),(1784,1148536116573946006),(1785,14430150852),(1786,507921),(1787,1711436586065559597),(1788,127008090284179),(1789,1720444884026613847),(1790,999883789739106446),(1791,1720444884764966974),(1792,314468810017979606455237853228),(1793,119860794368133),(1794,77380587431177754084917405),(1795,124808865546388),(1796,4464598510128979419204),(1797,59152836575139768046038293449271525420),(1798,30829305680793252013326340),(1799,1571814550109012044),(1800,32038674249289996760563716),(1801,382840057213919282),(1802,6247229771624791122842045827399686),(1803,14093884489945752133694),(1804,139104932782264),(1805,1387141674538803220),(1806,32039854985043494433767428),(1807,196819762864198),(1808,1612349146650796070),(1809,1860157077789138982),(1810,66527836299302),(1811,3911115110478942560300),(1812,116558701961237),(1813,32039965719555534293139484),(1814,549710667369995814319500083332),(1815,6247229764068414440926157362839558),(1816,1697926886695206991),(1817,103915929854108),(1818,138554371571889),(1819,959382182505652357),(1820,69827377815593),(1821,1071983720075411495),(1822,1031448572636012581),(1823,1071984270166999079),(1824,169334790332452),(1825,10920927384338698674184),(1826,1071984270166999175),(1827,63140865405549854994128037565457350700),(1828,1720444885033345086),(1829,4686036001307274756144),(1830,153937332576264),(1831,940872213290162886921618350126),(1832,11438026287822232150066),(1833,1612349146651090995),(1834,170436315299878),(1835,1333122117772058632),(1836,8523817013),(1837,1477237308465479748),(1838,8560329651542263783486),(1839,116561924366485),(1840,1657393389731881008),(1841,14093884498192559104071),(1842,815249400095998013),(1843,8523817008),(1844,9371945897974813687943),(1845,4464571480832016187412),(1846,1477236208819552297),(1847,1711436585126060123),(1848,1531279404482338836),(1849,207263780880446),(1850,1711436585125773371),(1851,29058474004),(1852,1121515618052923526),(1853,27717001269),(1854,1860056472005304382),(1855,102762089250996398223433765),(1856,9298226469626132537492),(1857,309517049787042102961060036652),(1858,10773132750418941878293),(1859,1603336999258267693),(1862,1319612968828518444),(1863,1711436585126027349),(1864,68727597342768),(1865,1720444885033345118),(1866,162730942472228),(1867,62870046285209169761992837),(1868,102762421355449467036540948),(1869,66527366406226),(1870,32038674240281149647765508),(1871,1121524415823552692),(1872,11275468849),(1874,1387177408666705956),(1875,18791178269),(1876,1711437685778645052),(1877,4161085478),(1878,6912720937),(1879,3910984488494408310790),(1880,32039854985043497118474286),(1881,7674566190327542120583),(1882,69827377815605),(1883,1878056575655444533),(1884,118211795878048),(1885,1531292599561445461),(1886,1333121018059104264),(1887,153937332297736),(1888,13134536697925339521029),(1889,210015244632123),(1890,21475876905),(1891,8523817001),(1892,1860053722890649619),(1893,1657394487230062640),(1894,180325276221481),(1895,93695661991115305863421973),(1896,202317387923497),(1897,175926021685289),(1898,1711436585125765173),(1900,32039855025580842439712786),(1901,4026695697),(1903,208915598762037),(1904,8120508436),(1905,1396176914292990014),(1906,8121016407),(1907,202317387923473),(1908,180877045629008),(1909,120410550665360),(1910,1333091880732368901),(1911,227056332455986),(1912,202317387915335),(1913,5132024103121443089840328007811204),(1914,7305658333200229924999),(1915,111232096363470263503101960),(1917,13429788191944442880044),(1918,14610384314611744284750),(1919,1711436585126035507),(1920,6896326306411165735022234807009300),(1921,1477228511097069575),(1922,5132024103121443089840328007811207),(1923,180326282944580),(1924,1477219162093846533),(1925,10773389486384832880644),(1926,981897982156111924),(1927,14463643525751222108166),(1928,222108462866476),(1929,140752388317400),(1930,32040039506528530462138412),(1931,195720251220053),(1932,837764099563724943),(1933,76473782489586229948162196),(1934,77078356079854138502127764),(1935,1135026966690889852),(1936,1580821747216007212),(1937,1035947774888738918),(1938,463926293131092053),(1940,192422991355981),(1941,1914099667869425712),(1942,981897982156013608),(1943,140751985574045),(1944,59243416400319521383055493),(1945,122115085071162836116783148),(1946,1387176309222187044),(1947,1040457421158686884),(1948,837766848812695697),(1949,299613528328916795408928260100),(1950,1135006070466060309),(1951,756690507694317608),(1952,188022327492615),(1953,1603338098971279396),(1954,12618608899682665685074),(1955,140752388227229),(1956,1026919677798555669),(1957,1022615853111018776673693253695),(1958,14315123785353289572356),(1959,170979897286676),(1960,169330495365149),(1961,3547156),(1962,1031444175731146949),(1963,1387164214124494893),(1964,14315123807345938309124),(1965,3910993494593413103620),(1966,1135026966891733116),(1967,8120680495),(1968,991279),(1969,76470978332271153312407700),(1970,10847144917140509089798),(1971,6641507992001781465140),(1972,1720444884831682607),(1973,1000371018179327176932072439861),(1974,524943402074188374230585884756),(1975,1657394489108856879),(1976,309517049787042102958375354372),(1978,851246853583683604),(1979,93098061459272188368846852),(1980,227057674961006),(1981,29059178549),(1982,1116978477548609557),(1983,37480611536681379645997084),(1984,1121522215793655977),(1985,1144000075715485717),(1986,120411020501188),(1988,8818579617206003564698),(1989,139105000169660),(1990,1126021967331893405),(1991,544994935452770372),(1993,136349106503689),(1995,1612349146650951731),(1996,8560329705973257265287),(1997,1117012568382251128),(1998,1139532766214004893),(1999,32038784929746192680665092),(2001,4026966036),(2002,8560329705971243860039),(2003,72241878051680067519840389),(2004,32988570394644),(2005,140204712951968),(2007,70126147164364328347664516),(2009,65894242622850078675615876),(2010,3023169),(2011,572025878931275826),(2013,8523317298),(2014,3407880),(2015,1603336999258103813),(2016,169333179719709),(2017,1139528367697461300),(2019,6912925737),(2020,1040455772629491847),(2022,140202431127709),(2023,810733704968315012),(2024,1130528865292820684),(2026,633901773084893518285124313237),(2027,19864559652),(2028,9445872513349582495932),(2029,8781695141198728511496),(2030,1787944996394024964),(2032,222122824515644),(2033,1612345298226176079),(2034,1441305819500363805),(2035,99143871148965503710101574),(2036,846764701413179405),(2037,1130534363857469606),(2038,13208364209366274596947),(2039,13134568224772870938629),(2040,1044961022799651021),(2041,92369781587984),(2042,11807177273346980290566),(2043,572023680042459206),(2044,69277353566295),(2045,1950234567625785373),(2046,66527567396893),(2048,21475328017),(2049,968391029953888402),(2050,1878060425154437188),(2051,1603340847884836949),(2052,92368641400852),(2055,9335034403677772824780),(2056,1035947775090065607),(2057,8043748804970039877716),(2058,140752186966231),(2059,9408884439714182652111),(2060,2293765),(2061,314474552821487180410968842286),(2062,224871670333446),(2063,1121527164602982598),(2064,65289853518030711005921414),(2065,118211795656861),(2066,66527567527980),(2067,67103352950414751847989380),(2068,9335020855490260271167),(2069,572025878931275824),(2070,4686036001304657494057),(2071,34088887427092),(2072,99140329878559292205432884),(2073,1531279404347858985),(2075,9408843898519966613556),(2076,1139528365549494324),(2079,999917878290653329),(2080,1540282205959020614),(2081,572025878931275817),(2082,812186593374775202268337193009),(2083,32947139713126520442175516),(2084,140204713033943),(2085,999917878290677905),(2087,210015244722286),(2088,126457864577158),(2089,102763306898248045389381652),(2095,140202162692246),(2097,75264155698221293917028518)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752834 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e0414485971539 0x339c399872f0d42 0x1b5c19c419d8a86 0x21444c886970d3a) (w 0x67442e85270e56 0xb8c22b8d8510ce 0x12f45948114897b 0x5c422b862910f2)) (q (w 0x210c43b8a67137a 0x3dc38d4115852a 0x18e47f0429581ea 0x127424b8aa8897b) (w 0x3b8408a46818816 0x1cae061818f101a 0x5c406189231041 0xa52395c1150e56))) (q (q (w 0x1cac205842f007a 0xf94226472b9086 0x1a0453749b787c2 0x3262340c8430e56) (w 0x1cae46082ad0462 0x1a0642184510d01 0x2ae24decf9918d1 0x13545f14a6786d6)) (q (w 0x102c47f4a6f90ce 0x29be537885c91ff 0x1fdc53784a118e5 0x10a401e833302e2) (w 0x210c08a868119be 0x10aa01ec03d052a 0xf6421803d0816 0x1a06109820d0e99)))) (q (q (q (w 0xf642184510079 0x17da55cc05f17d5 0x452177c2ef0a96 0x150c42e4b8d9712) (w 0x17b44c88821031e 0x16d43b986a102e2 0x2f7e406816510f2 0x20842c9818f1759)) (q (w 0x2eb60b889910be2 0x13ac21e837917d5 0x63c075885d1606 0xb8c17488210f96) (w 0x1a840b88bdf175a 0x1da445288890ee6 0x21e42da8767112e 0x2082581c80d02ca))) (q (q (w 0x2cd46c5885d031e 0x3fa59ac8a502e2 0xabc0238379000a 0x198c3568e7316f6) (w 0x35b46914bad8ee6 0x194c55c86390ce6 0xcfc5d6830d1e22 0x1d9c44b87730d5a)) (q (w 0xc342978f64975b 0xaac1568f410a5f 0x139c280859b0b32 0x139e42e887114de) (w 0x389a537c2e91759 0x10f42e78cf306b6 0x139c5378ca315ee 0x63c42e854f0a9a))))) (q (q (q (q (w 0x1ab40b888710502 0x1d9c44b88890ee6 0x2c0c59a88a5177e 0x16d43b48b8d101a) (w 0xf4428816510f2 0x2ce2273c1151086 0x139c410454f84e2 0x210c0b288790a9e)) (q (w 0x5c408a803d10a2 0x19cc5e98f64807b 0xc3418482ad0ca6 0x12450d41158556) (w 0x4cc162813889cf 0xe961d28346858b 0x1084169859903f5 0x7ee47988891296))) (q (q (w 0x365a2a7c3ed1efd 0x13643a2494b892e 0x12ae2558f548e8b 0x10b22f5c5930bd5) (w 0x407a537c40f01ca 0x26e20e7c4d9039e 0xc3c57bc271019e 0x12847164b0385d2)) (q (w 0x33e47e7894a966b 0x2e362088451085a 0x2245c783bf09fd 0x2e3e1a484328113) (w 0x1e6a599c30f1665 0xfdc7864bad95e2 0x157c6894bd387f2 0x69c710896a97bf)))) (q (q (q (w 0xc2c6574be38ac2 0x29f45b24bff8622 0x2ba63138ae894fb 0x1cb427085991661) (w 0x30162e6869b0efe 0x304640a854313e6 0x2042629cc611885 0xb9c7414c59810e)) (q (w 0x247c815856705b2 0x3a0a630c30f04be 0x15f44104c678ace 0x207c28084dd061e) (w 0x1ad45fe826a8afb 0x17642be882316ce 0x15f6280881f0c46 0x207c2be805d102d))) (q (q (w 0x1fe42938db68afb 0x17440b88151f8e 0x15f640f86230afa 0x26fc5b3c5270569) (w 0x2d7e40f862316be 0x114c40f86231061 0x204a418cb5f0816 0x133a2bec8310afa)) (q (w 0x31bc1ed89b7027a 0x412449a82b50a4a 0x188c22a849f1962 0x2e0c40f857d1f86) (w 0x207c311857d1f86 0x69c5d18a7c8afb 0x20c65b2873f0d5a 0x26de18781a714c1)))))) (q (q (q (q (q (w 0x409a53ec30f1041 0x2d7e63980f701ea 0x267a077c00701dd 0x3f3a4cfc6ad0e72) (w 0x23fc58f816f01c6 0x5be22a8629173e 0x37d43cd8bd31a79 0x18a422a9015061e)) (q (w 0x23fe2be8821103e 0x115c5a98d570d19 0x137447f88131f86 0x207c314857d1042) (w 0x1e6c13185f491ff 0x122c78984c717a6 0x204c7e184570d1a 0x207c314857d1042))) (q (q (w 0x2d9625084ca8afb 0x38645b3cb670b85 0x23fc40a857d08aa 0x25822bec81f0c52) (w 0x1a6435e85411766 0x1a66081865b0cc2 0x29342a0815d1759 0x57426848ff8c02)) (q (w 0x2c441f5879b149b 0xca435c89812062 0x30c4f188ff05a6 0x20444f988150d32) (w 0x1fe412f87f900de 0x34d42e1816f0a4a 0x205c02e881308aa 0x15f640f86290afa)))) (q (q (q (w 0x132c268849717a5 0x2714317469982ba 0xad247fc7b7105a 0x34845f749c5837a) (w 0x20443a9840b1112 0x15f42a18b97101e 0x227424f8b4a9707 0x18bc50b86b51042)) (q (w 0x20b43db854311fe 0x323c7238a9c91ff 0x252444488a5198e 0x13542a186b50d6e) (w 0x2b0c2ef8bd2942f 0xc1c18788211afa 0x96c12a8a170646 0x1e6c34c882d11fe))) (q (q (w 0x1fe429288171706 0x20542be8819138a 0x108c4f28b5491ff 0x1edc41689e308f6) (w 0x27cc5cb879b0d32 0x150c47f89bf1022 0x23fe5b3857d102a 0x3b424dfcd7d0f35)) (q (w 0x1ce45f149c58daa 0x1ab43fc88170f1a 0x15f41878e490f26 0xd8c1c04a17902e) (w 0x115c62c88129587 0x26325b3c81908aa 0x64427c84fb0776 0x2e0e0338384931b))))) (q (q (q (q (w 0x3a725d1c3b50999 0x330c2234bad84ee 0x2ece30e85a30b86 0x167460381a514b9) (w 0x1e4c4cf878c94bb 0x43c0a8499f8c1a 0x96612c859097c7 0x407c28c805702d9)) (q (w 0xb3a0b6c52109b2 0x28cc46242cf817e 0x43409848c58dee 0x112423585ac9467) (w 0x102c21680b1016a 0x33e47b340b589b2 0x2aa44a5839f085a 0x9fa62cc40b14ce))) (q (q (w 0x147c2d6857f03fa 0x34fc1b8846b206e 0x11ae1ca840b1a96 0x30c01c8f371831) (w 0x11ac391834f085e 0x2aa426c840b016a 0x11442058a670816 0x10be2288c58816b)) (q (w 0xdd2224d0370891 0x1c8a235cc9f1b06 0x25744d64c1981ea 0x19c02f863298b3) (w 0x330e0c88b5e9947 0x1882679c06b17d5 0x22bc44a4d039f12 0x341e2058446912b)))) (q (q (q (w 0x225247fc8ff0b8d 0x341a44ac3db07ae 0x150c7684d0788a6 0x1a2c3628fe69a1b) (w 0x2efc1ea858f04aa 0x1dbc45289d30eae 0x20642d987690ee2 0x15242a5845b07d6)) (q (w 0x125c6134d118a86 0x3d4c36d4c278736 0x10b419980c306fe 0x344440e84571f0a) (w 0x3446408840d07d6 0x20842b0839719d1 0x341c2288c9f103a 0xd744098693092e))) (q (q (w 0x152468883591046 0x204422d88190a96 0x327c4094d118a02 0x17ba68bc3591046) (w 0x1d9c45288970dd6 0x41422f7c5b10ed2 0x204c64f844900aa 0x20442068d170bde)) (q (w 0xfac46688210a02 0x17ba224c3951a22 0x112422888131046 0x112668885011022) (w 0x15842938d3b1041 0x17be76885890ff2 0x208c1bf89d30eb6 0xfac61383551026))))))) (q (q (q (q (q (q (w 0x103467c8501072a 0x207422b8f850666 0x11264088d110892 0x208473e83cf17fd) (w 0x22e40ad84cb0c4e 0x1b444e9875b0bde 0xd54409882306fe 0xe6c1f583fb184e)) (q (w 0x33e4280839508b6 0x103422b8f850666 0xe3c12d8c888bdf 0x331c68685910056) (w 0x1d5c6738bef191e 0x1d9c3b788891292 0x16cc26a85430ed2 0x116c1f58819102a))) (q (q (w 0x345c31586988eb7 0x396c4098451171a 0x179c1f5833306fe 0x274c1ca839b07f6) (w 0x17bc40e85b30ee2 0x98234cc8110a02 0xe0c7f3802100be 0x208c6b68e5b045e)) (q (w 0x1a6421584511026 0x1d9c3b8889713a6 0xfac3ad84dd0b66 0x17bc40e8501081a) (w 0x14ea010c8110892 0x9862b08949118e 0x40e46b880b32005 0x49c37285fe8167)))) (q (q (q (w 0x11446b8842d0166 0x10341f588210ac2 0x2ce40e90390bb6 0x40e4059903718dd) (w 0x8440f857d103a 0xe541cd88110a02 0x2d431287968043 0x177c1ca88112072)) (q (w 0x2d67e688108167 0x205426c80bd0c25 0x18842af85890a86 0x1edc6f083070c3a) (w 0x1dbc3ab83eb016a 0x205c059881f0b66 0x2044206846f0042 0x278c82940218bbe))) (q (q (w 0x11ec1748117128e 0x2d624f8c6e8167 0x1082093c4b31041 0x11260c3833d004e) (w 0x2e8229dc3690701 0x3dc0a945ef80e6 0x1a661b8844a8c27 0xe4a372d0050ea5)) (q (w 0x33e462283550162 0x35040b1842b0816 0x102c3e9842f0942 0x1ce47cb82aa8727) (w 0x34cc3c9878d0d5a 0x102c00c8359061e 0x205c413857d0b9a 0x222466d442f8726))))) (q (q (q (q (w 0x1e2c40a83330eb7 0x12747498aa90856 0x205c217848b092e 0xe4e2be840b0726) (w 0x35040b180b10659 0x3dc34c41639a0e 0x3062217c40b065b 0x83c275479781ee)) (q (w 0x23362e6869a9173 0x30c1c983b11039 0x3c0774393924a 0x215c105832681df) (w 0x1afc105c30f204a 0x206442bc5b90ee6 0xe4c229881d124b 0x251e04580a88727))) (q (q (w 0x49a5c6c5df18d9 0x9244c141278726 0x260e2ec861d1b86 0x33e421680b10401) (w 0x102c22888eb1a7e 0x33e40b18c448403 0x20825d0c40b08a6 0x49e09383930402)) (q (w 0x1b825ffc15d0991 0xb246414c199946 0x110e22186208593 0x309e44488a5140d) (w 0x162a637c2490afd 0xd4a372c5610dca 0x299201bc037077a 0x222447988150a86)))) (q (q (q (w 0xcec2a1897494cb 0x246a4bac88911e6 0x3b342c5823507da 0x78a644c25f0e92) (w 0xebc3494c9f9c6a 0x17c42f9848f072e 0x1e146fd8c750c1a 0x173434b86a1118e)) (q (w 0x24f6069893c99cf 0x86616082191905 0x147428f84d90a59 0xd640e4819f1907) (w 0x6f476683810b0a 0x157c71d4d0780de 0x344612f8d890392 0x120a68bc0cf0f79))) (q (q (w 0x1eea241c4890712 0x88c151448985d2 0xcaa690c19509f2 0x3c2195c4fb14ee) (w 0x26c2195c32b032e 0x39c01f49b18822 0x65c1a684fc807f 0x35061748fa89a7b)) (q (w 0x37f26a5c06f1ac1 0x2aca6b8c10f0936 0x27243ff45e18bc2 0x38407380f09ae7) (w 0x1ff403087fe9af7 0x24c1fb80a69b07 0x367e7aa84f69b1b 0x370e41f80611099)))))) (q (q (q (q (q (w 0xefe1df83bd199d 0x371637f81fd0bc9 0x1e441908f692035 0x1c044d286bf0d66) (w 0x246a710c5cd0e12 0x389e55589951cde 0x406a704c33b1c11 0x343454e85690fe2)) (q (w 0x1ab44374e358b9a 0x21be3b388970ee6 0x73a71dc2e52049 0x9f407841cf8a42) (w 0x391e1528197053e 0x396e155859d1e81 0xab2744cb7b0c72 0x3142745c2ab1eca))) (q (q (w 0x19bc31683a10806 0x3a4e02f80670cd6 0x3442751c6251305 0xd64282881709b2) (w 0x6f41c18d892062 0x344612f874900de 0x157c6838505102d 0x341e71e88148a0b)) (q (w 0xc2c2eb8ddf0641 0x1a1c32885710802 0x61c33586c109ae 0x83c4b041879032) (w 0x341c2c58235030e 0x1afc3b3881709b2 0x3a543a4876f0eae 0x205412f877313f2)))) (q (q (q (w 0xcf419a83330e0e 0x274c1c183ed0702 0x395c03785b90ee2 0x16e43b989f900de) (w 0xddc282418784be 0x344226bc58b0b22 0x100421045058b02 0x1b2c36786890cf2)) (q (w 0x15c472b83688ae3 0x163c1f883ed06ee 0x61c02384d70a0a 0x23cc4e987570e92) (w 0x1da43b8876f13f2 0x206412f85b90ee6 0x1bc2d784190196 0x32406a8632830f))) (q (q (w 0x34bc31043699dfa 0x17c226bc5cb0b26 0x14161738321041a 0xba419088df1679) (w 0x2a941574571861e 0x4340a845d787fe 0x237e0ad8c3c8d83 0x3f6245fc629117d)) (q (w 0x10441cf4aa58c52 0x2c7e3148b1e873f 0x2252574c4a315d1 0xfdc8094895895e) (w 0x15462988550987b 0x34122f0c5a10bc1 0x13648314d058016 0x23c619d88f09a0f))))) (q (q (q (q (w 0x3db2034c25d00d1 0x3ac640425d82ae 0x7ee06b81fa9903 0xb12036c1bd00d9) (w 0x3d1a688c161044a 0x340784d2f8936 0x38f6087810b1bbf 0x136457d818f1f5d)) (q (w 0x1c4424089ac9daf 0x1c2c1c785cd195e 0x7cc59247118d0e 0x173c22e85f2964b) (w 0x211403088369dbb 0x17c33c80fc9df3 0x8242714f278202 0x3d9617e81389e6f))) (q (q (w 0xaee15e82bb0555 0x267a15ec4570fc9 0x127c69f4f67861e 0xc3c6158d329edb) (w 0x10ec1e58f149857 0x227444b843d1182 0x3dfe1598d849ee7 0x38843598bd11d61)) (q (w 0x1234247830f0e02 0x141474e46b3916e 0x9e413b8597054e 0x318663088cc9c43) (w 0x1344758c3f91e45 0x57422a8aeb1a3e 0x32145a18d769f0f 0x2e6c0748dd31b6e)))) (q (q (q (w 0x211c030883908ae 0x32160ae86291f0e 0x3e1e03081651071 0x5742688aeb1879) (w 0x57461e8eb89f13 0x2dcc7c388471072 0x211a7c8cf87108e 0x3ac27cac06116e6)) (q (w 0x154c1e04eb187ee 0x278420e88530666 0x22142e985670e1e 0x179c42f860f0c22) (w 0x3ac44ad4f978746 0x184423815d1f2a 0x45c1878f9692b7 0x15442c44f95810a))) (q (q (w 0xcec12a825b1d86 0x3c1c1f68b870ace 0x35c7b288169f2f 0x33ac4704f998186) (w 0x1d5c7ca8f971f43 0x1dbc47988c713a6 0x219c3b487670ee2 0x179c42f80b50b72)) (q (w 0x2147cc83a30722 0x256c22a886302ba 0x15ea7cac061108e 0xdb40a983e90492) (w 0x1fc7b2457b81ee 0x5745bb80f11af6 0x29402d8e4c9f2f 0x42c6fe4e4d80fe)))))))) (q (q (q (q (q (q (q (w 0x393439080f51f53 0x24c2bd8f97102e 0x18942db87730cc6 0x3e54791849d099a) (w 0x1154431815d1d62 0x2dcc030884712b6 0x1322390c061108e 0x218a4adc3f7093a)) (q (w 0x11447c486291f22 0x2c62726c7211072 0x18a422b88fb190a 0x3934423816510c6) (w 0x132a390c7211072 0x18a422b8dd31156 0x18441c8f8710c6 0x4b455248ab908e))) (q (q (w 0x35e44558b53163e 0x3e1c43184570c52 0x3cbc42380611072 0x3e1c43184570c52) (w 0x22ae42380611072 0x1154314815916c9 0x36425b2c8ab1633 0x32162d183911aca)) (q (w 0x39366a884a11155 0x1c843d2830f1055 0x2d94431862510ce 0xb4c76d4e4d9c9a) (w 0xedc1dc86011f32 0x114441c87210f4a 0x3ac64558e4d0982 0x1d345f380d705e1)))) (q (q (q (w 0x2514340830b0622 0xbc613188670ed6 0x3ac479183db2092 0x218c2f3811710be) (w 0x1ac228883916ca 0x1c843d288ab1c9a 0x217c31282f0928b 0x2512178c06b0bce)) (q (w 0xbc42668eb11dd6 0x393445584511072 0x1c843d28b6510c6 0x22ac0ac84a1022e) (w 0x1c861e58e6285e3 0xaba1d5c3ab0609 0x22ae18782ab1c42 0x25160fb81fd04d1))) (q (q (w 0x2d9640581650ff9 0xe961c183a50701 0xf02710c0cb10e9 0x12845d0435786ae) (w 0x398e2cd87b89c9b 0x12844278eb18556 0x1e4c3c686ad0e72 0xc3c6c288651992)) (q (w 0x2612775c48b08ae 0xc3c35589a50916 0x133a4c2c81f1aaa 0x4ec6ba4f91912a) (w 0x225478f8d970822 0x189c22a849f098e 0x168c09e861c8277 0x189c22a844d0e4a))))) (q (q (q (q (w 0x143c6364725893e 0x127c30c8391126a 0x187a287c7250c4e 0x24d44758cab027a) (w 0x1c9428785a31aca 0x143e24f862708aa 0x189c22a813b0995 0x143c265413b893e)) (q (w 0x1154313849f0276 0x261c6518ac28277 0x10042018c9b0dc2 0x1c961ff8ade8a1f) (w 0x202c475c86d0e25 0x1922561c84f1082 0x1a3439ac30f0e6a 0x21e42b0884f15bf))) (q (q (w 0x32ae6c28865196a 0x1cec356878f0561 0x32aa158c30f0e7e 0x2b0e4058ac308ae) (w 0x236256fc56115bd 0x3bac00c83590562 0x102c09d88790ac2 0x149c42d8d8510ca)) (q (w 0x202c56184550b92 0x261c5728ca08033 0x15141f6805f1d26 0x401c61c8a0d0702) (w 0x1cf4479888913a6 0xac626a88d90e6e 0x33248038465196d 0x231c39785091a66)))) (q (q (q (w 0x314437986f91292 0xc3c26a8561047a 0x16543bb8d328a13 0x1b9239ec30f0b3a) (w 0x8a4347825b0a8e 0x3cf41d087c9158e 0x8f428480c301a2 0xac41ae83630e7a)) (q (w 0x21b400c884116a2 0x135409d88790ac2 0x21942e4852710b6 0x202c56184551b0a) (w 0x12843f98ba08033 0x8f44518840847b 0x21e418782b3103e 0x8f640580190276))) (q (q (w 0x3f2158c2631335 0xfdc78f840d14da 0x57422b84c907f2 0x34b46d287591082) (w 0x64159881f04e2 0x1ad415887ad1016 0x35543558661113a 0x213c1598985103e)) (q (w 0x202c00c830f047a 0x8f4475884e8a13 0xaf43e4473d9016 0x36dc292886511a6) (w 0x21e4313873d1082 0x213c159881f0a12 0x664058019047a 0xc3c0378dc11351)))))) (q (q (q (q (q (w 0x6424584a710f2 0x14266a58018847b 0x2d444f083731215 0x1cf61ff886d10b6) (w 0x1cf4557819f1391 0x220421e835906b6 0x3f1c432806f07fe 0x196444b865b11e6)) (q (w 0x216a3acc65f146e 0x18ec1ac8fbf155e 0x166c2ce838f087a 0x2dec155848d091e) (w 0x222444e88971b82 0x196c32c819f034a 0x1bc4368101113e 0xc3c3bbcfc710ca))) (q (q (w 0x3b2244fc0190746 0x3a7468c843709be 0x2a4456b8fd71382 0xfac12f8ebd00ca) (w 0x115c69a84c710b6 0x28dc42082bb1696 0x1d64444889d112e 0x40432d86590cbe)) (q (w 0x142444f88790c4e 0x21b47e3806f10ca 0x10de1d1823d0032 0x2b5a26fc9c51749) (w 0xfc43bb450980de 0x623acc019061e 0x1dde19b830f0eee 0x1ddc42d84d912cd)))) (q (q (q (w 0x21943ac85090666 0x142600c8fc7086e 0xd4c6a780071f49 0x37523acc98b0666) (w 0x3af40ba867d1112 0xabc2cd82771d3a 0x9b439e47778556 0x353c5d2888106b6)) (q (w 0xcec26e83ff00de 0x1aa436b86a511e6 0x1cf600c86ab134a 0x81c44fc5751385) (w 0xc1c788861d0c3e 0x21943bb83610c72 0x297c6a780d50192 0xcec39e8fc700de))) (q (q (w 0x8f400c87f310da 0xffc28488790c4e 0x148421b87588e7b 0x3f1c037886509b2) (w 0xffc20c8019037a 0x1a6239ec73d10b6 0x3a7234ccd490b4e 0x1d6612f80651d7a)) (q (w 0x1ad445a848b1741 0x97c284884f064e 0x142618780190fe6 0x2dec15582770eb1) (w 0x177c2b98f1e8eb3 0x1d64183861d0c3e 0x227451b885b0e92 0x97c32c865f1a6a))))) (q (q (q (q (w 0x3f1c21b810110ca 0x189c09d884f047a 0x21b4037850910f2 0x20c211ec4570032) (w 0x29ec00c44378ac2 0x1af476245098cc2 0x213c09d88790a12 0x6411e88410e7a)) (q (w 0x1bf42cd8a448033 0x35c0bc90330d0a 0x23cc4448abc8277 0x226a0bcce950cfa) (w 0x1dcc3b386ad1292 0x148c26c8e50847b 0x1ab435f883c8a13 0x1cf600c8e208d0b))) (q (q (w 0x1faa3acc2df1d19 0x91c6348391000e 0x43c681477789b2 0x62c16247f38bbe) (w 0x344466784f9006e 0x394451f483189b2 0x100c1a1483d9e9e 0x226e212841f0802)) (q (w 0x1902451c8ef0761 0x261a320c06f12ea 0x166452e83c51d82 0x1b5c6288ba513e2) (w 0x197c23c88f31112 0xcec0818b590cb6 0x39d464448d980de 0x274c19d85430606)))) (q (q (q (w 0x1cbc3c088890ea6 0x23ae39889391d76 0x242e60f8e9d0e91 0x1afc4248f111da5) (w 0xe8403789f91d7a 0x259c16c890a92cf 0x27e475e88490742 0x301c06a80c900de)) (q (w 0x198c03781030cc6 0x259e200854e9217 0x3440e3c1c70f79 0x242c4278e770186) (w 0x137409d8813037a 0x3440e388129217 0x13740de80c301ae 0xf141f9870e838f))) (q (q (w 0x31445d289f10802 0x196c32f88f30dae 0x1bc19d810316b2 0x213c08b81c71092) (w 0xf141d3898687e7 0x27c4628842502f6 0x1b6c37e8179174a 0x35ec020890b04be)) (q (w 0xfcc3d0815d0382 0x6f4424813b1026 0x213c0e3833b09ba 0x5e446c87bc82f3) (w 0x5e6424884f038e 0x323c65e417b8c82 0x321a0e3c4d506c6 0x28dc6b943f38cf2))))))) (q (q (q (q (q (q (w 0x6f42cd82ad0d52 0x71c1f9804700de 0x5e439986fd1d76 0x27c45d283c51092) (w 0xcec0bd890b0db6 0x5e4485873313d6 0xdd455d41798676 0x98c317417b9e1a)) (q (w 0x9dc6578c42838f 0x34b42b4856708ea 0x17341878c2b12de 0xc9473a490b85d2) (w 0x3af2192c2d90616 0x1d5c514859106fa 0x1dfc3c089f90e5a 0x150c4e781750f0a))) (q (q (w 0x61c40e49858b9a 0x1f7c41049a98afa 0x2044205839308a2 0x207481c84dd1352) (w 0x138a3efc81f0afa 0x164c2e782391526 0x1afc73a8a9d0642 0x97c73083c90ee6)) (q (w 0x1dbc3ab8ed10fe2 0x1da444488a50a86 0xdec6ca851c8473 0xdf40e4437b86b2) (w 0x246c34d82350bd6 0x14b41bd83311c56 0x8e417482d905ce 0x3b442af83c90fe2)))) (q (q (q (w 0x229444b87571cc2 0x1d9c3b789f91112 0x204c2d987730ed2 0x137440c8811024e) (w 0x1f7c40b8543037a 0x8e60c385af04be 0x3b441d38e01116d 0x15a440881271026)) (q (w 0x97c19289851032 0x3a221bdc7df0a86 0x225c03288b70c12 0x1d743a886ad13f2) (w 0x20642b4868f06f6 0x150c12f8325130a 0x204409388130fbe 0x49c187891e824f))) (q (q (w 0x49e41087df04be 0x18bc1bdc2bd0f6d 0xfac4df43c98d7e 0xf243ae8ed1101e) (w 0x150c093862708ae 0x8e440e825f0fbe 0x2b4c1bd41279022 0xdee3ef8543103a)) (q (w 0x262431c80df15a9 0x1a3c26486570916 0x1d5c0328f6f02b2 0x1e0433189f9112e) (w 0x204c1f587850ef2 0xc941c98b0d119a 0x1edc1bd8821130a 0x150c40c845715a6))))) (q (q (q (q (w 0x204440e825f0fbe 0x2e92093c239024e 0x150c2c887551302 0x44439142398fbe) (w 0x10403f80830452 0x18cc09a81390d22 0xe3c16982d905ce 0x30c5e580c91dfa)) (q (w 0x25d437a8ebb140e 0x1f4c4798889114a 0x4463ef85431032 0x24e416c8e830839) (w 0x134c270873111d6 0x157c11a851f130e 0x39840cf8359008e 0x1943a48ebd13e2))) (q (q (w 0x150c33e86d30ea6 0x4421bdc06f04be 0xdec4ba89e302ba 0xfc41f683f50f36) (w 0x137440c89f30472 0x205c093825f0fbe 0xf2c1d586928223 0x6fc0fc83971cde)) (q (w 0x26145ce88271c96 0x14042a188190b9a 0x1f3412f87df0222 0x4443ef85430dca) (w 0x189c6db412784be 0x401c2d88811103a 0x2e020dfc7330ee6 0x208429481bf13f2)))) (q (q (q (w 0x444280825f024e 0x6f426e87df0a86 0x153423b8b308223 0xcdc3f88c0e824f) (w 0x20543138cd4837f 0x9240a841f98222 0x146416786ff0496 0x14840cf8457155e)) (q (w 0x34e43db84d91536 0x44412f890b102a 0x6f415a85e7086a 0x122c1878fc7102e) (w 0x56c2be8821116e 0x208418780690f36 0xad47e3881703f2 0x9dc6964111837a))) (q (q (w 0x175c06f41f985b2 0x40407e8043008a 0x396a000c0010006 0x432c889d112e) (w 0x95417481f10caa 0x237415483270646 0x1404411400183f2 0x10f434586750362)) (q (w 0xaa4193859d04aa 0x225c35e82af0556 0x206432c8661113a 0x6c206fc57d03f2) (w 0x954345867506be 0x2274043894e8473 0x1fe411c83270d6a 0x37c80c80fd03f2)))))) (q (q (q (q (q (w 0xba408888190002 0x2e1211cc57d05ce 0x2dea167c89d112e 0x18cc0d88d6d134e) (w 0xc9c12a868b0cea 0x7e411c82cf0d6a 0x206400080df2032 0x8e62be82e70222)) (q (w 0x10b4264840d17a5 0x2624408848b08ae 0x26940ae86330742 0x1aac3cd868b0d1e) (w 0x25a4157826304aa 0x7e441682e70472 0x37c07e80c32032 0x15f408888190002))) (q (q (w 0xf2c76e838e81bf 0x370416788a50a92 0x1ad435b901d1886 0x37c69683230b2e) (w 0x62be88190002 0x10ca06fc48b116d 0x2c843a242398696 0x3a540cf8171155e)) (q (w 0x1bc4c0898f0392 0x159c74183048697 0x183443f82d92036 0x1e3415483211ed2) (w 0xc162e686b90efe 0x149c1cbcd3b14f9 0x1bc43c28a9c8793 0x172c15e87b7105a)))) (q (q (q (w 0x189c18683671592 0x15f44118c331042 0xf2440a80871022 0x206440b800116ce) (w 0x14941cb80008a3b 0x1fe2000cb670a3a 0x107a000c0010222 0xfd454841118742)) (q (w 0x11067418440872f 0x23fa28ec6791559 0x1536000881308aa 0x15343138a171041) (w 0x17ae15a8a9a8baf 0x440984550bae 0x64452588308baf 0x179c0ac8b5f0cab))) (q (q (w 0x195e26c84550a4e 0x205a2b8c47b0ae1 0x12843db865712aa 0x20442be87d30ae2) (w 0x11542eb83c90726 0x189c41080011026 0xe7c0bd43c98a9a 0x5ee5e983f907ee)) (q (w 0x13222b8c3a10d1d 0x1f4c250865702f6 0x189c41083930afa 0x204c22a85d70a9a) (w 0x98c3cd815d0002 0x20b467d43c98792 0xe4c40883c90f6e 0x204c2a686271042))))) (q (q (q (q (w 0x29921e4c57d0002 0x283409986d30186 0x43c5af835900fe 0xfac5e9817b1576) (w 0x1f4c250815b0992 0x304423d87b7102a 0xf2440a8b970f36 0xe4c408857d08aa)) (q (w 0x204c2a686271042 0x58c21640018002 0x31945e0417b8816 0x16b212bc2e704ae) (w 0xe3a05fc0bf017a 0x33cc40e43939e4e 0x2bba1e4c79b0002 0x151c1948591041e))) (q (q (w 0x1664650454d84b6 0x40c62880671d26 0x16241f686868afb 0x2cc3db45ad9d1e) (w 0x175e26a8a788167 0x96232bc30d0ca1 0x412481c42598a96 0x6ea34dc001103a)) (q (w 0xce440b41bb8096 0x16d43b889d30ece 0x1f36000881d1026 0x454284854d1029) (w 0x1fe400282791a4a 0x2ae47b0806f1fea 0x20641d88beb2032 0x456000881d0196)))) (q (q (q (w 0x3bc421d83f11b55 0x16542e786eb0b22 0x14264e7854b04b6 0x204c3e683390229) (w 0x1dcc33186ad0d7e 0x1d9c44b87691112 0x1dbc3ab877113a6 0x456000881d0b6a)) (q (w 0x2ca2a6ce930301 0x2f4c20880211422 0x45424f8cf30f36 0x864108001103a) (w 0x3f2059c39b1719 0x148c595479b93c6 0x157c6e58a650b16 0x2a64061803b0072))) (q (q (w 0x93c1338f39058a 0x1fc03985ef014a 0x1da42f3849f0fa6 0x20842da876f0eae) (w 0x440e81870ff2 0x56c08a8eb91022 0x2b40618a128073 0x81408580830266)) (q (w 0x1f4c04580910e46 0x2a3430545ef82b6 0x27b479c85ef02a6 0x61c3fc80390f2e) (w 0x198c75c88110f36 0x1f4c2da877302b6 0x20744108115093e 0x861e480210002))))))))) (q (q (q (q (q (q (q (q (w 0x207440c8e3b0ff5 0x32b418387b70002 0x208408a8021103e 0x32b434d82491abe) (w 0x20843e98021103e 0x231c8274021822a 0x1c7a01cc5b70ece 0x249401041158cf2)) (q (w 0xe72000c001103a 0x128c610402187c6 0x5e441a41878932 0xf2619f84e0873b) (w 0xe661cf83990025 0xf8e5878da10549 0x17be0b280cb106d 0x1a6e5fa8fcd1c05))) (q (q (w 0x3fa2391c9211125 0x30c800809d05a6 0x1dcc5f386bf0c9a 0x1e5e13185b100d6) (w 0x1bbc20682c30181 0x2440458c09040a 0x3063f0814b0126 0x30247c682c70409)) (q (w 0x1f8404981470122 0x30220a3c0850106 0x544163c49b094a 0x55c06081470f37) (w 0x4bc03f80850106 0xd5466540c18252 0x10c20a3c3f71812 0x1241aa86ef0176)))) (q (q (q (w 0x1fc04281470156 0x244163814d025e 0x182c10c82c10636 0x55c3f081290182) (w 0xfa205dc0850106 0xfdc6b1409f813e 0x1bbc00980490183 0x55c0488a870253)) (q (w 0x43c042807f0176 0x27e026809e828f 0x27c02c83d70155 0x54c1228249047e) (w 0x1bbc0878013028e 0x2140ab8a87026a 0xb1c04880bb00fe 0x20c3f08b07010a))) (q (q (w 0x1e6a02cc1570176 0x22c092808502ae 0x1fc02c80e30dde 0x413c22b88588177) (w 0x1ab42af87930992 0x3e3460488c107d2 0x81416582c71cd2 0x2140ab80a1047e)) (q (w 0x1bbc04580eb0002 0xc1c03f805901c6 0x1f8405d860b10ba 0x22f442c40a18106) (w 0x30241aa840d0b62 0x4ac44e876707ee 0x55c0a680491182 0x3ac0008125010a))))) (q (q (q (q (w 0x16407186ef0116 0x28405d830700fe 0xb1a02cc085058e 0x178c08940a1810a) (w 0x22c60482050dde 0x20c3f080930122 0x2ee050807f010a 0x43c08581290409)) (q (w 0x2ec0a886c102a6 0x21404181570fc2 0x2aa05dc0a100fe 0x34ac11f809f07ee) (w 0x27e3f0860b040a 0x1e444fa851d071d 0xfa42af860d0f16 0x173445b83f7091a))) (q (q (w 0x211403083ff10b6 0x7f473482ff01ee 0xc1c42a83c3013e 0x1043f0860b10ba) (w 0x1acc28f8f44813f 0x30c2d38f4f0afe 0xb04165813508de 0x55c42a81fd0572)) (q (w 0x17341ff810f0142 0x16441b806110b6 0x20c05d860b10ba 0x44e0428c090fc2) (w 0x1e0c13b85050881 0x3d3c55682ab0d7a 0x107447e83b28253 0x18cc1c78efd0a92)))) (q (q (q (w 0x32406a86790686 0x8fc05583eb0252 0x123c08982050452 0xffc42d85cd116e) (w 0x154029884500c2 0x43c0a680f70092 0x10404f8c0908b6 0x21403d815710aa)) (q (w 0xc1c0508059106e 0x20c05d860b10ba 0x21c400407b8fc2 0x329a04fc8551f8e) (w 0x2ac1fb8a631fd6 0x317417982191a56 0x1fc04281b900ea 0x27c42987130172))) (q (q (w 0x1fc37787e110aa 0x27e4228f4901ae 0x1e4430682350251 0x27c7a782af155a) (w 0x173445b848d091e 0x3d4422806110b6 0x1bbc550810b029a 0x20dc0ab885500f6)) (q (w 0xc1c050807f00b2 0x20c05d860b10ba 0xb2c23740598fc2 0x302410286ef082a) (w 0x24c048808b0286 0x1fc05080bb00b2 0x1663f08083010a 0x1f8410282cb1331)))))) (q (q (q (q (q (w 0x246a03dc1490122 0x21fc30683d11ed2 0x21842478880813f 0x16d442c8d29108a) (w 0x1afc49f87030642 0x224404f87930f1a 0x312c31a847710aa 0x217442d85cb05a6)) (q (w 0x28444a68ca7026e 0x302422d807b040e 0xc1c085805902ae 0x20dc05b81490126) (w 0x1ee070800101c6 0xb04102822306ad 0x38c03d83f9026e 0x42c02c81570fc2))) (q (q (w 0x1a144c8407b8122 0x1ec099409f8d42 0x1ee085805902ae 0x86405483f9058d) (w 0x1f8403d814d026e 0x1ee085805902ae 0x1ec050c0b10265 0x1ee085805902ae)) (q (w 0x42c02c81570141 0x211445b885c8143 0xbdc42d84a1094e 0x53c0a5848b0122) (w 0x42c0ab87e10142 0x335c6da407b80f6 0x1ec09b40a1910a 0x1ee02c81570216)))) (q (q (q (w 0x42205bcfc710a5 0x11f41c7866703f2 0x2dec55584671a62 0xc8c35a889d118e) (w 0x1f205cc30f05d2 0x8e10981190046 0x210203ec2791759 0x2ca05dc84f0e7a)) (q (w 0x38c07841098952 0x5c472040e381d2 0x6b4116823a8227 0x46618a82330ade) (w 0x3aa2094c2710e55 0x51e176812b92ba 0x52642880cb1085 0x52e3de80cb0f75))) (q (q (w 0x6e642380cb1071 0x20e2116ced51235 0x3e1c423423381ae 0xb062f788448477) (w 0x1572163c00f1cf1 0x13643a284f90692 0x9fc4d842cb8a42 0x13e40cb8db885db)) (q (w 0xe444c5855d06a6 0x145c0f981b714c6 0xd0e26c8a730a32 0x39e4125805502a5) (w 0xd5e1f086ff18de 0x10921d9c5211dad 0xb544484415932e 0x11062ae8db885ab))))) (q (q (q (q (w 0x2a0a1a6c34d0019 0x7dc2f2451d8b2e 0x56416241f799ea 0x30dc54380f0858b) (w 0x8de4f282368adf 0x26f22f1c3f909a1 0x1274533844d0b4e 0xa0415a45ef86d6)) (q (w 0x1a1617386908ccf 0xb8c2ce859503a1 0x147628e828a83a3 0xb8c06b81d11405) (w 0x8dc5aa41d18a86 0x3cb211bc54308f6 0x1843de46b387f2 0x19e44a146ef8f76))) (q (q (w 0x1cae3b2884e8e27 0x150c44488a51bd1 0x203409d885c8f37 0x1c6e494871a8f6f) (w 0x32f23e6c9d910a1 0x137c6a783ed06c2 0x11c423b854300de 0x18439e83ff11ca)) (q (w 0x23944da8e710fa7 0x1f4c52f47df8a86 0x21c4290882910ba 0x1fe63e6880d10a2) (w 0x20a2408c25f1cc1 0x353c0b883330e8a 0x203412f806f0396 0x10f438489f90f9a)))) (q (q (q (w 0x36ca409c85107fe 0x39ba40ac47708e2 0x3b643378e951e16 0x35406483a1183e) (w 0x23144f0841d177e 0x23cc4528a37102a 0xffc438865b0cbe 0xd841ad80610e7a)) (q (w 0x27843bb885c902b 0x214403083ff0832 0x205408048178f9a 0x1f34406806f0502) (w 0x205a40ac81310a2 0x1bdc06486331dfa 0x1c0433188f317c2 0xd8440a88810e12))) (q (q (w 0x1fe4409835906b6 0x2144030873d10e2 0x3dca3fcc7cd101a 0x19640b9847708e2) (w 0xffc22f87e9118a 0x21c406b80610e7a 0x20343fc800110a2 0x9c44d947cd8f9a)) (q (w 0x6f426e87b68ff3 0xd6451183809027 0xeec3f5800718d2 0x5c43a284f90666) (w 0x106406b806f13fa 0x148426c85e7037a 0x163240ac81310ba 0x29c58e87af07ea))))))) (q (q (q (q (q (q (w 0xedc3a281990062 0x36e41df85410776 0x7cc121824b0882 0x1a743ab87770dfe) (w 0x14840e7855f102a 0x179c409885d09b2 0xc60de82810832 0x3bcc5d4800905d9)) (q (w 0x7f42bb8db90aa6 0x3c12176c4d903e6 0x1bfc2bf8c690722 0x14840e782ed09b2) (w 0x21e43db87cd0832 0xc614081bd0062 0x330a176c6290b85 0x5744188a4b0942))) (q (q (w 0x21743e587af09b2 0xb8c0e886451db6 0x115406b82ed0032 0xa043e684190fee) (w 0xc4406852504e2 0x3a747888d388063 0x28a4596869302ea 0x23cc44488a51d76)) (q (w 0x3241f683f106f6 0x150c32084df01aa 0x97c438885d1052 0x333c01b80a8877f) (w 0xfac2a087af02ba 0x162c6bf824b0f96 0x1d5437f862f0b1e 0x17bc2af8dad0d72)))) (q (q (q (w 0x14840e7834b0eee 0x97c20c8879077e 0x422a8f7f101a 0x1f2a1dfc7cd0062) (w 0x11064388f8311b2 0x137c3d783eb1499 0xbf4300854115e2 0x34d442e88290882)) (q (w 0x3dfc40683bf0c52 0xc400087cd08aa 0x9f407282a28063 0x11061718fa2877f) (w 0x29fa2c6c0330e35 0x16ac151806f05a6 0x203412f803d085a 0xc442184571efe))) (q (q (w 0x88431788788c8b 0x1af41c08359155e 0x197c330819f0dae 0xc442186f70a2a) (w 0x1bfe406806f04be 0x1f2c37f8e4d10a1 0x3dfc32280c301d6 0x210c22b83330fee)) (q (w 0x5bc43c46458062 0x125c7aa885d0eca 0x115c3fb8ba114ce 0x210c21386450002) (w 0x88459746ff8062 0x17ac38dc1bd10ba 0x6f437f88510f6f 0x4018884308ae))))) (q (q (q (q (w 0xb8c49646ff8c8a 0x20342928ded10f2 0xc442180c30dfe 0x1bfe322800104e2) (w 0x56c2648dd11a85 0x2a2c3d747cd962e 0x14942c68d370f9a 0xff4622885104e2)) (q (w 0x10b4206840f0b4e 0x21e4322800105c6 0x210c22b86ff163e 0x1edc406458d8062) (w 0x1bfc62288510b1a 0x210c22b86450002 0x114c215458d8062 0x68469c46458816))) (q (q (w 0x30c6a087ca8dff 0x115c421843313f6 0x97c38d822110f2 0x36da3dbc843037a) (w 0x210c3db880d0a4a 0xc401e858d0e8a 0x1edc32288508f6f 0x1ede018858d1086)) (q (w 0xc4421858d0c89 0x163421588429027 0xba46a548158062 0x3dfc5448000902f) (w 0x21e41748817101a 0x146240cc7b70c52 0x1c40da85250f9a 0x3b6c197880d0f5e)))) (q (q (q (w 0x30c074871b05c6 0x20643e5843313f6 0x20542d3840f081a 0x210c3fb862910f2) (w 0xc401e858d0e8a 0x115c40988510f6e 0x32018c0311086 0xc240fc458d8472)) (q (w 0x13644c683b283f3 0x12cc5af43b38a4a 0x8b64e8822c8e37 0x16242c98f790ea1) (w 0x3f5415a47b79a9a 0x18a458f8ad11a6a 0x30d435d47cd88ae 0xc3c186874e8fef))) (q (q (w 0x247c2b48c609027 0xaba40ac25f061e 0x29ca40cc2ab00fa 0x203a40ec1f30afe) (w 0x309a40fc1c71f6a 0x382a410c5430676 0x343c3df48239d0e 0x2d4c2684827906e)) (q (w 0x22167508320905b 0x10b245ecb5b0001 0x275461348c5881a 0x1ec07848d98a86) (w 0x1dee3bd874491d7 0x1ab404f8ba71eb5 0x264c541409f84e2 0x23fe0db8ab291fb)))))) (q (q (q (q (q (w 0x260a485c33b0ff9 0xc640a849218c46 0x28243a549258122 0x42c492874b85a2) (w 0x379c3a540e181c2 0xb423a5c5df021e 0x250e49281310106 0x393a4aac0651d39)) (q (w 0x231c45282ab1ed2 0xc8435a86b7113a 0x2b324aec30f0b9a 0x92c054498585d2) (w 0x25a2125cdad0afe 0x1e522bfc30f1d42 0x347d9498d8c5e 0x264e79f880a801b))) (q (q (w 0x282417c82f311fd 0x16ac50e40118022 0x109c27a48ff885a 0xa6c3a244f58b56) (w 0xa6c16549978866 0x341c20681f3085a 0xcac1b780571eaa 0x265c0058a6f09b2)) (q (w 0x266629082ed1536 0xa6c14981f70595 0x15fa0fbca9b085a 0x348413481590e8e) (w 0x13240fb85ab084e 0xe6c7e483db033e 0x91c80f8aaf1a8a 0xbb469d80311332)))) (q (q (q (w 0x2a6c4cb83491252 0x29bc26c85210656 0x22120fbc00b1efe 0x34cc18787930d7e) (w 0x29c0cd82a305a6 0x359c2af8dad03e6 0x91c02880570a32 0x1c01885bd1252)) (q (w 0xe441da83bd1e5e 0x10cc2d585a706aa 0x17340fb80eb085a 0x3dfc3e680190062) (w 0x207c3d04057800e 0x56c45b88450f7a 0x131c268842f0916 0x3dfc3e6801903ee))) (q (q (w 0x2552134c0310002 0x2edc12f874905b2 0x1f0c3da87bf0552 0x22945bd8a4f061e) (w 0x1e2c35f86ad13f2 0x2aac149c30f0f26 0xc43e680190916 0x21140378fda8597)) (q (w 0x157c35b8cb31002 0x17341748c2b0646 0x157c7ed4427861e 0x1ef4037825f123e) (w 0xc3c21387b50f7e 0x16f4165817b084f 0x640fb800b04d2 0x1c0188f7f0f9a))))) (q (q (q (q (w 0x109a0bdc00100ae 0x3872134c4c70b7a 0x48408f8475004a 0x1adc44e866916f6) (w 0xba405c83230d6a 0x1a43ca4025861e 0xe8c1fc80250f6a 0x67c2bf4025861e)) (q (w 0x4c7e48ca507ee 0x10cc2d380c3004a 0x104199842b1f0a 0x173469983d10a66) (w 0x6401882931556 0xba461740258f9a 0x1f3400c8031061e 0x1bdc5108ecc8173))) (q (q (w 0x941f580b90f6a 0x5ec6ee84330186 0x3dfc0fb800700ae 0x56459240258002) (w 0x147c2de8a710996 0xf5c1ec83db0a2e 0x32ba02bc0011efe 0x22d44528c431dba)) (q (w 0xc8c0fc86b50d6e 0x2824114830f0b9a 0x9a205cc3c305a6 0x2c7bf80b901be) (w 0x410c42240b98032 0x3dfc05c87ff01bf 0x15c16980310032 0x102c11c82a3001a)))) (q (q (q (w 0x2ca42d585a7081a 0x940788b9901da 0x3dfc3e681f714de 0x2ba463840258002) (w 0x2d3a02bc1f70722 0xee41db8079044e 0xa6c14c857507f2 0x3e1421988af0026)) (q (w 0x3dfc2638ddd0856 0x15c31381f70016 0x1e62538a6f01e2 0x10342198239187d) (w 0x15c03c8b9901da 0x9600081f7004a 0x2e640768b291bc9 0x147c0cf8eaa80af))) (q (q (w 0xc3c149860d0abe 0x310a03cc36f0b9a 0x200462080b98a86 0x48612f895c823f) (w 0x37c45b848d091e 0x5ee2e6811f01bf 0x1f0c2b483a32035 0x1e4174860d0026)) (q (w 0x17341878293116e 0x89e17487bc80f3 0x5ec4c9807980f2 0x5ee2d3840d0816) (w 0x123424787c31bb5 0x22dc17482d90c1a 0x81c113830f0526 0xb4c03c8b0f09e6)))))))) (q (q (q (q (q (w 0x5ec19680df0b9a 0xc42e488ff01d6 0x3dfc6588cb50032 0x1e61aa83950746) (w 0x1e406fc993023d 0x23fc075817b0856 0xc42e6805701e2 0x946588cb50032)) (q (w 0x47bf8a6f03ee 0x15e03487a2804b 0x1c3a03cc0131bbd 0x19440c411f9bb2) (w 0x3c5c4458b6c82f7 0xcec52f825f0fa6 0x3a547858e8e83ef 0xfc44fc8783071e))) (q (q (w 0x107455a86fd1272 0xe84319866f1dfa 0x1bc06a80c90cf2 0x353c1ad836111ae) (w 0xc2113c3ff00de 0x1af43c187e51156 0x273a11ccaad1e9e 0x3a7431384a71696)) (q (w 0x1a0c45587490062 0x9a612f86bd0d56 0x106c52d8783177e 0x89c19e82390192) (w 0x215412f88170f7e 0x18439e806f03ee 0x69459f41f78a42 0x38d46d542399e06)))) (q (q (q (w 0x262440887f11cde 0x1ccc3ae87851d9a 0xd6c5bc86db0e12 0x205c00284071a9e) (w 0x97c11c806f0a86 0x2f2c50c80648473 0x8e62a1825f0472 0x204440c83ed1025)) (q (w 0x2cb417380651d9a 0x227451b86d70eae 0x196432f88a5184e 0x140411c86f70cb6) (w 0x204a11cc54304be 0x3af44088b7b170e 0x1d5c59682691a32 0x229444e8897146e))) (q (q (w 0x196432f86611112 0x97c03785010cb6 0x8e419f81010a86 0x8e641b883b00de) (w 0x29fc0b882d317e5 0xc2134c0c31472 0x2064183830f189e 0x3af40328d190916)) (q (w 0x222444e8897146e 0x1bdc32d86590cbe 0x8e400c862904d2 0x20ec41b826984be) (w 0x4012806f03ee 0x1a9c40c41f78a42 0xa6e24f89208527 0x40c6c483cd07e5))))) (q (q (q (q (w 0x260432e87570706 0x309435c86bb034a 0xb2e12f806f064e 0xcb630f85751765) (w 0x1aec41b87571a19 0x131c1f583270596 0x140414d801904be 0xc1c24f86270a42)) (q (w 0x189c005849f065a 0xdbe1ce88448597 0xdea00bc01700f1 0x159c1f88815114a) (w 0x150c48f84df0a66 0x1e612f833b061e 0x5a1bdc15d0bc5 0x5741bd8aeb1a3e))) (q (q (w 0xede5158030873b 0xb2e290836f0596 0x276a1ecc5431809 0x20844ba82d30186) (w 0x940fb82ca8837 0x31045fe860083ef 0x138435e829b0a82 0x642cc86610c52)) (q (w 0x22244ba84210afa 0x2004485800b11e6 0x3dfc0fb87fd0a42 0x3fca165c0250002) (w 0x1db4165865b160a 0x3dfc01281f70ffa 0xb2a213c1590002 0x6436981c10186)))) (q (q (q (w 0x242c3fe8b971622 0x14840fb8801004a 0x10ae21380011efe 0x641ce85bd0835) (w 0x1ff416580c30382 0x109c2908801004a 0x47bf842b0f32 0x3bc41bf41c183ee)) (q (w 0x109e3a986d307da 0xe3c238840111c9 0x150c2138c9307e2 0xe72217c6cf0da6) (w 0x10bc00c84f38c52 0x1e640e0865b1e4e 0x1ff440285010856 0x7dc40080251216))) (q (q (w 0x10d40008f7f0a42 0x1db41658a968383 0x7dc01287fd0382 0x24220e0c0011efe) (w 0xb2e3c5842711c2 0x1c041578f410361 0x1edc20d85690d4a 0x132c33a83eb0b7a)) (q (w 0x1bec2458efd0992 0x14040188c41116e 0xffc4728543100a 0x1ed45cb879902ba) (w 0x3dfc290880106e6 0x363 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1474612),(2,25389360799403214108672004),(5,163),(6,8043730788922128744582),(8,631419243840446822992326140039),(9,119860593524871),(11,14631420108),(12,16913473660),(16,15436669071),(17,1207024627612819469),(18,1121523315305521204),(22,7674638256168252850309),(24,139654688727166),(27,14228693133),(28,8523817070),(30,139649050722388),(31,59244043621148172366184581),(43,1026899886589067305),(44,1026907036435193956),(46,139103724535895),(48,16979255381),(50,1333121018260430853),(52,4161085457),(54,111233277801860082050605073),(59,11275468937),(60,8522967787932744327209),(61,8412422443576889213028),(62,3910939451399428431876),(67,761166616981053492),(68,70126146921143557438939268),(79,1072088112769207109553175543812),(80,945824577319936425974219505708),(87,15975249690491451768851),(89,1153061707776245979),(90,1148557008637190350),(91,1035953265332379689),(92,563017030409109564),(93,138552828133500),(94,12081062043),(95,9224389968032534266011),(96,62568368246138522636976263),(101,8120885333),(108,1148557008704356527),(109,1878047778421514269),(111,628949710696080889406011949096),(112,631416522096983577911708770449),(113,117108525670534),(119,98966516703367),(120,9798992004),(131,1270067325613342747),(132,1153061707776221399),(136,14943393974161282580486),(137,169335864860725),(138,192969995100166),(140,128461577598996836237328431),(143,7220844860069998326208207839150108),(144,4686035994158905655337),(147,4612235513112969232461),(148,767554864691446075213152927748),(149,572025880273846332),(157,55531041890345),(159,5792975780109901430917),(163,4686036011203349094429),(164,1144031967324389497),(165,963886878959804444),(175,6287809437951726278513988089298948),(176,16913375373),(177,75263823593770421912248452),(178,139102516093015),(179,66524614664230),(180,14095024016102882517052),(181,14020088513048997437500),(182,77380440005868694814769312),(183,9335174022963004088500),(188,963825851366547497),(189,767612288778751894273256685609),(192,10773132750418941878276),(193,10773348923201055662084),(194,10773348927599102173188),(195,1148540514888941654),(201,828761848849604741),(204,810742502202318980),(205,1026915284316102788),(206,4612149944718371233828),(212,446499648925451108525249122385554298781704),(213,9408843893572164190248),(216,345768261739415715622994330154586847346728),(220,1035945576267456614),(221,126455515504777),(223,114861087508186733451255816),(224,9187528014428624314420),(225,4612231000715570683924),(226,262474118076930293647676858374),(227,175930249289745),(231,1121527164602982526),(232,68726255427637),(242,140204712976591),(244,1819630179841818677),(248,1806001728584532012),(250,11364167244036677533749),(251,9187528014428622979113),(252,1024059),(253,126039962567257067520294965),(255,572025880273805374),(256,140202632470741),(257,1148554259388268664),(258,102266259734690),(261,175930384261226),(266,126034501461787381667758092),(268,105016045478050),(270,69219341984059482428383380),(272,1139536064345866327),(274,1067448230181314708),(275,2535563673971142910289595066613801),(277,202315508604967),(278,63140865403073974915611321311772975150),(279,180326148710470),(281,1035944469373296661),(283,68726255427613),(284,5050891988524009481768772588437545),(285,1139537163924217958),(286,207264854622246),(288,62870489056614781230874760),(291,9371990951566763475142),(293,76775608026058168688844940),(296,175930383654953),(299,563017030408970281),(300,1657393387718156329),(302,64080005122493576140341332),(304,1860056472005165118),(308,2776757236011395727133848097131975423086108680),(309,140204713124028),(310,1878056575655616589),(319,102266662445202),(321,69824827482160),(322,126035018141776923609833493),(326,30528992813381748808515604),(329,15532635925711757320196),(330,1144032512986611838),(333,1148557009912258722),(340,175930249560109),(344,21475876881),(349,20804247611),(350,140204444393629),(351,124826092160020613624643610),(352,1139536064412590180),(354,9297969755651077996684),(355,1121515618052923539),(356,860284847150874779),(357,8437796868765295855349036300730436),(358,105015844151461),(359,227054990180414),(360,9408654724793481052317),(362,169330495414325),(366,76774980881801156395933822),(374,139104932921560),(375,1711436584051908637),(376,139103657238630),(378,9371702650813008240680),(379,1139514621251829917),(381,1139514621721690274),(383,9371945884229978734734),(384,860291444757594268),(385,1711554783766814797),(386,1039908021006655643213911015472),(393,77078171504325911844724856),(399,8120868917),(402,572025879401029680),(405,574473397570477072627467960454),(406,633902378322634135639806369982),(407,950348591616016516),(408,114860570999345522087223366),(412,1860166974467530839),(417,623993719446428436608652574888),(421,15533280033379619045417),(422,1031444175261311109),(424,125358554316997),(425,116561924366468),(426,125358017388676),(427,76775977100560031247032480),(435,6912925703),(436,37782842991582287958810630),(439,1026938377012428841),(441,47834460618781),(442,126457663250566),(445,1153040265621250193),(455,1837526928123871308),(457,10330654112321578319948),(459,4697759752),(460,972895731106545799),(462,1153040266292338833),(463,120411020517511),(464,222656809050118),(466,99143871148965503038455812),(468,37480722248671019294900268),(469,1711436586065436741),(470,881443836964103230413219414052),(472,991252),(473,623997043955529872144346816681),(475,139654688727081),(479,959370086870974611),(484,1603340847750594565),(487,227057674674255),(489,1153060607525593172),(490,4095641104608263618604),(492,4686036000207159337028),(494,7637744768020833730696),(495,1896073721400377388),(497,574473397238435683150463410340),(499,1076487318427402390),(505,30830781623002576042762246),(516,14757823148216879308818),(522,1481734860644581396),(523,981902380739747986),(529,7707625167042179892444456842395668),(531,228705666981956),(539,572013784303386665),(544,8389042196),(545,77078245444445487419154622),(548,841887481988622120654861598757),(559,153937332576297),(565,77077507502626044578029774),(566,224857241894961),(577,1567320846287667228),(579,127558852722851),(580,954848891298807869),(597,8449613206687674122437),(602,1139537711398051893),(606,11806393621721171148804),(619,108208269694890482143649862),(621,1144040757645729833),(623,486444290798125097),(626,8120680489),(627,92370050932873),(631,77380587557302185970278588),(632,9371945885879246176398),(633,9335174016365933863057),(634,71637304380335269904613557),(642,14020966716627682312237),(644,940945663650434023504380354605),(645,1612442605139542023),(646,196819964190727),(647,59489605704199404844644805676062244868),(648,4026925076),(649,972895731307806868),(650,26391030841364),(654,114859316620748507757060116),(663,262474118261451777580300820486),(668,262474117818675876615743135750),(669,812187196989031196101783388166),(670,21476401212),(671,14094924830806597222462),(678,6896269354821095917332507136172036),(679,4575269962973801226268),(680,37480722248663321169739820),(685,626473226154690395735344709777),(686,138554371571884),(694,945824577910272770929064509484),(695,7859159740101682143366),(696,32039670427514273861378054),(701,5152301558848911588035202412298375),(702,7221379702755242727682439632977940),(710,8043753310768690528389),(719,314473948358500805854194155564),(726,7890798281476144269944055298433100),(733,32988570222600),(736,563016480653484092),(747,59153161093694031046224732977424089116),(752,77078282306397989200248994),(754,1144052860663316666),(757,9187519006129857659048),(759,8560329700476840435880),(762,572013783363747857),(765,138554371514557),(771,1022576860309104387222141550631),(773,140200551743650),(777,8191322747111268794503),(778,1157563659545469103),(781,9445881522747927412910),(790,213856219611140),(791,175930249445405),(792,216055242866692),(793,218254266122244),(794,68725651447861),(795,15237379927543069704211),(796,222652312633348),(797,224851335888900),(798,1950285696326287422),(799,15385147558008749203476),(800,563005484463104020),(801,77078171661973341225738360),(802,136903627808964),(803,176478864670768),(804,495452589698727998),(806,3547409),(807,15384953880132746117139),(808,1751958533056086060),(809,1769972931565568044),(810,2810232854804609451968963997283652711486824581),(811,1751958533391728684),(814,3449113),(816,3514649),(817,3547417),(818,3318043),(819,12416516149),(822,3252517),(824,3350821),(826,3252519),(828,224855832305670),(831,2531348),(832,8121065517),(834,15089999660526044921902),(835,1751958535203831884),(836,1769972933713313868),(837,1783483730447679532),(838,69825901346903),(839,1819512527466643500),(840,1842030525603495980),(841,1824016129241759820),(842,9335174024063388131496),(844,75264192600711142965428359),(845,9408807868620281618565),(848,3547445),(849,69827109380183),(854,3547447),(855,14647120165776485146642),(856,8191322747111268819079),(857,8043721781720458076200),(863,3547457),(864,8191210155471317213326),(865,1819630178432040989),(866,3252549),(867,3318085),(870,3285319),(874,3023177),(875,3481929),(876,4612235505416387600413),(878,224307217989731),(879,222108194734179),(880,1783483732595425356),(881,1878068121400131634),(882,4685959440113609506864),(883,3318109),(884,3318111),(885,188024743452742),(886,756685010740740136),(887,1139528367697264668),(888,1950116915854942214),(890,15385071001765033975876),(891,18790817812),(893,572025877991956559),(895,34088082071593),(897,3449175),(899,1477236208819552264),(903,37480611536681379444654108),(904,63140905975320217401431811584613105710),(905,262470492369558264015040454662),(909,9408879927867479441540),(910,963850593599782998),(912,1720444885033148487),(913,66526158225461),(914,463918596079779860),(915,537330359618613449152261136518),(917,9298122839000980299817),(918,3449189),(919,3481957),(922,572017632728571991),(924,3449191),(925,3481959),(926,138546787311701),(929,56630687875110),(930,1121523316177797284),(932,162730942472230),(933,42373828151974209794460550657968603281),(934,8120664112),(935,311994441502579288907440308268),(939,3481969),(940,10810269442293295915054),(941,1878069771003273284),(943,1860053722890649650),(944,1000348642941862224893879418886),(945,1117012568181407864),(946,68726255165481),(949,66527701630993),(950,756690505009790997),(954,4697784337),(955,628949710843938608910226210984),(957,75264192600718290529656996),(958,11363757328498919055401),(963,3137893),(964,140754603188397),(971,720662260162887697),(973,1878069770868719652),(974,9445872501803837989012),(980,1697925787183595597),(984,1153058409173942441),(985,14020912673430744506413),(987,4685968450061643415620),(988,1612358492500017239),(994,1787976885586771972),(1000,923324245609709713),(1002,66524480446484),(1003,1837528577726980174),(1005,1878069770868924493),(1007,309517050082199019189569093673),(1009,14021128846212858257453),(1010,140204444418205),(1011,9335097462319832539309),(1012,29139809894420),(1013,76170886956420412948971652),(1014,8389361709),(1016,14021128846212858519629),(1017,77077507502626042832748701),(1018,1031443076219117701),(1019,21542846481),(1020,169333179719700),(1021,8120680508),(1027,15238055566999756415063),(1031,202318528946193),(1032,1657393389731881001),(1033,33551602663459633196646444),(1035,8388943901),(1036,11437458741348236861444),(1037,1612356293946564646),(1038,76775349875234926388158632),(1040,1878069770868924476),(1041,59152836575139768046038293449472950318),(1042,1788117074863382532),(1043,93095700780472947628744754),(1044,1144039658134085701),(1045,8120680465),(1046,9445872501803837989024),(1047,1116972980930379896),(1048,343046002783765802241788522494364776374420),(1049,9445849972809779093624),(1054,70126220951271896192008212),(1061,207266398396503),(1067,8523817066),(1072,32039854985043497118474284),(1077,1612464595372122159),(1079,207263780380679),(1081,115465624213971494951698470),(1085,1540287703718486098),(1086,69824827482120),(1087,1720444885033271358),(1088,188022797295701),(1089,114860497212369227316109380),(1091,7674777877104563585159),(1092,3416421),(1094,51682885550100),(1095,51682885550088),(1096,1387155418501308469),(1097,169330495422517),(1098,9445881502405955821775),(1099,3383639),(1100,15237573608719688327227),(1101,102762605791365006471888902),(1102,3383607),(1103,9408970012505484394658),(1104,4161183764),(1105,222659225034758),(1106,3416445),(1107,1855541323680161798),(1108,1720444884832018494),(1110,140204444393656),(1112,136354408792184),(1113,14094753694022032130095),(1114,27717001310),(1115,69827377741911),(1116,13134568224770857869357),(1117,423386197285642260),(1118,7221379674953011108132994792587316),(1119,1139547610292068500),(1120,20804255797),(1121,1477237308465381417),(1122,120411020501140),(1123,3383679),(1124,3137917),(1125,4612231004563861577748),(1126,1711437685778587740),(1127,1387177408264028189),(1128,20669964317),(1129,56630687735837),(1130,140204713124076),(1132,126038486647613026869223484),(1133,1396185711593791535),(1134,21542658055),(1135,113812205387921),(1136,3911137635074820390988),(1137,140754603188412),(1138,563005484933226578),(1139,1148557009912398040),(1140,3121461),(1141,8412422442476639387748),(1142,9335128966624020021405),(1143,222653050953734),(1144,1878056576125411364),(1145,3416405),(1146,4612231013362706186300),(1147,2629941),(1148,571990141582049300),(1149,1153060607123431581),(1150,114861087508179586625478692),(1152,7748727289708029807475262499643431),(1153,9445872502350774812829),(1154,9445881522747860230306),(1155,1531274456545263621),(1156,210015244730462),(1157,954855486757838888),(1158,3137857),(1159,17114833084),(1160,4161241141),(1161,69822344200230),(1162,169328347742228),(1163,210563859578960),(1164,3023207),(1165,32039854985043497118449708),(1166,846777897163399315),(1167,4686036005155565453360),(1168,1148557009912316066),(1169,66524010545172),(1170,9408839372927153684625),(1171,1153060609606459549),(1172,1044962122310688903),(1173,3416373),(1174,32988906012692),(1175,33551454810262423126196228),(1176,1333091880732508167),(1177,1044962122310926447),(1178,140204444549335),(1179,6493974569610130817105),(1180,3514709),(1181,1153058409375244457),(1182,216057591799814),(1183,3449209),(1184,3088705),(1185,42373645526096368761749253812720402577),(1186,12550807720),(1187,7674638256168252833927),(1188,3383655),(1189,120411020517526),(1190,1139532766213980314),(1191,93694850352376715713495044),(1192,4685968442363652587568),(1193,1860047126156468294),(1195,14094852773211955454014),(1196,27716370470),(1197,972895730904858769),(1199,1391681012522254396),(1200,21475328041),(1201,21476286524),(1202,3121463),(1203,37480611536678631001169948),(1204,4161142822),(1205,170432825540646),(1206,69823015305254),(1207,69827377725500),(1208,2629929),(1209,1531292598621872157),(1210,1878069770868924436),(1211,1017933926738911410),(1212,37783433282875301464260644),(1213,102770058275970783923052564),(1214,1819630178432172085),(1215,38387896242240905932324934),(1216,3449161),(1217,1153061709319749794),(1218,572025877991956509),(1219,32039670540121858879045636),(1220,188022797295635),(1221,9298203974172413624516),(1222,11806618847889209032720),(1223,3449129),(1224,169328817643556),(1225,1134999475543580712),(1226,202318663221295),(1229,21475876912),(1230,9335097462319832735908),(1231,4686022494356817559590),(1232,1153060609606852813),(1233,3121495),(1237,572013783833526319),(1238,1711437685778645084),(1239,170432825565222),(1243,69825901346857),(1244,279256165802983444),(1245,68725181497397),(1251,563017030878797872),(1253,423386199231971366),(1254,180324604715016),(1255,208915598884909),(1256,1711436586065240109),(1257,3514697),(1259,14020088513050339409969),(1262,180325276237865),(1263,1531279404817883156),(1264,1531279404817883218),(1265,98966516178965),(1267,18790645767),(1268,114860497212360430753120276),(1270,9408839379524223475862),(1271,17114833086),(1272,180324605132841),(1274,15385147574503101579341),(1275,1531305793096949828),(1276,3547433),(1278,169330495365156),(1279,1139527816062607517),(1280,20804427814),(1282,9445872495206566756540),(1284,851279847053607069),(1285,9445872475962495828130),(1287,93090977724882706120196102),(1289,18791604244),(1290,2531609),(1293,92370050818182),(1295,1387155418031472676),(1296,2695449),(1298,8523522101),(1299,227057674731558),(1300,1603350193599184932),(1302,11275468809),(1303,9445872504003733766317),(1304,69825297088550),(1305,6936818032816577216652),(1306,391859901523525685),(1307,3481897),(1308,26391030824968),(1309,1153043564290375825),(1310,47834259308564),(1311,47834460635156),(1312,391858252256002086),(1313,7674638264415596716168),(1315,2793492),(1316,50583239802900),(1317,8560320698774942154901),(1318,1153040265822576785),(1320,1720444884832018526),(1321,2629913),(1322,2629652),(1323,4161142804),(1324,2293909),(1328,572013783833624614),(1331,1040450275608510671),(1332,1824111782659244038),(1333,20804182054),(1337,8781695141208057561256),(1338,1540401502702059558),(1339,8560320698775009263749),(1343,4026925064),(1344,1878069772278399068),(1345,1711436586065690677),(1346,153935184723973),(1347,959370085461631123),(1348,4026966045),(1350,62870636653085369849487502),(1351,434205),(1352,5369282568),(1354,1144002826575265808),(1357,1121523316177961144),(1358,1711436586065633340),(1359,986391683225854100),(1361,175925887311889),(1362,1139547610292068540),(1363,1031448572636569773),(1364,8449590689239293116622),(1365,210015244755038),(1366,235851083325460),(1367,1121523316177813670),(1368,6936754982421794029713),(1369,631419243840446821342454792354),(1371,3121509),(1372,991239),(1373,120411020517574),(1375,1144050653183565944),(1376,8043735294171023548500),(1378,1031448570488528965),(1379,6789217066326523355284),(1381,139103723774005),(1382,4686035992510107975709),(1383,846777897162416149),(1384,139104932765880),(1385,563009333223563293),(1387,5369266184),(1388,111232539170909070238826541),(1389,4058770141607283261478),(1390,1117019159478853673),(1391,8523669591),(1392,463921344993206292),(1393,64080337249461892902092932),(1394,1531279404348096565),(1395,202317387915312),(1398,1071983720074371111),(1399,13134568224771730079753),(1400,59378191638545),(1401,1657385143259996197),(1402,115461677083684206663426110),(1403,34088887427101),(1404,572025880273715260),(1405,1040457421158785193),(1406,66527366463575),(1407,11363685274753373192237),(1408,572025880273731646),(1409,69827377405981),(1410,18790645777),(1412,1035944471051493460),(1413,1035945576267300947),(1415,1022420481855627428),(1416,22012264465),(1417,1022418282630906004),(1418,633901772715958636259498950717),(1419,1144034166146474110),(1420,139104932782237),(1421,1720444883556851799),(1423,139104932765844),(1425,1711436586065502237),(1426,138551150108828),(1427,8449437547608159789189),(1430,208915598770235),(1433,572025879065493552),(1434,65289927286972264288927876),(1435,6936718953624775065733),(1436,563016477431971876),(1437,14906410421716353663005),(1438,1711437685778513980),(1440,70126147164342885991891080),(1441,77380587557302186171629781),(1442,1720444885033402430),(1443,6912622599),(1444,1135033560404377661),(1445,1396256639087788155),(1446,1130533264211607716),(1448,1135032458745126981),(1449,9445872501803837989073),(1450,1531279404817883165),(1451,50583239688212),(1454,15384967400829514850324),(1455,8523395679932774629508),(1456,9445849980507032027281),(1457,139104060145843),(1458,6198664521646495924264),(1460,222122824515613),(1461,16644513833),(1462,24696938544),(1463,72241878051680067519840390),(1464,137453652074653),(1465,139102919516317),(1466,3023129),(1467,118209647976595),(1469,20804255763),(1470,544961945942671368),(1471,544961945942654984),(1473,180325276221445),(1475,202316515500080),(1476,991273),(1477,118761148645521),(1479,1031443076219510932),(1480,29058572326),(1481,1612345298024710185),(1482,972894631594729629),(1483,68726255427601),(1485,118761551274131),(1487,14430150789),(1488,1121518367436087458),(1489,1153043564156461216),(1491,170427658084359),(1493,111229735725244657940938832),(1495,24696938576),(1496,11363649242107861958661),(1498,208924121587772),(1499,1711437685778587708),(1500,114857251049340193007632444),(1501,68916630976868551216070813),(1502,208915598762076),(1503,208915598639163),(1504,1711436586065633325),(1505,1117010915222388856),(1506,1720444884831576111),(1507,9150431836806961201300),(1508,1720545490481061935),(1510,140204712976546),(1511,1139542110049312935),(1512,20804149295),(1514,8412530535465772695652),(1515,15385147562958699274317),(1516,75264155684703894810968198),(1517,140754603188414),(1518,140204713033950),(1519,140754602672239),(1520,153937332477957),(1521,8191340761509778399374),(1522,1612345298024915023),(1523,8120336392),(1524,3088392),(1525,991240),(1526,20804558910),(1527,1603340847884836932),(1528,1603336998922854436),(1529,9445872479811256221844),(1530,118211795878045),(1531,13134536697925876686916),(1532,140204444549304),(1533,118211795779732),(1534,21476384830),(1535,999917878491979921),(1536,175930384293947),(1537,6308945927),(1539,18790817799),(1541,216195324518236168),(1542,2695289),(1543,66525822746632),(1545,1153060607526084765),(1546,195720251220036),(1547,1720444884026376251),(1548,3911115110478942191625),(1549,71939609662749818444439694),(1550,1153060606586691772),(1553,572024229194088508),(1554,279249567927812104),(1555,15385147566807593812028),(1556,1148548762098712766),(1557,69827176546364),(1558,1531274456948449348),(1559,4161241108),(1560,21542109192),(1561,572025879065829446),(1564,180326685523973),(1565,34087612088337),(1566,981902930293694548),(1568,139649251532840),(1569,563017030878871612),(1570,136903627808916),(1571,9335083949870810767524),(1572,202315508588581),(1574,26391030841352),(1576,1531279404348096532),(1577,68726725001276),(1578,1130504673687797908),(1579,14462706768234515324934),(1580,572025880273846364),(1581,4686035978764534849556),(1583,69823015329840),(1585,7859209291242790887558),(1587,2576175538225186111841110199746604),(1589,572013780746444808),(1590,9445881521098660233422),(1591,139654017433791),(1593,69823657410009289765077124),(1594,1720444885033402462),(1595,7564011834922329342097),(1596,3022856),(1597,7674638264415596716172),(1598,64382089111547529435299997),(1599,6493974569610130817159),(1600,68916630877785510250807453),(1601,9150657044278133719206),(1602,9261301474976778084557),(1605,2293767),(1606,1531292598487629853),(1607,1603350193599430733),(1608,130307430326404),(1609,99143944944950097314693188),(1610,170431214927919),(1611,170431214927879),(1612,6287809451552326234636451158573060),(1613,13209345994085242626116),(1614,9408915964910768808070),(1615,623993417214851902772849442952),(1616,881501563282706316697627066372),(1617,26642366473),(1619,9224371949235441213587),(1620,131407076188294),(1622,140204712845502),(1623,4612176960270029504558),(1624,139104932790456),(1626,140204444418232),(1627,4021845121114304888878),(1628,6494042131851214160008),(1629,77078245408419437501218966),(1631,14021128846212858413109),(1632,1603411766250586180),(1634,69521204589670402033369222),(1635,196819494387791),(1636,1720444883556876350),(1637,120410819035284),(1638,1044962115666780247),(1639,1121526065091354820),(1640,972895731307823254),(1641,188023401332823),(1642,1153058409308528824),(1644,7768410484947010900460645147361286),(1645,1603350193733673028),(1646,8276169015705756936495347660415054),(1647,14430150804),(1648,391859900986572820),(1649,837764099563708551),(1650,22012280849),(1651,765085332285319247030309584940),(1652,572025880273862718),(1653,1531276106215890964),(1654,563017580701925422),(1655,8120582182),(1656,227055460081702),(1658,1126026915805282482),(1659,169328817643540),(1660,118761551708293),(1662,69827377668125),(1663,544986138151632964),(1664,8120606749),(1666,9445881505701604622486),(1668,1387141674135879699),(1669,122060287901841),(1672,9298226465228086026388),(1673,140754603065534),(1674,227054990278726),(1675,963856087936049173),(1676,107607015996085506029576196),(1677,69822545502228),(1678,1819630179841818684),(1680,70126147164347284642439316),(1681,1396277519539568659),(1683,122060220833990),(1685,139654017310906),(1686,4161241138),(1687,140752186900637),(1689,210015244730478),(1691,71939646596776401702633522),(1692,34088082022438),(1693,140204444549336),(1694,8707894651364148945029),(1695,999917878962176135),(1699,1040453574143393927),(1700,9187523510829668032647),(1702,4058770140507771895876),(1703,391858252256149512),(1704,140752388292765),(1705,20804788274),(1706,20804788277),(1707,140751985573983),(1708,2293777),(1709,238052790648870),(1710,197370860421158),(1712,4026867720),(1714,1130525566757953671),(1715,9371990951566763212966),(1716,140754602819744),(1717,1819512527667970077),(1718,188023401275411),(1719,623991905946996022875291648157),(1720,986374640124436622),(1723,633901773121796015282944852148),(1724,9445872495206566863053),(1725,99516339626118),(1726,1153061706836607121),(1727,24696963089),(1728,138554371571901),(1729,1139528367697362984),(1731,2695489),(1732,202317522141225),(1733,1711436585126035509),(1734,932341889620869256),(1735,1220729),(1736,69521425955105635693084806),(1737,126033652911562739270451205),(1740,17114833132),(1741,1531276106215891012),(1742,140751448309855),(1743,71335183677961896652873934),(1745,8389115957),(1747,1612349146651205719),(1748,981901280825409620),(1749,4649056940368151035980),(1751,9334836216703174738065),(1752,886464203846024866999950450725),(1753,9371513495230343659596),(1755,140754200363221),(1756,71335183677961894102401192),(1757,14021002745424701399110),(1758,68725315903541),(1759,140204712812706),(1761,1139547059529613432),(1762,9372081034555299676359),(1763,572025879065829463),(1764,15385147558008279416877),(1765,16040902799),(1766,1697904893777846279),(1767,188023401275474),(1769,140751985565856),(1770,1603336999258464292),(1771,1603336999258398788),(1772,195719848419405),(1774,125358352932996),(1776,68727597416477),(1777,140204444410040),(1778,950360688592978068),(1779,1148555359436914863),(1781,1148557009912447198),(1782,139104932921557),(1783,136903627808789),(1784,1148536116573946006),(1785,14430150852),(1786,507921),(1787,1711436586065559597),(1788,127008090284179),(1789,1720444884026613847),(1790,999883789739106446),(1791,1720444884764966974),(1792,314468810017979606455237853228),(1793,119860794368133),(1794,77380587431177754084917405),(1795,124808865546388),(1796,544994935318478933),(1798,30829305680793252013326340),(1799,1571814550109012044),(1800,32038674249289996760563716),(1801,382840057213919282),(1802,6247229771624791122842045827399686),(1803,14093884489945752133694),(1804,139104932782264),(1805,1387141674538803220),(1807,196819762864198),(1809,1860157077789138982),(1810,66527836299302),(1811,520014602449234964372709370695047522500652),(1812,116558701961237),(1813,32039965719555534293139484),(1814,549710667369995814319500083332),(1815,6247229764068414440926157362839558),(1816,1697926886695206991),(1817,103915929854108),(1819,959382182505652357),(1820,69827377815593),(1822,927853683961716870),(1823,1071984270166999079),(1825,10920927384338698674184),(1826,1071984270166999175),(1827,8449455563656137965702),(1828,1720444885033345086),(1830,136903627808930),(1833,1612349146651090995),(1834,170436315299878),(1835,1333122117772058632),(1836,8523817013),(1838,8560329651542263783486),(1839,116561924366485),(1841,1612358492499927091),(1842,815249400095998013),(1843,8523817008),(1845,4464571480832016187412),(1846,1477236208819552297),(1847,1711436585126060123),(1848,1531279404482338836),(1849,207263780880446),(1850,1711436585125773371),(1852,1121515618052923526),(1853,27717001269),(1854,1860056472005304382),(1855,102762089250996398223433765),(1856,9298226469626132537492),(1857,309517049787042102961060036652),(1858,10773132750418941878293),(1861,11438305440068817715206),(1862,1319612968828518444),(1863,1711436585126027349),(1864,68727597342768),(1865,1531384958538129417),(1866,162730942472228),(1867,62870046285209169761992837),(1868,102762421355449467036540948),(1869,66527366406226),(1870,32038674240281149647765508),(1871,1121524415823552692),(1872,11275468849),(1873,140204712902818),(1874,1387177408666705956),(1875,18791178269),(1877,4161085478),(1878,6912720937),(1879,3910984488494408310790),(1880,13209264942486425100350),(1881,7674566190327542120583),(1882,69827377815605),(1883,1878056575655444533),(1885,1531292599561445461),(1887,153937332297736),(1889,210015244632123),(1890,21475876905),(1891,8523817001),(1893,1657394487230062640),(1895,93695661991115305863421973),(1897,175926021685289),(1898,1711436585125765173),(1899,70126220964851420994281604),(1901,4026695697),(1902,1711436584253612092),(1903,208915598762037),(1904,8120508436),(1905,1396176914292990014),(1906,8121016407),(1907,202317387923473),(1908,180877045629008),(1910,1333091880732368901),(1911,227056332455986),(1914,7305658333200229924999),(1915,111232096363470263503101960),(1916,1139536064413335652),(1917,13429788191944442880044),(1918,14610384314611744284750),(1919,1711436585126035507),(1920,6896326306411165735022234807009300),(1923,180326282944580),(1924,1477219162093846533),(1927,14463643525751222108166),(1928,222108462866476),(1929,140752388317400),(1930,32040039506528530462138412),(1931,195720251220053),(1932,837764099563724943),(1933,76473782489586229948162196),(1934,77078356079854138502127764),(1936,1580821747216007212),(1937,1035947774888738918),(1938,463926293131092053),(1940,192422991355981),(1941,1914099667869425712),(1942,981897982156013608),(1944,59243416400319521383055493),(1945,122115085071162836116783148),(1946,1387176309222187044),(1947,13134568224772871036973),(1949,299613528328916795408928260100),(1952,188022327492615),(1953,1603338098971279396),(1955,140752388227229),(1957,1022615853111018776673693253695),(1958,14315123785353289572356),(1959,170979897286676),(1960,169330495365149),(1961,3547156),(1962,1031444175731146949),(1963,1387164214124494893),(1964,14315123807345938309124),(1966,1135026966891733116),(1967,8120680495),(1968,991279),(1969,76470978332271153312407700),(1970,9334867740801054703756),(1971,572024230268166182),(1972,1720444884831682607),(1973,1000371018179327176932072439861),(1974,1148536666665402503),(1976,309517049787042102958375354372),(1977,1022570512304749686260184293420),(1978,851246853583683604),(1979,93098061459272188368846852),(1981,29059178549),(1982,1116978477548609557),(1983,1121523315305259177),(1984,1121522215793655977),(1985,1144000075715485717),(1988,9445705861466839720020),(1989,139105000169660),(1991,544994935452770372),(1992,77380661294731738014671008),(1993,136349106503689),(1995,9335020874733257367686),(1997,1117012568382251128),(1998,1139532766214004893),(1999,32038784929746192680665092),(2000,841831266753547104911782150164),(2001,4026966036),(2003,72241878051680067519840389),(2004,8191061516341776359566),(2005,140204712951968),(2011,572025878931275826),(2013,8523317298),(2014,3407880),(2016,169333179719709),(2019,6912925737),(2022,140202431127709),(2023,810733704968315012),(2024,1130528865292820684),(2030,1787944996394024964),(2032,222122824515644),(2033,1612345298226176079),(2034,1441305819500363805),(2035,99143871148965503710101574),(2038,13208364209366274596947),(2039,13134568224772870938629),(2040,1044961022799651021),(2042,11807177273346980290566),(2043,572023680042459206),(2044,69277353566295),(2045,1950234567625785373),(2046,66527567396893),(2048,21475328017),(2051,1603340847884836949),(2052,92368641400852),(2055,9335034403677772824780),(2056,1035947775090065607),(2059,9408884439714182652111),(2060,2293765),(2061,314474552821487180410968842286),(2062,224871670333446),(2064,65289853518030711005921414),(2065,118211795656861),(2067,67103352950414751847989380),(2068,9335020855490260271167),(2069,572025878931275824),(2070,4686036001304657494057),(2071,34088887427092),(2079,999917878290653329),(2080,1540282205959020614),(2082,812186593374775202268337193009),(2083,32947139713126520442175516),(2084,140204713033943),(2085,999917878290677905),(2088,126457864577158),(2095,140202162692246)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752834 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x374c265837b0355 0x1e640ae81b10c4e 0x1cf41b98b970f6a 0x242c0e087ff1b06) (w 0x14840fb87fd1002 0x6ae0008f7f004a 0x1edc2b4901b1885 0x150c09384c907d6)) (q (w 0x22dc24585cd07fe 0xd0c7d387ea8363 0xcec0d841c189b2 0x40fc0ab81c11002) (w 0x37d424587b50f32 0xc462088b7130a 0x1ffc39e88051a76 0x1eea0d8cd830ffa))) (q (q (w 0x704245879f207e 0x8e445b8069102e 0x3dfc0d88835061e 0xc401282ed0176) (w 0x7de0d580011a76 0xd2c2af878d1a65 0x97c05d85cd0686 0x89c19a8e008473)) (q (w 0xb640d0823910aa 0x48403c8d3905ce 0xc3c7bf81b104be 0x2ec45b848d0df6) (w 0xc40fb802505da 0x1e60d580011a76 0x6c403c823906dd 0xc41768f7f004a)))) (q (q (q (w 0x1e60d580011a76 0x6c60cb834d0e89 0x33d430a8dc514e5 0x3c4716827d0826) (w 0x170c005894b0362 0x13646a48f7f0bde 0x17940fe8a7283ef 0x9f41ca8cf51b8a)) (q (w 0x1ddc26c80f10fd6 0xe5440e855c83fb 0x7f40cb81b109f2 0x17bc6a481f7088a) (w 0x3dfc26c8d3b0eee 0x17341db80de8363 0x37e7bf80190062 0x38f4099807f07f5))) (q (q (w 0xa5c01f4133800e 0xed41dc80770272 0x5642648133207e 0x17bc25080df1af6) (w 0x6c42e48f7f1a76 0x12848134077800e 0x2c6fc80f700ee 0x401281ab00f2)) (q (w 0x1a6403b8b3481bf 0x37c7bf800b0bde 0x1e400081ab004a 0x960d585c30c52) (w 0x1dea03bc3d111c1 0x1dda03cc52109b2 0xa4467a889f1b8a 0xe5420b8079032a))))) (q (q (q (q (w 0x2dbc00784870382 0x37e29084d90566 0x26742a982970c01 0x15dc2ed900e8357) (w 0x1d1414b8a0b0bfa 0x37c3f381ab06a6 0x121c26c8b6f000e 0x3aaa06fc2b30a42)) (q (w 0x67c6c181cf061e 0x37c1a184d90a32 0x148415980250b7e 0xd5c1a140df8002) (w 0x131425c83b30eee 0x37c66a8bf90c52 0x115429080250002 0x2f8470840df804a))) (q (q (w 0x30041288b7b180e 0xc3c35f86ad0cc6 0x6c6292893a8357 0x1f7a0e0c4550049) (w 0x1c4a0e7c33b07fe 0x3aec738843d1e82 0x196447987db112e 0x3dc20fbc3ff0cb6)) (q (w 0xda44f041fd8192 0xd841ad83ff1ce2 0x3a2c2cd8ca08473 0xe843378677039e) (w 0xd8419d850101aa 0x1be439786fd0d5a 0x73e0fb80fd0472 0x20846a7820f0a99)))) (q (q (q (w 0x1b5c4f888891452 0x39c406a833b0e0a 0xffc21e870111e6 0x5c473241cf839e) (w 0x13a45da826f0186 0x222445286e31ce2 0x14c419d83ff11e6 0x16220fbc5350a6e)) (q (w 0x57431384cd07d6 0x34cc3d3848b0062 0x1d4c3c58d591102 0x1f0c0fb865b0e02) (w 0x73c29885370a66 0x179c000833b06e6 0x28a41698ace839f 0xcec444882112ea))) (q (q (w 0x11dc23882cb03ef 0xc42a185cd07b2 0x1ffc29282b317f2 0x73c42481790676) (w 0x6c43ff41cf8002 0x64314806102f2 0x14e20d8c001039e 0xabc1558f411ed2)) (q (w 0x1a94380878b0552 0x73e18785cd0d6e 0x2b1c3c880c31559 0x9dc34882291ed2) (w 0x1a4c1c786df0dc6 0x73c45289f5139e 0x261437d848d0f7e 0xc42e6830f116e)))))) (q (q (q (q (q (w 0x6f429282b317f2 0x1cf442a80010a02 0xa4a107c3ff00c2 0x17341878305139e) (w 0x8e612f80610e7a 0x3d3c37186790db9 0x34e440c81a500fa 0x112451c407d87fe)) (q (w 0xc34184868b0cda 0x215428089cf00fa 0x23cc452806f07fe 0x1f612f80610e7a) (w 0x28240618ab100ad 0x379c7a783070c16 0x1f42e58b4b0c3a 0x8e40188627094e))) (q (q (w 0x97c113833d02b2 0x200442a87e10002 0x25cc3df88a5041e 0x2114030873d11e6) (w 0x83c400806f1f7a 0x70406f81b1108a 0x4037826880af 0x1f641b88351076)) (q (w 0x229433889cf0301 0x323c27181cf071e 0x150c2e6859b0b3a 0x22242cd85430792) (w 0x34da0d8c59d039e 0x208c2af8dd909a6 0x2cb44ca8d331c4e 0x1d5c3c98bb9139e)))) (q (q (q (w 0x1aa43568889114a 0x12340d882ab0d4a 0xc3c45b8543091e 0x18a401880190b9a) (w 0x1494159893b17f2 0x20d441b807d0ffa 0x37c0e080571076 0x3f9202bc0010a02)) (q (w 0x15a03ec6b70cb6 0x32012c02508ae 0x152c77f400d8026 0xc2009c2ab1032) (w 0xae476182050aea 0x355401240578abe 0x6c61708af681bf 0x115c41a833b03f5))) (q (q (w 0xa0425a88450c52 0x37e06f86a5004a 0x1f7406f8bcd0061 0x37e0128281096a) (w 0x23544c18553030d 0x9fa0e0c6290fba 0x33d412382c3058e 0x403c2ed84690bfa)) (q (w 0x136425d816d07ca 0x37c0e086290a42 0x5b60128281096a 0x39140288c6f02a9) (w 0x2fc1238e7900aa 0x148426c900f0bb6 0xa0425a80df0382 0x29aa028c16d004a))))) (q (q (q (q (w 0x29aa05fc3e11c7e 0x227405f8aaf033e 0x17f416988930d2e 0x12d441a852109b2) (w 0xad205fc0250502 0x8142bb85190366 0x1f7402880bf0bba 0x13643148a2f19aa)) (q (w 0xa0425a80df0a42 0x1e2c57a4051804a 0xccc1698b5d061e 0x333c30085f9039a) (w 0x1442a980791b72 0x136451781c10062 0x12d441a80d70a42 0x18a466a80250502))) (q (q (w 0x14622a845701be 0x19c5428a151761 0x3a7c2e340bf81a6 0x14401282810b86) (w 0x37e18781b080a3 0x2e82028c62900a1 0x920b6c4a10016 0x1e1447e41c1951e)) (q (w 0xa2434e86a10e5e 0x7443dd41cd85c6 0x73e01287bf02da 0x20da0fdc30f1375) (w 0xb8c18781fb0172 0x9402880190b9a 0x1e7c3ab880e8173 0xc8c70986bb106e)))) (q (q (q (w 0xcb41ce830705c6 0x2e40188627093e 0x73c22a802504e2 0x2e60b680510032) (w 0x14401282810ca9 0x117a0e7c52109b2 0xb8c449869f0cc2 0x35246fc80f0841f)) (q (w 0x89e290845509b2 0x17c40cf8d5b0f09 0x13e40198541193e 0x89c0c8874500f2) (w 0x94028827105c6 0x24d401885cd09b2 0x115454d82b50a42 0x9414080190172))) (q (q (w 0x9205cc1c100a2 0x14405c884f041e 0x129c0c58d04841f 0x292c07980b10c4e) (w 0x7ec0e788310062 0x2c143d0815d0502 0xb8c449869f0cc2 0x9406b8051109e)) (q (w 0x1ffc29081c10f7a 0x2e441a84d9041e 0x73c0e88844839f 0x2e44278025106a) (w 0xc3c62141cf80a2 0x149469d80310b9a 0xb8c39585430ffe 0x213c0e78457004a))))))) (q (q (q (q (q (q (w 0x3362107c0b900a2 0x157c62d860d018e 0x39140de85cd061e 0x1c7415a80310082) (w 0x14843fa8a9b1a76 0x2e6c107884509b2 0xa0417181cf08ae 0x213c0e087bd04e2)) (q (w 0x2e601280510172 0x7062f888e919ed 0x2a4432c804712b1 0x3cca0e7c05f0202) (w 0x22943ab87b31daa 0x150c35286a91256 0x89e1718024841f 0x198c1568c8b1c19))) (q (q (w 0x7043c280c70d5a 0x14dc0f78227176a 0x9402882710a02 0x83c1be8c2683df) (w 0x18e43398e8b0d4a 0x40407e805f127a 0x8e613880bf0a86 0xcdc2ca85cf1ee5)) (q (w 0x229461387b3153a 0x150c32d86591256 0x3f40638238848f 0xab211cc765048e) (w 0x3f432c889d0a5e 0x9c400180c71142 0x37641f6822c8007 0xd847a081cf0dd6)))) (q (q (q (w 0x34641188e6f1c1a 0x227444b88c1055a 0x196c32c8889114a 0x1d9413880bf0a86) (w 0x83c4448aee839f 0x18e43398e8b0d4a 0x3f402f8287127a 0xb6c00181cf0202)) (q (w 0x1d940f7823905d6 0x2e41388501017e 0x17aa001c543004a 0x2fe012828108ae) (w 0x2fc3fe80d71079 0x9c440084d90a42 0x194a0e7c0b9004a 0x231c67b805705d6))) (q (q (w 0x3f432d86591256 0x3a2c5a08673127a 0x2f6428c80411252 0x2304156819f0462) (w 0x10d401282710a02 0x15e26c85250172 0x5c403c855d09f1 0x89c7178991040e)) (q (w 0x40407e805f018e 0x1a94355892b0cc2 0x2c028827100ae 0x9400181cf0a4a) (w 0x34c0e0405789b2 0x14c429b81ef044e 0x3eec0184079804a 0x35c41b84571a76))))) (q (q (q (q (w 0x149401282711f46 0x73c03c805705c6 0x18da018c003004a 0x57c4128407020e) (w 0x3b3c33287e902ee 0x68444b868b0d1e 0x15e138889d055a 0x3bbc1ff80bf1075)) (q (w 0x2e4012827110aa 0x1b7c44c848080f3 0x31c31986390e1a 0x3e8c0bb85f30a92) (w 0x3a942e888911daa 0x2e9c03c805705b6 0x229444e88cf0efa 0x40432d86591256))) (q (q (w 0xc01881bd00de 0x9405c82710a02 0x963438f588007 0x132c6e98499002d) (w 0xc00c403186f6 0x2bfc2f8400380a2 0xacc000405185d6 0x1e64648bb680af)) (q (w 0xf5205cc4a11089 0x2fe2c58591074e 0x3c4a083c5cd138d 0x18a46a8415f8c52) (w 0x9c418789b8839f 0x83e69d880c83df 0x1ffa113c3090cad 0x8b624584a10d1a)))) (q (q (q (w 0x24c10d83c11e59 0x55c0528241015a 0x122c25382f48473 0x1e4c39f853e848f) (w 0xc24c80b284a3 0xd140bf828c8167 0x6b40d7857084d3 0x3d607a86ec84ff)) (q (w 0x3fb471285030c0d 0x25242b08a511fee 0xc543884289918e 0x33a476187a9091e) (w 0x22942e68dfb18ea 0x16d43b388c70ed2 0x166474c8a1e851b 0x23cc3b986a10b36))) (q (q (w 0x138a148c0d70ed2 0x4142149c54715e6 0x20c54680a3009a 0x32c3ff42978042) (w 0x32c5b242b38ffa 0x9fc7418ae0856b 0x1924155856304ee 0x1ab43a181ad0552)) (q (w 0xd7c1ff843d0e12 0x4140578ca28573 0x9fc345815101fe 0x135c30f89cf1b96) (w 0x31041538627094e 0x1cec15c83070612 0x6b4384870502ba 0x1d0c3cc843d0f6a)))))) (q (q (q (q (q (w 0xd7c6ac83ff12e6 0xc22b88030ffa 0x1bcc3b385b51012 0x201435a87790cb2) (w 0x348c6518bea815f 0x1d5c284868b0cea 0x16c43b4876f114a 0x201428080031012)) (q (w 0xc2444b889d0ffe 0x202207fc30d061e 0x1ff422b8339181a 0x41644b8dcf07fe) (w 0xc3c3ff80ff1006 0x13ac65f818081ff 0x1dcc31e8766854f 0x408c00042b9861e))) (q (q (w 0x3ae07580008587 0xb1e2f3899305c6 0x48e0aa812302a5 0x5561cd84a908d5) (w 0x28a13ec27d0001 0x38f210cc1510432 0x53c0a9903f0116 0x59431542cb91be)) (q (w 0xbd640480cb0ffa 0x8b440180031905 0x237c253880d0496 0x124025804d0246) (w 0x12e045815b1d66 0xbd4796861707d1 0x115c21487ff0782 0x1246b8804d17ea)))) (q (q (q (w 0x51426684c91d66 0x1f3c02582c90436 0x48e0ad808b0152 0x37c42d582b70539) (w 0xbfa116c4590636 0x48c079822d0c4e 0x8fc16684c9099a 0x3c086804b028a)) (q (w 0x124054804d000e 0x4dc045815b1d66 0x2f142c7400f82b6 0x59441d404b8ad2) (w 0x82479a412390da 0xb7c34083291506 0x8263148458828b 0x8b2125cb731a5e))) (q (q (w 0x1c4026823f059a 0x4340a08eb30152 0x3d9409b8d7b0286 0x2140ad800105fa) (w 0xc1c46041418c52 0x20fc2da87730d5a 0xf9c1f441438c52 0x3e5c1b680f70af6)) (q (w 0x5046d4809308b2 0x130425c81430002 0x5060ad86250c52 0x133404580f702a6) (w 0x12845b98c3d1f2e 0xfe4560414382b6 0x20e40018458845b 0x8fe41a848b0d1a))))) (q (q (q (q (w 0x8b411f82090999 0xbf4487884302b6 0x92a0a1c0010286 0x40a18c130982) (w 0x9766bd825c8287 0x129c11fc23f1085 0x8260ad8209099a 0x56c10484a10c25)) (q (w 0x128411f42098116 0x92c0a084cd094e 0x19220a0c15b0412 0x17442188391612) (w 0x20d41fe8dbf060e 0x43c5b9894d02a2 0x22c0a084b7045a 0x50c140815b0fb2))) (q (q (w 0xbc04882188283 0x3e2c03f813305ee 0xf4c653883f01e2 0x12dc1168e3d0bb6) (w 0x1f641fc84c107ee 0x210a0a0c14102b6 0x18a441f86251cb2 0x50c0a0815b099a)) (q (w 0x17434688388283 0x129c2508843106a 0x50c14081410916 0x3acc02d8be68283) (w 0xbf47b2825d0186 0x20fc346883900ba 0x20d452680850c52 0x1284421822d002e)))) (q (q (q (w 0x2e2c24584a70936 0x20e20a1c15b0282 0x14c637851f0d46 0x22c6b8815100aa) (w 0x2e2c00082fd04ba 0x18a441f86251086 0x169c5b988350996 0x1324116810f129a)) (q (w 0x5460a1815b0282 0xa0402e8e9b1071 0x253441a83fd02a2 0x18a40878b73107e) (w 0x50c26484cb045a 0x2aaa02ec15b0282 0x5062db8767118e 0x50e1d583f10709))) (q (q (w 0x54637e878513d1 0x2104c2f90001 0xa7400041898312 0x8fe15080008433) (w 0x20c9c1930001 0xa8c000424b853e 0xa76152800084bb 0x2079c28101e5)) (q (w 0x39400040e781ce 0xa6614c800081cb 0x2076c0ed0001 0x9ec000418d831a) (w 0xa7e179800084f7 0x20c7c18f0001 0x65c0004195832a 0x6661408198832f)))))))) (q (q (q (q (q (q (q (w 0x2150c2fd0001 0xa0405e42a39412 0xa9617d8000817b 0x2164cb0f0001) (w 0x2e5400042df9626 0xbd65bb800085e7 0x217ccbc70001 0x2fcc00042fb9776)) (q (w 0xc165e7800085fb 0x218dcc7d0001 0x2c9c000432d924e 0xd1647d80008687) (w 0x21a5cc630001 0xa0471943579c6e 0xdb65ea800086d3 0x21b9c28113c5))) (q (q (w 0xb44000437d95f6 0xeae48e800085a3 0x21d9cf1d0001 0x241400043b793fe) (w 0xf263f380008773 0x35da180c2810601 0x320400043d98502 0x104e810800087cb)) (q (w 0x5ba20bc2811f9d 0xfc000416f8502 0x106e69e8000807f 0x2195c32b0001) (w 0x3b5c00044299a42 0x10be6bd80008857 0x2077c28101dd 0xa0468844459c8e)))) (q (q (q (w 0x11a67b280008893 0x2235cc550001 0xf8c00044879bca 0xefe1df800087c7) (w 0x2140c2810589 0x1d2c00040e181c2 0x12664a18000858b 0x2008c0110001)) (q (w 0x7dc000449b89ea 0x266c46d8b3a8003 0xc41c41f7861e 0x1dc43f44b5907e) (w 0xa3a25bc5cd0c1a 0x1a843b480dd1b26 0x2bb41c144bb8ee6 0x5cc14744d78392))) (q (q (w 0x6b412a891289d3 0x98c1fa895089eb 0x293426387a10916 0x289441a845716a6) (w 0x158426e81b10f7a 0x142675a884f061e 0x2a9406182d303dd 0x148675a884f117e)) (q (w 0x158429080391099 0x6b43474521908a 0x2b6423284930dd2 0x331c6998ec31992) (w 0x1a844a488c70eae 0x59c3b987670ede 0x9c4424884d0b6e 0x3c02292c30f0ac2))))) (q (q (q (q (w 0x1a7c4a48939198e 0x17f416988930d2e 0x172c2c985950ba6 0x259c1c2452f81ae) (w 0x14e600f84250842 0x27f45078e151932 0x1a84479898116f6 0x1e340d381af0d5a)) (q (w 0x22a44cf87930f16 0x1ef448182290a5e 0x20d406b81b11a36 0x212428488450a42) (w 0xc3c2b082710fba 0x1d9a0d8ceb5109e 0x16dc0b3850304c2 0x59e187884d0a4a))) (q (q (w 0x213c0b386290361 0x18442341679d6a 0x2f5c48d41b1896a 0x150c4528e8f1d06) (w 0xa8c55882d08a43 0x9ec14f825c8a4b 0x11442058aa8853f 0x14fe16f84fa8a5f)) (q (w 0x10b40588d3f204d 0x417c24f840b173e 0xb6434240b188a2 0x126449282a28a9b) (w 0x3a7449886388933 0xbac0be819c8ae3 0x2fbc55b84228aff 0x24ac452851c8847)))) (q (q (q (w 0xe62b080388a3b 0x219c429854318b1 0xc8a2dec86510c6 0x240421f45bf8912) (w 0x1824463889719e2 0x171e2da87671cba 0x12343048bed1045 0x150c0a082bb8576)) (q (w 0x171c29188371772 0x179c41d85690ace 0x229444487730d5a 0x1ff20a0c5b50ed2) (w 0x20ec14681411712 0x1d9c2e682891072 0x2e4a0a0c8350b6a 0x27bc42142898b36))) (q (q (w 0x3cda146c307061e 0x20ec42b45c7841a 0x1abc38b84928bbb 0x231c3af860f08c6) (w 0x178e030873c88c7 0x11c420183ed1831 0x1094210838106fe 0x17ae24f8f908bcb)) (q (w 0x124634487150921 0x113a2f7c14b0f8d 0x25ea225c44b0972 0xbea25cc92b11e6) (w 0xa840758f1b0b46 0x34b42cb8c2a8be7 0xc3c21b45f9861e 0x15b6470856c886f)))))) (q (q (q (q (q (w 0x167a303cbdb10a1 0xfc446388a9182e 0x1ca412a825b07da 0xcec80386e51a9a) (w 0x39222cfc56109aa 0x357440d407980f2 0x206a304c99f0b2e 0x1584354899f0e76)) (q (w 0x3d9a309c30f135e 0x89c7a64615834e 0x185e4c38ae4844f 0x36207840d0019) (w 0x10362768d8105f1 0xc3c6998ee31ce5 0x1d9c46387730d5a 0x13b615a85cd0b6a))) (q (q (w 0x18de3cc83eb1a15 0x11442058d8f0859 0x19560ad8b8a8c7b 0xb1c21983331621) (w 0x274c3b986bf2002 0x1e6415a85b30ee2 0x195e31e87ff0caa 0x10b2332c4a70991)) (q (w 0x296421983b5001a 0x16cc3b986630cae 0xb1c67b80ea801b 0x16cc3b986a10186) (w 0x195e31e87ff056a 0x57426884a70c55 0xccc588879917fe 0x5942d786570866)))) (q (q (q (w 0x1ffc2d9877113a6 0x2032268c00d0c7a 0x300c5348d1d094e 0x342c402848b1312) (w 0x1ed44c981c70f32 0x198c44b800d09a2 0x16cc3b987670d7e 0x18f43ff82b502ca)) (q (w 0xc8c07f8766801b 0x342da87730d7e 0x134631e87ff056a 0x18f43ff81651326) (w 0x8a40e282ae8caf 0x1bb410280411882 0xbe401a821f021a 0xb8c09c8135150e))) (q (q (w 0x201416982d9058e 0x13b44e781690f9e 0x1afc2d7880d0b9a 0x231c3b488a50d5a) (w 0x1dcc32b81590ece 0x18f43ff82b50b6a 0xabc02081c4826b 0x1bb4114810501fe)) (q (w 0x65c0ca8a8705a2 0xb8c17382f907ca 0x134416982d9058e 0x195c0ac81350c06) (w 0x1d9c2d787cf100a 0x342da87730d5a 0x3631e87ff056a 0x972022c0450c75))))) (q (q (q (q (w 0x1f3c72640ff832a 0x1ee2082c00d1012 0x1e144e841358e6e 0xad62e686a119ce) (w 0x1e3435687391d61 0x1ffc6208d330f26 0x15842e68603020a 0x3440480031006)) (q (w 0x1ac6c38382858f 0xfac3cc81c706be 0x200c26584c702b6 0x189c08287ff0006) (w 0x203415e87b508ae 0x71e0068809058e 0x17d41ed8deb1019 0x35e475087991e5a))) (q (q (w 0x57c26584c702b6 0x200c0e380190c52 0x115c08287ff0006 0x200a0afc00d1012) (w 0x344048003048e 0x360af81050ffe 0x180c2b08c410c21 0x162c1098320820b)) (q (w 0x20141ef415f84b6 0x29840d6815f0f1a 0x1e3c3ab86031882 0x4143c986bf0ac2) (w 0x189424f8982838f 0x343e78d83048f 0x31b46428f2c858f 0x115408484c7112a)))) (q (q (q (w 0x28b45f442f9893e 0x133459187b502ba 0x1da4452852b1fe2 0x31b42d985a10b96) (w 0x343fe82c71016 0xe4417c8809093e 0x264c3b681c287cb 0x14041f244cb8f6a)) (q (w 0x3426587fc87cb 0x1e5c3cc44cb9016 0xfac44a83f70986 0x132c261c49f1e8e) (w 0x20241f281091e5a 0xf96163850105f2 0x1e6426483eb0f2d 0x8c04e44d1a07e))) (q (q (w 0x402451683f50ed6 0x1e642d987730c9a 0x20240ac84d08047 0x13461fa8796813b) (w 0xb8c09c800f085d 0x16c5f444ed85a6 0x1afc194824f015a 0x1e6404284ed0ee6)) (q (w 0x27426284c109a2 0x202c2d984cb093e 0xb1c1f286271012 0x30a204ec1c7101a) (w 0x86c19084f9060e 0x9046e5824f042e 0x10322fac0a5015a 0xbc27d84ff0892))))))) (q (q (q (q (q (q (w 0x103603a8a1b0066 0x1343f585a70895 0x13620680070092 0x157c4a282cd0885) (w 0xd6401085070156 0x3dc07a42cd8a02 0x169c26982cd0896 0x5844c584ff0b42)) (q (w 0x1342fa803700fe 0x252424f84c90a56 0x40043cc815d0ece 0x16cc3b986bf0996) (w 0xf943138809001a 0x3cb207ac501058e 0x55626083f702aa 0x1afc800879901ea))) (q (q (w 0x202428085b30ee6 0x1bb207ac3e50c4e 0x112c07b82b70756 0x16842d384d3059a) (w 0x1fc0b0898b09fe 0x16cc3b38949006e 0x5540ae8809001a 0xb3631385010a56)) (q (w 0x85c10d8e5f09fd 0xb3405682410272 0x554264852b009a 0x34265849f02ba) (w 0x14041f286271012 0x202c07a82e305a6 0x1594328404d858e 0x20140118d7f0c96)))) (q (q (q (w 0x3a842d9876f0eae 0xb6402680238f32 0x202440580f505ce 0x13616383e50c4e) (w 0x2760e3880d013a 0x1e6207ac0d71609 0x5646ac80af0062 0x198c4798c8d0f6a)) (q (w 0x10e43848701112e 0x32c404862706be 0x202c04e87ff07fe 0x1ff40e3880d058e) (w 0x177c5b8409d801a 0xc40482b302ab 0xfe43cc41c7801a 0x3cb40ac84cd09a2))) (q (q (w 0xacc24f81c70986 0x71e00680031012 0x198c1998a130471 0xc40485b10ee6) (w 0x85e1fc8085072a 0x150407b841b0dd9 0xff41ac85f10896 0x85c21085e50b2a)) (q (w 0xc0c3b889d309b2 0x1da445281c711e6 0x13b415982f50b62 0x13443cc808507f2) (w 0x201400687fd02b2 0xb1c40580031012 0x11ac2738152842f 0x379c18c80910482))))) (q (q (q (q (w 0x85c061852503e6 0x127c3e7808507f2 0x13443cc82b70566 0xb1c265800d02b2) (w 0x306a10bc0031012 0x3cb404d857907ee 0x127c3e782c50a4a 0x494007409b82b2)) (q (w 0x2d7c6fe80110982 0x39c07b83710116 0x1f3c10b809b085e 0x71c159849f09b2) (w 0x340ac84d10f32 0xc40482c70996 0x3c1718722801f 0x343fe80031012))) (q (q (w 0x2f9a007c2c71016 0x22d43b3409b9946 0xc404880d0b62 0x200c00781c79006) (w 0x39c09c409d813a 0x3c406421780fe 0x8e61f68588801f 0x1afc40488050415)) (q (w 0xc40485b90ee6 0x29a40fb400f801e 0x9063658c9283ef 0x163c2c4820d0ca5) (w 0x238424983f10e2a 0x1d5c2b08435100a 0x310215bc5b10ede 0x274232860d0c06)))) (q (q (q (w 0x20242d88767118e 0xb1600788030ac2 0x200c404809d056e 0x134c5d542b7801e) (w 0x3c1c5f283ed0666 0x25244e98757056e 0x16c43b387710ede 0x158404e88090a56)) (q (w 0xdd215bc00f1006 0x1154166cabb073e 0x180c620826086eb 0x1e640ad904a8757) (w 0x3cb41d587511afe 0x122c1e183cb06ea 0xeae22a88030ac2 0x116c264895b0d65))) (q (q (w 0x10d4245849302b6 0x1e6410686530e2a 0x20146bf858f0b12 0x2ff42fe43e588aa) (w 0x183440585cb0c52 0x1d7435f85611c92 0x180c6208751118e 0x35fc31b83e487fb)) (q (w 0xadc22a83ab07fa 0x200c2b0809d0916 0x264c19142b7801e 0x1324263815d0c52) (w 0xfdc1ba8f2c8757 0x35fc3cc83ab07f2 0x1d5c2d8880908aa 0x1e343c786bf127e)))))) (q (q (q (q (q (w 0x200c2b08c170f26 0x206a1d5c48b0616 0x25242b0804b0456 0x1dbc3ab8767118e) (w 0xfc416288e08097 0x20242d8804b078e 0xadc4018435100a 0x12e04e800f0756)) (q (w 0x9546bf86370b1d 0x122c025845507fa 0xeac15b88030ac2 0x4042025c09d001e) (w 0x168c22384c7190a 0xf1c2958baa8457 0x134c3b787570b5e 0xf443b389490a0e))) (q (q (w 0x274c78383330796 0x200c04e85b10ee2 0x189c17c42b7801e 0xb16025880d001e) (w 0x8c026815d18ed 0x11946fb8bbf0996 0x33ac76e82d30186 0x23cc181849108ba)) (q (w 0x201421a82b7114a 0x2034163880b013a 0x20242d887690096 0x1ff40078803058a) (w 0x34159800f801a 0x1ff43b68a3e8047 0x2bc6a8404b801a 0xd7c025843d112e)))) (q (q (q (w 0x178c04e848b0c4e 0x200c3fe87ff07fe 0x3c01188090006 0x158439a404b801a) (w 0x8c40480031006 0x3c3ff804b101a 0x2dd46bf400f813a 0xc1cd83748047)) (q (w 0x1367a981508097 0x9fa04ec2e103dd 0x972057c89b177e 0x180c0e3415193ee) (w 0x33ac08f8420838f 0x38c4290411f884a 0x17344e78b2d132a 0x1d5c3b488a50a86))) (q (q (w 0x9c62841ef8ede 0x13ac2cc82910302 0x1da444488f309c2 0x41608281c6856f) (w 0x23cc4858c2d08ba 0x16e43b388c70ed2 0x343fe800f1002 0x32dc1888f5e838f)) (q (w 0x265474682b6858b 0x16e43b78757058a 0x145c1ac8706858b 0x138415b84d31d26) (w 0x274c3b4888911e6 0x1a2412042b78ee2 0x200c15b85450b02 0x3b0c18588a90abe))))) (q (q (q (q (w 0x10d440282c50baa 0x1dc44e98767118e 0x200400687fd0b72 0x153c2c84241801e) (w 0x1d5c2a3825b1c12 0x412162c5b90ede 0x71c16282411e0e 0x16bc296890b022e)) (q (w 0x1dc44e98767118e 0x3c40085b903de 0x416402800d0ffa 0x412465688ed0c01) (w 0x15042a1880b0c4a 0x203400788010f9e 0xa4427041c7820a 0x1da4444890b038e))) (q (q (w 0x200400687fd0b72 0x157c2d641ef801e 0x273c15382b70cd6 0x5741d9880b0606) (w 0x14b44028b110f32 0x1dc44e988a50b5e 0x414406876f0eae 0x30c2c990071006)) (q (w 0x13842cc8c51004e 0x242c0e384eb11e6 0x1ff42dc87691112 0x7bc0078801001a) (w 0x4162a1859e804f 0x24d4107880b1882 0x1ff4402845505da 0x14a44018801001a)))) (q (q (q (w 0x9c404800f0006 0x164c66085fe804f 0x84c45c41c78b96 0x23cc73f88f083df) (w 0xe141e28706841f 0x3246518efc8483 0x39c420e83811936 0x1c1447986d70e76)) (q (w 0x13541ff85e30e02 0x242c1af843d06be 0xc40183ff100a 0x343fe80cb1012) (w 0x3c40080270ffe 0xffc0688a48804f 0x1ff2153c5e308f6 0xade013800d0eda))) (q (q (w 0x1dfc396890b19b5 0xc40189930bee 0x11ec2a182b31012 0x200421a80610bc6) (w 0x1ed400687fd001e 0x150c21142b3804e 0xbb4405899308f6 0x242c29482b708aa)) (q (w 0x343fe800f1002 0xacc3ff80270f6a 0x15f2159c0031006 0x222406d82b781a2) (w 0x1dcc3b4866311e6 0x3c400890b0b72 0x9c3da800d0ffa 0x28ea006c2b31012))))))))) (q (q (q (q (q (q (q (q (w 0x334c426400f894a 0x30545fb8616804f 0xcec148817f041e 0x36e3b4888911e6) (w 0x83e3b180031e45 0x1a3a148cf1710a9 0x3abc19142b38ae2 0x1e7c02e87bb01fa)) (q (w 0xb3c35a86591ab2 0x210a162c0611076 0xb14183830f17b6 0xd7c3a18367035a) (w 0xc3c30342c580c2 0x1e1c6ea42c7860e 0x172c10c81711152 0x238c42885fd0b4a))) (q (q (w 0x13541628835058e 0x16bc02b8ad10362 0x15c5688ef90006 0x1045e88f9e858f) (w 0x30c4178a57185e 0xccc17e83bf06ae 0x138c27081710056 0x168c5bd82ab0b36)) (q (w 0xd143e388690bfa 0x2f1402f8eae85f3 0x3f408083231336 0x1ab433086b50f26) (w 0xd5e18786ab113a 0x3f46458bc91d5d 0x198c46383231336 0xc3c39987290d7e)))) (q (q (q (w 0x1f1c187835705f2 0x594434885910ee 0xbe62fe85cb068a 0x1ab43318b7b03ed) (w 0xc3c3b98ab90d7e 0x21443de83758b62 0x150417c8849109a 0xb1c300890f068a)) (q (w 0xeae2458d5085f3 0x243c0e381491212 0x20d419d82b70296 0x222447987730cc6) (w 0x16dc3b388c70ed2 0x24241168d568767 0x17f442185cb0bb6 0x1846ac879f121e))) (q (q (w 0x1d9c33188c70766 0x370c22c85b70ee6 0x6f416382f91df2 0x184091820a858f) (w 0x1afc31281490bce 0x18a46e185b10ee6 0x403c2ed855a8417 0x122c08f903f0186)) (q (w 0x71c30689090ace 0x1e840a5815b1716 0x179c22c82b1056e 0x1dcc33186bf061e) (w 0x231c3b4888911e6 0x21246e185b10ece 0x82c77c88350676 0x18940de8dc30292))))) (q (q (q (q (w 0x7da08fc2c70c52 0x56c2f987bd1572 0x198c5bd82b10f42 0xc3c3b986bf0d5a) (w 0x212442688510b62 0xaec302835683ef 0x123c2468cb719ba 0x22247fd870912ae)) (q (w 0x1a4403e87550f1a 0xb9416b825507be 0x82e18783231336 0x2dec66e9019125d) (w 0x39f432e8757055e 0x407444e88c7079e 0x1ad435c86bb11ba 0x1f1c10582bb861e))) (q (q (w 0x37d43d5815b0be6 0x21a442c8877061e 0x189408f81f702ca 0x47e0de82c70c52) (w 0x21dc18782bb0645 0x82a0fbc86910b2 0x52409186ef1282 0x7dc0b282c10b62)) (q (w 0x1842f386290c4a 0x2ae47b08ff48417 0x1dcc35f86630577 0x5942d881230dde) (w 0xb1e03082a10bce 0x1bbc17cc05715a1 0x122c06c43578f8e 0xce480c88631a32)))) (q (q (q (w 0x1ae444b89810cba 0xece30188690d6a 0x40043d5815b1f55 0x7dc03e88890766) (w 0x6f417c886910b2 0xb1425a41f78452 0x18400582a503ee 0xb4c10582c706ae)) (q (w 0x7de08f82a1037a 0x231c4288cc70ad9 0x19642ca88d51292 0x2d542be8c5108e6) (w 0x34419d84d51092 0x401c2a285470a82 0x3445238003108e 0x19c23c850e8417))) (q (q (w 0x24e40818b5518a2 0x1cc4331894913a6 0xcec26a87330e52 0x20d410582c781a2) (w 0x6f400182f9108e 0x3ff4426420b9092 0x1ef415282290416 0x7dc42487dd108a)) (q (w 0x223208fc11f0542 0x1f020fbc48b06be 0x122c0fb82f11176 0x1e745a980c3098e) (w 0x7de001862908ae 0xc3c6aa86ad04a1 0x21dc0ac8faa8417 0x234c1af87c70416)))))) (q (q (q (q (q (w 0x7de0fb8acb10c6 0x131c28484a710a1 0x18a422b884716a6 0x7dc422884d0006) (w 0x129c4c141f7823e 0x6c4314850910a2 0x82e0058dc30006 0x6c410586290589)) (q (w 0x7dc77c8dc30006 0x326c06d41f7823e 0x1da419d8eb713fa 0x325c3b889d30d42) (w 0x9c426a87730d5a 0x326206dc7671292 0xc3c5bd84630baa 0x15040bf8d9910a2))) (q (q (w 0x22247c78f431936 0x274c3b389490ed2 0x21243508f570ee2 0x1ab41388c9509aa) (w 0x82e2db80db0ee6 0x9464248b7b1e75 0x326448780c71ee9 0x944187830910a2)) (q (w 0x1a847ab820b067e 0x1ab464b8c951092 0x47c2db82710ee6 0x1c1a105c1f70582) (w 0x2142021c043008e 0x82c11d8bcd1aaa 0x16dc3b986ad0fba 0x4a2023c11f03ee)))) (q (q (q (w 0x31c11d81298612 0x179c0918acb1182 0x33dc4c8817f00c2 0x1dcc3508f570d5a) (w 0x522105c2710b6e 0x8ec6d3890f1612 0x59410582d31596 0x1d9c4a4804700c2)) (q (w 0x47c0fb82c10b6e 0x17f460e8fd0808f 0xc34a411f940a 0x6c20fbc221109a) (w 0x370c1b780031f8e 0x7de023800d03ee 0x7da105c22905fd 0x7de023800d1712))) (q (q (w 0x243c110c8071085 0x148c146832105a6 0x1dcc35f876702ca 0x344a128c0610b72) (w 0x254c0a4855f0c4a 0x403a146c307061e 0xdc01983d31b1a 0x63c1be842b133a)) (q (w 0x148c131879f1596 0x93c030816509b2 0xb0431282208583 0x1d9c0b2852304a2) (w 0xa32110c0610b72 0x39cc2dc876702ca 0x16e4110823b06be 0x8860fb8b89001a))))) (q (q (q (q (w 0x176430d83690bf9 0x1cc038882e84a3 0x93c12f80a3001a 0x252446388728147) (w 0x173c0b5428d8ac2 0xdfc00e804482d7 0x9bc156401d870a 0x18442840458852)) (q (w 0x327428d42c19086 0x2a043b442c58a32 0xbe667f85b50b2a 0xcfe47988a51105) (w 0x97c14686b51335 0xd5e1878003108e 0xda63ee84a71241 0x211c0d3835710a2))) (q (q (w 0x11a1abc00d0006 0x11e1ab80570f62 0x11a1abc9170c19 0x59c42840478c52) (w 0x11c001884706d2 0x59e1fa8ee6808f 0x320f3c1e70019 0x1694125418f831e)) (q (w 0xdf67c0800c86d3 0x7d21d9c3651d05 0x67c53a41f59256 0xf1628b851906b2) (w 0x211a0e1c0d10385 0x10bc09c43c78006 0x1eac065879e879f 0x5e442243df8f42)))) (q (q (q (w 0x1ef40b2814a82f3 0x217466d886687cb 0x12bc00b43fd90f2 0x2d342ff440d8952) (w 0x108e6008e008837 0x61a091c5e30245 0x189c0594187893e 0x6c611d81b08167)) (q (w 0x1ea074c0e90b19 0x56c007407b8012 0x10ae36c85e2801f 0x31b221ccacd0bc5) (w 0x14cc3a744438006 0xee631283b88897 0x15ba195c00b0655 0x254060446382ae))) (q (q (w 0x3062998812812b 0x382018c15d0061 0x3741344015802a 0x9a6171851c81c3) (w 0x1fca232c2e318b5 0x17344594491895a 0x12660ab8498894b 0x4112254c1570a49)) (q (w 0x2642bd44ad8a92 0x83610688608133 0xa12257c4d50a15 0x135479290070bd2) (w 0x1b5c6d8800d010e 0x137414887050e76 0x1c044448f430e4a 0xcec2f183ff1b9e))))))) (q (q (q (q (q (q (w 0x99e133800c810f 0x320c4c1890019 0x148c00642858a4e 0x996132800c8987) (w 0x320edc1db0019 0x1cc00641d583aa 0x1c6038800c80e7 0x320c6c18d0019)) (q (w 0x76400641dd83ba 0x6ce0d9800c83b3 0x320dac1b50019 0x644006418b8316) (w 0x74e0e9800c8323 0x320ebc1d70019 0x784006405780ae 0x77e0ef800c83c3))) (q (q (w 0x66a006c1e30019 0x6f40cc419b837a 0x78e0de85288333 0x199a03ac1bd00e9) (w 0x63c27d41bd837a 0x139e171896e8997 0x28d2275c2e31195 0x1ec3d144ed86be)) (q (w 0x103c218407b8f7e 0x5060a08840881f 0x2b2283c4350441 0x206040826700e6) (w 0x14261718a890f8d 0x217a026c2e90099 0x20d2285c8690006 0x3e4c4e6450f8942)))) (q (q (q (w 0x35b40d4451b8f56 0x1bc1af8703131e 0x21320d4c9811186 0xd246f9851d95ba) (w 0x19fc147452388ae 0x146c6c390008a4b 0x1f1c04285278f56 0x63c1718525019e)) (q (w 0x275a292c35f02e2 0x229444b89530dd6 0xca407e865b0cb2 0xba4061835f14aa) (w 0x1dd43d580850f8e 0x149427e8e070186 0x148c426886306be 0x115c43a83491be6))) (q (q (w 0x3e6c7c98a908a4b 0x2b7c43b452987d6 0x14a41e085251b32 0x37cc426886306be) (w 0x14961ca84570692 0x95419c84230d19 0x1afc4c0862f04b6 0x21a43c287790efe)) (q (w 0x3f9a211c8750f8e 0xfb436385890daa 0xc2448d868f07aa 0x18bc191825b04aa) (w 0x1f1c174886909ba 0x158c11c43d590ea 0x40c06683a48473 0x8e437086c51946))))) (q (q (q (q (w 0x260432e87571ada 0x1ad435c86bb112e 0xd7c43484dd07aa 0x108c2fb84750f8e) (w 0xf5643a87c705d2 0x25c44780a71f25 0xfc2fb832f08ba 0x9740ee81db05a6)) (q (w 0x81426585ab090e 0xa7c7038431081e 0x1fbc541818f01d6 0x173c22b8df3109a) (w 0x29c68a8778814f 0x37cc426835f080a 0x3c241d240a788ae 0x1b843628ca30206))) (q (q (w 0x26043ab8d6d0472 0x1dfc3c08663112e 0x40e1af87850ef2 0x1b8436483ed1fcd) (w 0x19c02f8ca30c76 0xb4c075813880bf 0x38ac033c5f71b16 0x57402f838307da)) (q (w 0x45c43484190a36 0x38ac0ae806680bf 0x10640b382390f56 0x17a033c11710d2) (w 0x1d5444b89811ada 0x29c08180670ea2 0x21a426e841907aa 0x21d46f9884d06be)))) (q (q (q (w 0x99463d405f88ae 0x5842ab805e80cf 0x14a429285410aa6 0x218c1af83950746) (w 0x37cc22b8523109a 0x30c140405f8692 0x21d41718fa30a12 0x132c2a981610aae)) (q (w 0x13641c884c31b3e 0xd2422b805f072a 0x21d41718d60814f 0x1f1a081c06f1596) (w 0x21d407581db902e 0x5c41698c47053a 0x40c5b58a3914fe 0x2134053806f04be))) (q (q (w 0x17c26c83491be6 0xd40cc405f88ae 0x13f41e0821f006b 0x10f42818a6a814f) (w 0xbc03a41038b32 0x1d60658140805f 0x10b422485a709f1 0x30c46c87688283)) (q (w 0x33420ccc7d50b66 0x64453b41dd998a 0x105a140c4c309b2 0x5d405f429f99f2) (w 0x1e6c5698e750b9e 0x229412f8543153a 0x258435d87570d6e 0xd3c289432f85d2)))))) (q (q (q (q (q (w 0x8d611a81c4869f 0x3c20eec40b03b9 0x54c085810d19c6 0xa448a414f829e) (w 0xb6c70d40298056 0x10f41e5843a85b7 0x96422585888723 0xe560388c7e84b3)) (q (w 0x17821d2c1a70c25 0x260a0dbc1b706e2 0x36421eac49f0016 0x16da207c49f1eda) (w 0x2194420885b01b6 0x108e0ba881881b7 0x13e2218c4a3002d 0xe3a0c5c5550316))) (q (q (w 0x14e4491446d88da 0x1dcc35080dd0052 0x1dc44e9876911e6 0x63412e40298b66) (w 0xaac21780f104de 0x111a06ec2f501ee 0x187c2d18d651952 0x1cc05244478c3a)) (q (w 0x171c78844a380fe 0x51409483228a07 0x26840c3412985c6 0x5162ec86251d46) (w 0x2d482483db0999 0x3dda05ac49f0c4a 0xa416a87230eb2 0x2c26e814510da)))) (q (q (q (w 0x1dcc3508f510196 0x3a8c06d40298b72 0x325424f800b0052 0x16e43b986ad04e2) (w 0x219417887c08053 0x1a847a8802901b7 0xc2014c5b90ee6 0x34041f240318c4a)) (q (w 0x2ec07a83df0062 0x198c2d7802908b2 0x163a014c5b90ee6 0x19441f682550ad6) (w 0x8440c1866b0d0e 0x35c16a8269051e 0x5ac47988210606 0xb8c25d88a505c6))) (q (q (w 0x1dcc35080291dbe 0x1da43b78757114a 0x14f465640298b72 0x18cc13c864e8063) (w 0x10042308421067a 0x154411c86931136 0x1dbc3ab876911e6 0x100c65141838d16)) (q (w 0xcd41f88f01070a 0x279c0c183870712 0x1da447987730cc6 0x60e345877113a6) (w 0xe8413f83630479 0xc341848f110306 0xb407b80f08307 0x56c048826502a6))))) (q (q (q (q (w 0x2044a380f0805b 0xb4168808304ce 0x2c17a84911eba 0x1f220c3c15b093e) (w 0xc1c0c382119d4e 0x8f62dc87730cc6 0x400401887ad0646 0x9e62dc87730d7e)) (q (w 0x84c11e876b0f59 0x60e2dc831d0306 0x10bc109c5ab04b9 0x99c14b83951be2) (w 0x61c06e860b0106 0x60a11ec15d0016 0x2224184830d0bae 0x8f20c1c5b90ed2))) (q (q (w 0x1eb40c3860b0312 0x2c08b81831056 0x16e43b982d30d5a 0xb4c331890f0422) (w 0x60e2dc877304f2 0x60c43683b90521 0x16e43b488890016 0x60c75188648307)) (q (w 0xf920c1c00b093e 0x1dcc19686631d4e 0x2ec2db86250bb2 0x5a0c1c0290306) (w 0x251c0558085011e 0xfe41fb8016811f 0x37c2108c08f030f 0x32ec0a985a30042)))) (q (q (q (w 0x234102423d893e 0x13044a380ab0106 0x8441cd8109059a 0x4fa046c00b00e2) (w 0x3c4084c49900e6 0x9e617a849f01ee 0x10bc0ac80f70479 0x9e613c823c852f)) (q (w 0x2ae4166c3a10761 0x1fec3a6825b1e22 0x1da445285e7176a 0xa5c13c42d58b72) (w 0xf3a13cc1590016 0x99c04642978106 0x9e43058317052e 0x3c42046c00b02b2))) (q (q (w 0xc7455c8b6d059a 0xb362dc876f0eae 0x1a3c34583a10135 0x2dec04dcf611572) (w 0x1ab417382d9059a 0x1e9a18ec5b90ee6 0x20ac18e87c3011a 0xba417382d3059a)) (q (w 0xb560c1802905aa 0x13c5f18655002d 0x1fec18382cb01f2 0x5642538015207e) (w 0x70c800814b07be 0x16dc3b986bf0b5e 0xb544248459063a 0xa406585af0306)))))))) (q (q (q (q (q (w 0x9e4104860a8053 0x4a44204183811a 0x1eec06380d300ba 0x40043cf88d10faa) (w 0x1a8435686bf1076 0x16cc3b488a50ee6 0x20ac3cf41299072 0x32b405a830702ba)) (q (w 0xb8c17088410f76 0x2ae47fa41298252 0xc3413c87bb05ab 0x1e7c094883b060e) (w 0x9e40c185be84f3 0x4004018879f1082 0x16e43b986bf0cc6 0xc601481290016))) (q (q (w 0x9e20c1c90f1081 0x1dcc33186bf1ab2 0x2343cf42798b72 0x60c24482791056) (w 0xa4094803105a6 0x2366638cae8063 0x1d9c41c86030671 0x20d42db877113a6)) (q (w 0x254a014c0290062 0x782018c30717be 0xe4424a4129833e 0x70e17481c28307) (w 0x6340ea839511d5 0x375a0eac15700b2 0x17b405f42798682 0x16a40a840bf88e2)))) (q (q (q (w 0x150427f84f90666 0x1b842a485f682a3 0xcb218ecefd02d6 0xb4c0a8432d8bb2) (w 0x30618480c082a3 0x5a1c2c62507a9 0xbe218bc3171c0a 0x13e427d85410666)) (q (w 0x2b217cc4d9031e 0xe1e0ab808304ce 0xcfa17cc4c305f1 0xaaa19fc5410666) (w 0x1384173859b059a 0x67c02242cd8676 0x86c3b9800d0d5a 0xcc123855d0b62))) (q (q (w 0x13ec52583bb06a6 0x1364261818f09f2 0x1160058029063e 0x6d403880f71de9) (w 0x379c168438986e2 0x2940408f188737 0x42403f807313da 0x3d741c4842f01e2)) (q (w 0x1eb40ae8155002a 0x274c15b8b110f92 0x1dc433188f31112 0x216c2d887730ed2) (w 0x91c24f804516a2 0x1160058029063e 0x34137819f19dd 0x88c1a9803304ba))))) (q (q (q (q (w 0x292c1dd855d0436 0x130c0c784f909f6 0x1e8a052c02909b2 0x30c1b68b050712) (w 0xda40c4839a8213 0x75428c4189853a 0x379c3d18c2908d6 0x400430585750366)) (q (w 0x62416982090546 0x1efa0c4c0010212 0x1afc0c481c30002 0x16c43b487730cc6) (w 0x16940ec825c8313 0x6cc6f38c290a32 0x756168860b0aea 0x7cc26884a90f45))) (q (q (w 0x7660e187bf02b2 0x3c43d18e030059 0x379c16981b72002 0x764168860b03aa) (w 0x1efc0aa82f50212 0x1afc0e18663093e 0x26a016c5b10ee6 0x25d417382d90192)) (q (w 0x2224148802d1042 0x127c0c485b10ed2 0x2c1238045014a 0x2f32016c31f0052) (w 0x892022c0290016 0x11ec0a581591496 0x13ec1dd855d05f2 0x1364261818f09f2)))) (q (q (q (w 0x11405d831f0052 0x1ab416685c08137 0x16cc3b488890ee6 0x2ec04d88450a86) (w 0xb6065802d008a 0x18ca04dcab90979 0x712084c6751a46 0x2e4476a85951b9a)) (q (w 0x1a842a187b3153a 0x16d43b488a50ee6 0xd34078418985c6 0x1f4404283c10216) (w 0x130c80b80170892 0x6de1c4815509b2 0x2b9c38582550ca1 0x362c2e78e2b0902))) (q (q (w 0x1ecc54e83371daa 0x6dc41b8cbf0a86 0x1e7c0ac8155045a 0xb8c3fc90010186) (w 0xa43dd88411076 0x1da445288890d7e 0x1a847e0876f0eae 0x11442085b50ee6)) (w 0x1b7805a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15385413288531457646644),(1,2040039),(2,25389360799403214108672004),(5,163),(6,8560081975006121230376),(7,17181565073),(8,631419243840446822990715346996),(9,940928126220072593253959278596),(10,77077212075463598836686900),(11,14631420108),(12,16913473660),(14,15090913876957219430418),(16,15436669071),(17,18858491921),(18,262473514794783262530454724612),(19,12618689956780719267934),(20,1148544363044741160),(22,1148534461332889640),(23,81922811281449),(24,124831036756650737246191679),(26,774709855079800873),(27,14228693133),(28,8523817063),(30,139649050722388),(31,59243416400315122732539956),(33,1477236208819298311),(34,1148557007428460584),(35,139104932773974),(37,16711901399),(38,563000536660680724),(40,114859316620756203868667949),(43,136901613223976),(44,1026907036435193956),(46,1139527264494559316),(47,1031443625975324792),(48,16979255381),(50,1333121018260430853),(51,7674633752568625463336),(52,4161085457),(54,111233277801860082050605073),(56,79723788034088),(57,79723788017704),(58,9298122900026627661911),(59,4095654618156864553036),(60,4686036001307274756156),(61,1026901535856230416),(62,228705532493853),(64,7674624745369370665000),(67,56631627538517),(68,70126146921143557438939268),(70,886402851082049366701893959726),(71,539804727765020336780639010951),(74,7637740264421206327431),(76,628943061382923777836328419463),(77,11806461201007167815684),(78,69822545371156),(79,1072088112769207109553175543812),(80,945824577319936425974219505708),(81,614066621905435571060833452081),(82,77078319190886630522519592),(83,584376917884737610024944574505),(87,517285692445210998266949557543150660411398),(88,140202162692258),(89,17114800347),(90,1148557008637190304),(91,1035953265332379689),(92,125359291662422),(93,138552828133500),(94,12013756469),(95,7464236250286907393395231803441196),(96,499955638966149164),(101,8120885333),(108,1148557008704356527),(109,126452159528988),(110,767587811056422976629175124008),(111,8523259933),(112,3726683702385613094917),(113,117108525670534),(114,117107988783156),(115,86321663090740),(116,8043753310768690602117),(117,117108525670452),(118,117107988668468),(119,85771907293237),(120,9798992004),(121,954845044417790005),(122,153937332576273),(127,8449455560357066211380),(129,12618969118933311479861),(130,38388006936221095813619774),(131,572025879400980528),(132,14648110966487646257156),(136,14943393974161282580486),(137,169335864860725),(138,192969995100166),(140,128461577598996836237328431),(143,9445872501803837989052),(144,4686035994158905655337),(145,68177841971287),(147,4612235513112969232461),(148,8560118009300697546791),(149,572025880273846332),(153,63173975052245038164770949),(154,1873567270887506007),(157,55531041890345),(159,5792975780109901430917),(160,41875387953294725030023287750987513909),(161,14021002745424701399048),(162,1148557008569647190),(163,4686036011203349094429),(164,1144031967324389497),(165,963886878959804444),(167,549702807765550169408197017732),(168,6896593738636850556526258238758964),(170,140202431144093),(175,1657500592115269677),(176,16913375373),(177,75263823593770421912248452),(178,139102516093015),(179,24696946705),(180,14095024016102882517052),(181,1711436583985127484),(182,16711868629),(183,9335174022963004088373),(188,1026938368556703785),(189,767612288778751894273256685609),(192,10773132750418941878276),(193,105793627356732256011608146),(194,10773348927599102173188),(195,14631444625),(196,2535600813986263675510036554432552),(197,9335097462319832473640),(198,90718635196456),(199,125905154768936),(200,125905155432488),(201,828757449729155124),(202,125905692565556),(203,125905155432500),(204,65289853135181856356401205),(205,1026915284114505769),(206,4612149944718371233828),(212,127243242994126701935853609),(213,130870906009286563630252073),(216,1139537163924963430),(217,127005338427432),(218,127004801294376),(219,9408807868068109131816),(220,1035945576267456614),(221,126455515504777),(222,12415574057),(223,114861087508186733451255816),(224,4612235516959581970452),(226,262474118076930293647676858374),(227,13135221294549273714756),(230,4612172462716038299684),(231,1139547609822331037),(232,68726255427637),(233,101716705189928),(235,101715899654184),(237,1116978477884440617),(238,8486475169637701173382),(239,6789194543930004275240),(240,8560118009300832780328),(241,128108541542441),(242,140204712976591),(243,8560118009300698333224),(244,1819630179841818677),(247,1603336997245001773),(248,1806001728584532012),(250,15385557452105359786037),(251,16980410582),(252,1024059),(253,69827377668149),(254,309517049787042102958576680964),(255,572025880273805374),(256,140202632470741),(257,1148554259388268664),(258,102266259734690),(260,103915459944500),(261,9371945876532726186031),(262,32947139699609123953262641),(263,981897982155620454),(264,65892951143573497557614727),(265,950362886475251764),(266,126034501461787381667758092),(267,6936696433976565342260),(268,846777896962129972),(270,69219341984059482428383380),(272,139102583201879),(275,32040223852353383504846852),(277,77380513756811244093505751),(279,180326148710470),(281,1035944469373296661),(282,274854729018971232707811794950),(283,68726255427613),(284,202317388111951),(285,1139537163924217958),(286,9408875423716418519190),(287,828760198978109492),(288,12101519022650376617992),(291,140204712845474),(293,846777896961998900),(296,77380661434351021366411317),(299,563017030408970281),(300,61147043699233844846019327730840354857),(302,846774597487591476),(304,1860056472005165118),(306,97318524297256),(307,97318390079528),(308,1878069771338424340),(309,140204713124028),(310,1878056575655616589),(316,1603336999258464333),(317,12550823988),(318,12013690932),(319,32040334631904714414153749),(320,1040457422299242536),(321,69824827482160),(322,136904835899432),(324,1612345296145506345),(326,1860056472005099558),(328,195728371441749),(329,13578406980197492211757),(330,1144032512986611838),(331,56825896815999336489992244),(332,103916265185332),(333,1148557009912258722),(334,846777896022474804),(335,65289853518007069492551733),(336,139100905775156),(337,851275997957562420),(338,1139514621251829812),(339,5839167517),(340,175930249560109),(344,21475876881),(345,6003855703500418425139639011655684),(346,765085332285319247030309584949),(347,7221379702755242727682439632977949),(348,25301082222),(349,1441305820507488285),(350,140204444393629),(351,124826092160020613624643610),(352,1144053407936053374),(353,118211795460148),(354,77077581330138584218648710),(355,13171452706820748648477),(356,1022420481855488052),(357,67103352837823662390427793),(359,227054990180414),(360,9408623198495906701364),(362,11807177281597344170013),(365,1387177408666705940),(366,76774980881801156395933822),(367,1022418281489924148),(374,139104932921560),(375,1711436584051908637),(376,139103657238630),(377,972894631594532916),(378,118208037281844),(379,1139514621251829917),(381,68916630976868549806759988),(382,9445872479810115239988),(383,9371945884229978734734),(384,860291444220592181),(385,1711554783766814797),(386,1139542110049198132),(393,77078171504325911844724856),(395,5192928284427464971358665824288925),(397,64382089098034530724585524),(398,119697676230352540797616188),(402,572025879401029680),(405,70126147164364874680680500),(406,1153061709319217204),(407,563006585048473629),(408,114860570999345522087223366),(412,1860166974467530839),(415,15385652018895737552981),(417,8449437545957482864692),(418,1153060607123234868),(421,7859209280796557885492),(423,8449581681490282053765),(424,125358554316997),(425,116561924366468),(426,125358017388676),(427,4686022494357153251390),(435,6912925703),(436,1130506872912248884),(439,1026938377012428841),(441,85767611654165),(442,69827109404701),(445,1153040265621250193),(446,1121522215793655848),(450,17114833111),(451,7674624743720103247912),(452,1040449721154461736),(455,1837526928123871308),(456,188022327492687),(457,10330654112321578319948),(458,6493974569610130808872),(459,4697759752),(460,972895731106545799),(462,1153040266292338833),(463,120411020517511),(464,222656809050118),(466,69825901010985),(468,37480722248671019294900268),(469,140751985156191),(470,881443836964103230413219414052),(472,991252),(473,20771337624601056419397614313392160812),(475,1139527816062410804),(476,1148557008569647156),(479,959370085729984564),(482,103374595630360764526379095),(483,136903559790678),(484,9335097462319832473652),(487,6936696433976229806132),(489,1153060607525593172),(492,633901773121796015282944852021),(494,7637744768020833730696),(495,1117010369560313872),(497,574473397238435683150463270964),(498,1139528363938881564),(499,1076487318427402390),(505,30830781623002576042762246),(510,107603770026725006237483076),(516,14757823148216879308818),(518,140202699579596),(519,9408875424267852464334),(521,65289853518030709730623540),(522,1481734860644581396),(523,702644564997996597),(525,9335115476716328812708),(529,93695662184775037441318916),(531,228705666981956),(532,70126147164345635039248436),(533,549486988999696413),(535,86321663098932),(536,140202699604172),(539,69825901404201),(540,572004987136606237),(544,8389042196),(545,9445881521099935301838),(546,8449455563653923258420),(547,77380661330763833635692734),(548,9298226454232768348213),(549,38085258954455229361668140),(559,153937332576297),(561,959370085260206214),(562,572025876313972756),(564,9334773163559008436276),(566,3911115110478942519345),(577,1567320846287667228),(579,950360687451996212),(580,954848891298807869),(589,71637304380335269904613428),(593,62870046285209169761968168),(594,14094753694022233456687),(596,77075441197039722041581620),(597,8449613206687674122437),(598,99143871261569238558097457),(599,1612442605139566599),(602,116556286443604),(603,945824578020966743970912239678),(604,15384998935372755279892),(609,128108608659496),(613,8560320698773867495464),(616,87971467304977),(619,6653363282440614524867427883622408),(621,1144040757645729833),(623,486444290798125097),(626,8120680489),(627,69827377725493),(628,11363464594522804396052),(629,563016480049242132),(630,463918596079714357),(631,77380587557302185970278588),(632,9371945885879246176398),(633,9335174016365933863057),(634,69825900986415),(641,122114642340295120261734449),(642,14020966716627682312237),(643,16979533911),(644,1116978477884440629),(645,8053940326),(646,196819964190727),(647,122609774280788),(648,4026925076),(650,26391030841364),(653,1477317026884026438),(654,1117019165787357225),(656,8458074321772828756794144199131180),(659,1116971880478720060),(663,1031444175865422030),(669,812187196989031196101783388166),(671,70126147029240944149037108),(678,1842040974185308206),(686,138554371571884),(703,563006585048571949),(719,38387379746922589688864830),(733,32988570222600),(734,76776087821561268934590556),(735,11806871056065411842110),(750,116556756361300),(753,8322211925),(757,9445881502405955805344),(759,1117010369560412188),(764,8523726908),(765,138554371514557),(772,572017632728301606),(773,140200551743650),(777,69825901010982),(778,572024230268166185),(790,213856219611140),(791,175930249445405),(792,216055242866692),(793,218254266122244),(794,68725651447861),(796,222652312633348),(797,224851335888900),(799,15385147558008749203476),(800,563005484463104020),(801,77078171661973341225738360),(802,136903627808964),(803,176478864670768),(804,495452589698727998),(808,1751958533056086060),(814,3449113),(816,3514649),(817,3547417),(818,140202229760160),(822,3252517),(828,224855832305670),(837,1783483730447679532),(838,69825901346903),(839,1819512527466643500),(840,1842030525603495980),(841,1824016129241759820),(845,9408807868620281618565),(848,3547445),(849,69827109380183),(854,3547447),(856,8191322747111268819079),(863,3547457),(864,8191210155471317213326),(865,1819630178432040989),(867,3318085),(870,3285319),(875,3481929),(878,224307217989731),(880,1783483732595425356),(881,1878068121400131634),(883,3318109),(884,3318111),(885,188024743452742),(887,1139528367697264668),(888,1950116915854942214),(890,15385071001765033975876),(891,18790817812),(895,34088082071593),(897,3449175),(899,1477236208819552264),(903,37480611536681379444654108),(909,9408879927867479441540),(912,1720444885033148487),(915,537330359618613449152261136518),(924,3449191),(925,3481959),(929,56630687875110),(932,162730942472230),(934,8120664112),(939,3481969),(941,1878069771003273284),(944,1000348642941862224893879418886),(945,1117012568181407864),(946,68726255165481),(963,3137893),(964,140754603188397),(973,1878069770868719652),(988,1612358492500017239),(994,1787976885586771972),(1002,66524480446484),(1003,1837528577726980174),(1005,1878069770868924493),(1007,309517050082199019189569093673),(1009,14021128846212858257453),(1010,140204444418205),(1014,8389361709),(1016,14021128846212858519629),(1018,1031443076219117701),(1019,21542846481),(1020,169333179719700),(1021,8120680508),(1031,202318528946193),(1032,1657393389731881001),(1035,8388943901),(1043,93095700780472947628744754),(1044,1144039658134085701),(1045,8120680465),(1046,9445872501803837989024),(1047,1116972980930379896),(1049,9445849972809779093624),(1061,207266398396503),(1067,8523817066),(1077,1612464595372122159),(1079,207263780380679),(1085,1540287703718486098),(1086,69824827482120),(1088,188022797295701),(1091,7674777877104563585159),(1092,3416421),(1097,169330495422517),(1098,9445881502405955821775),(1099,3383639),(1101,102762605791365006471888902),(1102,3383607),(1105,222659225034758),(1106,3416445),(1107,1855541323680161798),(1108,1720444884832018494),(1110,140204444393656),(1112,136354408792184),(1114,27717001310),(1115,69827377741911),(1118,7221379674953011108132994792587316),(1119,1139547610292068500),(1120,20804255797),(1122,120411020501140),(1123,3383679),(1124,3137917),(1126,1711437685778587740),(1127,1387177408264028189),(1128,20669964317),(1129,56630687735837),(1130,140204713124076),(1132,126038486647613026869223484),(1134,21542658055),(1136,3911137635074820390988),(1138,563005484933226578),(1139,1148557009912398040),(1141,8412422442476639387748),(1143,222653050953734),(1145,3416405),(1146,4612231013362706186300),(1147,2629941),(1148,571990141582049300),(1153,9445872502350774812829),(1155,1531274456545263621),(1156,210015244730462),(1158,3137857),(1159,17114833084),(1160,4161241141),(1164,3023207),(1165,32039854985043497118449708),(1167,4686036005155565453360),(1168,1148557009912316066),(1170,9408839372927153684625),(1172,1044962122310688903),(1173,3416373),(1174,32988906012692),(1177,1044962122310926447),(1178,140204444549335),(1179,6493974569610130817105),(1182,216057591799814),(1187,7674638256168252833927),(1188,3383655),(1191,93694850352376715713495044),(1193,1860047126156468294),(1199,1391681012522254396),(1200,21475328041),(1201,21476286524),(1202,3121463),(1204,4161142822),(1205,170432825540646),(1206,69823015305254),(1207,69827377725500),(1208,2629929),(1210,1878069770868924436),(1211,1017933926738911410),(1212,37783433282875301464260644),(1214,1819630178432172085),(1215,38387896242240905932324934),(1216,3449161),(1219,32039670540121858879045636),(1222,11806618847889209032720),(1223,3449129),(1229,21475876912),(1231,4686022494356817559590),(1233,3121495),(1237,572013783833526319),(1238,1711437685778645084),(1243,69825901346857),(1253,423386199231971366),(1255,208915598884909),(1256,1711436586065240109),(1257,3514697),(1262,180325276237865),(1263,1531279404817883156),(1267,18790645767),(1272,180324605132841),(1274,15385147574503101579341),(1276,3547433),(1280,20804427814),(1296,2695449),(1299,227057674731558),(1300,1603350193599184932),(1304,69825297088550),(1305,6936818032816577216652),(1307,3481897),(1310,47834259308564),(1311,47834460635156),(1312,391858252256002086),(1313,7674638264415596716168),(1316,50583239802900),(1317,8560320698774942154901),(1321,2629913),(1323,4161142804),(1331,1040450275608510671),(1332,1824111782659244038),(1333,20804182054),(1343,4026925064),(1345,1711436586065690677),(1347,959370085461631123),(1350,62870636653085369849487502),(1351,434205),(1352,5369282568),(1354,1144002826575265808),(1358,1711436586065633340),(1359,986391683225854100),(1361,175925887311889),(1362,1139547610292068540),(1363,1031448572636569773),(1364,8449590689239293116622),(1365,210015244755038),(1369,631419243840446821342454792354),(1371,3121509),(1372,991239),(1373,120411020517574),(1375,1144050653183565944),(1378,1031448570488528965),(1381,139103723774005),(1384,139104932765880),(1387,5369266184),(1389,4058770141607283261478),(1391,8523669591),(1393,64080337249461892902092932),(1400,59378191638545),(1404,572025880273715260),(1406,66527366463575),(1408,572025880273731646),(1409,69827377405981),(1410,18790645777),(1412,1035944471051493460),(1413,1035945576267300947),(1416,22012264465),(1418,633901772715958636259498950717),(1419,1144034166146474110),(1420,139104932782237),(1421,1720444883556851799),(1423,139104932765844),(1425,1711436586065502237),(1426,138551150108828),(1430,208915598770235),(1433,572025879065493552),(1435,6936718953624775065733),(1436,563016477431971876),(1438,1711437685778513980),(1441,77380587557302186171629781),(1442,1720444885033402430),(1443,6912622599),(1444,1135033560404377661),(1450,1531279404817883165),(1451,50583239688212),(1455,8523395679932774629508),(1456,9445849980507032027281),(1457,139104060145843),(1460,222122824515613),(1461,16644513833),(1465,139102919516317),(1466,3023129),(1469,20804255763),(1470,544961945942671368),(1471,544961945942654984),(1473,180325276221445),(1475,202316515500080),(1476,991273),(1479,1031443076219510932),(1483,68726255427601),(1485,118761551274131),(1487,14430150789),(1488,1121518367436087458),(1489,1153043564156461216),(1495,24696938576),(1498,208924121587772),(1499,1711437685778587708),(1502,208915598762076),(1504,1711436586065633325),(1505,1117010915222388856),(1518,140204713033950),(1520,153937332477957),(1521,8191340761509778399374),(1523,8120336392),(1524,3088392),(1525,991240),(1528,1603336998922854436),(1530,118211795878045),(1532,140204444549304),(1533,118211795779732),(1535,999917878491979921),(1536,175930384293947),(1537,6308945927),(1541,216195324518236168),(1543,66525822746632),(1553,572024229194088508),(1554,279249567927812104),(1555,15385147566807593812028),(1556,1148548762098712766),(1557,69827176546364),(1558,1531274456948449348),(1560,21542109192),(1561,572025879065829446),(1564,180326685523973),(1565,34087612088337),(1569,563017030878871612),(1570,136903627808916),(1572,202315508588581),(1574,26391030841352),(1577,68726725001276),(1579,14462706768234515324934),(1580,572025880273846364),(1583,69823015329840),(1587,2576175538225186111841110199746604),(1589,572013780746444808),(1590,9445881521098660233422),(1593,69823657410009289765077124),(1594,1720444885033402462),(1595,7564011834922329342097),(1596,3022856),(1606,1531292598487629853),(1607,1603350193599430733),(1608,130307430326404),(1609,99143944944950097314693188),(1610,170431214927919),(1612,6287809451552326234636451158573060),(1613,13209345994085242626116),(1616,881501563282706316697627066372),(1617,26642366473),(1622,140204712845502),(1623,4612176960270029504558),(1624,139104932790456),(1626,140204444418232),(1627,4021845121114304888878),(1628,6494042131851214160008),(1631,14021128846212858413109),(1635,196819494387791),(1636,1720444883556876350),(1637,120410819035284),(1638,1044962115666780247),(1645,1603350193733673028),(1647,14430150804),(1648,391859900986572820),(1650,22012280849),(1652,572025880273862718),(1654,563017580701925422),(1658,1126026915805282482),(1659,169328817643540),(1660,118761551708293),(1662,69827377668125),(1664,8120606749),(1668,1387141674135879699),(1673,140754603065534),(1675,963856087936049173),(1676,107607015996085506029576196),(1683,122060220833990),(1685,139654017310906),(1689,210015244730478),(1692,34088082022438),(1699,1040453574143393927),(1705,20804788274),(1706,20804788277),(1708,2293777),(1714,1130525566757953671),(1715,9371990951566763212966),(1716,140754602819744),(1717,1819512527667970077),(1719,623991905946996022875291648157),(1726,1153061706836607121),(1727,24696963089),(1728,138554371571901),(1732,202317522141225),(1733,1711436585126035509),(1740,17114833132),(1741,1531276106215891012),(1742,140751448309855),(1745,8389115957),(1749,4649056940368151035980),(1751,9334836216703174738065),(1753,9371513495230343659596),(1755,140754200363221),(1757,14021002745424701399110),(1758,68725315903541),(1761,1139547059529613432),(1763,572025879065829463),(1764,15385147558008279416877),(1766,1697904893777846279),(1767,188023401275474),(1769,140751985565856),(1774,125358352932996),(1776,68727597416477),(1777,140204444410040),(1779,1148555359436914863),(1782,139104932921557),(1783,136903627808789),(1785,14430150852),(1786,507921),(1788,127008090284179),(1789,1720444884026613847),(1790,999883789739106446),(1791,1720444884764966974),(1798,30829305680793252013326340),(1799,1571814550109012044),(1803,14093884489945752133694),(1804,139104932782264),(1807,196819762864198),(1809,1860157077789138982),(1812,116558701961237),(1813,32039965719555534293139484),(1820,69827377815593),(1825,10920927384338698674184),(1826,1071984270166999175),(1828,1720444885033345086),(1833,1612349146651090995),(1834,170436315299878),(1835,1333122117772058632),(1836,8523817013),(1841,1612358492499927091),(1843,8523817008),(1845,4464571480832016187412),(1846,1477236208819552297),(1847,1711436585126060123),(1853,27717001269),(1856,9298226469626132537492),(1857,309517049787042102961060036652),(1858,10773132750418941878293),(1861,11438305440068817715206),(1864,68727597342768),(1866,162730942472228),(1867,62870046285209169761992837),(1870,32038674240281149647765508),(1873,140204712902818),(1878,6912720937),(1879,3910984488494408310790),(1881,7674566190327542120583),(1882,69827377815605),(1885,1531292599561445461),(1887,153937332297736),(1889,210015244632123),(1890,21475876905),(1891,8523817001),(1893,1657394487230062640),(1897,175926021685289),(1901,4026695697),(1902,1711436584253612092),(1903,208915598762037),(1904,8120508436),(1906,8121016407),(1908,180877045629008),(1910,1333091880732368901),(1915,111232096363470263503101960),(1917,13429788191944442880044),(1920,6896326306411165735022234807009300),(1923,180326282944580),(1927,14463643525751222108166),(1928,222108462866476),(1930,32040039506528530462138412),(1936,1580821747216007212),(1940,192422991355981),(1941,1914099667869425712),(1944,59243416400319521383055493),(1957,1022615853111018776673693253695),(1959,170979897286676),(1962,1031444175731146949),(1966,1135026966891733116),(1968,991279),(1969,76470978332271153312407700),(1972,1720444884831682607),(1973,1000371018179327176932072439861),(1974,1148536666665402503),(1981,29059178549),(1982,1116978477548609557),(1985,1144000075715485717),(1988,9445705861466839720020),(1993,136349106503689),(1997,1117012568382251128),(1998,1139532766214004893),(2000,841831266753547104911782150164),(2001,4026966036),(2004,8191061516341776359566),(2011,572025878931275826),(2019,6912925737),(2022,140202431127709),(2030,1787944996394024964),(2032,222122824515644),(2033,1612345298226176079),(2039,13134568224772870938629),(2042,11807177273346980290566),(2044,69277353566295),(2048,21475328017),(2059,9408884439714182652111),(2060,2293765),(2061,314474552821487180410968842286),(2068,9335020855490260271167),(2069,572025878931275824),(2070,4686036001304657494057),(2071,34088887427092),(2079,999917878290653329),(2080,1540282205959020614),(2083,32947139713126520442175516),(2084,140204713033943),(2095,140202162692246)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2752834 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c459c8189044d 0x38346e6859500a2 0x34c0638a6b0462 0x6dc41a88c11cd6) (w 0x1a8445280451082 0x16d43b987690d5a 0x20ec014850104e2 0x93c49b4051805a)) (q (w 0x9320c4c58b0b12 0x6cc18c809104ca 0xa8c14b41b78aea 0xb520e1c15b05a2) (w 0x1eec0eac5bf061a 0x20ec1c481b70386 0x1e7c3b986630d7e 0x16cc3b78757101e))) (q (q (w 0x91c42080a5106e 0xb401480510016 0x20c1ca83ce814b 0x56c16882a304ce) (w 0x7542f741c3836e 0x16bc6ac879f0386 0x14441d80290016 0x198c35f8841014a)) (q (w 0xb402285b50ee6 0xb62a98d988053 0x1160738b3704b9 0x292a028c20901fd) (w 0x10bc22240a58592 0x70e13d897681ff 0xcb20eac25f1319 0x2e2401441d98c4a)))) (q (q (q (w 0x88e77689068053 0xfb41c183cd1b11 0x3bdc12c422580de 0x8c61718978845b) (w 0xf6c30582671519 0x31b430e86190126 0x1cc07842478016 0x2fd43e4407180e2)) (q (w 0xb8c0fa407391a2 0x1dcc350876900e6 0xf5c1f08bdd0b72 0x1144205840f1a4e) (w 0xd2c66f40738052 0x11447b68d2700e6 0x1ce00580290816 0x3d545fd811309f5))) (q (q (w 0x372448d41138986 0x2f467a41f59c56 0x102c08985df08de 0x3a205ec4d90052) (w 0xa43e4871b1f9a 0x1a6c1fd40e98016 0x10cc26483b51bba 0x102c2288a67017a)) (q (w 0x1dcc35080730052 0xa043df40bd8b66 0x2c014871b0332 0x44c0ac80bc8227) (w 0x3a43fc82e30186 0x1144533838511a2 0x1a8401480730816 0x349a039c5b30ee6))))) (q (q (q (q (w 0x102c2288f6d0826 0x2e2401480730016 0x2f655c88a280e7 0x1ca058c00b0161) (w 0x14cc69940738966 0xd420d40e98a6e 0x4e42d08037043a 0x182c0a740358bfe)) (q (w 0x20e005807f0106 0x44e07487870521 0x9cc651846d0b75 0x1f1a0ccc6e104ea) (w 0x1564180421d951e 0x9ac311840d04a2 0x2c00188d51242 0x105c07781dc849b))) (q (q (w 0x102c2298c4519f2 0x77626184f881df 0x12aa128c2850b89 0xc07742598962) (w 0x9ae0f182ec81df 0x2e84322825902dd 0x1fdc15842598016 0xa6c42142739612)) (q (w 0x18a47c4879f04e6 0x2c001825908aa 0x9ce0de8de284b3 0x131c44a822b0885) (w 0x8ae31380b3093e 0x12d422a8eb51086 0x96400c800302da 0x8e01180f484b3)))) (q (q (q (w 0x1d843568b7b0c71 0x33240d786970f26 0x184c73d80e11356 0x38626a8271061e) (w 0x1d8413c86e70909 0x6bc0d686970e52 0x117426a86131cf6 0x3d45298aa284f3)) (q (w 0x75c0e98ae28523 0x150427c84f70322 0x17142d085cb0382 0xa140ab8003048e) (w 0x1ebc0258b168323 0x224c49586b72002 0x1f9425081590992 0x8aa0e0c45505c6))) (q (q (w 0x7020e9c4550006 0x96458c801903f6 0x1eec714809c8383 0x6412680ef1086) (w 0x74c581884283af 0x3be07781d70f76 0x75e00c81bd1c31 0x75c23d81fb0f95)) (q (w 0x9e407041d783a6 0x2743e087c30f7e 0xb847d1409d86e6 0xbb4142809d0f96) (w 0x11541b980030032 0x1f2a04ec1d703a6 0x27423d87c11d6a 0x70400180ef03a6)))))) (q (q (q (q (q (w 0x3db4071842c813b 0x1ad44be40e190ee 0x21dc3738e7b061e 0x21a42f380b10906) (w 0x3be04e883f022e 0x3c40e0c3490731 0x75e3fa8b9b1be6 0x98c083854310b2)) (q (w 0x180c315839d0f56 0x21d441f84510816 0x1144070809d01de 0x38604e883f0816) (w 0x3be1938a530ded 0x4341228d2b0a3d 0xdc46fe815305fe 0x56425080f70116))) (q (q (w 0xec08580f2820f 0x2140538035026e 0xbc74b40358aa6 0x15dc1f38daf1786) (w 0x5c1b5809307d2 0x1eac7cd8107006a 0xc3c47c8c3b05a6 0x2dcc1d2886309b2)) (q (w 0x35c20c84a102b2 0x4ec42c825f0c06 0x274070802f8016 0x198435e82b0806b) (w 0x3d45108b108077 0x2f0c7d480f0814f 0x24c04c81078946 0x204102409982ba)))) (q (q (q (w 0x4dc085810d01e6 0x21403382f71b5e 0x2dcc7cd8099002e 0x3c2040c00b02ba) (w 0x5741ee821100fe 0x21400b409980e2 0x5747cd8099015a 0x1284040409980e2)) (q (w 0x218c2b080230f56 0xd407086030832 0x128408340ad813a 0xe1c10240f382b2) (w 0x4dc085810d00e2 0x24c17b8017010a 0xe247cd80f30122 0x2160058b7302b2))) (q (q (w 0x2143d5803b01e9 0x38401a80ad0077 0x7ec0704035813a 0xd604e803510ea) (w 0x18940f280d9062d 0x55424f80b5195a 0x21d2042c00b02b2 0x38406b80850882)) (q (w 0xd604e803510ee 0x1f1a049c29f0859 0x2b604e803501be 0x417a05ac00b1d45) (w 0x20fc20584510126 0x21dc05a887508f6 0xd43e384a1015a 0x99465c4035813a))))) (q (q (q (q (w 0x2762b083568127 0xd1a056c2eb09d1 0xa0407840b58056 0x14ba06fc40b1a8e) (w 0x113a070c497093a 0x1044087814d0042 0x3d619e8b8281e7 0x246a083c35d0925)) (q (w 0x196c0b9892b05b6 0x1bc06b845f1816 0x28dc36b84d68217 0x43e2b48c66821b) (w 0x18ea086c10d0cbd 0x68c0bb85ed1a12 0x1d240e5858b1d06 0x28dc3ab80ad05b6))) (q (q (w 0x35c32d865f1256 0x11dc238838f00de 0x4de4af8cf6815b 0x5de19e841501e9) (w 0xbda0d1c00b0409 0x2c15141e58016 0x816005872683f7 0xc6a115c00b0549)) (q (w 0x2c63942458016 0x9360058ab2848f 0xb4212cc00b0695 0x2c1dc42798016) (w 0xa6e0058902852f 0x36ba14fc00b1ec5 0x2c20942a38016 0xb260058b5e854b)))) (q (q (q (w 0x182a0b1c00b02c5 0x2c25442cd8016 0xb56005892085a3 0x5120a7c00b029d) (w 0x11440eb400b8016 0x1eaa0a2c83f0816 0x218c04085610046 0x106410e84a10076)) (q (w 0x10d400540238c06 0x2c01188768017 0x2fd201dc21d028a 0x2065cf8df31bba) (w 0x8740408023107d 0x21443b40238076 0x20fa011c21d0046 0x2afc09b403b8c6a))) (q (q (w 0x10b406180e31eda 0x114420582e3006a 0x8c43a803b8076 0x196a011c035043a) (w 0x21641f86f70972 0x128412383a510c5 0x337c5cf8877082e 0xb8404284510162)) (q (w 0x8c01a87c7019e 0x5140178876810b 0x2e01180850016 0x216409d8081107d) (w 0x2e04280230016 0x21d404280350075 0x28cc0d1400b8016 0x1b2011c09303ca))))))) (q (q (q (q (q (q (w 0x1154005402f8eae 0x1b6166814e8077 0xbb2040c2850b85 0x38e0b78085850a) (w 0x4ee41384f30f45 0x1e7c3dd815d1629 0x51614589df05c2 0x35c7148f890f3d)) (q (w 0x4ec0258629028a 0x1ad434b86f30562 0x133a09dc2711cf6 0x1ebc250815b030e) (w 0x12c3148829014e 0x38c042813b1086 0xe14005803b006a 0x331c6768d8a810b))) (q (q (w 0x1a9439b8785192a 0x4dc31f86a10b26 0x29e17182710ff2 0xc27388671bde) (w 0x4f422340e38032 0x103c24f86270bd6 0x2c205800320be 0xd401d808501c6)) (q (w 0x18d441c40e38016 0x3ad431a8842826f 0x4ee00c8003026e 0x38c0058085006a) (w 0x58a042c00b03a6 0x10b4070cb9f01c2 0x38e005803b0816 0x38c0f181bd0b91)))) (q (q (q (w 0x2c00180850076 0x2c0de8cb081c7 0xd409d803b010a 0x21413980e30016) (w 0x8cc232400b8016 0x79a01ac30f1d6a 0x8ba01dc1e10376 0x2161d783a71dd2)) (q (w 0x117c08585690159 0x25fa056c47108ee 0x11fa071c365091e 0x21422e848f1c1e) (w 0x178c434835f0d1a 0x2b2c4318561109a 0x21dc005884d10ea 0x33c0cc88ce810b))) (q (q (w 0x23dc0f4410b85c6 0x42e3498e2b0216 0x2a0c09dcf7b0f09 0x21a422e810b075e) (w 0x1d8a085c8770b9a 0x22da09ecaa900be 0x214005884d0216 0xdec458410b90ee)) (q (w 0x3b6c3e387ab16c2 0x106406b842b08b2 0x179c31585cd0216 0x2c426887705c6) (w 0xd6c21f410b810a 0x1e34381800b109a 0x42c2b3848f18ea 0x2c4268877010a))))) (q (q (q (q (w 0x42e56f8862810b 0x213443b88751596 0xc5437f41458016 0x4ec59e416f84a6) (w 0x21dc0a282e3010a 0x17e02f8b8e810b 0x89a09dc4d903b9 0x8c43f68785013e)) (q (w 0x36ac2e7845d1dba 0x216402f87630786 0x516171827110d2 0x22940fa88970661) (w 0x2a4432d865907da 0x18e465183610202 0x7340be8f110d16 0x106443481450a86))) (q (q (w 0x31c06980c303f2 0xc3413882e3125a 0x516005884d1b46 0x1ba449e88dd1fc1) (w 0x3ca40a2417d8e2a 0xb8c138892d02fa 0x516434800b109a 0x29fc44e806f1d15)) (q (w 0x19dc7f0825b0d6a 0x300c31986390d16 0x34c063830d028a 0x21a40fc892d1b46) (w 0xb8c005884d04e2 0x21d47e681170c06 0x2b2c43a80850a12 0x5f6005884d10c6)))) (q (q (q (w 0xa6c0168fcd0c85 0x213446981f70f8e 0x1e241668d130016 0x1afc7f041998c4a) (w 0x9c0ddc6390e12 0x24b40a280d3018e 0xd9c171827110d2 0x373a013c00b109a)) (q (w 0x5162028edd1346 0x29c13486d3045d 0x36ac38a8549127a 0xd9c1718145092a) (w 0x45c01340a786be 0x180c2848fcd10ea 0x2140be819910ea 0x98c04c87aa804f))) (q (q (w 0x191c1944085849e 0x21346de85e28133 0x9e013883f0016 0x173459e90470be1) (w 0xc0c0b58692828b 0x1e0437c878f1ed6 0x2d120bec2e30d76 0x35f20ccc321121a)) (q (w 0x73631380b3030e 0x2b7c14288e70f95 0xc3e087bd03ee 0x75e00c86ef08ae) (w 0xb4c0d486b912c1 0xbb40f184ef09ba 0x1f0412f84570c52 0x178c37781d70006)))))) (q (q (q (q (q (w 0x9c00587bd0032 0xc434b41d7951e 0x253a0eeccf7205e 0x236431c86a51e22) (w 0x5fc0ee80c3018e 0x2043df857f033a 0x3ad41b387cb0c4e 0x115c20c82e30f86)) (q (w 0x1ef400187c106be 0x1f020bfc0270016 0xb8c3dd800309da 0x9c00587bd02fe) (w 0x5120bfca8f03ae 0x1f2a0cec2831636 0x40040ea819d039a 0x6a435c877f0f1a))) (q (q (w 0xc3e0825f0f86 0x1d9417184570832 0x5fc0eb800b0f7a 0x5f20cec027151e) (w 0xa0c2468caf1e56 0x1a3481683110616 0x35a20e6c25f05c6 0xa443ca815b030e)) (q (w 0x7343e586270166 0xb8c3e180030f82 0x75c0bf819d0f76 0x9c0058a8f0f7a) (w 0x11e023884e82ff 0x67616980c30a21 0x20408f812d1059 0x20658f84570c52)))) (q (q (q (w 0x2d0c0968dd307b1 0x78c22b8629154a 0x20458f80031bda 0x206013817f0032) (w 0x2cc16a802d0861 0xbc456f81f70582 0x20400c817f0006 0x2060058027008e)) (q (w 0x9c00188471d6a 0x246411c412d8016 0x31c0dd41cd9fc6 0x6ee7d1843f01a6) (w 0x211c75a82bd10a1 0x5fc01380030016 0x25940a241d58102 0x22dc246848f1aaa))) (q (q (w 0xc42f87e510ce 0x5020ebc2e3022e 0xf4142892d0186 0x179c3f2815910ba) (w 0xb8c0eb8eb504e2 0x1de20a0c41908ae 0x7862998edf12a6 0x50405385430399)) (q (w 0x75c1af81e11d6a 0x7840dd841908ae 0xb8c0eb835f06ce 0x5fc0ea841908ae) (w 0x136a053c081004e 0x7540de8cb518be 0x20400182e304be 0x29e053802708ae))))) (q (q (q (q (w 0x214431384a70321 0x5fc0138003006a 0x3b6c3d081d1108a 0x20d406b808105c6) (w 0x1ad20a0c00b014e 0x18e44888fe10062 0x189c0ee80d3018e 0xb8c01a83671086)) (q (w 0xc41c835f1076 0x50404080a7004e 0xa2c39d8e528063 0x35c17182b502fa) (w 0xffc2e680e30ac2 0x14d41348134806b 0xd606b80350a62 0x5040408dbd0061))) (q (q (w 0x4dc14180ac8063 0x512056c85f1072 0xa0c0d4848d0efe 0x2b401a883b0d1a) (w 0x29c0bf8117025a 0x2043b2825f05c6 0xd601380030062 0x2b60c3815d1ad1)) (q (w 0x38e31380b30f42 0x2c41a88510522 0xb8c053817f004e 0x2e01a80310102) (w 0x189c05980ad0f49 0xc41c88670522 0xd40058fc705c6 0xc404080a702fe)))) (q (q (q (w 0x3d2c167400b804e 0xc672c800a804f 0x1ef201ac23b10c9 0x3c3a040c7c902ca) (w 0x9c47358ab9127a 0xfb44ee40a78016 0x36ec78a40ad86b6 0x1bac663840513a2)) (q (w 0x2304081843d15fa 0x1da445287730d5a 0x274c3b38949112e 0xd7c00585b10ee2) (w 0x1eec02e879e8207 0x14cc699887080bb 0x1f5c63a41178a6e 0x12b42c186910e42))) (q (q (w 0x30042528af90d8e 0xb8c7b58a831d22 0x1d9c46387730d7e 0x17344e8877113a6) (w 0x2c2d88769114a 0x9842e98106825b 0x1584463830f1a66 0x4d61d8800a820f)) (q (w 0x30c06b8cdf1085 0xc60188851026a 0x16c43b986bf0135 0xb8c06380d30016) (w 0x1f5204dc0731092 0x1cc427890f05a6 0x1dcc35087f90016 0x35e018800b0b62)))))))) (q (q (q (q (q (q (q (w 0x3e7409bc1870999 0x1e840ae8625094e 0x213c6cc854102ce 0x1cc2d8876f0eae) (w 0x2c014809b0016 0x2c06b80731a2e 0x2c73580318062 0x21e204dc00b1dc2)) (q (w 0x35e21a82210d46 0x10d40a4816510f1 0xc406b809a8283 0x1604607409b8016) (w 0x2d42408dfb1946 0x129436386e70d16 0x231c3b986bf1ed6 0x3b7c17180cb0ece))) (q (q (w 0x2c2d88769114a 0x2d62a485430a96 0x2d4433813b10b9 0x150c13a81711a02) (w 0x13ac145828f0a82 0xb6c3b482e304d2 0x2c2d887730d42 0x2ef40a38480816b)) (q (w 0x14c41c5838d10e2 0x1bdc05a40d78016 0x2c2d887730cc6 0xd7c70f8102816b) (w 0x2c2d887671292 0x1ee46d9887a8207 0x41042cd859d198e 0x9a4275828b0a92)))) (q (q (q (w 0x225c350876905c6 0x1d9c3b9835f1292 0x26c05a800b0b62 0x39640a0409b8062) (w 0xe0205ac00b0062 0x9601286e10f8a 0x50600580cb0286 0x4b600580cb0259)) (q (w 0x1e9c23180410c59 0x1f0c1fa82d30e16 0x2ebc41d8bb501ae 0x1d5c3b488a5025a) (w 0x34c06585b10ede 0x2c2f380c7019e 0x1dcc35680a681af 0xe0a053c00b0b62))) (q (q (w 0x6fc715835b07da 0x1524116412d8196 0x50401285d107e2 0x1da4452877313f2) (w 0x1bc065876f0eae 0x16c43b889d3015a 0x328c38640258016 0x362c2e78481025a)) (q (w 0x32fc2a18a9d066e 0x274c3b488a51112 0x2c06585b10ee2 0x258409d40ad85c6) (w 0x57422480ad10ba 0x1f2c17190010f5e 0x35c438803d10ce 0x32c2d887730d7e))))) (q (q (q (q (w 0x179c06380cf0186 0x2c018809b016a 0x26e01880b50206 0x27a056c6031095) (w 0x97c74a828702e6 0x48c2d8877313f2 0x4d405380c701a6 0x16c4056800b0062)) (q (w 0x27e00580310136 0x2b65d783f50f4d 0x2a053c0a70061 0x3b7421d40b59dc2) (w 0x390c1438025080a 0x22943b989f91d2a 0x16c43b388970ed2 0x31c069806f0016))) (q (q (w 0x29c05a8edf04be 0x180c2d88769114a 0x27c00580310136 0x27c08180308017) (w 0x7438f400b8016 0x366c470849307e2 0x274c3b488f31e0e 0xfb4236401d8ee2)) (q (w 0x37a012c5890b16 0xc622884a11bf2 0x26e43c8073109d 0x27e424807310e1) (w 0x29e42e80731089 0x290a05ac1231091 0xa416040c784ca 0x1f2c03987bc819f)))) (q (q (q (w 0x35e014884281a7 0x12da06fc0290291 0x1e4c081c47708e2 0x4b61e88fa08247) (w 0x4d654f8c77002d 0x5060d1800b0385 0xb0c0a1c3750f91 0x2c436884f0136)) (q (w 0xd42618ccc828b 0xe60a284350072 0x51e0da89290019 0x360410d83bf0656) (w 0x4ec26583bb0aba 0x3fe401a84d90986 0x51421a818f0072 0x215a01acb890016))) (q (q (w 0x16e43b388c701d2 0x1b0c0ad820a8073 0x113445187af0042 0xa5406989e7160a) (w 0x114401884a10186 0x27c66f8b9f0586 0x1afc03981650072 0xd42dc87730cc6)) (q (w 0x116c47040218016 0x84c179403187e2 0x51600580eb0542 0x130413280970155) (w 0x2a1c231814500e2 0xa841a282a302b2 0xac41f287a101d6 0x16c43b986bf06ea)))))) (q (q (q (q (q (w 0x1e8204bc00b02ca 0xf4c8008017001e 0x243c312802d05a6 0x63c20c809710a2) (w 0x5942d887730d7e 0x8405a80350016 0x15c1be40219712 0x6443a40358016)) (q (w 0xd3a055c021012f 0x70441740b581da 0x2e7c2288df301ca 0x38466f414999be) (w 0x1bc0d38c4c81c3 0x840a4416784be 0x31aa0a4c00b0816 0x5220b9c06f04be))) (q (q (w 0x1c404a414981c2 0x2a1c1028135053e 0x2c0ad82a1028a 0x10b42608eb2812b) (w 0xbf424d8071105e 0x2c0ad818f077e 0x17e40d98932828b 0x2240a282d30456)) (q (w 0xa040c7813b012a 0x136426183c90996 0x22c05140958016 0x39452b8089105e) (w 0x63c04a80c301d6 0x136426183c90502 0xc3c6fa87ab02b6 0x524426810b0016)))) (q (q (q (w 0x229a044c02110ea 0x218c1af8367004e 0x1f1c101822901b2 0x18940ec802d0456) (w 0x21a40448877121e 0x8443a8149109a 0x3abc53f40898016 0x34e43e381a514ae)) (q (w 0x2dac187816f076e 0x97c037887510d2 0x25600580210112 0x36435c81a910c5) (w 0xb4c115820312c2 0x25443b890f005a 0x106426e808904be 0x8443a8149109a))) (q (q (w 0xa6455240218016 0xb600588bf15a2 0x226005805704a1 0x86010802d0155) (w 0x13ea016c5610c29 0x179c261813b0bf6 0x256005818f0042 0x31a051c18717fd)) (q (w 0x3ac00a82d100e2 0x2ae005815b094e 0xda407c80550021 0xc640488de702a6) (w 0x129c075801505a2 0x273a008c00b02b6 0x246370868b0b9e 0x31e13e80e5047d))))) (q (q (q (q (w 0x2d206cc30f03fd 0xd8411a40b58016 0x1414157853304ee 0xc3c6998d53059e) (w 0x1ab435f85cd0d46 0x231c3b488a50ee6 0x2d22085c5b50ece 0x150412e813b01d6)) (q (w 0x124c3718e6f04de 0x7c438f86dd0812 0xb4c16c854d0ace 0x273c0ff8b7b1ed2) (w 0xc3c0b48aab1a66 0x106426e85cd01d2 0x2294010818f0bce 0x61c05541458016))) (q (q (w 0x13447e687a10293 0x2c161815910a2 0x5f605e8fe082a7 0x27c0a980d305d2) (w 0x1afc3b48021028a 0x1d9c46387730d5a 0x25474041458b62 0x842f384d90276)) (q (w 0x5fe00580eb031e 0x1e940c8cfcd0291 0x5fe0ac817f10ce 0x157c1df80710311) (w 0xf1404a854102c2 0x56c26c84c30276 0x179c0bf87950f82 0x35643b78757112e)))) (q (q (q (w 0x42c0c783390cc6 0x1dcc356877113a6 0x51401085b50ece 0x2ed40be410b8016) (w 0x1afc2f3810b05d2 0x16d43b488a50ee6 0xa9428b410b8042 0x218c26c84c31c8a)) (q (w 0x1734615855f0ac2 0x8417484510816 0x51600582c30f8e 0x5f643b8bc320bd) (w 0x213422880b5028a 0x51c41741458216 0xeec2ae83bf0436 0x4ec14080950996))) (q (q (w 0x31a04ac4d90986 0xfd456b40c78016 0xb4419987ab1f26 0x5842d4831309fa) (w 0x842f3813904ba 0x2aa09dc00b01d6 0x4ec16985271f36 0x3ac02f8fcd02b2)) (q (w 0x2b7c43b818f0f8e 0x42c431814506be 0x2342f8413b8016 0x16542cc84051292) (w 0x7e407e8a3d0cb2 0x852046c2e906be 0x96c177854b0236 0x23bc337868f030a))))))) (q (q (q (q (q (q (w 0x1f4452808d019a 0x1d0c0d6813b05d2 0x1374431836706be 0x8408581f910d2) (w 0x179c04a800b028a 0x2c085818f0042 0x1f1a066cb89012b 0x42e00580cd0586)) (q (w 0x11f422e820d1885 0x28c4612827707a2 0xc3c4b6861512de 0x21a42e681a705d2) (w 0x254010817d00de 0x213422880b50216 0x96455d40b5819a 0x299c09e842d073e))) (q (q (w 0x102c22880b510c6 0x2d600580cd109a 0x4847cd82d3153d 0x1a424688330f56) (w 0xc3c45b887d0c56 0x56407585e70c06 0x432085c00b00de 0x5c1fa8d590ae6)) (q (w 0x21dc0088fcd0f56 0x1bc12f8b6b0216 0x17c7e38863086a 0x218c26c802101d6) (w 0x33404a80b51f8e 0x25406681db0016 0x61c264405f8042 0x2d6070805e812b)))) (q (q (q (w 0x33627c83491b01 0x59c070c03500bd 0x17c00180b5108e 0x14fc16f80cc816b) (w 0x33600580210bce 0x2d602f84570169 0x258a085c00b0585 0x2c94330803b0d7a)) (q (w 0x33406180eb01fa 0xb4c00180210bce 0xa14070818f07c6 0xee005805f00ae) (w 0x28a066c00b05e5 0x1f043d280eb118a 0x22dc40b80690916 0x8402f80031f8e))) (q (q (w 0x17c22b800b061e 0xea070c03b016a 0x388a05ac0b51f8e 0xaf43e0410d913a) (w 0xec0708867102e 0x8402f8003016a 0x2cf40a889ac8043 0xcfc27c403b8016)) (q (w 0x1a9472a405f89f6 0x292c005805f04ba 0x29414e40b58042 0xa32052c00b0042) (w 0x292070c30f034e 0x2c0c78057050a 0x46e2f18046814b 0x862090c00b0411))))) (q (q (q (q (w 0x2c11f413b8016 0x5160058192827b 0x9720a3c00b0495 0x2c14e41518016) (w 0x3ae00580ea82c3 0xa62072c00b01c9 0x2c07641678016 0x5f6005818081db)) (q (w 0x6520bfc00b04f5 0x2c0cb41818016 0x64e00582a0830b 0x8aa0cac00b03f5) (w 0x2c16f41978016 0x6d600582f48353 0xbea0ddc00b1179 0x2c00241bd8016))) (q (q (w 0x6fe0058304800b 0xd0a0e0c00b0489 0x2c13c41c38016 0x756005829683a3) (w 0x328201fc00b007d 0x2c21441d78016 0x776005846883b7 0xeda0f0c00b090d)) (q (w 0x2c00a41e58016 0x79e005842e802b 0x39a000c00b0001 0x2c10b40e78016) (w 0x7c600582d083d3 0x132a0fac00b0a7d 0x2c02b41fb8016 0x63e005818e80af)))) (q (q (q (w 0xada0c6c00b0319 0x2c06e41ff8016 0x80e0058e8481bb 0x14207fc00b01fd) (w 0x2c02240518016 0x2e00581d8808b 0x7662e9845d0c1d 0x231c29981030075)) (q (w 0x1d9c67488f3114a 0x842ee85b50ed2 0x2294282403b861e 0x81667e87c68207) (w 0x176420837500b9 0x6aa104c37501b5 0x1e4c3c586bf0206 0x11dc2e6830f096e))) (q (q (w 0x3f1c41a410388e2 0x9fc7418a488417 0x3f1c426420d835a 0xdc2d481fa8427) (w 0x63c01081dd02a2 0x30c09641dd8326 0x172c0a889091a66 0xe8c2a985ff16c6)) (q (w 0x115401a412d8326 0x79c2d58d46842b 0xea210bc1610276 0x162c2e9815f170e) (w 0xb435a87511b12 0xc3c0708561136e 0x3bec20e40e184be 0xfc419a87410b12)))))) (q (q (q (q (q (w 0xd740d6891b0ca2 0x98414685950ba6 0x1afc187815f1152 0x1d5c3b488f30ee6) (w 0x231c2b08ec30ede 0x386210cc5b30ece 0x86402e421b80ae 0x137406c82b101d2)) (q (w 0x1d9c46387730d7e 0x37fa074c0210b72 0x15842dc8767118e 0x1a2c6518be88433) (w 0x5a41548f6905b2 0xdd45bd80db0b9a 0x1dcc35686bf061e 0x1d9c4638769114a))) (q (q (w 0x876074885f0b72 0x124c78081af0229 0x2142a083c315b6 0x4b40da85ff0ec6) (w 0x10d43e3819316e6 0x33242b08869031e 0x174c2ca85930b96 0x218c43a830f1152)) (q (w 0x87410a8021107e 0xd7413088a6822b 0x13d45a3847911c2 0x10d408a80d1083e) (w 0x16542cb8cc910d2 0x218c18788a90ba6 0x85410e8021107e 0x4640af8f20822b)))) (q (q (q (w 0x1ab44a481070eae 0x1bf437986f90d7e 0x22a46648597022a 0x158443484351d86) (w 0x87410a830f10c6 0x45604584f0820f 0x37403880f10422 0x64c5b981b503d2)) (q (w 0x2da208cc15b0942 0x1eac08c87c714d2 0x1ce41588b7b0a1a 0x1e3435f86ad0cc6) (w 0x21d418781070f26 0x218c2b088690c06 0x354a083c215043a 0x2b12096c91b04ee))) (q (q (w 0x331c11c837f09a6 0x1ce44c083ed06ba 0x89e3c787570f1a 0x2ba115c27f1135) (w 0xc0c113812d08e2 0x23cc452875702be 0x6b40d786bf0d5a 0x267c3c9878b0f1e)) (q (w 0x1584434830f1152 0x41c010883f0b9a 0x8540c7821d10c6 0x68c0bf8150815f) (w 0x5c0188a26820f 0xd641b5819f06fe 0x157c2b385170a32 0x274c3b382b9086a))))) (q (q (q (q (w 0x1d9c46381170ee2 0x13e41dd83330b62 0x130c0fd8603031e 0x83a018c0af09b2) (w 0x14641b581b30282 0x41a0a0c5010a2e 0x32083c1bf0366 0x5040838d670486)) (q (w 0x85401888750316 0xeec1a980331496 0x180c010818f09f2 0x2bc26c84c303f6) (w 0x2d43568122801b 0x20fc434830f12d6 0x359c137819f0076 0x15746c081f303b6))) (q (q (w 0x7ec1dd800d0bce 0x13642618a4b09f2 0x840c78215015e 0x266a006c4350c06) (w 0x36c068806f1862 0x8412f81731072 0x4940a34031801a 0x16ac0a684f10152)) (q (w 0x61c6a3808b01ee 0xce2508b7301fe 0x6847b4859712d5 0x22e463889d061e) (w 0xac2054cec70019 0x5c43d58e9512e2 0x64c10b81590066 0x97c30184a116d6)))) (q (q (q (w 0x3ba019c003001a 0x20fc01980af9efa 0xc3c12f80a9012e 0xc4001800d0042) (w 0xce1f68eca8063 0x3a0c7d080d50025 0x23cc45289cf0606 0x694367853a8027)) (q (w 0x1d24159854d0056 0x1b4c76982a90396 0x159c00986b70cfa 0x22c5bd8b451556) (w 0x97c187889d118e 0x4e03785cd005a 0x68474e8e830445 0xaa475f87490066))) (q (q (w 0x196433d86f30ea2 0x97c18780130d6a 0x119c555401380de 0x227446382bf025a) (w 0x6642a486b50ace 0x9dc16c83251da6 0x10d400981eb03da 0x2a425a850b061e)) (q (w 0xc42e6802d0042 0x3d2006c00d04be 0x27e436b87490b0a 0xcf421086fd0df2) (w 0x46c6e1401381aa 0x93c09440318176 0x2a61e3884c8117 0x2d60648f4f16f5))))))))) (q (q (q (q (q (q (q (q (w 0x292c01d81dd0175 0x52c26c84c302b2 0x212407483750372 0xee010818f001a) (w 0x8401d850700e9 0x18ac1d5403b801a 0x11643018205116e 0x213441f8dc30176)) (q (w 0x34010803b0193 0xc3c04586088077 0x16bc05485611666 0x2b7c25a408b80ae) (w 0xdc09781f481b7 0x1f043d2819500ce 0x841878df515be 0x22c06d8439031e))) (q (q (w 0x18a426284c10176 0x2941698089006a 0xc2d7828500ae 0x34010818f0076) (w 0x273c0b5812c806f 0x15a444e88a513ea 0x3b4c0cc86b50d6e 0xee12f830f0b9a)) (q (w 0xdc0068ec71099 0x36e1108dc28117 0x22c06d80750191 0x11a03ac00d0042) (w 0x22e2d780a91c72 0x137405d80e10361 0x3401b80750006 0x3540bb40db8042)))) (q (q (q (w 0xb9c74e847707e2 0x2d469c901b05b2 0xc3c12f88b70076 0x2c2c037887d02de) (w 0x36c7e3883910be 0xdc03a80030116 0x20fa006c00d0042 0x18c07d403781ae)) (q (w 0x273c347827f0c72 0x19741558b7b0b2e 0x6b40d7889d114a 0x25a435a86b70d72) (w 0xee0fc8263064e 0x18e426802910a1 0x9fc1068365147d 0xe3a03ac3ff0bc6))) (q (q (w 0x11dc238867907de 0x152c3f685110132 0x2922045c26305ce 0x1d41d087430766) (w 0x178c1b3808b1e22 0x1d6184830d07fe 0x40a2045cf8301f9 0x4640f483070d62)) (q (w 0x12840c984d10f5e 0x133204cc159036a 0x56425080f3162e 0x3560498194816b) (w 0x2d414a80dd00fe 0x6d441587af00e2 0x65409840d782b2 0x3c403f813f0126))))) (q (q (q (q (w 0x1c435880b503ce 0x35c1838d590f5e 0x6d425086630d5a 0x2d62da877302b2) (w 0x130c06bc0211add 0x26431580b509b2 0x21440c7808b02b2 0x16d43b986ad0cc6)) (q (w 0x8400680370052 0xe1c04981d0816b 0x56403881870106 0x74409f89248107) (w 0x61c04183871786 0x5640da849f00e2 0xec3d5408382aa 0x24e43488630106))) (q (q (w 0x3c4405f89870221 0xd741b188f30eae 0x196c32f82e7066a 0x29fc56b8a910036) (w 0xc2411e8bc30202 0x1eac1fa8093060e 0x55404280831f26 0x21a443181b502b2)) (q (w 0xeec0aa8016810b 0x130c27c84fb202e 0xdc0c7808509b2 0x2c04b8021109a) (w 0x24e05a800d10ee 0x75404b847b0099 0xdc7be87c710ee 0x24c026c021001a)))) (q (q (q (w 0x3a0c1154093816a 0xaa4155856304ee 0x6b41b385e30c92 0x1ab435f835f0e86) (w 0x373c38088f30e12 0x221c0e840b587fe 0x61c1088017070e 0xb2c07c804f17c6)) (q (w 0x1c481f80b5060e 0x56436b851b002a 0xd7c6e78705094e 0x21a41ff843510c6) (w 0xd840fe805e802f 0x29043528f4f0796 0x9bc0cf82ad1396 0x1c00d8051058a))) (q (q (w 0x13ec1dd83530aba 0x136426184f91496 0x63c15385ef002e 0x21a403085e307fe) (w 0x32c21a845910ee 0x24c010800d006e 0x19c09781a8802f 0x1f2c3d7819501ae)) (q (w 0x23cc36b8c8d19ca 0x1c0438284c50982 0xd7c6e78089006a 0x219c1ff85e3014a) (w 0x2fe442882c11086 0xc1428057042a 0x34010818f002e 0x28dc36b802e802f)))))) (q (q (q (q (q (w 0x6040c2806c805f 0xc745f08632806b 0x85c16981930136 0x395c0d2817110ce) (w 0x8945b5874916fe 0x10d404f825f0116 0x274c3b488a513f2 0x3afc3b787570ee2)) (q (w 0x1bc2d987730cc6 0x3401b80290942 0x70a028c0170042 0x8f45e182ad04de) (w 0x19ec44e8ead060e 0x21dc5b5825f0e92 0x218c0d3800d02b2 0x70a02fc01700a2))) (q (q (w 0xc646f3814f0b4a 0x85a030c1950242 0x74201ac061006a 0x70c0a285a51bce) (w 0x17c5b580351786 0x21dc24f801702b2 0x144026800d00a2 0x8406f851c806b)) (q (w 0x14601a8017001a 0xbe6ac802f0cbd 0xd4c1088aa70499 0x14c0248be30d82) (w 0x3e4027800700aa 0x5426c80210596 0x56253903f02b2 0x58413780c319c1)))) (q (q (q (w 0xb340c081210276 0xbc1ef8015060e 0x5c5b5804d08b2 0x21dc0288037109a) (w 0x34010803501be 0xab41b18288802b 0x3ab418480910c66 0x15942b180131d7e)) (q (w 0x43433083031402 0x23cc452889d1292 0x1d2433e867b0d06 0x210c0e7801900de) (w 0x219c0d388710042 0x1154250825f0006 0x4e0068017002a 0x97c0098f830a29))) (q (q (w 0x844218867034e 0x5400b8003001a 0x4c0e980148027 0x3426d88508027) (w 0x5c00980150006 0x344c2af810c801b 0x1d2433d8ead060e 0x5c313825f034e)) (q (w 0x1e92009c015001a 0xbe0348021826e 0x840378c791afd 0x129c1838d130abe) (w 0x1f040ac802f02b2 0x129c00c8013102e 0x3431380b303aa 0x3600a8003002e))))) (q (q (q (q (w 0x3c407b8115011d 0x2dcc0c9818703d2 0x56c25081b500e2 0x2ec06780308027) (w 0x340c981bc802b 0x39407680f0802f 0x9b43668c928043 0xf44249870f0e32)) (q (w 0x7640e389091a66 0xbe19d8889061e 0xd546ee83bd128d 0x1bd2003c00d000e) (w 0xb2201ac3410a8a 0x114420584a119f2 0x1ccc16981ba8093 0x40c0d5896f0dfa))) (q (q (w 0x20fc19d85cd04ae 0x315a026cb6b10d2 0x1940e48631034e 0x11f423a8076809f) (w 0xc3c4b78c2b1846 0x21a4028c5cd05d2 0x3ac3e340538f8e 0x15616982e9028e)) (q (w 0x66a02fc5ab0379 0x4e40228151043e 0x7da022c00d01d6 0x17c0e04061801a) (w 0x11202fc00d032a 0x18400c40458b56 0x1a60b3811e80cf 0x1b620e811d0841)))) (q (q (q (w 0x1de006817310a5 0x97c0b98b492055 0x2d243e1859e8113 0x22e2a182e90912) (w 0x2743c583770eb5 0x2c8a047cc331c92 0x20dc1878e491192 0x342e687bf10a6)) (q (w 0x20ac00987a28127 0x216c18783750f7e 0x276006860310aa 0x6347988ba306a1) (w 0x1c41c481e701e2 0x86425081b510ca 0x1eb40a1810b02ba 0xac418786030c56))) (q (q (w 0x86410440a5801a 0x180c3b388c7022e 0x7405040b5861e 0x109401a841d185a) (w 0x23cc16981ef005e 0x1dc44e987691112 0x180c3b388c7022e 0x1741ba87fb0676)) (q (w 0x29405a85010092 0x1afc18782b116f6 0x231c08b87730d5a 0x180c04e85b30ece) (w 0x359200ec30f09ca 0x47c00385ff097e 0x37cc22880211922 0x1e0068cdf173e))))))) (q (q (q (q (q (q (w 0x75c32f86d701e9 0x167c1638ff50b0e 0x1c335883f0676 0x266c1698651049e) (w 0x1f1c19182e505ae 0x180c15887ab0026 0x216426a809710d2 0x158430481af035a)) (q (w 0x3262003c00d061e 0xa4c1d68cb71fde 0x22a476185970ba6 0x22243ab8b7b198e) (w 0x1aec44e8949118e 0x6b400386b50d6e 0x21642b084d50c12 0x1e006830f10d2))) (q (q (w 0x1da433188f303fd 0x3c1a010c33b0ee6 0x197c05088e10dae 0x7fc036847908e6) (w 0xbe19d82e516aa 0xba01ac9e71fe9 0x19644798889118e 0x266c12a80350cb6)) (q (w 0x1f1c41f832301a2 0xac43d580130092 0x25c43488590c06 0x740038863061e) (w 0x4c3e3402f801a 0xcec58881ff0f56 0x260432e8049107e 0x1adc35c88f31112)))) (q (q (q (w 0x180c0038863005e 0x3400e809710b2 0x6940278e6c800f 0x1243a48033107e) (w 0x26044c7875716f6 0x1ad435c86bb113a 0x5cc431806f1d8a 0x2164187800704be)) (q (w 0xfa003c00d003a 0x1c419988eb031a 0x1ec649838900b2 0x16042de87a30f7e) (w 0x124c73781d90a86 0xba42a686cf0e3e 0x229446389d302d2 0x14cc2b485670d7e))) (q (q (w 0x1dcc3b487670ee2 0x2c042d98ce91056 0x179c301830f01b2 0x4e763800d000e) (w 0x79c07883f90265 0xe240da800f099a 0x5742cf88630942 0x179c31582b10f56)) (q (w 0x21642a188690c06 0x34085883f061e 0x2334596810e803b 0x231c4528b45139e) (w 0x150c2e686b50d6e 0xbc026801c805f 0xc3c029810b107e 0x1c009885910d2))))) (q (q (q (q (w 0x9ac10d4007801a 0x3422a80030032 0x7600681128027 0x1e8a019c16d000d) (w 0x1e4c35f82b1012a 0x24c1878e4902b2 0xd600680b910a6 0xb4c22686ad01b9)) (q (w 0x1e404583590f26 0x12d42878c331c92 0x179c22a85af0006 0xfe18780070026) (w 0x28a026c30f0209 0x1343e087a50942 0x7401780510562 0x12c001830f007e))) (q (q (w 0xd4003801308aa 0x1154001804b0066 0x214a00ec0070026 0x5ea016c00d005a) (w 0x2c2429086a50cfa 0xb9c08585690ace 0x40ac044891f0a16 0xc942f3830f02e6)) (q (w 0x74016825f0a86 0x4c2e685af0006 0x1844274007800e 0x80c5f34013800e) (w 0x2fc4335817d003e 0xb9c48d88890ca2 0x15a42b3876905b2 0x31642d9812b08ba)))) (q (q (q (w 0x21244268b0119d2 0x21140098543061e 0x211a00ec00d000e 0x150c00e8003011e) (w 0x1c42280130b9a 0x2a2009c00d061e 0x4c12f84371cce 0x1e0068007108a)) (q (w 0x4e328866b02f9 0x159c70b401d8056 0xc03b401f800e 0xb6006803910b2) (w 0x1ab439c8e631aa5 0x6472487930f1a 0x214c016805715a2 0x1c42c8003061e))) (q (q (w 0x7da016c00d0072 0x34003802f886a 0xd66e380068067 0xfe4665813306a9) (w 0x122c00784cd030e 0x5646fa88b70f56 0x1c187803901d6 0xba4621403f801a)) (q (w 0x18ac187803f0f8e 0x17343018057007f 0xe401980970a86 0x180c01f404d805a) (w 0xcc04b85430b9a 0x2eda01fc02d0072 0x5c41698a29156e 0x16ac0f08333028e)))))) (q (q (q (q (q (w 0x115c07580cd0866 0xd45a48c52809f 0xe404b8543061e 0x13401f8003009e) (w 0xb401c8033012e 0x2c7c31480688067 0xfe0068b6b08ae 0x166c13b84230759)) (q (w 0x354c00f848d00ca 0x231c45a8889131e 0x1adc35c81a1113a 0xc3c4cd89690d6a) (w 0x1c01f8ad110d2 0xcc12f802d0072 0xb4c0ac8044803f 0x97c044902b019a))) (q (q (w 0x115c0018039012e 0xfe019801f005a 0x1f1c2d581590379 0x40ac16982e900aa) (w 0x7c04b803f16d6 0xe4016803304be 0x10d4064401f801a 0xb600f8039000e)) (q (w 0xce003843500cd 0x1c0018adf10a5 0x15a448f403f801a 0xc3c16c901b08da) (w 0x123c01c80350a16 0x11600388b7091a 0x40ac7db827708d9 0x49c247848d008a)))) (q (q (q (w 0x142c41c8b0b116e 0x1c21a803f006a 0xcc2e680030072 0x29a003c01f005a) (w 0x1c00688591ff2 0x5c6ac8a94803f 0x140c3fd4017800e 0x34c4518d6b0e9a)) (q (w 0x135443584af002e 0x22243b986630d7e 0x16cc3b389490ed2 0x1c039840b013e) (w 0xce4003809b00c2 0x16cc3b889d30ece 0x34a016c007003e 0x178c43c80210132))) (q (q (w 0xb401b80150052 0x1dcc3b486ad1112 0xb6003801f0b66 0x21dc019c0b11099) (w 0x9240cb85fc806b 0x213465690490c4a 0xe643a88770bb2 0x21d40178007005a)) (q (w 0x54a016c00d005a 0x140c6f0402f800e 0xe4a01fc62f017a 0xdc19d8ebb1936) (w 0x323c01f80d3005e 0x23cc444894913a6 0x1d9c3b886bf0cc6 0x27c2d987730ed2))))) (q (q (q (q (w 0x1c016801f09aa 0xb641848322807f 0x1c01f8034808b 0x2134042802c806b) (w 0x21dc01a80370a02 0x2d5a026c007007e 0x1343e38f7d08f6 0xfc01a80370676)) (q (w 0xd6003801f005a 0x17dc2e787f11c55 0x4c17389cf1892 0xd2009c543165a) (w 0x1d401d403f9dca 0xd7c03583968077 0x13e0c88876809b 0x1343d58087006e))) (q (q (w 0x1c01f801f006a 0x2340158fdc80a3 0x1e6c6138c8f0122 0x1f40e68889114a) (w 0x1443e382e90a86 0xd9c43484d503f2 0xd41af8743035a 0x7e01f801f005a)) (q (w 0x102c00b82bb01a5 0x1afc3318851006e 0x1c43885b50ee6 0x9041f98706802f) (w 0xe243d7806b160a 0x34c0da80f10082 0x7c43388290042 0x1da4444866310a2)))) (q (q (q (w 0x21743b9877113a6 0xd60068007005b 0x1c40e282070045 0xc24021815700fe) (w 0xaac15687af061a 0x39c0a8826f1ab2 0x63401080d30326 0x7c00b80350012)) (q (w 0x1da444486630d5a 0x16d43b9877113a6 0x34003885d10e2 0x8e0248866802f) (w 0xd60038851003e 0x1c01a802d006d 0x3540f4402d801a 0x16c03587af00fe))) (q (q (w 0x1c0ac885d0482 0x3040c4403f801a 0x2f0403f80710a86 0x166c2c987af0556) (w 0x1b8433681d71ab2 0x3aec0698159007e 0x2400d88290042 0xd401b87db005a)) (q (w 0x274c3ab801710f2 0x198c4798889114a 0x1da43b8876f0d5a 0x21c400f85b50ee6) (w 0x26006800710ba 0x165401583910025 0x2a743cd88f50452 0x3c09a82d3032a)))))))) (q (q (q (q (q (w 0x21e4438862b0a86 0x1da4452888902ca 0x1dbc3ab8767112e 0x3ac0ad885d0b6a) (w 0x3400380370f96 0x198c6ac87af0576 0x32c2da87730d7e 0x2600388710012)) (q (w 0x309a007c1b703e1 0x1f8c12a879b003a 0x18bc022854305d2 0x34a00bc8a51112) (w 0xaec0038029005e 0x16cc3b986bf0cc6 0x6e0038009013e 0x3f346ac81490f49))) (q (q (w 0x2aa00ec0290f82 0x3f346ac87ad1eba 0x39bc0c140218052 0x42468c84070e2e) (w 0x2ae407e9019000a 0x22243b986630d5a 0x1d9c44b8769114a 0x1600385430b6a)) (q (w 0x356400780ad0f46 0x1dbc3ab80eb0042 0x16d43b98663003a 0x34014841902ca) (w 0x1efc3e18004803b 0x106400f801d0102 0x6c004802900e6 0x21547fa4005801a)))) (q (q (q (w 0x167421e837903ae 0x383433782ad0b36 0x4064062886f11de 0x1407e81011ec2) (w 0x198c35686bf003e 0x225c3b488890ee6 0x3400d85b50ece 0x14085884c800b)) (q (w 0x2e5c04187aa8013 0x2425a800b10ea 0x213400f887710b2 0x26003800d000a) (w 0x6e00380050071 0x127c10082370969 0x213400487c70036 0x7c002887710b2))) (q (q (w 0x3562004c00d000e 0x1eaa00dc80f16ea 0x7dc43a801b009e 0x1442c8009086a) (w 0x9200ec007001a 0x172c3ab86210abe 0x2a7435d833708ea 0x5c61384a70bee)) (q (w 0xc1c186807d114a 0x743e382e918a6 0x150c43b886903f2 0x2421a81f710ea) (w 0x1c006800510b2 0x3f44ba865a802f 0x1eac061800e803b 0x218c43b8b97003a))))) (q (q (w 0xa9c3e38435002a 0x216400f8017096a 0x1c00680050012 0x1422b842c800b) (w 0x3b425081628013 0x26002840b0012 0x5fc09e819d0275 0x93c13282670346)) (q (w 0x1ebc0cf807103be 0x21441af804d0e86 0x210c01e80c70012 0x1402b800310ce) (w 0x15c4568009800e 0xf800a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1878102208072687701),(1,2040039),(2,2031656),(3,127),(4,17046339624),(5,17114833053),(6,229),(7,14294876200),(8,631419243840518893780704927889),(9,34714767708308335775031575896866274907725504937988),(12,16913473660),(13,8389435409),(17,1144032517147312230),(19,124831036756716159261925446),(20,17114497145),(24,963886876812312661),(25,1148554258716491862),(27,136353669955668),(29,4612163456618577174545),(35,136903559970902),(37,16711901399),(43,16711622696),(47,959367887377924253),(48,2072790),(49,1117010369560166486),(57,17114521721),(75,16912449656),(77,1134976383652405334),(83,1026889992394014806),(84,117655798071382),(87,74959156740736694901669929),(89,17114800347),(91,1035953265332379689),(113,9408960991557367545872),(117,14295474325),(133,14430150813),(141,136903559970901),(154,7600905323069748445329),(155,1153043565028573329),(188,1026938368556703785),(195,14631444625),(202,12685000861),(230,486445391383552079),(241,128108541542441),(242,139102516609181),(251,16980410582),(261,963886875402731561),(265,1117010363385962537),(269,139104932782120),(274,202332151865385),(283,68726255427613),(339,5839167517),(366,76774980881801156395933822),(374,139104932921560),(407,563006585048473629),(412,1860166974467530839),(435,6912925703),(439,1026938377012428841),(495,1117010369560313872),(505,30830781623002576042762246),(510,107603770026725006237483076),(531,228705666981956),(549,38085258954455229361668140),(602,116556286443604),(621,1144040757645729833),(623,486444290798125097),(645,8053940326),(759,1117010369560412188),(800,563005484463104020),(818,140202229760160),(888,1950116915854942214),(929,56630687875110),(932,162730942472230),(939,3481969),(941,1878069771003273284),(1007,309517050082199019189569093673),(1032,1657393389731881001),(1035,8388943901),(1044,1144039658134085701),(1088,188022797295701),(1106,3416445),(1138,563005484933226578),(1178,140204444549335),(1257,3514697),(1272,180324605132841),(1400,59378191638545),(1430,208915598770235),(1461,16644513833),(1470,544961945942671368),(1471,544961945942654984),(1476,991273),(1483,68726255427601),(1525,991240),(1556,1148548762098712766),(1564,180326685523973),(1622,140204712845502),(1645,1603350193733673028),(1742,140751448309855),(1755,140754200363221),(1777,140204444410040),(2019,6912925737),(2042,11807177273346980290566)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2752834 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x3c420821b03ed 0x138a00ac00d000a 0x1d447fa8c390026 0x1de432c86d10e52) (w 0x129c0d680270d6a 0xd7c1b381cd0e86 0x150c3138de3106a 0x20e441d883709aa)) (q (w 0xc0048015001e 0x26006800500ae 0x1408d821b0031 0x128416e400f8012) (w 0xce4428804b08aa 0x1ebc36987cb02ae 0x2e5c00082370e52 0x219c42e882907fa))) (q (q (w 0x3400380030bce 0x1e8c0ac81368027 0x129c153803b0f7e 0x378c31380b3108a) (w 0x34001885510a6 0x15c6f18012802b 0x5e004800f000a 0x1ca419c80e30f79)) (q (w 0x8dc5cb833b19b6 0x61c6ce401d800e 0x189c059888102ba 0x743e080a90f4a) (w 0x8dc3698701002e 0x4c00a8b970002 0x2400780570b5e 0x4d2002c0050006)))) (q (q (q (w 0x262b98575032a 0x36da007c3191851 0x34001862703c6 0x2e240024013800a) (w 0x340538858802b 0x3f1c0024017800e 0x44007805e803b 0x1bc2007c4a702b6)) (q (w 0x1f2c3b981a50342 0x21dc0f285b116fa 0x1bc12f887110f2 0x46003800516d6) (w 0x3403981f70135 0x460088033000e 0x25a004c009001d 0x4421a806117d6))) (q (q (w 0x8a007c00500de 0x21dc4288b7d034e 0x2042008c005000e 0x1d5c59682250896) (w 0x69c0d088a513a6 0x1da43b8876f02ea 0x97c2d88b7f16fa 0x14003854300de)) (q (w 0x97c00b80110066 0x46002800f00de 0x5e003801510ed 0x1eac07581590011) (w 0x218c40b801b0f8e 0x5c00a88590426 0x2dac0078011086a 0x1c0068005006e))))) (q (q (q (q (w 0x11c22a82ec8013 0xcbc3e5400f8032 0x217442888670216 0xc0f1800f0026) (w 0x460068005000e 0x78c421893506dd 0x3400280090006 0x460048011000e)) (q (w 0x1c001801309b5 0x82c25a4013800a 0x16bc00884350026 0x1064004c0050012) (w 0x6940d383f28023 0x19f4369874913e2 0x2dac3208001084e 0x150c12f84350676))) (q (q (w 0xa442c800b012e 0x340028009002e 0xc1c05740018022 0xa412f8875195a) (w 0x240028001002e 0x1f1c42c82370022 0x2400b80290002 0x1992000c00d0022)) (q (w 0x57422c84df07d6 0xcec2a18af107be 0x5c014803110b2 0x4400480050002) (w 0x11ec472400b801a 0xc41ff800b0bde 0xa442c800100c6 0x1c0088009002e)))) (q (q (q (w 0x1d6c0074001801a 0xcec3a481e30cfa 0x219c42e8435034e 0x34000825f0006) (w 0x1e0038009000a 0x1c49a800303c5 0x1e00680050002 0x34004800502f2)) (q (w 0x400180b68017 0xe002800d0016 0x1f7a006c01d0015 0x1c1ff811b0676) (w 0x342d7850b0006 0x24002800b0002 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h11 h12 h16 h27 h28 h32 h33 h36 h44 h52 h56 h58 h59 h64 h79 h100 h110 h112 h122 h123
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752834 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4026,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1069 85),(R u57 Z2070 57),(R (R Z3210 u110 110) u122 122)⟩,⟨Z285,Z1288,(R Z2351 u48 48),Z3512⟩,⟨(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),(R Z1547 u96 96),Z2594,Z3718⟩,⟨Z904,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u56 Z2862 56),Z3877⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4049,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1109 85),(R (R Z2141 u44 44) u58 58),(R Z3263 u123 123)⟩,⟨Z395,(R Z1338 u122 122),(R u112 (R u79 Z2415 79) 112),Z3570⟩,⟨(R Z694 u16 16),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2675,Z3763⟩,⟨(R u27 Z941 27),(R u101 (R Z1904 u69 69) 101),(R u121 Z2939 121),Z3908⟩⟩,⟨⟨⟨Z88,Z4122,Z88,Z88⟩,(R u85 Z1158 85),Z2200,Z3333⟩,⟨Z455,(R u85 Z1475 85),(R u112 Z2478 112),Z3620⟩,⟨(R u79 Z762 79),Z1729,Z2753,Z3810⟩,⟨Z992,(R Z1957 u110 110),Z3098,Z3954⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4149,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u56 Z1201 56),(R u37 Z2285 37),Z3437⟩,⟨Z491,(R u32 Z1512 32),(R (R Z2562 u52 52) u58 58),Z3665⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1774 36),(R u56 Z2811 56),Z3835⟩,⟨Z1037,(R u101 Z1996 101),(R u121 Z3144 121),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4031,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1077 21),(R Z2086 u33 33),Z3231⟩,⟨(R Z298 u69 69),(R (R Z1310 u28 28) u58 58),(R Z2355 u48 48),Z3519⟩,⟨(R (R Z644 u5 5) u15 15),(R u32 (R u27 Z1554 27) 32),(R (R Z2616 u52 52) u59 59),Z3724⟩,⟨Z920,(R u37 Z1875 37),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3881⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4090,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1129,Z2158,(R u112 Z3302 112)⟩,⟨Z403,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2420,Z3577⟩,⟨Z705,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R Z2696 u100 100) u120 120),Z3775⟩,⟨Z946,(R u37 Z1908 37),(R u121 Z2943 121),Z3913⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4127,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1170 85),(R Z2219 u123 123),Z3341⟩,⟨(R u12 Z463 12),(R u85 Z1487 85),(R u112 (R Z2483 u110 110) 112),Z3641⟩,⟨(R u79 Z770 79),Z1755,(R u56 Z2767 56),Z3820⟩,⟨(R (R Z1014 u28 28) u52 52),(R u37 Z1961 37),(R (R Z3102 u122 122) u123 123),Z3959⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4156,(R u12 Z158 12),(R u12 Z158 12)⟩,(R (R Z1230 u96 96) u120 120),(R u101 Z2313 101),Z3452⟩,⟨Z503,(R u32 Z1516 32),(R Z2566 u58 58),Z3674⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1791 u33 33),(R u56 Z2815 56),Z3859⟩,⟨(R u21 Z1044 21),Z2009,Z3166,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4039,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1083 21),(R u121 Z2102 121),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u79 Z334 79),Z1316,(R Z2403 u48 48),Z3525⟩,⟨Z650,(R u32 Z1562 32),Z2630,Z3747⟩,⟨Z925,(R u101 Z1889 101),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3885⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4100,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1140 21),(R (R Z2168 u110 110) u122 122),Z3319⟩,⟨(R u65 Z434 65),(R (R u27 (R Z1367 u11 11) 27) u59 59),(R u79 Z2426 79),Z3602⟩,⟨Z718,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2710 21) 37),Z3782⟩,⟨Z959,(R u37 Z1915 37),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3941⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4132,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1187 32),(R u112 Z2250 112),Z3403⟩,⟨(R u12 Z472 12),Z1496,(R u112 (R Z2487 u110 110) 112),Z3652⟩,⟨(R u79 Z774 79),(R Z1759 u100 100),Z2778,Z3826⟩,⟨Z1023,(R u37 Z1972 37),(R u57 Z3112 57),Z3983⟩⟩,⟨⟨⟨Z173,Z4160,Z173,Z173⟩,(R u57 (R u27 Z1239 27) 57),Z2335,Z3496⟩,⟨(R Z507 u76 76),Z1525,Z2580,Z3703⟩,⟨Z883,Z1811,Z2832,Z3863⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u56 (R u36 Z2023 36) 56),(R (R Z3180 u58 58) u64 64),Z4013⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4044,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1104 85),Z2117,(R Z3258 u123 123)⟩,⟨(R u79 Z344 79),Z1326,(R u112 Z2411 112),Z3564⟩,⟨Z688,(R u79 Z1599 79),(R Z2642 u123 123),Z3754⟩,⟨Z930,(R u101 Z1894 101),(R u57 Z2926 57),Z3900⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4117,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1144 21),(R (R Z2191 u44 44) u59 59),Z3325⟩,⟨(R u65 Z446 65),Z1447,(R u112 Z2467 112),Z3616⟩,⟨(R Z723 u110 110),(R u36 Z1725 36),(R u101 (R u85 Z2736 85) 101),Z3787⟩,⟨(R Z983 u91 91),(R u101 Z1935 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3948⟩⟩,⟨⟨⟨Z139,Z4145,Z139,Z139⟩,(R u56 Z1195 56),(R (R Z2273 u76 76) u100 100),Z3432⟩,⟨Z477,(R u32 Z1504 32),(R u121 Z2516 121),Z3658⟩,⟨(R u112 (R u79 Z807 79) 112),Z1765,Z2799,Z3830⟩,⟨Z1030,(R u101 Z1986 101),(R u121 Z3132 121),Z3996⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4167,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,(R u57 (R u27 Z1251 27) 57),Z2347,Z3506⟩,⟨(R (R Z562 u76 76) u91 91),Z1543,(R Z2589 u122 122),Z3712⟩,⟨Z898,(R u36 Z1822 36),Z2852,Z3873⟩,⟨(R u85 Z1064 85),(R u112 Z2052 112),(R (R Z3205 u110 110) u122 122),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4027,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1073 85),(R u57 Z2074 57),Z3211⟩,⟨Z287,Z1293,(R Z2352 u48 48),Z3514⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R Z1548 u96 96),Z2610,Z3719⟩,⟨Z906,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u56 Z2863 56),Z3878⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4082,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1111 85),(R Z2142 u58 58),Z3291⟩,⟨Z400,(R Z1339 u122 122),(R u112 Z2416 112),Z3572⟩,⟨Z698,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2677,Z3765⟩,⟨Z942,Z1905,(R u121 Z2940 121),Z3910⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4123,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1159 85),Z2201,Z3335⟩,⟨Z459,(R u85 Z1478 85),(R u112 Z2479 112),Z3632⟩,⟨(R u79 Z764 79),Z1730,(R u56 Z2764 56),Z3816⟩,⟨(R Z1010 u28 28),Z1958,(R (R Z3099 u122 122) u123 123),Z3955⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4151,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u56 (R u32 Z1202 32) 56),(R u37 Z2287 37),Z3439⟩,⟨Z492,(R u32 Z1513 32),(R (R Z2563 u52 52) u58 58),Z3666⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1775 36),(R u56 Z2812 56),Z3841⟩,⟨Z1038,(R u101 Z1997 101),(R u121 Z3150 121),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4032,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1078 21),(R u121 Z2093 121),(R (R Z3232 u59 59) u64 64)⟩,⟨(R u79 Z331 79),(R (R Z1311 u28 28) u58 58),Z2382,Z3521⟩,⟨(R u79 Z645 79),(R u32 Z1557 32),(R (R Z2618 u52 52) u59 59),Z3742⟩,⟨Z922,(R u37 Z1876 37),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3882⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4093,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1130 21),(R (R Z2164 u110 110) u122 122),(R (R Z3312 u96 96) u120 120)⟩,⟨Z404,(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),(R u79 Z2421 79),Z3578⟩,⟨Z708,(R u101 (R u65 Z1692 65) 101),(R (R Z2698 u100 100) u120 120),Z3776⟩,⟨(R u27 Z953 27),(R u37 Z1910 37),(R u121 Z2944 121),Z3915⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4128,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1171 85),(R Z2220 u123 123),Z3372⟩,⟨Z466,(R u85 Z1488 85),(R u112 (R Z2484 u110 110) 112),Z3644⟩,⟨(R u79 Z771 79),Z1756,(R u56 Z2768 56),Z3822⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 Z1969 37),Z3105,Z3960⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4157,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R (R Z1233 u96 96) u120 120),(R u101 Z2316 101),Z3488⟩,⟨Z504,Z1518,(R (R Z2567 u52 52) u58 58),Z3677⟩,⟨(R u85 (R u65 Z868 65) 85),Z1808,(R u56 Z2816 56),Z3860⟩,⟨(R u21 Z1046 21),Z2011,Z3167,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4040,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1085 21),(R u121 Z2106 121),Z3239⟩,⟨(R u79 Z335 79),Z1317,(R (R Z2404 u15 15) u48 48),Z3528⟩,⟨Z651,(R u27 Z1566 27),Z2636,Z3749⟩,⟨Z926,(R u101 Z1890 101),(R u57 Z2923 57),Z3886⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4102,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1141 21),(R (R Z2169 u110 110) u122 122),Z3321⟩,⟨(R u65 Z437 65),Z1435,(R u79 Z2427 79),Z3613⟩,⟨(R Z719 u110 110),Z1712,(R u37 (R u21 Z2716 21) 37),Z3783⟩,⟨Z969,Z1931,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3942⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4141,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u56 Z1189 56),Z2252,Z3410⟩,⟨(R u12 Z473 12),Z1500,Z2488,Z3653⟩,⟨(R u79 Z775 79),(R Z1760 u100 100),Z2796,Z3827⟩,⟨Z1026,(R u37 Z1974 37),(R u57 Z3117 57),Z3984⟩⟩,⟨⟨⟨Z179,Z4161,Z179,Z179⟩,(R u57 Z1242 57),Z2336,Z3500⟩,⟨(R Z509 u76 76),Z1532,Z2583,Z3707⟩,⟨Z894,(R Z1813 u100 100),Z2849,Z3864⟩,⟨(R u85 Z1060 85),(R u36 Z2024 36),(R (R Z3181 u58 58) u64 64),Z4014⟩⟩⟩,⟨⟨⟨⟨Z35,Z4045,Z35,Z35⟩,(R u85 Z1106 85),Z2135,(R Z3259 u123 123)⟩,⟨(R u79 Z346 79),Z1328,(R u112 (R u79 Z2412 79) 112),Z3566⟩,⟨Z689,(R (R Z1601 u91 91) u96 96),(R Z2644 u123 123),Z3755⟩,⟨Z932,(R u101 Z1895 101),(R u57 Z2927 57),Z3901⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4118,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1154,(R (R (R Z2193 u11 11) u44 44) u59 59),Z3327⟩,⟨(R u65 Z447 65),(R u21 Z1449 21),(R u112 Z2468 112),Z3617⟩,⟨(R u79 Z751 79),(R u36 Z1726 36),(R u101 (R u85 Z2742 85) 101),Z3789⟩,⟨(R Z988 u91 91),(R u101 Z1937 101),Z3095,Z3950⟩⟩,⟨⟨⟨Z141,Z4146,Z141,Z141⟩,(R u56 (R u32 Z1197 32) 56),Z2276,Z3433⟩,⟨Z478,Z1507,Z2537,Z3660⟩,⟨(R u112 (R u79 Z812 79) 112),(R u36 Z1770 36),(R Z2802 u120 120),Z3831⟩,⟨Z1033,(R u101 Z1987 101),(R u121 Z3137 121),Z3997⟩⟩,⟨⟨Z247,(R u121 Z1268 121),Z2348,Z3508⟩,⟨(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),Z1544,(R Z2591 u122 122),Z3713⟩,⟨Z899,(R u36 Z1825 36),(R Z2854 u120 120),Z3874⟩,⟨(R u85 Z1065 85),(R (R Z2060 u100 100) u120 120),(R Z3206 u122 122),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4028,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u85 (R Z1075 u69 69) 85),(R u57 Z2076 57),Z3225⟩,⟨Z288,Z1296,(R Z2353 u48 48),Z3515⟩,⟨Z618,(R Z1550 u96 96),Z2613,Z3721⟩,⟨Z907,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u56 Z2869 56),Z3879⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4084,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1112 85),(R (R Z2143 u44 44) u58 58),(R u112 Z3293 112)⟩,⟨Z401,(R Z1340 u122 122),(R u112 (R u79 Z2417 79) 112),Z3574⟩,⟨Z702,(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2682,Z3773⟩,⟨(R u27 Z944 27),(R u37 Z1906 37),(R u121 Z2941 121),Z3911⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4125,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1166 85),Z2211,Z3337⟩,⟨(R u12 Z460 12),(R u85 Z1481 85),(R u112 Z2480 112),Z3635⟩,⟨(R u79 Z766 79),Z1732,(R u56 Z2765 56),Z3817⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z1959 37),(R (R Z3100 u122 122) u123 123),Z3956⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4152,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1214,(R u37 Z2290 37),Z3447⟩,⟨Z495,(R u32 Z1514 32),(R Z2564 u52 52),Z3668⟩,⟨(R u21 (R u1 Z847 1) 21),Z1782,(R u56 Z2813 56),Z3854⟩,⟨Z1039,(R u101 Z1998 101),Z3155,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4033,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1080 21),(R u121 Z2096 121),(R (R Z3233 u59 59) u64 64)⟩,⟨Z332,(R (R Z1312 u28 28) u58 58),Z2394,Z3522⟩,⟨(R u79 Z647 79),(R u32 (R u27 Z1558 27) 32),(R (R Z2619 u52 52) u59 59),Z3745⟩,⟨Z923,(R u37 Z1885 37),(R u56 (R Z2882 u52 52) 56),Z3883⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4094,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1131 21),(R (R Z2166 u110 110) u122 122),Z3317⟩,⟨Z405,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),(R u79 Z2424 79),Z3579⟩,⟨Z709,(R u101 (R u65 Z1698 65) 101),(R (R Z2699 u100 100) u120 120),Z3778⟩,⟨(R u27 Z954 27),(R u37 Z1911 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3916⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4130,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1180,(R Z2221 u123 123),Z3399⟩,⟨(R u12 Z470 12),(R u85 Z1490 85),(R u112 (R Z2485 u110 110) 112),Z3647⟩,⟨(R u79 Z772 79),Z1757,Z2770,Z3823⟩,⟨Z1017,(R u37 Z1970 37),(R u57 Z3106 57),Z3981⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4158,(R u36 Z160 36),(R u36 Z160 36)⟩,(R (R Z1234 u96 96) u120 120),(R u101 Z2320 101),Z3491⟩,⟨Z505,Z1519,Z2574,Z3680⟩,⟨(R u85 (R u65 Z873 65) 85),Z1809,Z2823,Z3861⟩,⟨(R u21 Z1050 21),(R u56 (R u36 Z2017 36) 56),Z3178,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4042,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1102,(R u121 Z2109 121),Z3240⟩,⟨Z336,Z1322,(R (R Z2406 u15 15) u48 48),Z3540⟩,⟨(R u79 Z657 79),(R u27 Z1571 27),Z2639,Z3752⟩,⟨Z927,(R u101 Z1891 101),(R u57 Z2924 57),Z3896⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4114,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1142 21),Z2170,Z3322⟩,⟨(R u65 Z440 65),(R (R (R Z1441 u76 76) u91 91) u96 96),(R u79 Z2428 79),Z3614⟩,⟨(R Z720 u110 110),(R u36 Z1723 36),(R u37 (R u21 Z2719 21) 37),Z3784⟩,⟨Z972,(R u101 Z1932 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3943⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4142,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u56 (R u32 Z1191 32) 56),(R u112 Z2255 112),Z3417⟩,⟨(R u12 Z474 12),(R u32 Z1501 32),(R u57 Z2490 57),Z3654⟩,⟨(R u79 Z776 79),(R Z1761 u100 100),Z2797,Z3828⟩,⟨Z1028,Z1983,(R u57 Z3118 57),Z3992⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4165,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u57 Z1245 57),Z2339,Z3501⟩,⟨(R u79 Z551 79),Z1533,Z2586,Z3708⟩,⟨Z896,(R Z1814 u100 100),Z2850,Z3866⟩,⟨(R u85 Z1061 85),(R u56 (R u36 Z2030 36) 56),(R Z3183 u58 58),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4047,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1107 85),(R (R Z2138 u44 44) u58 58),(R Z3260 u123 123)⟩,⟨(R Z379 u16 16),(R Z1336 u122 122),(R u112 Z2413 112),Z3568⟩,⟨Z690,(R u32 Z1608 32),(R Z2645 u123 123),Z3756⟩,⟨Z934,(R u101 Z1896 101),(R u57 Z2928 57),Z3905⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4119,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1156 85),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3328⟩,⟨(R u65 Z449 65),(R u21 Z1452 21),(R u112 Z2469 112),Z3618⟩,⟨(R u79 Z756 79),(R u36 Z1727 36),(R u101 (R u85 Z2745 85) 101),Z3791⟩,⟨Z989,(R u101 Z1938 101),Z3096,Z3951⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4147,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u32 Z1199 32),(R u37 Z2278 37),Z3434⟩,⟨Z479,Z1510,Z2541,Z3661⟩,⟨(R u112 Z818 112),(R u36 Z1771 36),(R Z2803 u120 120),Z3832⟩,⟨Z1035,(R u101 Z1988 101),(R u121 Z3138 121),Z3998⟩⟩,⟨⟨(R Z272 u5 5),(R u121 Z1271 121),Z2349,Z3509⟩,⟨(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),Z1545,(R Z2592 u122 122),Z3715⟩,⟨Z901,(R u36 Z1831 36),(R Z2855 u120 120),Z3875⟩,⟨(R u85 Z1066 85),Z2064,(R (R Z3207 u110 110) u122 122),Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4029,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1076,(R u57 Z2080 57),Z3227⟩,⟨(R Z296 u69 69),Z1305,Z2354,Z3517⟩,⟨(R (R Z642 u5 5) u15 15),Z1553,(R (R Z2615 u52 52) u59 59),Z3722⟩,⟨Z908,(R u37 Z1873 37),(R u56 Z2875 56),Z3880⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4088,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1128,Z2152,(R u112 Z3296 112)⟩,⟨Z402,(R u27 Z1352 27),(R u112 (R u79 Z2418 79) 112),Z3575⟩,⟨Z703,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2688,Z3774⟩,⟨(R u27 Z945 27),(R u37 Z1907 37),(R u121 Z2942 121),Z3912⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4126,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1168 85),(R Z2217 u123 123),Z3339⟩,⟨(R u12 Z462 12),(R u85 Z1482 85),(R u112 (R Z2482 u110 110) 112),Z3639⟩,⟨(R u79 Z768 79),(R Z1737 u33 33),(R u56 Z2766 56),Z3818⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z1960 37),(R (R Z3101 u122 122) u123 123),Z3958⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4153,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,Z1220,(R u37 Z2291 37),Z3449⟩,⟨Z502,(R u32 Z1515 32),(R (R Z2565 u52 52) u58 58),Z3670⟩,⟨(R u21 (R u1 Z849 1) 21),Z1785,(R u56 Z2814 56),Z3858⟩,⟨Z1041,(R u101 Z2000 101),Z3158,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4037,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1081 21),(R u121 Z2100 121),(R (R Z3234 u59 59) u64 64)⟩,⟨Z333,(R (R Z1314 u28 28) u58 58),Z2399,Z3524⟩,⟨(R u79 Z648 79),(R u32 (R u27 Z1560 27) 32),Z2626,Z3746⟩,⟨Z924,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3884⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4098,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1133 21),(R Z2167 u122 122),Z3318⟩,⟨(R Z429 u11 11),(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),Z2425,Z3589⟩,⟨Z714,(R u101 (R u65 Z1703 65) 101),Z2700,Z3780⟩,⟨(R u27 Z956 27),(R u37 Z1913 37),Z3052,Z3917⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4131,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1182,(R Z2222 u123 123),Z3401⟩,⟨(R u12 Z471 12),(R u85 Z1493 85),(R u112 Z2486 112),Z3651⟩,⟨(R u79 Z773 79),Z1758,Z2771,Z3825⟩,⟨Z1020,(R u37 Z1971 37),(R u57 Z3111 57),Z3982⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4159,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,Z1235,(R Z2325 u110 110),Z3495⟩,⟨(R Z506 u76 76),Z1520,Z2579,Z3701⟩,⟨(R u85 (R u65 Z875 65) 85),Z1810,Z2824,Z3862⟩,⟨(R u21 Z1052 21),(R u56 Z2021 56),(R (R Z3179 u58 58) u64 64),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4043,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1103 85),Z2112,Z3246⟩,⟨(R u79 Z343 79),Z1325,(R u112 Z2409 112),Z3563⟩,⟨Z671,(R u79 Z1595 79),(R Z2641 u123 123),Z3753⟩,⟨Z929,(R u101 Z1892 101),(R u57 Z2925 57),Z3899⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4116,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1143 21),Z2181,Z3323⟩,⟨(R u65 Z441 65),(R (R (R Z1445 u76 76) u91 91) u96 96),(R u112 Z2466 112),Z3615⟩,⟨(R Z721 u110 110),(R u36 Z1724 36),(R u37 (R u21 Z2720 21) 37),Z3786⟩,⟨Z981,(R u101 Z1934 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3944⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4143,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1193 32),(R u112 Z2261 112),Z3418⟩,⟨(R u12 Z475 12),(R u32 Z1503 32),(R Z2511 u33 33),Z3656⟩,⟨(R u79 Z805 79),(R Z1762 u100 100),Z2798,Z3829⟩,⟨Z1029,(R u101 Z1985 101),(R u57 Z3124 57),Z3995⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4166,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,(R u57 (R u27 Z1248 27) 57),Z2346,Z3505⟩,⟨(R u79 Z556 79),Z1536,(R Z2588 u122 122),Z3710⟩,⟨Z897,(R u36 Z1819 36),Z2851,Z3868⟩,⟨(R u85 Z1062 85),(R u112 Z2046 112),(R (R Z3184 u58 58) u64 64),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4048,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1108 85),(R (R Z2140 u44 44) u58 58),(R Z3262 u123 123)⟩,⟨Z392,(R Z1337 u122 122),(R u112 Z2414 112),Z3569⟩,⟨(R Z692 u16 16),(R u32 (R (R Z1627 u16 16) u28 28) 32),(R Z2646 u123 123),Z3757⟩,⟨Z936,(R u101 Z1898 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3907⟩⟩,⟨⟨⟨Z87,Z4121,Z87,Z87⟩,(R u85 Z1157 85),(R (R (R Z2195 u11 11) u44 44) u59 59),Z3331⟩,⟨(R u65 Z450 65),Z1470,(R u112 Z2471 112),Z3619⟩,⟨(R u79 Z761 79),(R u36 Z1728 36),(R u101 (R u85 Z2746 85) 101),Z3792⟩,⟨Z990,(R u101 Z1941 101),Z3097,Z3953⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4148,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R u56 (R u32 Z1200 32) 56),(R u37 Z2284 37),Z3436⟩,⟨Z484,(R u32 Z1511 32),Z2551,Z3663⟩,⟨Z830,(R u36 Z1773 36),Z2806,Z3833⟩,⟨Z1036,(R u101 Z1995 101),(R u121 Z3143 121),Z4001⟩⟩,⟨⟨Z284,(R Z1282 u91 91),(R Z2350 u48 48),Z3510⟩,⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),Z1546,(R Z2593 u122 122),Z3716⟩,⟨Z903,(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z2856 u120 120),Z3876⟩,⟨(R u85 Z1068 85),(R u57 Z2067 57),(R (R Z3209 u110 110) u122 122),Z4024⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
