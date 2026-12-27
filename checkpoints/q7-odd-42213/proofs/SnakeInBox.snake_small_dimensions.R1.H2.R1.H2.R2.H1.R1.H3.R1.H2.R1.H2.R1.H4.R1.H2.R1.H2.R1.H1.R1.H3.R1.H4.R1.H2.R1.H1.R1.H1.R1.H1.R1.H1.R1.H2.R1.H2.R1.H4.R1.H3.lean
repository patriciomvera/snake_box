import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2691904 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1925283) (lf 57349) (lf 57349)) (lf 26941189333009) (lf 5436465223) (lf 9298240007368015970476)) (node (node (lf 114361021636748) (lf 14227767363) (lf 114361021636748) (lf 114361021636748)) (lf 12953510069) (lf 1761367) (lf 16980549845)) (node (node (lf 53330676293663) (lf 16108052592) (lf 53330676293663) (lf 53330676293663)) (lf 34638576148511) (lf 1008927827197329612) (lf 3178761)) (node (lf 11879653543) (lf 56629748359175) (lf 61029808136231) (lf 3318163))) (node (node (node (lf 2483101701) (lf 15771959336) (lf 2483101701) (lf 2483101701)) (lf 132503030849705) (lf 16040845519) (lf 1076488969238724782)) (node (node (lf 5704425477) (lf 16912449603) (lf 5704425477) (lf 5704425477)) (lf 1531963) (lf 2040023) (lf 1007675)) (node (lf 55528357437477) (lf 35738356162593) (lf 6375989279) (lf 3227941)) (node (lf 1925293) (lf 40136939708425) (lf 128108608659625) (lf 3187075))) (node (node (node (lf 4765048839) (lf 131953475846196) (lf 4765048839) (lf 4765048839)) (lf 3691421747) (lf 132505178595529) (lf 9445818464107210014928)) (node (node (lf 102815008776339) (lf 14227955796) (lf 102815008776339) (lf 102815008776339)) (lf 68723839311931) (lf 8255168603) (lf 9445872513900345131228)) (node (lf 8412490009117514285188) (lf 811075) (lf 53332622934048) (lf 3178801)) (node (lf 3984766962290204639244) (lf 12175328519692063703106) (lf 9150666052578913616040) (lf 10940039198))) (node (node (node (lf 96217938927759) (lf 138550679928886) (lf 96217938927759) (lf 96217938927759)) (lf 29140413874196) (lf 6107619411) (lf 2007219)) (node (node (lf 1302559) (lf 15772418144) (lf 1302559) (lf 1302559)) (lf 139101174472891) (lf 8389369947) (lf 141304224751809)) (node (lf 127005875364007) (lf 97926681079912863791333380) (lf 59930162274341) (lf 3162439)) (node (lf 7449468967) (lf 7315497029) (lf 62129722466349) (lf 12214255651)))) (node (node (node (node (lf 1106053) (lf 98967321215016) (lf 1106053) (lf 1106053)) (lf 35737416605737) (lf 7449731143) (lf 62129856897071)) (node (node (lf 5570207763) (lf 15033172035) (lf 5570207763) (lf 5570207763)) (lf 1581239) (lf 51682885648406) (lf 16443416757)) (node (node (lf 53330676293649) (lf 16913358972) (lf 53330676293649) (lf 53330676293649)) (lf 4228309039) (lf 53332690034775) (lf 3211535)) (node (lf 15637815465) (lf 98530627489893313900199942) (lf 60480052314150) (lf 3309923))) (node (node (node (lf 4630683653) (lf 100067638165556) (lf 4630683653) (lf 4630683653)) (lf 132503030833321) (lf 62127843434569) (lf 62129856716849)) (node (node (lf 47830836371475) (lf 123158724870216) (lf 47830836371475) (lf 47830836371475)) (lf 8254906427) (lf 1745097) (lf 1135045110511911098)) (node (lf 29140078338053) (lf 35738289045536) (lf 123710025097375) (lf 3162407)) (node (lf 1532067) (lf 40136872591368) (lf 136904835915977) (lf 92368640737296))) (node (node (node (lf 108862792384647) (lf 12214362166) (lf 108862792384647) (lf 108862792384647)) (lf 3691405331) (lf 132505178595473) (lf 9445818463007429755056)) (node (node (lf 4093911067) (lf 138552693194836) (lf 4093911067) (lf 4093911067)) (lf 35738221977645) (lf 14832853203) (lf 9335178535360133824700)) (node (lf 56628003282983) (lf 1859779) (lf 15101321425) (lf 3277107)) (node (lf 12684992677) (lf 1925325) (lf 876643) (lf 105563719991326))) (node (node (node (lf 113810124955783) (lf 116561118134336) (lf 113810124955783) (lf 113810124955783)) (lf 1499191) (lf 14698602707) (lf 2023603)) (node (node (lf 52229017165847) (lf 126459138850916) (lf 52229017165847) (lf 52229017165847)) (lf 139101174472877) (lf 68725987057741) (lf 1157563659344150720)) (node (lf 8486322024707362447522) (lf 117111478853765) (lf 59380406452260) (lf 3342663)) (node (lf 11879702695) (lf 14027432133) (lf 110016824881924623630630956) (lf 1335363)))) (node (node (node (node (lf 1204359) (lf 13087604776) (lf 1204359) (lf 1204359)) (lf 62126769446957) (lf 4058707078566841466894) (lf 7449927727)) (node (node (lf 3025491222364862709779) (lf 15436636262) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1581237) (lf 1108007568553951430) (lf 16577650871)) (node (lf 417827) (lf 106115691405471) (lf 6510338127) (lf 3277079)) (node (lf 876589) (lf 127008023060679) (lf 9076870068535266394278) (lf 3309933))) (node (node (node (lf 13221601413) (lf 109963242962996) (lf 13221601413) (lf 13221601413)) (lf 106114751733905) (lf 62128917192781) (lf 62129789599792)) (node (node (lf 47832447049751) (lf 15772221512) (lf 47832447049751) (lf 47832447049751)) (lf 12685107355) (lf 2040033) (lf 68727664902204)) (node (lf 88255274378863047984037892) (lf 17248559295) (lf 1008928926708908190) (lf 3309863)) (node (lf 3288703013) (lf 14027399367) (lf 132506789388489) (lf 13087408144))) (node (node (node (lf 40134926016521) (lf 117659958689846) (lf 40134926016521) (lf 40134926016521)) (lf 12550856883) (lf 132506252353737) (lf 811091)) (node (node (lf 4093911061) (lf 14362173526) (lf 4093911061) (lf 4093911061)) (lf 68723839311917) (lf 16846119067) (lf 8255168575)) (node (lf 30239724199943) (lf 42336097181701) (lf 1859683) (lf 3211583)) (node (lf 15906349229) (lf 1794243) (lf 1925347) (lf 117658348077086))) (node (node (node (lf 44532435656713) (lf 126456722931776) (lf 44532435656713) (lf 44532435656713)) (lf 34638307581975) (lf 51132995510293) (lf 1859795)) (node (node (lf 122056462254222) (lf 136354743648356) (lf 122056462254222) (lf 122056462254222)) (lf 35738356244535) (lf 6241820749) (lf 3195139)) (node (lf 22542605918217) (lf 8412634141899923931268) (lf 8707908163813707907236) (lf 3260747)) (node (lf 12819226791) (lf 14832738501) (lf 139104396091621) (lf 14228414548)))) (node (node (node (node (lf 1597587) (lf 123156577386536) (lf 1597587) (lf 1597587)) (lf 62126769446929) (lf 14027448463) (lf 132507192058031)) (node (node (lf 3556941843) (lf 16107044931) (lf 3556941843) (lf 3556941843)) (lf 16711688361) (lf 15101255881) (lf 1024123)) (node (lf 1466531) (lf 864796144299327662) (lf 6376087583) (lf 3178785)) (node (lf 10994736881380318609442) (lf 8486430125394151096454) (lf 9076870067985174806694) (lf 3285391))) (node (node (node (lf 2617319431) (lf 125356405981236) (lf 2617319431) (lf 2617319431)) (lf 7084346957107568115856) (lf 62128917192721) (lf 141303419347121)) (node (node (lf 1269787) (lf 117661971955796) (lf 1269787) (lf 1269787)) (lf 9224227824150620029082) (lf 6376104027) (lf 68726725247036)) (node (lf 125906229469349) (lf 1597507) (lf 53332689952801) (lf 3244331)) (node (lf 4094009381) (lf 745549) (lf 136905372803241) (lf 125353990062096))) (node (node (node (lf 112711552868493) (lf 12214689846) (lf 112711552868493) (lf 112711552868493)) (lf 33538661834773) (lf 1728595) (lf 2023669)) (node (node (lf 6241624097) (lf 138552827412566) (lf 6241624097) (lf 6241624097)) (lf 8389107765) (lf 68725987057755) (lf 8188051518)) (node (lf 88859811084653856798556166) (lf 55531042086981) (lf 1876069) (lf 3178821)) (node (lf 4228259887) (lf 5436448837) (lf 62129722662989) (lf 138549069316126))) (node (node (node (lf 114358941237388) (lf 136352327729216) (lf 114358941237388) (lf 114358941237388)) (lf 34088551759894) (lf 414377900465750036) (lf 16980582645)) (node (node (lf 999903581552459918) (lf 131956831289446) (lf 999903581552459918) (lf 999903581552459918)) (lf 35738356211743) (lf 139103053766869) (lf 3293443)) (node (lf 22542538801160) (lf 56630151028807) (lf 1892455) (lf 3211601)) (node (lf 16040583343) (lf 14832738445) (lf 139104396091565) (lf 15033720928))))) (node (node (node (node (node (lf 155653) (lf 16107462768) (lf 155653) (lf 155653)) (lf 62125695688745) (lf 6376005711) (lf 1957999)) (node (node (lf 1204243) (lf 14228676692) (lf 1204243) (lf 1204243)) (lf 12282405033) (lf 52232641470487) (lf 16980549813)) (node (node (lf 4362346513) (lf 16643981419) (lf 4362346513) (lf 4362346513)) (lf 4228341815) (lf 1135030266232520916) (lf 3211529)) (node (lf 128104984289447) (lf 56630687948871) (lf 60480052543558) (lf 3162467))) (node (node (node (lf 4630585349) (lf 131952670539816) (lf 4630585349) (lf 4630585349)) (lf 106114751783057) (lf 16040714383) (lf 1974385)) (node (node (lf 5704687637) (lf 16913031292) (lf 5704687637) (lf 5704687637)) (lf 4228358203) (lf 15101239497) (lf 16980599003)) (node (lf 29139809902597) (lf 35738221944865) (lf 105784551419033653416149022) (lf 3260709)) (node (lf 1433763) (lf 44535120453641) (lf 136905372803303) (lf 3219847))) (node (node (node (lf 11208351879) (lf 136351522422836) (lf 11208351879) (lf 11208351879)) (lf 3959857203) (lf 114912858284177) (lf 9445818464107210014896)) (node (node (lf 120409073901723) (lf 15772319828) (lf 120409073901723) (lf 120409073901723)) (lf 4094124085) (lf 8255135771) (lf 9445872513900345131196)) (node (lf 1368103) (lf 1614019) (lf 53332622835744) (lf 3244337)) (node (lf 11879686309) (lf 1695949) (lf 1925227) (lf 92369580261406))) (node (node (node (lf 113810124972175) (lf 12885450816) (lf 113810124972175) (lf 113810124972175)) (lf 32988905898004) (lf 5839151123) (lf 2056439)) (node (node (lf 18144022454295) (lf 131956428636256) (lf 18144022454295) (lf 18144022454295)) (lf 139100906021045) (lf 53332555767885) (lf 141304224686305)) (node (lf 127005338427527) (lf 97926681115943859833552900) (lf 59380406698052) (lf 3211591)) (node (lf 4228243471) (lf 5167947789) (lf 68726792429645) (lf 12215148598)))) (node (node (node (node (lf 1204357) (lf 100066832859176) (lf 1204357) (lf 1204357)) (lf 26941055115281) (lf 5302181903) (lf 7584211023)) (node (node (lf 1812127763) (lf 15033983072) (lf 1812127763) (lf 1812127763)) (lf 1499305) (lf 47834259308566) (lf 16712130791)) (node (node (lf 10625756967207516225552) (lf 136355548954736) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 4228309023) (lf 6510338139) (lf 3162391)) (node (lf 1044931881915957412) (lf 98531217785703672605851654) (lf 135805726957799) (lf 3342691))) (node (node (node (lf 4630814725) (lf 105565196386356) (lf 4630814725) (lf 4630814725)) (lf 106114751766673) (lf 62128917192783) (lf 62129722499121)) (node (node (lf 47832446984211) (lf 125357748158536) (lf 47832446984211) (lf 47832446984211)) (lf 8254873627) (lf 2040021) (lf 2072701)) (node (lf 55528894341157) (lf 35738154827808) (lf 122610245099679) (lf 3211559)) (node (lf 1925307) (lf 43985364631560) (lf 136904835915945) (lf 98965710602256))) (node (node (node (lf 22541129293831) (lf 13087719478) (lf 22541129293831) (lf 22541129293831)) (lf 92484965266054652776169490) (lf 132506252353741) (lf 1007715)) (node (node (lf 4093861909) (lf 123159664394326) (lf 4093861909) (lf 4093861909)) (lf 4362575925) (lf 14832853147) (lf 9445872510601273245884)) (node (lf 30239321546759) (lf 1613893) (lf 17248821471) (lf 3309875)) (node (lf 11611185293) (lf 1695939) (lf 1007723) (lf 13087522846))) (node (node (node (lf 113811198828687) (lf 117660629778496) (lf 113811198828687) (lf 113811198828687)) (lf 34638307680295) (lf 8043744303020015894674) (lf 2056419)) (node (node (lf 52231030448159) (lf 15301697636) (lf 52231030448159) (lf 52231030448159)) (lf 139100905971885) (lf 6510321741) (lf 1157561459784024256)) (node (lf 8486285992611741450374) (lf 125908377247941) (lf 130307497435301) (lf 3162443)) (node (lf 12819243183) (lf 14832771277) (lf 110016382146554406048989228) (lf 1597603)))) (node (node (node (node (lf 1335431) (lf 109962437656616) (lf 1335431) (lf 1335431)) (lf 35737416572945) (lf 14027448519) (lf 7449731119)) (node (node (lf 12013756563) (lf 1925187) (lf 12013756563) (lf 12013756563)) (lf 1482921) (lf 15101255893) (lf 2039929)) (node (lf 811043) (lf 106115691307167) (lf 6510338079) (lf 3293463)) (node (lf 483375) (lf 127008023109831) (lf 8781695141208057757862) (lf 3342701))) (node (node (node (lf 13221798021) (lf 116560312827956) (lf 13221798021) (lf 13221798021)) (lf 132504104607913) (lf 62128917192777) (lf 62129655382064)) (node (node (lf 47832446984199) (lf 131954818023496) (lf 47832446984199) (lf 47832446984199)) (lf 12819325083) (lf 2040009) (lf 68727664771132)) (node (lf 88255274414894044026257412) (lf 12953559217) (lf 1843297) (lf 3326247)) (node (lf 4094042157) (lf 14027399365) (lf 132506789388457) (lf 116557896908816))) (node (node (node (lf 9740061023700435124228) (lf 123157516910646) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12282388627) (lf 132505178546321) (lf 811059)) (node (node (lf 6241394709) (lf 15772336214) (lf 6241394709) (lf 6241394709)) (lf 8389140541) (lf 9224371956933029675162) (lf 7449862207)) (node (lf 56628540203047) (lf 55531042054213) (lf 6913040483) (lf 3277119)) (node (lf 15906218125) (lf 1925339) (lf 2056427) (lf 123155906297886))) (node (node (node (lf 2951695233922430500872) (lf 12885778496) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 34088551858214) (lf 50583239802948) (lf 1859763)) (node (node (lf 122058542669978) (lf 138553766936676) (lf 122058542669978) (lf 122058542669978)) (lf 35738356244511) (lf 8389369941) (lf 3227907)) (node (lf 26940786663433) (lf 8412670170696942895236) (lf 9003056068993060733092) (lf 3293515)) (node (lf 11745419407) (lf 15906480325) (lf 132507057823949) (lf 14362001443)))) (node (node (node (node (lf 873787397950718084) (lf 125355600674856) (lf 873787397950718084) (lf 873787397950718084)) (lf 91882494582086001678942224) (lf 14966972615) (lf 132507191861423)) (node (node (lf 5704425491) (lf 16107724912) (lf 5704425491) (lf 5704425491)) (lf 2040001) (lf 16711950551) (lf 8389615707)) (node (lf 1859747) (lf 1581121) (lf 6376054863) (lf 3211553)) (node (lf 1433773) (lf 8486466157489704943750) (lf 132506789404901) (lf 3309935))) (node (node (node (lf 4764803079) (lf 126455917625396) (lf 4764803079) (lf 4764803079)) (lf 8855301943827497320616) (lf 101553310987325458780586000) (lf 141303419314385)) (node (node (lf 2080595987) (lf 123159530176596) (lf 2080595987) (lf 2080595987)) (lf 1548349) (lf 6241869907) (lf 141304224653533)) (node (lf 125906229502117) (lf 565315) (lf 53332555735073) (lf 3260715)) (node (lf 3020201997) (lf 745551) (lf 136904835670185) (lf 15771762704))) (node (node (node (lf 112161729912964) (lf 15772074038) (lf 112161729912964) (lf 112161729912964)) (lf 33538661720085) (lf 5839167571) (lf 2056437)) (node (node (lf 6241624085) (lf 125359358771296) (lf 6241624085) (lf 6241624085)) (lf 8389107757) (lf 6510321755) (lf 7382745150)) (node (lf 88859811120685952352403462) (lf 46734412128261) (lf 59930162520133) (lf 3227973)) (node (lf 7449485359) (lf 6241787981) (lf 62129722662957) (lf 11275624488))) (node (node (node (lf 936845489248256140) (lf 138551351017536) (lf 936845489248256140) (lf 936845489248256140)) (lf 12282388647) (lf 50583239688212) (lf 16712114405)) (node (node (lf 4362346527) (lf 136354877866086) (lf 4362346527) (lf 4362346527)) (lf 4362592311) (lf 139103322218709) (lf 3318163)) (node (lf 26391030841352) (lf 43435608825863) (lf 61029808365639) (lf 3293521)) (node (lf 16040452239) (lf 15906480269) (lf 139104127590605) (lf 15302156388))))) (node (node (node (node (node (lf 155655) (lf 16644333688) (lf 155655) (lf 155655)) (lf 35737416622097) (lf 7449747535) (lf 7584211047)) (node (node (lf 1543675923) (lf 14362001475) (lf 1543675923) (lf 1543675923)) (lf 1499317) (lf 52232641372183) (lf 16443547861)) (node (node (lf 6509830161) (lf 16644923512) (lf 6509830161) (lf 6509830161)) (lf 4228341791) (lf 1135030266232471756) (lf 3326217)) (node (lf 128104984289445) (lf 56630151012359) (lf 60480052543526) (lf 3195235))) (node (node (node (lf 4630618117) (lf 136350717116456) (lf 4630618117) (lf 4630618117)) (lf 132504104607919) (lf 1712209) (lf 62129856946257)) (node (node (lf 46732801122309) (lf 116561655005256) (lf 46732801122309) (lf 46732801122309)) (lf 4094124083) (lf 16711950549) (lf 16980598971)) (node (lf 55528894308389) (lf 35738289143856) (lf 123710025195679) (lf 3309861)) (node (lf 1532079) (lf 44535120437257) (lf 132506789404873) (lf 86871082516496))) (node (node (node (lf 13355835527) (lf 138550545711156) (lf 13355835527) (lf 13355835527)) (lf 3557187603) (lf 132506252353743) (lf 8892402629997261095088)) (node (node (lf 119859250946194) (lf 131955623329876) (lf 119859250946194) (lf 119859250946194)) (lf 68723570860085) (lf 4501428942933745877018) (lf 9445872513900345000124)) (node (lf 30239724216359) (lf 1630403) (lf 53332488618016) (lf 3326257)) (node (lf 12685025453) (lf 1679555) (lf 893035) (lf 98966650126366))) (node (node (node (lf 113811198713999) (lf 13087801408) (lf 113811198713999) (lf 113811198713999)) (lf 12685058213) (lf 14430150867) (lf 2023651)) (node (node (lf 34636831121435) (lf 136354475212896) (lf 34636831121435) (lf 34636831121435)) (lf 106115557138605) (lf 68725987057749) (lf 141304224686273)) (node (lf 127005875298439) (lf 125907840344261) (lf 59380406698020) (lf 3227975)) (node (lf 7449600047) (lf 7315628109) (lf 68726792429613) (lf 12885426211)))) (node (node (node (node (lf 1335429) (lf 105564391079976) (lf 1335429) (lf 1335429)) (lf 62125695672361) (lf 7449862223) (lf 7584210991)) (node (node (lf 3422740499) (lf 15301640259) (lf 3422740499) (lf 3422740499)) (lf 2039991) (lf 51682885550102) (lf 16577781975)) (node (node (lf 303139) (lf 138554572243056) (lf 303139) (lf 303139)) (lf 4228243487) (lf 53332690001999) (lf 3211543)) (node (lf 385069) (lf 98531217821735768159698950) (lf 131407277777095) (lf 3178861))) (node (node (node (lf 2508919334607006007301) (lf 12080144436) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 132504104607917) (lf 53331750395977) (lf 62129789829200)) (node (node (lf 30238650327047) (lf 126457259802696) (lf 30238650327047) (lf 30238650327047)) (lf 4501284810151336230938) (lf 16711950537) (lf 68726792364093)) (node (lf 55528894275589) (lf 12953575613) (lf 122609976598687) (lf 3227943)) (node (lf 1053944579064430754) (lf 43985364615176) (lf 128108608430249) (lf 100065222246416))) (node (node (node (lf 40134925950983) (lf 109963377180726) (lf 40134925950983) (lf 40134925950983)) (lf 12282405043) (lf 123709085556881) (lf 1007699)) (node (node (lf 6241345557) (lf 125358687682646) (lf 6241345557) (lf 6241345557)) (lf 68723839311925) (lf 14967070875) (lf 8255299679)) (node (lf 56628540153895) (lf 46734412161093) (lf 15101305041) (lf 3326259)) (node (lf 15906218149) (lf 1794255) (lf 1941739) (lf 109961766567966))) (node (node (node (lf 1187857) (lf 123158187999296) (lf 1187857) (lf 1187857)) (lf 34638307680279) (lf 1744981) (lf 2056403)) (node (node (lf 34636696870935) (lf 15772450916) (lf 34636696870935) (lf 34636696870935)) (lf 864795044787683500) (lf 8389402717) (lf 3162371)) (node (lf 1384489) (lf 125908377182341) (lf 9003074085041039229124) (lf 3195211)) (node (lf 11879702671) (lf 15906513101) (lf 110016824881924623630434348) (lf 13423108168)))) (node (node (node (node (lf 1597575) (lf 116559507521576) (lf 1597575) (lf 1597575)) (lf 62126769446953) (lf 14966989007) (lf 110620845065368920025317422)) (node (node (lf 14161240211) (lf 1597547) (lf 14161240211) (lf 14161240211)) (lf 2039989) (lf 16711868629) (lf 17249018089)) (node (lf 1351843) (lf 105015911309471) (lf 6376087639) (lf 3326231)) (node (lf 876591) (lf 127008023044231) (lf 9076843046387410583718) (lf 3211631))) (node (node (node (lf 1105927) (lf 117659824472116) (lf 1105927) (lf 1105927)) (lf 132503030800529) (lf 53331750363153) (lf 141303419363565)) (node (node (lf 10256632915856606773254) (lf 136352864600136) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12550824091) (lf 1117015867253227720) (lf 563017030879117372)) (node (lf 99517413531813) (lf 17248559281) (lf 53332690051153) (lf 3162411)) (node (lf 3288702989) (lf 1044949476249747652) (lf 136904835899593) (lf 117657408552976))) (node (node (node (lf 9740205138888510980100) (lf 125356540198966) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 6863008549520194945170) (lf 132506252353681) (lf 679987)) (node (node (lf 4093911053) (lf 131955757547606) (lf 4093911053) (lf 4093911053)) (lf 4094074925) (lf 1810525) (lf 8188182622)) (node (lf 56628540137479) (lf 46734143692805) (lf 106993846205060452603936802) (lf 3309887)) (node (lf 1433647) (lf 1053962173398220994) (lf 1941613) (lf 15771877406))) (node (node (node (lf 2951695242168969052172) (lf 15772155968) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 34088551858198) (lf 50583239802900) (lf 1728691)) (node (node (lf 999903581552459918) (lf 15435915366) (lf 999903581552459918) (lf 999903581552459918)) (lf 4362592315) (lf 8389369933) (lf 3252619)) (node (lf 26940786647049) (lf 1630279) (lf 9003074083391570215076) (lf 3342667)) (node (lf 16040452263) (lf 13758931085) (lf 132507057823917) (lf 14362632278)))) (node (node (node (node (lf 1089541) (lf 126455112319016) (lf 1089541) (lf 1089541)) (lf 91882494649641645491191824) (lf 16040714439) (lf 131407143362735)) (node (node (lf 46732801122323) (lf 16643981379) (lf 46732801122323) (lf 46732801122323)) (lf 2039977) (lf 1843415) (lf 8389615675)) (node (lf 1351717) (lf 35738356260913) (lf 52232641437727) (lf 3178789)) (node (lf 1417379) (lf 1646665) (lf 136904835916005) (lf 3342703))) (node (node (node (lf 2617434119) (lf 12080472116) (lf 2617434119) (lf 2617434119)) (lf 8855234388183685070992) (lf 101553901283135817486237712) (lf 141303419314353)) (node (node (lf 3959676955) (lf 125358553464916) (lf 3959676955) (lf 3959676955)) (lf 35738222026805) (lf 8255152219) (lf 141304224522429)) (node (lf 125906229436549) (lf 581699) (lf 53332622934096) (lf 3309867)) (node (lf 7315234853) (lf 876623) (lf 9150634525732254580904) (lf 131951059927056))) (node (node (node (lf 9961593105864873598982) (lf 131953610063926) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 32988906012708) (lf 6107603027) (lf 2007267)) (node (node (lf 270233571573268492) (lf 126458870415456) (lf 270233571573268492) (lf 270233571573268492)) (lf 95509714830349899919687724) (lf 68725718605909) (lf 141304224751857)) (node (lf 127005338443943) (lf 55531042021381) (lf 59930162520101) (lf 3293509)) (node (lf 4228243495) (lf 7315529805) (lf 68727060930637) (lf 12080021539))) (node (node (node (lf 936845489248256140) (lf 13422362691) (lf 936845489248256140) (lf 936845489248256140)) (lf 12819292327) (lf 14832804037) (lf 16712114357)) (node (node (lf 6509830175) (lf 138553901154406) (lf 6509830175) (lf 6509830175)) (lf 4362592303) (lf 139103322218701) (lf 3326211)) (node (lf 26391030824968) (lf 56630687899719) (lf 61029808365607) (lf 3342673)) (node (lf 1450033) (lf 8707854109071898083468) (lf 139104127590573) (lf 15436374118))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16912769148) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 62126769446959) (lf 6375989319) (lf 62129856897103)) (node (node (lf 3422724115) (lf 14362894422) (lf 3422724115) (lf 3422724115)) (lf 16711606453) (lf 51682885648454) (lf 16443547829)) (node (node (lf 6510092321) (lf 16912449643) (lf 6510092321) (lf 6510092321)) (lf 34638307647519) (lf 1826911) (lf 3178765)) (node (lf 15637749925) (lf 56630687883271) (lf 56631426072614) (lf 3228003))) (node (node (node (lf 2483200005) (lf 138549740404776) (lf 2483200005) (lf 2483200005)) (lf 132503030849681) (lf 53331750412361) (lf 62129856946225)) (node (node (lf 30238650327059) (lf 117661166649416) (lf 30238650327059) (lf 30238650327059)) (lf 4228341811) (lf 1843413) (lf 16846119099)) (node (lf 55528088969221) (lf 35738289143840) (lf 123710025162911) (lf 3326245)) (node (lf 1925295) (lf 43985364631620) (lf 132506789404841) (lf 10939924496))) (node (node (node (lf 13356032135) (lf 105565330604086) (lf 13356032135) (lf 13356032135)) (lf 3959873587) (lf 123709085573265) (lf 9445818464107209818288)) (node (node (lf 2214813717) (lf 136353669906516) (lf 2214813717) (lf 2214813717)) (lf 8389107771) (lf 14967087323) (lf 9445872513899808129212)) (node (lf 25841275035655) (lf 1728707) (lf 15101321437) (lf 3227955)) (node (lf 15906250925) (lf 1794253) (lf 909419) (lf 100066161770526))) (node (node (node (lf 96217938911367) (lf 109964048269376) (lf 96217938911367) (lf 96217938911367)) (lf 1098981675319574692) (lf 14295916691) (lf 2023635)) (node (node (lf 34636831121431) (lf 138553498501216) (lf 34636831121431) (lf 34636831121431)) (lf 139101174472885) (lf 6510321749) (lf 141304224555201)) (node (lf 6715398561535624495238) (lf 125908377215173) (lf 55531914428452) (lf 3293511)) (node (lf 4058562945784431820814) (lf 3984911095072614285324) (lf 110016824881924623630630988) (lf 12886237248)))) (node (node (node (node (lf 1597573) (lf 11274838056) (lf 1597573) (lf 1597573)) (lf 35737416605713) (lf 7449731087) (lf 7449927759)) (node (node (lf 5570224147) (lf 15302418532) (lf 5570224147) (lf 5570224147)) (lf 12953493673) (lf 14967038151) (lf 16577781943)) (node (node (lf 319523) (lf 138555109113976) (lf 319523) (lf 319523)) (lf 96111964126363120197550110) (lf 6510338135) (lf 3227927)) (node (lf 483373) (lf 127007486189767) (lf 9076870068535266394310) (lf 3244397))) (node (node (node (lf 11074117765) (lf 13087703092) (lf 11074117765) (lf 11074117765)) (lf 132503030833297) (lf 62127843418185) (lf 62129789829168)) (node (node (lf 47830836371463) (lf 13422649416) (lf 47830836371463) (lf 47830836371463)) (lf 12819341499) (lf 1843401) (lf 68727664902236)) (node (lf 88253503491431971867082756) (lf 12953575601) (lf 1008928926708973774) (lf 3260711)) (node (lf 1417261) (lf 114912455614661) (lf 136905372803301) (lf 105562780467216))) (node (node (node (lf 40134925950981) (lf 116560447045686) (lf 40134925950981) (lf 40134925950981)) (lf 12550840499) (lf 132505178579089) (lf 1007667)) (node (node (lf 6241624091) (lf 126458199326806) (lf 6241624091) (lf 6241624091)) (lf 4362575917) (lf 14698569883) (lf 8255299647)) (node (lf 56627600613383) (lf 55530505183301) (lf 1153045214564942032) (lf 3309885)) (node (lf 12684992653) (lf 1925327) (lf 1958123) (lf 116558836432926))) (node (node (node (lf 26940249612297) (lf 125357211287616) (lf 26940249612297) (lf 26940249612297)) (lf 30239992635415) (lf 51132995624981) (lf 2056371)) (node (node (lf 104464276209806) (lf 131956697071716) (lf 104464276209806) (lf 104464276209806)) (lf 1564735) (lf 68725718556749) (lf 3187075)) (node (lf 26940786663461) (lf 7822338331541218279556) (lf 9003074085041039229092) (lf 3244363)) (node (lf 16040468655) (lf 14027432077) (lf 110016824868412175078228012) (lf 14227767331)))) (node (node (node (node (lf 1335443) (lf 117659019165736) (lf 1335443) (lf 1335443)) (lf 62125695639569) (lf 16040730831) (lf 132507192058063)) (node (node (lf 115460667555987) (lf 1925315) (lf 115460667555987) (lf 115460667555987)) (lf 1581225) (lf 1761493) (lf 2056315)) (node (lf 1368227) (lf 105015642808479) (lf 52232909938719) (lf 3277083)) (node (lf 876603) (lf 7896134315035445444742) (lf 9076870068535266164902) (lf 3244399))) (node (node (node (lf 1543577607) (lf 123157382692916) (lf 1543577607) (lf 1543577607)) (lf 132504104607889) (lf 62127843385361) (lf 141303419347177)) (node (node (lf 10256777031044682629126) (lf 138551887888456) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 16845856923) (lf 1794139) (lf 563017030879117372)) (node (lf 125905692598437) (lf 1153027620231151792) (lf 53332690051105) (lf 3195179)) (node (lf 7315267629) (lf 647245) (lf 136904835899561) (lf 123154966773776))) (node (node (node (lf 9887797121270329483268) (lf 126456051843126) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1482805) (lf 8855446076609906966728) (lf 67076786634802)) (node (node (lf 6241394701) (lf 136353804124246) (lf 6241394701) (lf 6241394701)) (lf 68723570810925) (lf 53332555817045) (lf 8188182590)) (node (lf 88858040197222780681601030) (lf 55530236715013) (lf 15504023779) (lf 3350935)) (node (lf 3288719399) (lf 1679437) (lf 68727060930661) (lf 136350046027806))) (node (node (node (lf 96766755192972) (lf 131954281152576) (lf 96766755192972) (lf 96766755192972)) (lf 30239925518358) (lf 46734747664404) (lf 9224480056518695862450)) (node (node (lf 122058542669966) (lf 15772467302) (lf 122058542669966) (lf 122058542669966)) (lf 35738356211759) (lf 139103322218715) (lf 3260675)) (node (lf 26391030841380) (lf 47834058006599) (lf 9003074085041038983332) (lf 3178833)) (node (lf 12819226767) (lf 15906611405) (lf 139104396091597) (lf 15033172003)))) (node (node (node (node (lf 1409359877) (lf 11275165736) (lf 1409359877) (lf 1409359877)) (lf 97318524493969) (lf 13893165199) (lf 1080995317913600174)) (node (node (lf 3556941829) (lf 16644595832) (lf 3556941829) (lf 3556941829)) (lf 1116998272919437480) (lf 1761481) (lf 1007707)) (node (lf 29140078370853) (lf 35738356260897) (lf 6376054815) (lf 3195173)) (node (lf 1532077) (lf 44535120453701) (lf 128108608659657) (lf 3252619))) (node (node (node (lf 4764917767) (lf 15772057652) (lf 4764917767) (lf 4764917767)) (lf 1466419) (lf 101553901350691461298487312) (lf 132506789224625)) (node (node (lf 10404369013426501148690) (lf 126458065109076) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4362575931) (lf 6376087635) (lf 139104127525053)) (node (lf 6641602578041397330052) (lf 680003) (lf 436900847076114464) (lf 3326251)) (node (lf 7315365933) (lf 876635) (lf 9150666052579047833768) (lf 136349106503696))) (node (node (node (lf 87420906365063) (lf 136351656640566) (lf 87420906365063) (lf 87420906365063)) (lf 32988906012692) (lf 5704933395) (lf 2007251)) (node (node (lf 414364153214615564) (lf 15033262176) (lf 414364153214615564) (lf 414364153214615564)) (lf 106115557187765) (lf 6241869909) (lf 141304224751841)) (node (lf 127005875314855) (lf 97926090784102505085681668) (lf 55531981545509) (lf 3342661)) (node (lf 3154436111) (lf 6241755205) (lf 68727060930605) (lf 12080930868))) (node (node (node (lf 114361021636750) (lf 13423370312) (lf 114361021636750) (lf 114361021636750)) (lf 1107989974220161190) (lf 1098999269653364932) (lf 16980549861)) (node (node (lf 35736342749201) (lf 16107044971) (lf 35736342749201) (lf 35736342749201)) (lf 4362592287) (lf 139103053717709) (lf 3350935)) (node (lf 97318121824421) (lf 47833655336967) (lf 56631493189671) (lf 3211615)) (node (lf 35737416622121) (lf 1695823) (lf 8855504637150434525356) (lf 1335403))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x244607d82f9064d 0x121a489c37d090d 0x1b6248ac3830a1a 0x246618589178d32) (w 0x11ca48dc45b0911 0x1b6248ec6af0c9a 0x196c363491f8c9a 0x194c13b465b8d96)) (q (w 0xdf424646c78b0e 0x246628989188d97 0x15c62b8865d0aed 0x664184814504e5) (w 0x1bd438e87390262 0x1c37686f30dde 0x19a433985908aef 0x248e30286d69243))) (q (q (w 0x1222492c64f04e9 0x90413a49278caa 0x11d2495c0b11253 0x1a64359492d88b6) (w 0x2c428f8488925f 0x944062493188b6 0x1e64397493384a6 0x21e414e880c8e5f)) (q (w 0x21142f88838926b 0x17c445e49379082 0x21b249cc8c51192 0x1b0236fc6e10dbe) (w 0xa44406493b8cc6 0x6b249fc293127b 0x22924a0c3110626 0x231a4a1c4ab0966)))) (q (q (q (w 0x250e4a188b50952 0x251625984b11151 0x251447284af1169 0x20c42548832928b) (w 0x252622d8486928f 0x1db24a5c29b1269 0xa5c412494d8f46 0x206249ac9351296)) (q (w 0x20924a7c815094e 0x22ea4a8c293052a 0x22924a9c8a90952 0x254e4a984af094e) (w 0x2556454849f1195 0x255424e84af114d 0x255e328856692ab 0x21a24acc5f10ad9))) (q (q (w 0x211a4adc8670952 0x202a4aec80d0516 0x25764ae8289052e 0xaae26182ab017d) (w 0x982261c6990da9 0x193436a495f803e 0x11da4b1c48712c3 0x12bc436496588b6)) (q (w 0x1a6436b496790ce 0x202414e884292d3 0x23b40d6495192a2 0x4d608a81350272) (w 0x25ae42684a9109d 0x1a644b6c2fb0db1 0x25c638680b492df 0x9824b9c70d016d))))) (q (q (q (q (w 0x8400f89758482 0x78c0ef827292ef 0x78e17d832883bf 0x21124bcc64f0da9) (w 0x196a33ec67d0cf2 0x1bec389497b8be2 0x19e434088c68df7 0x20ac14b88088e27)) (q (w 0x1e043b9493f927e 0x25f60cc83c10e7a 0x102e205840f12c5 0x1b12207c50f0a85) (w 0x1cfa4bfc68305ce 0x121a39fc1990dfe 0x194c2b34981923e 0x261635281ac9307))) (q (q (w 0x1b6a387c79f0e1d 0xa2c41449878c0a 0xa1440549899012 0x1c524c4c9890526) (w 0x227c00d47158dfe 0xa2c42c489f900a 0xa7442f498b903e 0x12cc46b498d8516)) (q (w 0x1284453498f893e 0x196a4c7c98f116a 0x1a7c36c49918baa 0x26562f886409327) (w 0x134a4cbc64f0db1 0x195423b49998d46 0x1cf639e81989337 0x1b6a4cec6610d81)))) (q (q (q (w 0x247c244499f8c06 0x1f043e5801a9343 0x268e17d83268f97 0x1aca4d2c24104bd) (w 0x1a6435849a789da 0x26ae14a88329353 0x26b614682951051 0x9044d7c2fb04e5)) (q (w 0x1336266852e9363 0x26ce07b80ef0836 0x19da4dac3670ae5 0x143c24346a78d4e) (w 0x26e632a825e936f 0x26ee1e0894d0f29 0x4740bb49bd8c2a 0x27061a583a6937f))) (q (q (w 0x26bc4e1c64f12d9 0xca24e3c50f138b 0x272e08089c985fe 0x1ce44e6c79f0de5) (w 0x73430049cf800e 0x6b20e6c56d0ae6 0x1dba4e8c2e305d6 0x27361e08007139a)) (q (w 0x9724e9c02b02f1 0x1e7c3b749d58482 0x27661a9847293af 0x15ba4edc4e70a89) (w 0x194c13949dd8bf6 0x2786120827293bf 0x159a4f1c1070651 0xacc18c49e5824a)))))) (q (q (q (q (q (w 0x1bf24f3c0f701e2 0x19442b146fd8dfe 0x7240d646ff88e6 0x27ae128867693d3) (w 0x27b628781070a81 0x1aba4f7c12502ed 0x1a8c33b49f18d32 0x27d6051847493e7)) (q (w 0xdd44db49f789ce 0x4942b449f988b6 0x27f632a847293f7 0x27fe437835310cd) (w 0x1ac2500c2bb066d 0x13b42a04a038bbe 0x281e31386b0940b 0x1a504c4390a85))) (q (q (w 0x15b2379c6f50de6 0x195423a46f58cf6 0xb643594a0b84c2 0xd4c1d44a0d8d32) (w 0x143c28987d0941f 0x1a9e23486a69423 0x284e41883531071 0x213250ac73f0f39)) (q (w 0x1aba50bc85506a6 0x93441f4a1987c2 0x5760ae81ac9437 0xeaa50ec2ef0dad) (w 0x273c0cc4a1f8866 0x288621983a6939f 0x1aba39cc7390331 0x158a511c4750c9a)))) (q (q (q (w 0x1dbc1e04a258c96 0xb7e16f81ac8edf 0x289e239864d0d65 0x952514c353074d) (w 0x139c29e40938126 0x28ae11f826684ab 0x1502516c5fd0add 0x138c2394a2f89ce)) (q (w 0x1bbc37680069463 0x19f409288f28ddb 0x139c496467d8cf6 0x28ce17d887a8ddf) (w 0x150251ac45b136d 0x7441764a378a1e 0x185417a8a149473 0x285636a86d903ca))) (q (q (w 0x9da51dc24104ed 0x24ba51ec48b0caa 0x19542454a3f89da 0x290e09281789483) (w 0x97c522c64f0d65 0x29262878816948f 0x1ad2525c9c71055 0xbec4f146b58d32)) (q (w 0x213a527c215149b 0x20d2528c9c7146a 0x26b414a829b1496 0x27b2525c1430942) (w 0x28c3774a5389ce 0xdd40a18a508ddf 0x29444d8885094a3 0xa3452584ab0286))))) (q (q (q (q (w 0x24c43e44a4b8942 0x21ac423886901ee 0x59c0f8829b0956 0x107c20d811702da) (w 0x252c0238345072e 0x128414686931496 0x28c12f441b8966 0x2782525c2d91297)) (q (w 0x3f42a04a5185f2 0x295e2eb86ae94ab 0x296625584a11171 0xade15b82b50ced) (w 0x296e2ef82d70d61 0x1dfa52ec4330a79 0x121a3bfc3c1129a 0xb9416f494d8c9a))) (q (q (w 0xb9627689ec85bf 0x14f252fc23500fd 0x34451b4a6189da 0x299630686d494c7) (w 0x1b62533c651136d 0x1aca534c51f05fe 0x1592535c2d909e6 0x29be1308a6d8ca6)) (q (w 0x28c538c4f31259 0x122c328858294e7 0x29de279847494eb 0x1b5253cc06100fd) (w 0x155c2ca4a7b8c0a 0x11da53ec68b0b3a 0x1aba53fc35312ae 0x242416f4a818c96)))) (q (q (q (w 0xd2c2ba42df85ce 0x2a162a985849507 0x25f2543c41d0c3d 0x24ba544c60f0c22) (w 0x19442c34a8b89e6 0x2a3e2ab8590951b 0x1814548c14d0b11 0x2a5630285829527)) (q (w 0x162254bc6050c5d 0x192c2c14a998c06 0x116c50984769537 0x175c3584a9d873a) (w 0x2a862798472953f 0x2a342454aa386a6 0x2a9e2f886c2954b 0x22fa554c6c31211))) (q (q (w 0x122a555c8c50c0a 0x16642df4aad86fa 0x2ac621b83ac955f 0x1a559c68d0b31) (w 0x1a342ca46fd8dfa 0xeb255ac5570b36 0xdf42c44ab780a2 0x85410987bc9573)) (q (w 0x2aee1698a8a8f7b 0xdf455ec5530b0d 0x2b0634b86c8957f 0x6b2561c4af1061) (w 0x29da562c2e905c2 0x155c2c74ac78146 0x2b2e30185989593 0xd841e089d70eb5))))))) (q (q (q (q (q (q (w 0x2b36335857493af 0xd4c4794acf8d82 0x72c0a04ad1916e 0x5a2569c115005e) (w 0x174c3544169822e 0x18862e786208d53 0xe621cdc3450735 0xd141cb4399868a)) (q (w 0x11ae1a3846a872f 0xdc21b7c34306dd 0xd0c1b943718686 0x59e08b816686e7) (w 0x187a0b5c11702d5 0x17342ff461f8b9e 0x18062e686008bff 0x4fa0a0c1150281))) (q (q (w 0x19e433e413f822a 0x24e15a80928cfb 0x179a15ac5cf150d 0x17142f745e78b8a) (w 0x17b62e285ec8bdf 0x17a22f5c5c50bd5 0x43c0ab45e98b8a 0x56e087815a82af)) (q (w 0x92a0acc10f02b1 0xcec1b1424b8222 0xd8619d836086c7 0xe321c4c33d0711) (w 0xcf41c5438d867a 0x4be086812e8717 0x18521afc33b06bd 0x17242aa46158b8e)))) (q (q (q (w 0x4c608681308aab 0x2772099c10d0265 0x1a144da49dd8cfe 0x28b633f8a2c936b) (w 0x102a543c67f159d 0x171c544440b8a36 0x15de08685769513 0x1a37cc6f9000d)) (q (w 0x1bdc00346f18de2 0x1bde39a8198800f 0x66239ac7370331 0x1d1c12541998e76) (w 0x1cee3a4824a8e6f 0x92a3a3c74b0495 0x1dac1e0424b8e9a 0x1d2e3b683c08e93))) (q (q (w 0xf023a6c7710781 0x1dd41e0476b8ee6 0x1db63c385548783 0x15523b8c78b0aa9) (w 0x1e242aa47738f0a 0x15563c185548eeb 0x1ca2385c7a10e15 0x1e843b047298f42)) (q (w 0x1bde3d086f68ec3 0x15523a4c7a10e91 0x1e8c38f45558f42 0x1bc63d186f08e3f) (w 0x1d2a39ac7a30e69 0x1e8c3b9474b8f46 0x1c863cf87208ee7 0x1d6a396c79f0e59))))) (q (q (q (q (w 0x1e7c3b2475b8f3e 0x1cde3cf87368ecb 0x1c8a3b6c79f0ed9 0x1e6400347238f32) (w 0x6663cc8198800f 0x1d723a6c7990e99 0x1e043b3475d8f02 0x1dee3c0877a8ecf)) (q (w 0x1daa37cc7810df1 0x1d5c393476b8f02 0x1cce3ab87328e4f 0x1d12382c7570e09) (w 0x1d5c12547458eae 0x1d5e44b801a8497 0x6a1e5c3cb0035 0xd0c00d4347868e))) (q (q (w 0x1e0644a801a8687 0x6a19cc3390035 0xd2400d4345868a 0xf161e2801a8693) (w 0x6a1e8c3d10035 0x223c00d47839022 0x1e1e43f801a8f0b 0x6a3c4c8830035)) (q (w 0x228c00d478b90ca 0x1e7e44d801a8f33 0x6a3d0c8870035 0x224400d47a39096) (w 0x212e445801a9023 0x6a417c82f0035 0x641ea401b8f62 0x1ec63f583d48033)))) (q (q (q (w 0xf52007c00f07a9 0x20043d84015802a 0x1d5e400875687ab 0x1e02049c1190125) (w 0x1fa419c47818ffe 0xd2608d83488673 0x1dd23b8c1130ee1 0x44c2aa47758226)) (q (w 0x1dce08987728aab 0x1e0a089c1130ed9 0x1fec3c2476d8fb6 0x1e163f687868f07) (w 0x1e2a3c3c7f10f11 0x201c3cc47898fce 0x1e66401879e8f17 0x1e8a3cfc7f50f41))) (q (q (w 0x1ff440847a18fc6 0x1ec63fc884a8f47 0x6a3f5c7df105d 0x494537401b8f4e) (w 0x4944c1825c8f4f 0x91412189ce9003 0x98c12f81231023 0x5400c889e905f)) (q (w 0x5f2425c905001e 0x29b412e486580a2 0x57c347859490ff 0x1a9411482ec9107) (w 0x17c432d86c10c92 0x1902443c5b30cfe 0x1b12445c5f30896 0x24aa447c5ff03a2)))))) (q (q (q (q (q (w 0xbfc19348918616 0x225e165832a912b 0x225244dc0a308ed 0xdf441d48a38596) (w 0xdfc37949059062 0x24ae244848d08c6 0x29be28e85170ed5 0x2b3e42086051075)) (q (w 0x2442447c88f0d81 0x10dc3194ad585a6 0x2b660af859095af 0x11fa56dc12504b9) (w 0x193c56d4add8696 0x180c36b4adf953e 0x19ac34b859915c3 0x7ac0fb807695c7))) (q (q (w 0x2a06540856483ef 0x273622f845d1399 0x97a572c4330759 0x71c4c2499b9336) (w 0x273a4c2c65b0d8a 0x1baa573c149029e 0x88c0d64ae98636 0xc2c3e74aeb8456)) (q (w 0x18140a6858495db 0x142c4c94aef8aa6 0x10ac21883c095e3 0x2bd62ec862c95e7) (w 0xcaa57bc14d1509 0x171c3174af9842a 0x135c1e04afb8b8a 0x216c3f18aea95fb)))) (q (q (q (w 0x1e442f74aff8f5a 0x92413a4b018ed6 0x2c1626b84729607 0x135c583c50b0a81) (w 0x2c2e26a89909613 0x2c3636183f70bfd 0x195a587c65504e9 0x1a943624b118ab6)) (q (w 0x2c56031807c9627 0x2bcc583c4db160d 0x2c661fa805a962f 0x1b6a58dc14d0b0d) (w 0x2c7e1858b1d8a26 0x1e2254ac5531529 0x2c8600780150032 0x9da591c64f04e5))) (q (q (w 0x135423a4b258296 0x139c2188544964f 0xc1618286d89653 0x223445085d70ac5) (w 0x241a595c33b0682 0x2cb62e285cb0d62 0x1aba597c2ef066d 0x1a743594b318b96)) (q (w 0x27c259ac2c71667 0x76c36b4b378bae 0xcec2394b3983b2 0x76c36d4b3b867e) (w 0x171c36b4b3d83b2 0x1e342f64b3f8b96 0x6dc1ee8b418e92 0x17145a04b438b8a))))) (q (q (q (q (w 0x2ce25a2c1b71683 0x2c8e0ec81d71646 0x1d025a3c6150da9 0x15a210ec21d0dee) (w 0x1d243bb47418052 0x9ca5a4c43d0eef 0x5bc1394b4b8606 0x2d3e0db85ec969b)) (q (w 0x1d7a5a5c2471695 0xcec014835f0dfa 0x28ae08e8a2a96a3 0x219a5a9c5c90ac9) (w 0x185436b4b55886a 0x161a5acc6a116af 0x75c13c4b5b8ca6 0x7641394b5d83b2))) (q (q (w 0x2cc62e28b3096bf 0x2cca5b0c1b30d71 0xfc2c34b638582 0x2d9e173826696cb) (w 0x2d925b4c5530ac9 0xa42b34b65807a 0xd7e1ec835e96d7 0x1d025b6c5530ac5)) (q (w 0x27441334741824e 0x109c3b74b6f8d06 0x211c372885c96e3 0xf942b44b7390c2) (w 0x1b944314b7587be 0x1b125bbc8a11132 0x2d125bcc2670cde 0x1cfc3c94b4587ca)))) (q (q (q (w 0x1b525a7c5c5169e 0x1b625bdc5cb0b8e 0x2dfe17a8b7d8d42 0x158a5c0c47116a1) (w 0x1a0c5bc4b8387ca 0x2e1634488c896f3 0x2d925c3c3910b1d 0xaec1934b898aa6)) (q (w 0x2e362ea86c09717 0x150c5c7c4050da9 0x17145a94b918a22 0x2e4e17a832696a7) (w 0xd0a5cac4270755 0xbcc1934b978066 0x9c0bc42f38582 0x6400a87829733))) (q (q (w 0x6dc5b04b9b801e 0x2e163418b8496c3 0xb7e173880705bd 0x2e5a5cec2ef0db1) (w 0x21d45904b97822a 0x2e7e08e85689643 0x2e861ec83dd0dfd 0x2e8e42e82370f59)) (q (w 0x191a5d2c7970c29 0x17242b14ba7845e 0x1a8436b4ba98b8a 0x2eb62e586d69757) (w 0x2e9a5d7c0bf01bd 0x180c50e4bb18c06 0x2ece0a1827e943b 0x2ed61ec83dd1239)))))))) (q (q (q (q (q (q (q (w 0x2ede3b587910bd5 0x1e7430a4bb9837e 0xe343b2876e9777 0x2efe34d86b2977b) (w 0x1cf25c9c2c11725 0x1e7a5e0c1ff0412 0x234c00c800f002a 0x2f165bf897c9787)) (q (w 0x1b225e3c45d08e5 0x270c13a4bc98d4a 0x2f2e351884a9387 0x161a5e6c237066d) (w 0x5342a98af70812 0x2f4622c8472979f 0x1b0a5e9c06500fd 0x545cb4bd58d4a))) (q (q (w 0x2f6600a87a097af 0x2f6e27682d30d65 0x2f76288850b0ed5 0x2f7e288850b0edd) (w 0x2c82582c45d1609 0x115a5f0c52b0a5a 0x13942a04be38826 0x8b411281ac97cb)) (q (w 0x2f9e21a8542845b 0x12425f4c7630719 0x19c42ca4beb86ea 0x9b432b4bed8922) (w 0x2fc65ef86d497df 0x240400c80150f31 0x4644f983d497e7 0x270a5fac349068a)))) (q (q (q (w 0x7d40b349c385f6 0x2c725fbc5950b1e 0x18403e4b1d85fe 0x4ba5fdc22717f3) (w 0x178c2b14bfd8e4e 0x2cec4404bff869e 0x300639681589677 0x300e17b815304e5)) (q (w 0x160a602c15504ed 0xe9a603c4050802 0x6f40974c0986ea 0x303616686b09817) (w 0x16362c6841d0731 0x140e28283c70a05 0x141600387110169 0x28ba607c0b302b1))) (q (q (w 0x16c0404c11820e 0x30562eb862e9827 0x158a60bc5f10d81 0x13b45064c198baa) (w 0x306e2198542941b 0x307630383790b05 0x307e376875906c1 0x1b22610c4090715)) (q (w 0x1a844be4c238bfa 0x1b6c36c84090c1a 0x2a344894c25890e 0x17d409d856e984f) (w 0x163c20d85908beb 0x30a62ab856e8837 0x30ae2ce85570de9 0x59c03081e900ed))))) (q (q (q (q (w 0x30be2128646985b 0x106a618c4d50a81 0x30ce345859d0aae 0x104261ac60b0da9) (w 0x182c1bb840b8816 0x30de390876e8823 0x3e261cc3530acd 0x13ec32d40f9818a)) (q (w 0x30f61a9847a9877 0x2d861688b610655 0x12fe25c84bf08e9 0x2b7a61fc2fb04e9) (w 0x1a6432b4c41859a 0x281c36b4c438482 0x3116169892e940f 0x11da623c9b71109))) (q (q (w 0x20b4051833b067e 0x312e05189649893 0x313644084e71675 0xb2c627c1071345) (w 0x1b8c22a854e98a3 0x31162768c4498a7 0x315619f833d136d 0x122a62bc68d170d)) (q (w 0x228262cc33f067a 0xe9a621c82d1886 0x34c4d14c5b884a 0xcec4b28b3b01b6) (w 0x5fc2c849659102 0xd0419d89e498bb 0x311e623888898bf 0xcfc19e84a7092e)))) (q (q (q (w 0xa443738c4298c3 0x12d424385070a9e 0x1a4c1a0833d110a 0x139c4444c43867e) (w 0xe9c2128c43093a 0x220419d833d073a 0x311a621cc611676 0x310c43e84af093e)) (q (w 0x11fa621c33f067a 0xba4361456b8ad6 0x318e1098328988f 0xca2632c4e713b1) (w 0x2222633c2f90202 0x9942b74c698962 0x31b61b3856c98d7 0x2cea4e3c14d138d))) (q (q (w 0x143c4b74b3b89aa 0x31c6165825e98df 0x305a639c2d904bd 0x40c1934c178cfe) (w 0x31ce1208c7298eb 0x310a63bc2330c91 0x221259dc4a71676 0x218c253849d12ca)) (q (w 0x2722424c8491676 0x17c45ea496583fa 0x2f562ab85729677 0xc92553c67f154d) (w 0xb445014c4385f6 0x31e61208c3e9407 0x2272535c69914d5 0x2126299884918d2)))))) (q (q (q (q (q (w 0x121a634c2150c61 0x15c263dc33f067a 0x186c3214c7d823a 0x212462a888898ff) (w 0x320e08383269903 0x212444484971899 0x1ae2424cc81110a 0xa146244c4d8596)) (q (w 0x3206212854e9893 0x25ea642c67f12b1 0x1a4413f4c878dc6 0x228e07d88a29913) (w 0x31844408c491091 0x31860e5813e9893 0x5400780190f0d 0x7bc30f4c8b9186))) (q (q (w 0x323622d848a83df 0x16442c9868d072d 0xf9425c83c0991f 0x27ae34789ea9923) (w 0x324e181830912f9 0x72464ac033027d 0x1b04335856f0dea 0x1bd636e85f112f6)) (q (w 0x160c2c381e102ad 0x220e2ab8882992f 0x10bc35783df074d 0x4043d24c998bba) (w 0x29437e4c9b8212 0x13945134c9d813a 0x327e15980c4944f 0x6b2650c92704e9)))) (q (q (q (w 0x1b1436081d1055e 0x24040078bf29947 0x9c37e8c9097e7 0x974359825f0d62) (w 0x2046408825e994b 0x269a64fcc9f01e1 0xb5c35949a785b2 0x9140158504994f)) (q (w 0x11c412f82630482 0x220e2d088828a0b 0x1c840598b250261 0x32a639e87390df2) (w 0xb5c12e81bd0d71 0x9dc020848a9957 0x10041c54cad8166 0xbec28789a0995f))) (q (q (w 0x32ce1be8a349963 0xb4c65ac0fb064d 0x1fde25387f6996f 0x1e5a547c161151d) (w 0x144c52a4cb98eca 0x32ee22a807e94ab 0x1f924b0c9610911 0x4440878291135e)) (q (w 0x2522087c2850fc2 0x4ec51647e186fa 0x32f638a8af28fcb 0x2e1a65fc2bb0d91) (w 0xf841d34b878aae 0x330e26a853c9983 0x1baa662c1051411 0x143c36a4cc78d26))))) (q (q (q (q (w 0x10741cb4cc98d32 0xd9c23f441d8b22 0x2642666c6851997 0x28c13049918576) (w 0x1f74088810d199f 0x4441304cd1821e 0x334e08787dd021a 0x29e266ac50f0a79)) (q (w 0x36c531421f843e 0x434088825d04c2 0x1fbc3fb810f0fba 0x19344db410d99a2) (w 0x2a3a088cb910802 0xf6c31947f78d1e 0x2a3e212854294c7 0x26a25c8c2cb04c5))) (q (q (w 0x2c2a668c5d7059a 0x71411c4b0b8576 0x3366019836e99af 0x1fcc24b80a30fdd) (w 0x334c08787dd021a 0x43e2ea8640821b 0x1dd21fbc3f70c01 0xd0408947758682)) (q (w 0x1dc61a087708227 0x1dca2aac3410aa9 0x1a2c20d43418682 0x1dce33f8b3a8837) (w 0x2d0a3eec5c51921 0x171458047ef8c56 0x1bd633d86f48fe7 0x1042571c66315c5)))) (q (q (q (w 0x19942cb44118a36 0xf6c5d045938b26 0x1bd62d786f48b2f 0x244a580c4ef1769) (w 0x10a42084b3b8a1e 0x2d0e09289748823 0x273464e8afd08e5 0xea42168427009a)) (q (w 0x2bf608680a5074e 0x2e8626b84e30781 0x11cc29e842d1399 0x124464e85071742) (w 0x2bf41ba83790702 0x279257ec10d014a 0x19b42b549e58aa6 0x15ae362865b16f2))) (q (q (w 0x27ea5dac01917ad 0x2c2e40089d91616 0xa8c0428b65139d 0x5dc130825d03b2) (w 0x53412089e104ee 0x6cc12e49cf821a 0x53412089cf02ee 0x9a4424824112be)) (q (w 0x5340bc8af70b8e 0x1dc432b495f8aa6 0x2ac13686fd139f 0x122448b837f06fa) (w 0x4341348849090e 0x116c1a9835517af 0x982648c45b08e6 0x116c4ec4cd3825a))))))) (q (q (q (q (q (q (w 0x307e0868c1e99b7 0x21b266ec14d04ed 0xfcc32d4cdf8962 0x338e1f88cd899c3) (w 0xa941394ce58ade 0x277c2c24ce78546 0x33a60ed81d913bf 0x154c675c37d0b05)) (q (w 0xe9c22c8adc99db 0x23b45cd4cef890e 0x17e4175865a9737 0x33ce328847499e3) (w 0x158a67ac03902ad 0x33de328834f0bb2 0x307c1e084dd08e5 0x9da67cc10d0dfa))) (q (q (w 0x11ca67dc0ab0492 0x4ca67ec4ef1432 0x143c6624cff8362 0x340e27686b89a03) (w 0x2c428f830b1341 0x3f408287a49343 0x11f41fb856c9a0b 0x158c0de85ec87ef)) (q (w 0x6a683c6510ace 0x1eec00a800f0032 0x75c0f086309a13 0x34363268c349a17) (w 0x18b431881b70fe5 0x344616886b29a1f 0x9d4139803d016d 0xf842ed897c9a27)))) (q (q (q (w 0x345608685670aca 0x345e34f85150da9 0xe2a68cc9250dad 0x146c4be4d1b8ed2) (w 0x11fa68ec10d0a2a 0x1502338c65d0ce2 0x285268fc54307b6 0x4345444a15821a)) (q (w 0x20be086882e9513 0x1bb2573c10d15cd 0x43400346ed821a 0x1bc608686f0800f) (w 0x1bf24e6c10d1399 0x43437946fd821a 0x1be608686f88de7 0x1cfa39ec10d0e79))) (q (q (w 0x43439c473f821a 0x1bde08686f68e73 0x66239ac10d0e69 0x4344954199821a) (w 0x2f160868bc49257 0x2f024bec10d12f9 0x43410e4bc1821a 0x2e060868b80843b)) (q (w 0x2d3a5a8c10d16a1 0x4346124b4f821a 0x324e0868c92984b 0x2042282c10d0a09) (w 0x4346524811821a 0x32760868c9c994b 0x24ba086c10d1951 0x125c46b4ca9859a))))) (q (q (q (q (w 0x1cc40ac4d218956 0x167c5c34d238df2 0x1be43988156970f 0x1e5a692c08516ca) (w 0x10241bf86150de6 0x25f2693c913136e 0x1642107cb49041e 0x34a62ab815f0b42)) (q (w 0x1c92380c6ed0e01 0x55a695c1310df2 0x1b6a0abc7390e5a 0x10cc3184d2d8a36) (w 0x34c628786da9a5f 0x6400780150f61 0x1bf41e04d3391c2 0xcac1788bc09a6b))) (q (q (w 0x41c5024d37864e 0x9dc3298584940b 0x33861f88ce09a73 0x1b0c32d86a30a01) (w 0x34f609282609a77 0x5724cec66f1339 0x133c062415d822e 0x9c6954d3f812a)) (q (w 0xcda695c25d04be 0x18b26a0c1d1038e 0x350e30586d50806 0xd4c23b825b0ad1) (w 0x146c1bb84869a8b 0x25c637889709a8f 0x6960cd81a505d9 0x18526a4c12b04b9)))) (q (q (q (w 0x28c5234d4b83b6 0xb2c4a54d4d89e6 0x35461a68d349a9f 0x1aba6a9c6991245) (w 0x12c44704d5589e6 0x35660af85989aaf 0x19026adc1670b31 0x35762e685cf08a2)) (q (w 0x17342e9867f0d85 0x15b466c856e9abf 0x17442e683c919b3 0x358e0a185909ac3) (w 0x31b2694c68f1a51 0x17442e686850b3e 0x174c34086c298db 0x15c44764d658b9a))) (q (q (w 0x78437b87589acf 0x18bc011847106be 0x5f43d385690c66 0xb5c1628a8113de) (w 0x2a0609285d715be 0x2b6256fc34b1811 0x4940be4ad98d1e 0x173c0c28c5c9813)) (q (w 0x11c2c741858ba2 0x31762e885cf0b22 0xe2a6b4c49d1785 0x2afa6b5c76f0eca) (w 0x1a0c3614d6d829a 0x35c62e685d31adf 0x32426b9c57d04e5 0x2422648c6990a1e)))))) (q (q (q (q (q (w 0x116c4fa4d759aca 0x35e60a689e09aef 0x22c46998cb311a5 0x12cc25884a11186) (w 0xf4c1e783c90956 0x35f63028d2e9af7 0x23da6bfc0b31a69 0x12744704d7b9af6)) (q (w 0xd9c342856c9b03 0x2a226c1c5d10b9a 0x361636b89170a32 0xf3c699810513b5) (w 0x361e46183d30792 0x5f41d6811d1505 0x14421a85d10b9a 0x361a6c4c3671162))) (q (q (w 0x19046b084251aba 0x216a6c3c5cd0b9e 0x36360a68d8b8512 0x363e458805102f6) (w 0x34244108d870b62 0x361e1e483d3079e 0x16c408e88651161 0x17340fe856d0aea)) (q (w 0xf3c11b8d090ba2 0x2f0a432c3c907a6 0xf241d4837d0926 0x22c402883d3079e) (w 0xd2c6c4836711c2 0x7f419a8d8710ca 0xf3c11b8d091042 0x2f0a432c3c907a6)))) (q (q (q (w 0x139429e850f093e 0x19046ae84251a66 0xf3c1e485cf0b62 0xcd46c785cd07a6) (w 0x1a1433f88c31212 0x7f411b8d0910ca 0x20841e983cf0792 0xa455c89d690cb)) (q (w 0x345c68e84730292 0x224c2e1845b125a 0x35a430286990daa 0x153c26a86b30546) (w 0x177c21285070806 0x2a5c31886d50bba 0xf2430286991aa6 0x208448083d3079e))) (q (q (w 0x324c6c54d5d9186 0x17742ef842b0a16 0x354c54b86310daa 0x224c2e186050d32) (w 0x24246ae8d699a66 0xf240fe83331abe 0x219448083d3079e 0x16fa6aec33511da)) (q (w 0x17342b7857506ce 0x2fc26c3c6850ba2 0x26432784310de6 0x98c12e8631029e) (w 0x13ec00e8d3302ee 0x1b0415d883f027e 0x174c0d08d5f05ce 0x170c1e983cf0792))))) (q (q (q (q (w 0x1a1441088930b9a 0xfda5f8c605023a 0x10942a784a30b7e 0x68436a86310a0e) (w 0x1a6448086850ba2 0x2fc44848d691212 0x7f46ae8d870c0a 0x15e41e983cf0792)) (q (w 0xcd447688651202 0x16d62da8d8287ef 0x2f0a5f8c5df12f9 0xf246648d5d8942) (w 0x18141fb83d3079e 0x355c47688651202 0x35dc4614d6987ee 0x173436084d509f6))) (q (q (w 0x22c26c3c67b0ba6 0x34cc2808d2f0b6a 0x361c1e983cf0792 0x174c2e686c10c0a) (w 0x125428045b58cf6 0x20fc2da8bc30936 0x24246af82e70d82 0xf242e981fd1ad2)) (q (w 0x24042e683d3079e 0xfdc33d833510ca 0xa4441f43f791da 0x16d61858278892b) (w 0x27ba432c14d02f5 0xf4c6ae4d69829a 0x5da6aec3c9079e 0x20840fe81251b1a)))) (q (q (q (w 0x230a1fbc49507ee 0x12bc4584d8789f6 0x18c421c843711c2 0xf3c1188d0903fa) (w 0x240430283c907a6 0x432118c3f70466 0x1bf468d43f78606 0x1cfc2ee8bba9a37)) (q (w 0x362e347827e9b13 0x34ca6c6c125107d 0x1b026c7c4b10836 0x36462e685d30cf2) (w 0x24240d382df1ae1 0x30260288c0885bf 0x16942cd88b11736 0x364e1e983cf0792))) (q (q (w 0x164447686590add 0x5f40a1811d024a 0x7f40288d9582f6 0x208411b8d090b9a) (w 0x174411888f70466 0x173c1e483cf07a6 0x17342e78d949b2f 0x32542b64d958ba2)) (q (w 0x17340d08c958ade 0xec43204d998ba2 0x365c45885cd066a 0x23dc2e785930b9e) (w 0xa240b343b18462 0x23b42b7865918ba 0x50c0bb811d024a 0x69c0fe83b11b2f))))))))) (q (q (q (q (q (q (q (q (w 0x23dc11988210b9a 0x230a1d8c5d10462 0x69c6cb4d9b892e 0x365e2e888210b9a) (w 0x27ea6cec4a91185 0x2a042eb8633074a 0xaec19a86c31212 0x2e6c120812504ba)) (q (w 0x19643478d9910b6 0x20846ca8d970b22 0x7f41d88901052e 0xf3c1e485cf0ba6) (w 0x17442e685c307a6 0xec612b823111ee 0x1bc46cac09d1185 0x15448487031aca))) (q (q (w 0x5f400f839d1502 0x15640928b430b82 0x188c41088930b86 0x1be423186569503) (w 0xb1439f873d0ee2 0x5c4027825d05ae 0x9d41818d1c9acb 0x170c231808517ae)) (q (w 0x245a5ebc6991126 0x2f5c0868ca50606 0x96c49786b107ca 0x1a6412088930b86) (w 0x365e089865697af 0xb142bb873908c6 0x47c0918bd704be 0x104434c8d6502fa)))) (q (q (q (w 0x167c6af88b11212 0x5140a58a8111da 0x208447b88930b86 0xc241fb4a818482) (w 0x9cc67d811f0246 0x170c540817713de 0xfde12088211126 0x15dc39c808f1b2d)) (q (w 0x48c02683090606 0x5ec13b8273023e 0x3602540c24102ee 0x22432b4bd7943e) (w 0x1cf439c86f90226 0x25d412e82d7058a 0x52c5eb8171009e 0x242434c8a81028a))) (q (q (w 0x22c42e085591abe 0x1a342cc83750722 0x8f403683f71786 0x173c0d081fd0c46) (w 0xf4c1e783c9034e 0x23dc44985d10b86 0x342211ec2411042 0x24041fbc2371b26)) (q (w 0xa2414d885b047a 0xf240fe83350666 0x8c447b83d3079e 0xfda11ec8210762) (w 0xf4c1e783c903fa 0x34ca1fbc23111ee 0x2f0c367849d1a5e 0x15dc4588cfb1502))))) (q (q (q (q (w 0x23b401b83030b3e 0x9dc139811f0246 0xf240bb817b13de 0x224c2e183d3079e) (w 0x195a540c24111ee 0x2e40794bd78da2 0x12243ea80910a0e 0x34264d080ab08c6)) (q (w 0x216c1fb8a811201 0x208411e81430512 0x8c61d8823103fa 0x8c211ec0ab0911) (w 0xe5a118c3b10312 0x8c424a43b1895e 0xfde51a8d9c8463 0x125634185010d91))) (q (q (w 0x6842d285ad0475 0x272251ac231034e 0xaec1334a8181f6 0x141c4f34d65864a) (w 0x26844b780430faa 0x1a3442d816711a6 0x17442c785930d1e 0x190443a86e31212)) (q (w 0x8ec2e785cd08aa 0x69c0d082310472 0x367602289e69b2f 0x234c4d087d50762) (w 0x69c347868d10b6 0x12041d84d9f879e 0x127446943b1879e 0x367c62e83b11b43)))) (q (q (q (w 0x11543208d970a96 0x8e411d85cd0b9e 0xec611881a70342 0x17341a583531acd) (w 0x365e142883e9acf 0x273437e8477013a 0x10b458284270782 0x125c4618d67074e)) (q (w 0x5dc026804f023a 0x170c1c888b102f6 0xe5a6cfc3751126 0xdd41e788d307ee) (w 0x20840fe8d9f07ef 0x59c0a183b111c2 0x17442c881a718ba 0x2c42464c5d8b9e))) (q (q (w 0x4402280f90faa 0x234c29783f70a1e 0x1a3c346885b0632 0xf3c0d5837518ba) (w 0x238411881a707a6 0x3e43ea43f78762 0x14bc008804318ce 0x1a3442d831902ce)) (q (w 0x173c2c785930d1e 0x17441e983cf0356 0x69c1d888e103fa 0xec61fb823110ea) (w 0x11da1fbc2d31211 0xf044e686fd0136 0x134027842d084e 0xd4c1d483a7160a)))))) (q (q (q (q (q (w 0x127447084971186 0x208444985c306ea 0x166c4768a351162 0x8c40d0823b0762) (w 0x4946cb4c5d834e 0x7f46d1c1771b3f 0x31742cc814311da 0x166c34785d10b9e)) (q (w 0x69c11881a10476 0x5f262ec8210762 0x367e47688211b3e 0x35d615d82cd1ae9) (w 0x121c245851f12e1 0x35d412e8655048a 0x9a44498285107e 0x12e42018d349b4b))) (q (q (w 0x122c1d3808507b6 0xd4c23b8473090e 0x369e44985c308b6 0x230c1428d8d1b49) (w 0xd46cf804f1b4e 0x7f41e78375072e 0x22c4410823110ea 0x368a01ac8d311da)) (q (w 0x317401a85990286 0x7f42e885cf0d1e 0x23b451a863d1042 0x68411d83b10b36) (w 0x1dba01ac1a70462 0x317637984df09e2 0x30fa6c6c8930b86 0xddc6c680ab0492)))) (q (q (q (w 0xd4c22d8da708e6 0x36026c6c04f009a 0x19544d74d8189ce 0x16640a18d8113b2) (w 0x173c6c688d30d1a 0x21d451a88b10ba2 0x166c476803510b6 0x8c40d0823b0762)) (q (w 0x35926c6c821034e 0x20fc32c866905f6 0x50c08e81250b32 0x173c6c6817b02fa) (w 0x216c43a81fd0ba2 0x166c4768821006a 0x8c40d0823b0762 0x36042394d65834e))) (q (q (w 0x1340278da711a6 0xdd441083530752 0x8ec2cd88ed1aca 0x22c40d382310342) (w 0x26ba6c0c3b1146a 0x1954328856702e2 0xdd41d48d8106a6 0x28d445883531aca)) (q (w 0x23b401a885b10ea 0x68411d83b10b36 0x359641081a70462 0x9040928d7504b9) (w 0x21d40fe8c429aeb 0x3606118803510b6 0x143c6c6c49711a5 0xaec6b883f69b3f))))) (q (q (q (q (w 0x230c6ba883f1b02 0x23b401a885b1aca 0x8ec1d8863d0b36 0x21d40d381a11042) (w 0x367c47040358462 0x57c0f1885a8763 0x143c469868d0b22 0x17442e7803503fa)) (q (w 0xe9a0f1c23110ea 0x163c45883751ace 0x234c3468c57030a 0x173c0f185390a1e) (w 0x28a20c2c0350ba2 0x234c346859906ea 0x10cc2e885cf0a1e 0x60c45888ed1202))) (q (q (w 0x61451a85a10b4e 0x238401a83b11186 0x1b0434088c2830b 0x176c39f89091742) (w 0x1354305860d0bae 0x2dfc29e8d2f0c66 0x23b448084330dd6 0x16ac2d085a71162)) (q (w 0x17342e185d3146a 0x8c443a81fd1126 0x6160c288e1006a 0x17342e986810d81) (w 0x23b409a856e83c7 0x17442e681ab034e 0x17442e78ad8826b 0xec4526885a8763)))) (q (q (q (w 0x21d447081fd030a 0x9ca0c2c0350462 0x60401a4539932e 0x36742578c8e8303) (w 0x1a3446989a10faa 0x173c0c085910b26 0x6142e883cf034e 0xc920c0c23104d2)) (q (w 0xb2c41f41858596 0xd40c481808b57 0x216c0c483b08303 0xd20c0c0350302) (w 0xbec4c04a4d8312 0x29341d8898190b6 0x8c443a839511a6 0xdd40c08507006a))) (q (q (w 0x1cac0dc8734872b 0x192c34f81591a2a 0x25b401e860b0c1a 0x270c6218b7f0db6) (w 0x224c2e182fb0a72 0x141c0b6857903fa 0x24042d088ed0302 0xd411888750b4e)) (q (w 0xe542478396949b 0x35621cac181079e 0x123e2e885cf0d1e 0x216c2e78a4d0b25) (w 0x2712526c035091e 0x123c42d8a4d0286 0x141c01a823110ea 0x2604469448f8302))))))) (q (q (q (q (q (q (w 0xe5451a83910762 0x604283848f06ea 0xd61188875006a 0x6fc6038c0312f9) (w 0x193c325869f07ba 0x248c54b86311756 0x7f444985c30c0a 0x21d417d803511ee)) (q (w 0x40c3dd41818462 0xca40c08901046a 0x21d40fe82fb1886 0xa2c42d41818462) (w 0x11ea0c0c181072b 0x1a1c09a43b184b6 0x121413c413591da 0x2606013812e891f))) (q (q (w 0x27160dc81bf0ac9 0x244a51ac1e512f9 0x36444844a4d923e 0x984343883e95b3) (w 0x474042808d0ada 0xd4c6b386f311da 0xe9c026804f0696 0x1d2c3bc843f0756)) (q (w 0x121c67e85150ede 0x230c22d8c8d1a8e 0x17342e1837d094e 0x1a6447088930ba2) (w 0x23846d0803511ee 0x15c455e88ec98af 0x32362e6811d02e2 0x22c26acc6850add)))) (q (q (q (w 0x1904371890918ae 0x23842e785cd08aa 0x8e4036823b0c46 0x20840d381a10462) (w 0x2d6c4d7406d8302 0x1bf43b44b5b829a 0x2384257806c98af 0x2af42318ae680db)) (q (w 0x359644985c3136e 0x1ce2024c05f0091 0x2b9c3798a850c22 0x1241c387570106) (w 0x4840938d6506ea 0xda447685530ace 0x8e444985c31b06 0x143c5bf81a70342))) (q (q (w 0x23dc41089cb0faa 0x21d40368181006a 0xda61a581fd0462 0x1b41b48a531185) (w 0xed21b4c23110ea 0x68411d823908a6 0xda41188181034e 0xbbc07c436991a6)) (q (w 0x26dc008805f123e 0x1f541b483750736 0x234c297850f1396 0x7f41e983cf0356) (w 0x6040d381a10472 0x14cc1188875006a 0x286c64441ab80da 0x8e619482ef112e))))) (q (q (q (q (w 0x27920d5c49f0355 0x7f411c436986a6 0x23b211cc23110ea 0x20fc6cc825d024a) (w 0x322411f8661049a 0xe6e41082ef063e 0xe6c19282850b55 0x21d40c081fd0472)) (q (w 0x1bc44b942398462 0x13c1dac2490737 0x219413c89af009a 0x8e442d814d05f6) (w 0x22c44e588930902 0xd447b88210356 0x8c443a806d0302 0x48c0be423983fa))) (q (q (w 0xa14027883f0a5f 0x16ae42d889312e2 0x2d6c328846316ca 0x143c1be8913091a) (w 0x22c44e5823911a6 0x21d40fe806d0356 0x208401a88f70462 0xdf4613406d8302)) (q (w 0x8e638080548357 0x1c061c380b31549 0x1d5e26a84e515b1 0xfda4b9c7210e71) (w 0x7f419282bb1abe 0x216a1fbc23110ea 0x12c447089c7051a 0x208401a88f710ea)))) (q (q (q (w 0x238250dcd5d0462 0x22c40fe849b1a5e 0x16e448086050b76 0xd447b806d1436) (w 0x16ec67588b08937 0x18142db88ed0aa6 0x1b450d85b91202 0x234a2dbc03511ee)) (q (w 0x16f224dc5b70936 0x8ec31e849f07ee 0x69c0d082fb0312 0x21d424d803500da) (w 0xb346cb45b78462 0x127c2de8aa71212 0x16dc42d80350ba6 0x69c0d0823b0c7a))) (q (q (w 0x7f419282bb00da 0x126e11888750936 0x2aa22dcc10711c1 0x17342e982bb059a) (w 0x125c57e88c28b77 0x127c2ba88b10696 0x97c08e812511da 0x127447085bb04ba)) (q (w 0x198433a824d107e 0x126c177827f047e 0x684410823b0c7a 0x17442e685c3034e) (w 0xd447b806d1126 0x216c348823110ea 0x126e03681890b6e 0x20fc0fe82ef0309)))))) (q (q (q (q (q (w 0x9fc1188875050a 0x8c42dc88748b6f 0x21d40fe832b094e 0x2742d54a1b8462) (w 0x160c26a814f19e6 0x141c369854f0b12 0x22c41be8aad090e 0xd447b81fd095e)) (q (w 0x21d417f863f0c7a 0x8c403681891042 0x16e424d88d308b6 0xc941958a1b1186) (w 0x18f42db86590b76 0xa1441f826903fa 0x16ae118887500da 0x6842d581890475))) (q (q (w 0x16ae118806d034e 0x14e22dbc18900d9 0x53417d8b5b091e 0x216c2db8821091f) (w 0x21d401a88f70b56 0x16ae24d88d30462 0x1bcc36980850d95 0xea40b8804d0b12)) (q (w 0x15d4458834b06fa 0xbf447687390b62 0x48c092811f05ea 0x97412f8325023a) (w 0x216c126883f0b76 0x208411d863d091e 0x17342e181a70342 0x1b40fe88930ba2)))) (q (q (q (w 0x8c443a803511ee 0x198411f849b11a6 0x1b603681890b56 0x17340c1817f0add) (w 0x3da0bfc06d0ba2 0x5ac0b4804304fa 0x121c0bf87d50a0e 0x192c328868514d2)) (q (w 0xdf455f858711da 0x21d40368143034e 0xd447b88b10462 0x22c2021c4a91b1a) (w 0x127425788d306fa 0x18f436983f682d3 0x116c64688ed090e 0x234c1b78abd0b12))) (q (q (w 0x2424e84af02d2 0x8ec0b5817b02ee 0x69c0d081811042 0x50c11881fd0792) (w 0x230c01a88f700da 0x16c411d41698086 0x8c40d381a10306 0x5a4470418980da)) (q (w 0xfde2728ca882d3 0x1a1c33f883f1212 0x2408e836f0aea 0x60c410816b02ee) (w 0x17442e683c9034e 0x5a4036814303fa 0x230c01a823110ea 0x47412e416b8086))))) (q (q (q (q (w 0x1acc513864f1ace 0x20fc48484e5059a 0x5ac6b086870cfe 0x5a402188c31162) (w 0x275a0b5c23110ea 0x1a6c60f8587070a 0xa404e83e10c96 0x291c51386b30d72)) (q (w 0x50c44985c3059a 0x156401a88f700da 0x8c443a816b073a 0x5a402188c309ca) (w 0x20844df856e8307 0x17442e681350d0e 0x1564036814303fa 0x19fc0bf8d98826b))) (q (q (w 0x4d441f81831212 0x25f209ac16b0312 0x170c5a0816b8c12 0x41c195417f9126) (w 0x8c408388748307 0x2e8436985408313 0xca40f282a30e7e 0x5dc09081890656)) (q (w 0x224c2e181811042 0x102402188c303fa 0x21d40b48abd150a 0x23dc09a88ed0462) (w 0xd60368143006a 0x2da2021c75719b5 0x363c6bd406d824a 0x17441e983cf0792)))) (q (q (q (w 0x143c60d41358b9e 0x60608e826282d3 0x22c20c4c50f14b9 0x12cc46988c30086) (w 0x4d2021c4a10956 0x10e6ab80430d2a 0x35ea0d3c37d1529 0x4d402188ed0b3a)) (q (w 0x4d6165825c8087 0x8c62ed85d912f9 0x18ca1c2c37d1525 0xaec192449b885e) (w 0x16de10a83248b57 0x24222dcc35308ed 0xaec12f45bb941a 0x159c60585628c7f))) (q (q (w 0x1d5e121825c8d2b 0x1f56288860f0da9 0x26fe1a984dd178d 0xdf42308515090d) (w 0x2a1637b878c9437 0x5f2549c6f91781 0x10fa54ac1210412 0xd742b347778eee)) (q (w 0xe1c55e4aa5824e 0xbd45d54aa9829e 0x100c305863095b3 0x1ce40a586f295fb) (w 0x309e33f86c89817 0x323634d84b90d5d 0x32a634e82c50d61 0x78a6abc4e912f9)))))))) (q (q (q (q (q (q (q (w 0x183439c41e389f6 0x135415d865a9abb 0x358623a825f1abf 0xc926b2c69914f5) (w 0x6dc3164d678422 0x138c4be4d758c62 0x360627185449af7 0x17442e6867f0ae9)) (q (w 0x363639a872a9b07 0x177435783db0c59 0x100c20383a69b1f 0x36366c681589b23) (w 0x365e17e82f50e79 0x36763028a9b1245 0x8546cfc2931041 0xaec63a87ba9b47))) (q (q (w 0x1b8c3238d7108aa 0x1b9c16f4c759202 0x24b46c342df9212 0xaec06880d90d92) (w 0x17342e98329064a 0x21d448486831b46 0x2c44e14d7185be 0xbec6b84d878a3e)) (q (w 0xb7c43a828510b6 0xd42e685cf18ea 0x2424142885b05f6 0xb7e6d082df10ea) (w 0x34742ee8a630d5d 0x224c2e183250582 0x1a6436b860d1406 0x31d625388c294c7)))) (q (q (q (w 0x1abc1608d1d09de 0x183453186270d62 0x21d444985c31406 0x1bca531c6990dae) (w 0x5dc0bd80b30042 0x352c0f0827919f6 0x1dbc3a587950c2a 0x33f26b8c8930b86)) (q (w 0x35c463a8da388b6 0x1a6436b840d091e 0xbec4b78a630a2a 0xb7c43a828510b6) (w 0xb7e1488da11b3e 0xda40a18c8f11ed 0x173c47685c113de 0x208402185d1079e))) (q (q (w 0xdba531c8b10c46 0x4742358d830016 0x50c13d81770cee 0x36642df868f0b32) (w 0xe5c4618a630cfe 0x173c2e984af094e 0x17441e983cf0792 0xa2c410883f0086)) (q (w 0x120443a82150c46 0x23da005c28b1042 0x1446c983ab06fa 0x115445887bb0426) (w 0x190c323842508a2 0xd42e685cf0dc6 0x23dc3478590879f 0x17044f783690286))))) (q (q (q (q (w 0xdbc4618d8311da 0x173c25784a71162 0x208402185d10792 0x6840058009027e) (w 0x24241e78901042a 0x21d447082df107e 0x230a005c28b1042 0x20fc12084a71a9e)) (q (w 0x2c42d88e105be 0x2e4708da110ea 0x6862538a731185 0xf3e131811f105d) (w 0xb7c41f81a10015 0x2e4708da111c2 0xf020d0c0d3064d 0x116c6b04a638812))) (q (q (w 0x28c6d082410b9a 0x78c461828910b6 0x78e16f883f0dce 0x2746a38cad1a69) (w 0x22c4461845b09ba 0x224c2e184af094e 0x9741f280270482 0x1a6435989a50d62)) (q (w 0x20fc0f189090482 0xb64144885b05be 0xb7c41f81e31212 0x2e470800b1b42) (w 0x35ba0f1c1b104b9 0x25bc62189090576 0x216a16fc5cd0ba6 0x85437582df050a)))) (q (q (q (w 0x10c00585330636 0x13540c442df8c46 0x238614888749187 0xb7e005850f05be) (w 0x114c2a181090f75 0x347a3ddc00b084a 0x26dc2048d71020e 0xbec48f86db15e2)) (q (w 0x143c142885b091e 0x238441082df0016 0x357c19542df8526 0x41c00585cd0a82) (w 0x182c6ab48e18016 0x332449784d914b6 0x23844848699059a 0x854375818505fa))) (q (q (w 0x14cc44985c30c46 0x2dfc18d82df107e 0x2084005850f0086 0x9140148238830b) (w 0xc8412e826302fa 0x2c4498109063e 0xcac1048b4e91c3 0x2dfc17e88e10596)) (q (w 0x2da41f08aa9073a 0x16c447689e5024a 0x1eec32285a511ee 0x17342e780350a1e) (w 0x5fa470c00b1202 0x2bc448a825d0592 0x238448f89970db6 0x4944f28b6907c2)))))) (q (q (q (q (q (w 0x16942d888f711da 0x17342e787bb0c8a 0x2c2878b7f006a 0x41c005417f9202) (w 0x11844898a148f77 0xcac104897d0d3e 0x150c68f84270596 0x224c2e182fd0f76)) (q (w 0x22c4005850f16fe 0x20840c286ab02fe 0x159a3ddc2df107e 0x23b452181250742) (w 0x163c2cc859b0286 0x192c1ba88f70d1e 0x247c36c89b71226 0x2c28785d10b9e))) (q (q (w 0x1aac0bf88b10f76 0x240441082df107e 0x2814484417f830a 0x5fe005850f02fe) (w 0xa7a0c2c213112d 0xc6c16f804302fe 0x5fe32585848087 0x9723ddc60514f6)) (q (w 0x1cd437882c90252 0x7842c081590e56 0x2cc48f86db136e 0x270c4d882fb0156) (w 0x2dfc44985c30482 0x25f2470c00b0a1e 0x23841ca4915880a 0xb7c41f804302da)))) (q (q (q (w 0x4346368d948087 0x9c092811f11da 0x224c2e189a504ba 0x48c08643958482) (w 0x25d45a18d0911c3 0x90444985c301a2 0x296e184830305de 0x296c58bcb170a85)) (q (w 0x224c2e182d50e7e 0xb7c41f800b0a1e 0x33ea52dc3090606 0x47c47b810d029a) (w 0x9741ca8027024a 0x90444985c3134a 0x1ce4055892a872b 0x49408f88b1021a))) (q (q (w 0x269412e8395004e 0x2c28788930b86 0xe5618483030482 0x16ea636c14d0355) (w 0x296c19b89010dca 0xd417783950576 0x21d416f883f0016 0x49468a40358086)) (q (w 0x16942cf890111da 0x26921cac8930b86 0x1b2415d85bb81a6 0x174c0c48c1b09aa) (w 0x170e005850f0b9a 0x48c4768b750a79 0x35c4693859b085a 0xe5445885c31202))))) (q (q (q (q (w 0x10242c985990cb2 0x1a8447b80ab06ea 0x50c0a289b70c96 0x1b646bc82751212) (w 0x278448f86db15e2 0x216c1208035122e 0x224c2e885cf0512 0xb7c41f800b0a1e)) (q (w 0xa5c410804310ea 0x1bca01ac04310ea 0x5bc4f040438166 0x55438042df864a) (w 0x7740f28584872b 0x173e11f8bb28b87 0x27842e8c16f04b9 0x1c3884893864a))) (q (q (w 0xbec6bc48b19a26 0x24061aa847a91ef 0x140416c8c271211 0x17341e983c90ba6) (w 0x23b415d800b0a66 0x10cc12a48ed824a 0x255e1a9895694b7 0xf4c1e485d30929)) (q (w 0x2c23685330b9a 0xb4c64143c9907e 0xbec00583c91212 0x21d441f828510b6) (w 0xf4e15d8c828793 0x216c1e482fb0016 0xf2643a883f050a 0x27da084c10918c5)))) (q (q (q (w 0xf2424acd4f0caa 0xa44005c00b10ea 0x25d4476825e8793 0xa2442d82410146) (w 0x11b400583c9107e 0xd44698d9b1042 0x173633f856e8793 0x366c1e482970015)) (q (w 0x1bca005c03511a6 0x3641924035814a 0x1040bd43c98652 0x365a2e9c38b0076) (w 0x3472410c32b059e 0x18c431785970bb6 0x2bec17a82fd0da6 0xca40688324907f))) (q (q (w 0x21d6203848a90b7 0x1bf2469c21510b5 0x12e45e348ed8166 0x24263af83c106c2) (w 0x2e0e1ac8b8308e5 0x172c0cb873b0cad 0x2f1e20484c2832f 0xca2613c51b090e)) (q (w 0x101c5e348219042 0x146c6a58baa978f 0x342639c8c759b2e 0x2efa693c5c9032d) (w 0x85463a4d5789ba 0x26fc1c54c759782 0x357e37e87690782 0x11ca6b0c5e50d61))))))) (q (q (q (q (q (q (w 0x171c69a4d6f86b2 0x2bde0a68af719f6 0x21ea6b8c2a70e8d 0x56a6c1c8610502) (w 0x364e0bc817d03ae 0x27c26cac04102f1 0x63c3a34d998ac2 0x1a5c36a4d9b8266)) (q (w 0x1a743584d9f8d92 0x36961f089f09b43 0x4cc0bd818d02b5 0x1d226d3cd9319fe) (w 0x195a6d4c8730a36 0x18b447f457d8afa 0x36b60fe83369b57 0x5e435085810dad))) (q (q (w 0x36c617d86d69b5f 0x1be439587251b4d 0xd3468d4db38de2 0x171c0a583c11b6b) (w 0xbec2478d1904f2 0x122c2038c590a2a 0x6cc3194c5988b6 0x5e467f817a9b6f)) (q (w 0x8c1d08c1e9b73 0x172c60688729b77 0x2f044104dbd8b8a 0x2e426e0cb7f1b7f) (w 0x160436d4b91824a 0x37162c08d929b87 0x130c5bd840912f9 0xe0c4be4dc7867a)))) (q (q (q (w 0x31d61048c749b93 0x146c34c8da30781 0x1ccc6e24dcb8a2a 0x5e419e83c11a1e) (w 0xb2409582629b8b 0x1b6c25e8a629b9b 0x298e37c8d970db2 0x130c48b81e51b8d)) (q (w 0x373e26e82d71b8f 0x1541928a951b2d 0x2f046e0810301b2 0x31241e0876b0e0a) (w 0xb446b04dd196fe 0x374e1a989669ac3 0x156414284af142d 0x375e14288529bab))) (q (q (w 0x102469682fb1baa 0xfc1ef8dd31ba2 0xd7448d845b090e 0x12bc5094dd186a6) (w 0x37446ecc8371bab 0x11dc2ac847509be 0x91c39e4dd188b6 0x15641488dd89bb7)) (q (w 0x374622d84771ba2 0x1c0cb8af71a35 0xefc2e48657011a 0xd4c6e885cb077a) (w 0x11dc1ef8c4906ba 0x116c243803f08ea 0x15ec32b41979236 0xeec25e8d170716))))) (q (q (q (q (w 0x369c0818054877b 0xef44eb83831b82 0x1ca43b087270e0a 0x2343ac875f0eba) (w 0xf7c6248c1f06c2 0x369a02ac487007e 0x1d243b7871d0e5a 0x17c42d886488e0b)) (q (w 0x1bf40558da68e53 0x2bde1e087270e66 0x37461bb83a106fa 0x376632b826f1b71) (w 0xe841be84df15ed 0xfc1ef896706ee 0x1c743998da695ef 0x195c6eec5550ee2))) (q (q (w 0x15404683a106fa 0x3124534896d12e2 0x1526efc487007e 0xf7c6248c1f0156) (w 0x12f46e88487007e 0xfc1ef8c491bbe 0x246c6248af7090e 0x164a02ac45b090e)) (q (w 0x21c42cf899f933e 0xa144238271029a 0xdd4415886f10ce 0x2bde0a1845b090e) (w 0x1cdc0ad83bd1b91 0xef639a872b0e72 0xbec2478c210db5 0x8245e08767077a)))) (q (q (q (w 0x5e40eb8af716fe 0xd54011802b02fa 0xf7c62480550006 0x246c22d8487007e) (w 0x195c25e870480ab 0xef66d9808d1bba 0x1dc439284bd1bb1 0x195c3b387748e0b)) (q (w 0xeee1dd84bd0716 0x368225ec13302ed 0x274c60f47378582 0x274e6dd837d029a) (w 0x30861aa83771a69 0x116c23a805508ed 0x85c21d4055832e 0x20da21dc17d1b8a))) (q (q (w 0x37261488dc59586 0x374622d848706fa 0x37241aa83770779 0xef601f83df08b6) (w 0x37441de83a11b91 0xef648d845b090e 0xeec6b584091a59 0xac0bc827104de)) (q (w 0x2ac4e98dbb183e 0x1c121ddc3df007e 0xd5461086fd0df2 0x2ac4e98dbb08b6) (w 0x3092382c3df007e 0x1c141dd49d3841a 0x246c22d8487077a 0x11d423b80551892)))))) (q (q (q (q (q (w 0x2bea02ac19708b6 0x2dec02a4197842a 0xeee37e8a6280ab 0xef61c1814912f9) (w 0x116c23a84e700a9 0x2de42ea8b9e80ab 0x28462e47058cb6 0x12bc433837714c7)) (q (w 0xfc02a80851892 0x2dec48d845b090e 0x7c5cc4b7990da 0x7c013817c9733) (w 0x1b6c2048a62973f 0xfc0428c4905f6 0x2dec48d845b090e 0x34b6142886098bb))) (q (q (w 0x2d46c982ff1b85 0x2f0439c86fb0e5a 0x2e7c0bc81ff0412 0xfc042801f004e) (w 0x34c06d88948df7 0x2dfc62e86fb12e2 0x2146248b7916f6 0x116c243803f00aa)) (q (w 0x172432b4b799236 0x10243164c5d8b96 0x12bc45b4dc38802 0x95c1488b789b93) (w 0x3746142884696f3 0x37446e0c0fb1b81 0x1be412b8d2712e2 0x3124243803f000e)))) (q (q (q (w 0x37664ec89669a4f 0x121c23983a112cd 0x1a7c6104ddf88b6 0x9bc3b8834d0cae) (w 0x33fc0bc814d15ee 0x1c9437e84731bb2 0x116c243803f0df2 0x2bde6ef88731236)) (q (w 0x1d7c6108dd306c1 0x11cc01480850dfa 0x121c01f8c4916f2 0x95c02a891b08b6) (w 0xedc6da4dd990e6 0x219413889931bb2 0x349c6ef8af702f6 0xa46248487007e))) (q (q (w 0x246c0428b7908e6 0x2bde22d825700aa 0x2dfc17d8bc110b5 0xd341e04db596f6) (w 0x349c6da8af69bb3 0x11cc01480850df2 0x121c01f8c4916f2 0x95c02a891b08b6)) (q (w 0x806100873895ef 0x264a57bc29115ed 0xd346dc8c2104e2 0xfc37c872506a6) (w 0x2de648d845b090e 0x349e2e289f1120d 0x36d608f82c904c5 0x98c0be831d132d))))) (q (q (q (q (w 0xc76011802b04c2 0xc741dd82451a9d 0x377e23b83df1b6a 0xb240bb81e10e71) (w 0xbfc19286db04b6 0x1bcc37c89711782 0x378662480a5013a 0x36d41ef831d0775)) (q (w 0x1be46e0431d88ee 0xfc62486fb12e2 0xa7a1ddcb7f010a 0x20f441583bb04d2) (w 0x121c57b869300aa 0x98a14fc91b08b6 0xc121ddc11f0366 0x2cf439c43058d42))) (q (q (w 0x1a7c1e046fb8776 0x370636d86d90812 0x5f432989c51b75 0x1ce408f826104c6) (w 0xc1437d8dc1061a 0x1bcc23a847707be 0x116c243803f0dfa 0xfc62489711236)) (q (w 0xc3648d845b090e 0x30c23546fb96f6 0x6b435282b913d6 0x166413e827b02c2) (w 0x219c1cf862d0c06 0x15d42cf85d50bfa 0xdd434785570ae6 0x2c33f87e70696)))) (w 0x4f7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(5,235),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,657604719426961424),(26,119989023840511190087385094),(33,119989097627488584571437060),(36,891803996355960967),(42,3468379745757711114260),(54,486445391383273513),(73,100067639189659),(124,67103426624814251013980302),(132,436884902143926289),(134,1182075622925584638699248678375628351238979588),(135,9445818464106941382765),(136,436896998047211552),(137,218259904036963),(151,10773132750418941878276),(152,10773348923201055662084),(153,10773348927599370608644),(154,35737685082148),(159,810742502202318980),(160,1026915284316102788),(171,262460819745340580137078677510),(172,10847144907794660253702),(173,10847144912193109417990),(174,8634116660276118233255),(179,819750800968704134),(180,508960090045882400),(181,18777597050402363529304283675741339692),(191,67627347927078),(192,90713736257556),(193,53330676514864),(194,292763115588943889),(196,508960090381541449),(203,62129588150313),(204,1806001728584532012),(208,418870503634599957),(210,105565801316527),(211,508963389520404553),(213,463922444504735782),(230,5111771407403575510474127448834244),(239,30239925592079),(241,270245118056210477),(247,131957436039345),(251,105015105691788),(256,119687567112827634096349201),(263,1248986025796747394734326425294449235749904430),(270,277330607695589446404865884176),(271,936844941103194257),(278,8892384591956164354210),(280,2292182188181463838263381710028846),(284,21763099804354644795244548),(286,423386199232012307),(293,15089697890763104739346),(298,53332622876752),(317,1551058362998058577834732205555827514763612588801264230464),(335,3894638628327868850761122554740777),(341,1270082716897075218),(346,131957435981998),(347,9076897086833086128283),(367,19647332235249081842475045),(370,68725987008577),(377,562985691508899871),(386,6308716575),(390,17614177706080137074805346574958477316),(398,9683496608940727977764782269718984239840074285062),(412,80273342496835),(416,216060880781411),(417,887298196832829572),(418,896305396087570564),(419,950348591616016516),(420,124804368744580),(431,11953868506667541897220),(432,11953940561512800755716),(433,11953940565911115702276),(436,3800484189480675614761),(439,954875284611965060),(440,1026932878649892996),(441,1026937276696404100),(450,4169428079253633032233),(452,12027664488512367419398),(453,12027736546106405347334),(454,12027736550504854511622),(458,56630687752199),(459,963883583378350214),(460,1035941177416278150),(461,25994340227052891329839108),(472,3394583752918373408805),(474,212945636062480596847296561156),(477,238717721305751572),(478,144296839210555928168030771995941166981159),(480,15053020595190753755202),(482,923326993851793540),(484,51131653275696),(485,932334193106534532),(487,262463237818372264576912883718),(488,986377388634980484),(489,103910358917182),(490,119860593524899),(507,563003285440045109),(517,4058707082415199346758),(519,53332153073696),(520,62128246087753),(525,9187550532977523703905),(526,4990047236500344315685013342699654),(541,16873609667073989666996327487959129138281727843852468493549574),(565,981902380739747986),(583,463918594737496105),(586,53332018733109),(589,508966136688746544),(606,722987208006830026910370938884),(607,52232909922324),(609,8389509214),(614,1008928926440472731),(641,138553499295956),(642,1886474563802689492889026859032582),(663,238717171281231877),(668,51681207705638),(682,213861857525859),(693,633901773675247879289155584181),(696,1062977070777794724),(699,144296340263207871467024375518977994047492),(702,4501505510174120886311),(710,1076488417469587590),(713,1071984270166769830),(715,55531042119757),(725,103908211408944),(730,30239120154646),(731,508942496182009897),(732,454910297112125460),(733,418867754385711137),(737,56631426015279),(742,9335115478367811158180),(743,1107989974219120679),(744,2213848007116476194855),(745,98531217785703672605704233),(755,13429788193594314358860),(756,13429788193594314358828),(757,13429734148748914294828),(758,13429788193594314162220),(759,13429788191944442740780),(762,73753367372096930460377261),(767,1080994217999302828),(768,1135039063399170220),(778,13503521126143398363182),(783,131957436039342),(784,131407076245678),(799,103907406004244),(813,1153060608667254972),(824,124809335447748),(830,1121531005711491109),(842,88255311515560969450618884),(851,74357940935341591244529842),(852,138555311210682),(858,68726725247036),(867,463909248217432086),(869,463922444504735766),(879,1157564209166024768),(886,1751936540138848260),(887,53332153114677),(888,1769950938648330244),(889,1787965337157812228),(890,76473745654667421699965096),(891,1751958533056086060),(892,1823994134176776196),(893,1906761930001758829903026243911684),(894,1842008532686258180),(895,486444291267928132),(896,463918594066268167),(898,77380587498732848476364868),(901,3186967),(903,3252503),(905,139104663568468),(906,3350807),(911,3219749),(912,3252517),(913,3285285),(915,3350821),(916,77380587593330982452273328),(918,3252519),(919,3285287),(921,3350823),(922,1769972931565568044),(923,68726725025851),(924,1783483730447679532),(925,14757656497436332810258),(926,1819512527466643500),(927,1842030525603495980),(928,486444287844851717),(930,3350833),(931,14905230450026009223186),(932,14352044320389790793794),(933,14499618272979467206722),(934,14794766178158820032578),(939,32989308690468),(941,3252549),(942,3318085),(944,3187015),(946,3252551),(947,3318087),(949,14942340130748496445506),(950,756685010740740136),(951,14610298737421724516418),(952,224307217989731),(953,9445872508951535780027),(954,222108194734179),(955,2271892347914856037619194541916176),(957,3318097),(959,12950091770787864870978),(960,80273342496875),(961,1026900988382969956),(962,900800198816596040),(963,954843394345042004),(964,864771401797632064),(965,1134987379439861884),(972,1080944183911415920),(975,963850593599782998),(976,819735405523927094),(977,1035908187637710950),(979,486444288650321940),(984,1008886589873487968),(989,62129319952422),(990,1080943079768596521),(997,711649014467035166),(1002,67077122302031),(1006,15053034108739421585474),(1008,463922444504834121),(1010,9335097462319832539309),(1013,810728206269186100),(1015,37480722203630075017445425),(1017,307042076661112988414421516332),(1019,8781695141208258961583),(1024,454900949786730537),(1032,2150098844208105591415719610859524),(1040,1819512527936421920),(1047,2150098844208105591415721020260358),(1055,2292162377815772736880093952466992),(1060,1491011),(1061,1117012568181407864),(1069,35738289045525),(1074,463901001410486280),(1082,427889798859579414),(1087,486444289120182308),(1089,1040457421293019305),(1091,5192923329040936262423042153939113),(1093,77380144857964065217847501),(1095,633901773896676373164203933900),(1096,47832447229983),(1097,19647332235249081842548777),(1098,35738154696735),(1099,35737685065760),(1101,46734747664437),(1103,1116972980930379896),(1105,4362510367),(1112,1744450652739608897727085804568580),(1121,995357646566121545),(1129,508942496181854229),(1136,9683563503006389360224246080095095127960367439890),(1142,123615875086332472095555588),(1147,463906499438485545),(1152,414377899861377029),(1154,8486403092793753395252),(1156,67792777968065419576748815993490915332),(1160,35738154885151),(1161,463922444504809545),(1162,2251609936497483573855380341899308),(1163,8389378110),(1164,68725986746399),(1165,51682885672982),(1166,563009333223923780),(1167,6308913214),(1168,1071984270166614182),(1169,67077793439806),(1170,67624126308374),(1171,51682885394454),(1172,34088551882774),(1173,119989355976491107170304004),(1174,50583374045204),(1175,8389361724),(1176,47834460512287),(1177,119859049816219),(1178,8053588008),(1179,8744567407048492089396),(1180,8744711522236567945300),(1181,9445872512251077689564),(1182,99517077127208),(1183,4295393320),(1184,8633945526239057166495),(1185,8053751880),(1186,8053850184),(1187,98961684234292),(1188,51682885673030),(1189,46733271146546),(1190,67626274054214),(1191,92365419872296),(1192,8053489704),(1193,6443139144),(1194,6443155528),(1195,454910297179234340),(1196,76473561187228334476247236),(1197,105558754000960),(1198,4295409704),(1199,3800484172986658922532),(1200,60479448473622),(1201,60479448473670),(1202,97311141396511),(1203,105559559307328),(1204,8389509182),(1205,100061195862070),(1206,67076518060087),(1207,68725785501751),(1208,19949268407121976427069444),(1209,1319612968828518444),(1210,30240126828564),(1211,30240126607365),(1212,7382745139),(1213,9445872508951536042172),(1214,262470492037476332793191841836),(1215,9445872513898734166197),(1216,10773132750418941878293),(1217,55529901023268),(1218,5192923329947815094563755007525026),(1219,62129319952446),(1220,3624304680),(1221,7181090856),(1222,11342381110),(1223,8053768264),(1224,1153060607592603709),(1225,6308978750),(1226,77380587593335931865440464),(1227,6308741171),(1228,9335052421375286984858),(1229,382843355748802580),(1230,1153060608667254963),(1231,8560329690577946525758),(1232,5838921759),(1233,35738154885152),(1234,32989040254996),(1235,68727664812085),(1236,8389492796),(1237,136903425425460),(1238,16710549556),(1239,35737819299878),(1240,35737819324454),(1241,8265105224756295360654),(1242,8560320698775009566884),(1243,53332153090118),(1244,45633759518740),(1245,13540387581146570522690),(1246,2271904730338006202848682145497134),(1247,563005484866117705),(1248,108307264643142),(1249,51681409032214),(1250,55531914371117),(1251,3800466176181140906025),(1252,35737349390367),(1253,53330676416543),(1254,262468981064678267941168398340),(1255,15053092659383337893938),(1256,9335106447525834768546),(1257,153825244025977693868251871259364050739241),(1258,32989040255012),(1259,2150183033198643116711202311913476),(1260,454914145604223049),(1261,53332018855968),(1262,9335097462319832735908),(1263,495452588020785190),(1264,34088551882790),(1265,53330676531248),(1266,463926291520200745),(1267,8191219159922732425358),(1268,8633927509091902857378),(1269,75566866777478066511241399),(1270,53332488675393),(1271,454892702644117542),(1272,8389492828),(1273,76473634987712128990462130),(1274,50583239802933),(1275,53332018872373),(1276,109407917236309),(1277,486444289657053225),(1278,50583239688243),(1279,8412616123095850721344),(1280,1153027620231053373),(1281,563017031214440493),(1282,68725987065921),(1283,4612235519708495314993),(1284,508960090515308561),(1285,414377898519330836),(1286,8389402677),(1287,454910296508121096),(1288,117658348167263),(1289,8412616116498780954676),(1290,302091223419751159162976346156),(1291,8412616117598292582454),(1292,563017029805252677),(1293,56630956449865),(1294,16040583290),(1295,508960089106333704),(1296,508960089106333764),(1297,563009333223923732),(1298,67627213692996),(1299,563003285440069692),(1300,454910296977907782),(1301,1098981675318534181),(1302,9335097462319832473764),(1303,53332622876704),(1304,436895898602676292),(1305,1135012667535646775),(1306,2251609936497372893390938420232236),(1307,53332488675360),(1308,1067458677488173236),(1309,30240126844950),(1310,391851654179504150),(1311,8389402684),(1312,47833453846550),(1313,454892702174330888),(1314,68725651243059),(1315,563000534983155732),(1316,963862685744357416),(1317,68725181423666),(1318,463922444504735806),(1319,508960088569339945),(1320,292764215905927199),(1321,53332153114689),(1322,6510313503),(1323,563017031214735452),(1324,16710811732),(1325,508960090515742793),(1326,508960090515800137),(1327,1085481870748164238),(1328,68725987065936),(1329,262471398990104467993778077702),(1330,67077793366063),(1331,54432335847494),(1332,67076048298015),(1333,8389304373),(1334,59380406312996),(1335,122407650373614628820762655),(1336,68725315903508),(1337,68725315903541),(1338,495452589698629654),(1339,68725181661204),(1340,936845491261661329),(1341,67077793439838),(1342,1121523316177813670),(1343,454910296507842580),(1344,4362469407),(1345,9003074083391569952837),(1346,1643872141999194156),(1347,77380587570812985120686244),(1348,33551491928950896100589612),(1349,8389304380),(1350,56630419439654),(1351,114905475432480),(1352,495452588557656105),(1353,2150098845719447346883892655210500),(1354,454899299512557576),(1355,62129655570480),(1356,131398552305702),(1357,67627347927110),(1358,68915412937760300121620500),(1359,563017031214735420),(1360,68725181661252),(1361,563005484463439945),(1362,454917444138770437),(1363,9445872513900143747260),(1364,463926292795170823),(1365,1080990368634101844),(1366,463918595878494230),(1367,41211057936378048911392574108870181030),(1368,508946894630821896),(1369,8781690634858913120422),(1370,8892371100950437871782),(1371,360328106927792145),(1372,495452589698654246),(1373,8389304385),(1374,56631627399206),(1375,463926292795432998),(1376,9335151509363249086587),(1377,123707138310196),(1378,9335106449725394895010),(1379,68725181661237),(1380,9076870068535266418886),(1381,9076838540037124833391),(1382,9261364533069014925476),(1383,1080990366486618164),(1384,9298185943824139460677),(1385,125355601207437),(1386,68723839262751),(1387,508966136420106257),(1388,7382507579),(1389,454896551270432809),(1390,1098999269653364805),(1391,109414628065353),(1392,16040017982),(1393,1130530513351917630),(1394,508960089106317320),(1395,2150190453584585897409895756611588),(1396,1157561459784024129),(1397,8633945523490613641361),(1398,954849988058800183),(1399,508963389520142377),(1400,6510305342),(1401,123314603042287727034376258),(1402,508967237811044429),(1403,6678153751929970925609),(1404,508942496047636512),(1405,7584178224),(1406,62128782958640),(1407,7121280982050014674960),(1408,68725181653069),(1409,34088551628819),(1410,53332421550148),(1411,6510305312),(1412,53332421550112),(1413,5192923286723219292046818753814569),(1414,5192923331761572848961158693486764),(1415,45633893752854),(1416,4501496501875354673202),(1417,9445872510600199241915),(1418,7674777876553733906572),(1419,123314603042287727302688800),(1420,108313439215748),(1421,463924642386993193),(1422,60479649619999),(1423,60479649538079),(1424,981897982156210240),(1425,3691388975),(1426,247725470047715335),(1427,121501739794452),(1428,508960089911697440),(1429,138553766846531),(1430,16912310332),(1431,1153027620096835647),(1432,8389484636),(1433,68725651243067),(1434,8389361723),(1435,68727060865116),(1436,8187682863),(1437,463924093772251209),(1438,6308634671),(1439,876606),(1440,307042983687519092713074475052),(1441,454893802491289620),(1442,307042983687532610109160570929),(1443,110621214004751794283593774),(1444,2271892346101135253292025345753104),(1445,3959873574),(1446,2287643990610569142309),(1447,307042983687456031321362907180),(1448,25390246441303524251942918),(1449,7181475876),(1450,7379562373944026071057),(1451,110621214004751793209720878),(1452,110620845024821127531683886),(1453,463909248888660009),(1454,30239858483222),(1455,247725470584791078),(1456,563000535318634528),(1457,68725651284027),(1458,56631425687559),(1459,9335151485721131761828),(1460,59380540940324),(1461,454917440850272261),(1462,59380540940356),(1463,76473191982101192137539746),(1464,980480551227314684194674253890),(1465,9482446177196128600118),(1466,55531578957860),(1467,1157493281471881280),(1468,9683496600773950989115620953206878939778826436612),(1469,876638),(1470,6308741179),(1471,6308765755),(1472,28110329535436439895031814),(1473,454917444139106381),(1474,134702322122836),(1475,9076870067985376272585),(1476,56631627014151),(1477,103908211408928),(1478,9445872513900345000045),(1479,67076518191183),(1480,454899300049428500),(1481,68723839295520),(1482,436892599463755784),(1483,108312969494662),(1484,22542538678277),(1485,1026940575633997924),(1486,12818792542),(1487,26391030702085),(1488,123314344747336099095494722),(1489,7121262964898364047376),(1490,14610325770565971460142),(1491,77380144857966262831390865),(1492,7181475908),(1493,7382483003),(1494,7382851646),(1495,5719867316400044381368080465543180),(1496,77380144848943668064821359),(1497,1107989974220161063),(1498,8634058124478226407589),(1499,2271899778577775274351287710793772),(1500,2271899778577775274351287710793789),(1501,15053047628335000698926),(1502,2150187984959095415146879673450502),(1503,68725651497020),(1504,14905446628855839596585),(1505,981902380337037398),(1506,2150168177918171692144604718940204),(1507,8389255239),(1508,9335151509363249086651),(1509,9335183041156771053688),(1510,9445818439365111021713),(1511,463926292258414633),(1512,116004651442244),(1513,936862533759131793),(1514,9003056070092773687460),(1515,441404995788070962),(1516,579421832443704358700487573558),(1517,68727664812097),(1518,14942340134597927993410),(1519,14610298741271156064322),(1520,8228216242957416915008),(1521,8855446076609772716231),(1522,563003286044188704),(1523,436900845800652817),(1524,14462706768234515324934),(1525,1108007568553951303),(1526,74357498236003469619675302),(1527,4501446951832817950743),(1528,20771479616327491572077834781940203566),(1529,1080983771162443888),(1530,42041825443638678169279933591151755396),(1531,609136625549358428175966994566),(1532,7674638264415529607308),(1533,8892267488468435869836),(1534,15089670863666976956420),(1535,563005485335814217),(1536,14647174186978827886598),(1537,463906499438460975),(1538,463901001544548359),(1539,56631426162767),(1540,3726571094802407170065),(1541,17613609726801645310645872814238875652),(1542,563017030878896181),(1543,727939573918184966781059522583),(1544,53332622876737),(1545,7674764365755724210308),(1546,563012083211083824),(1547,9445872513900143747292),(1548,130298906689604),(1549,508960090515644448),(1550,508963389319012425),(1551,247610980104290664207699984388),(1552,144294679154210597108698960016868626284550),(1553,76473782561666368001245357),(1554,18777495608639855208526839753340338220),(1555,68725315878991),(1556,9003074085041173471396),(1557,1121526065091354820),(1558,55012323650662952535687302),(1559,9445818464107209556049),(1560,121502545199136),(1561,1121527164602982497),(1562,67077793366095),(1563,10810269458237556883522),(1564,454917444139032612),(1565,9445872506202488479932),(1566,454914145604149268),(1567,35737819299862),(1568,4612194980714980483113),(1569,35738154885168),(1570,8389402689),(1571,77380587633871627314798765),(1572,67),(1573,47834460618805),(1574,563009333223759925),(1575,53330676514871),(1576,53330676473909),(1577,9335137992517187502225),(1578,6510272579),(1579,1472713363241877508),(1580,555356609162201624428960646370086738870276),(1581,114903864623172),(1582,7181320242),(1583,55529833930793),(1584,810740302977540228),(1585,292768063391268881),(1586,454916894383292489),(1587,436884901674221599),(1588,508967236401635369),(1589,73753182904656193364926645),(1590,3800452665382795665449),(1591,563003285574262839),(1592,35737685082132),(1593,68723168157716),(1594,8194999684024329533104423275208745),(1595,77380144848956864553558185),(1596,35737819324438),(1597,6308945987),(1598,1062977070777794597),(1599,77380144848956864486310063),(1600,1153045214564941905),(1601,53330676531260),(1602,9335137996365948010692),(1603,9335137994716412084412),(1604,968378385771675814),(1605,981901280825409620),(1606,68726725271643),(1607,589329584920792348176835461254),(1608,37782510945686461541326903),(1609,262470492037476332793527459884),(1610,604186074354943536044875022504),(1611,88859848212345678522023942),(1612,4612235519709502054470),(1613,711647912471830561),(1614,15089819494550180372486),(1615,8191336258459839643790),(1616,423386197889835030),(1617,5192923331761572821935160869372066),(1618,170161456337575601869779096912309474443270),(1619,563017029805056045),(1620,68726724976693),(1621,563000534513369133),(1622,391858251249369095),(1623,12027736547755672788998),(1624,436896996973273110),(1625,463924093772275785),(1626,35738289143839),(1627,68723839320095),(1628,3006791),(1629,1085491217066762382),(1630,84326745359715936150102082),(1631,9335178535360133824573),(1632,490936345016475718),(1633,121502545199184),(1634,62128917299217),(1635,1157557060663509113),(1636,68726859505751),(1637,9003042553245503996105),(1638,1031445275242807497),(1639,46732801359908),(1640,563012082606809141),(1641,454892702778163205),(1642,53332488675408),(1643,7084401001952498221200),(1644,604186074354943536047022768328),(1645,454914145738465353),(1646,463901001544704022),(1647,136902083346496),(1648,1153060606586691772),(1649,995412079304810661),(1650,4949492321115697447302158857339077),(1651,33539064520742),(1652,463901001477644326),(1653,495452590436966473),(1654,495452590638293065),(1655,604181237950080740354748391494),(1656,9445872508950931742893),(1657,54432000286740),(1658,10846928735012546469897),(1659,508962288800735305),(1660,1393940871248812579427992966671942448186441732),(1661,47832447107091),(1662,563017029335531597),(1663,10773348927599706152964),(1664,62128917241873),(1665,68726725287996),(1666,86871083065377),(1667,110016824881920224040419396),(1668,4505289598186841340625970691063810277406785580),(1669,62127776063527),(1670,62128715882575),(1671,2515298598550835422096582739853378),(1672,563017029805154349),(1673,84023517582450822507380754),(1674,18777495625973433720823837405930176548),(1675,7382720599),(1676,60477300727830),(1677,252563344724350999821138575364),(1678,262472003526792244406432153644),(1679,53332622811168),(1680,14295171158),(1681,252559716987521837668862312452),(1682,17115798285296357108853676720672382980),(1683,16912310364),(1684,1071983720276615337),(1685,2028404386586195586886435954900998),(1686,138550612820022),(1687,508967237542551600),(1688,60479649800254),(1689,1008926177124515936),(1690,262470492037476332790507159556),(1691,122105418783588137889505312),(1692,495452587550883862),(1693,633901773675279406685503455420),(1694,454892702778335252),(1695,14161494171),(1696,1153051809688305837),(1697,67077793480783),(1698,32644723754748930249170997),(1699,47834259382345),(1700,454896551270432813),(1701,13503521126143398363185),(1702,68725181481013),(1703,46733606690866),(1704,17614096571487847391846150224063021060),(1705,68727060881470),(1706,68727664902229),(1707,68725584339004),(1708,8707908163813708046500),(1709,4990062091780815668180820811907206),(1710,14610330274165867102252),(1711,1393940871581444104355520597332455419044478980),(1712,563017030409134125),(1713,9076870068535266394151),(1714,68727060881502),(1715,508942496182009901),(1716,3800484172986658979881),(1717,2150187984958800258232302042628102),(1718,3800484190580187258921),(1719,454914145604223053),(1720,14905252968024146075666),(1721,4095641109555126394930),(1722,62129789599789),(1723,50583374045237),(1724,463904850171043881),(1725,17614238568165740802326436309092384812),(1726,508963389251854384),(1727,17614096576439607659654618920056406020),(1728,436895898468458528),(1729,1135006620221702198),(1730,2535603288958688493228051057180703),(1731,47833118335007),(1732,20771439051508284711458845205685714988),(1733,1040435979809603750),(1734,262474118076930293647676858374),(1735,563017031214809165),(1736,52232104517700),(1737,88859811120683203371794438),(1738,319778115947659271),(1739,1819512527936544812),(1740,563005484933095461),(1741,8194816467083355486296141260275716),(1742,62129319755838),(1743,76473561164703736517214302),(1744,68726724984891),(1745,563017029469773901),(1746,68725651382341),(1747,48855051561269917769169213553247305732),(1748,963175382508654101877039317056),(1749,1080924390957080656),(1750,1153027620231151665),(1751,31132459571990783246761992),(1752,67077591801911),(1753,16949685350642450149446969670903054340),(1754,292763115857453076),(1755,508966136889974829),(1756,88255274414892394825711620),(1758,105561505751093),(1759,14905446628855839531040),(1760,123314344733815953424924734),(1761,62129655373895),(1762,98962489540660),(1763,37782400256208771775676460),(1764,138553565610056),(1765,123315045764144396350693442),(1766,454899300049461268),(1767,2535533961294506049330354818859061),(1768,105565263495222),(1769,7084004640649095192640),(1770,8412728706489465217076),(1771,123157449801782),(1772,1010191111911886874112713859138),(1773,14905446623357811671084),(1774,2069053397503233977329353310126084),(1775,1182067457146084958223240023159055693339852806),(1776,144295343727594147316893410240686708662278)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2691904,get4 s2691904 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2691904 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe0c3028d1713ad 0x9ec438427d86fa 0x21bc643887704fa 0x353c24088470f92) (w 0x97c08e81250576 0x20c12280a904c2 0x121c624846d0df6 0xf7c26a8b7b1236)) (q (w 0x9ee22d847508ee 0x15dc61083031325 0x25d4092811f183e 0x121c01f82410156) (w 0x11d423b83df1236 0x377c43646fb88b6 0xfc62486fb04f6 0x11d45bd891b090e))) (q (q (w 0x29ec6c9427b88b6 0x321c39c88770e5a 0x90c15d81b303ae 0x5e4436886f0c9e) (w 0x25d4130826302fa 0x48c1ae8023063a 0x11dc26a827b0006 0x121c01f8c4908ea)) (q (w 0x28c5bd891b08b6 0xd4c6d9427b853e 0xa2441449938052 0x121c1d08b789b67) (w 0xa45618b7988b6 0x246c042883d1892 0x9ec02a88371b66 0xddc5614dbb95ee)))) (q (q (q (w 0x121c01f8c4914c6 0x246c042883d08b6 0x15441b8dbb08e6 0x17b26ddcaf708b6) (w 0x4943d38263037e 0x1bee09186fa9bbf 0xa2442a4de392ea 0x379e144885c9bcb)) (q (w 0x1ce26f4cde5190e 0x299436c81130546 0x19fc36286970cae 0xaec6f4827d1bca) (w 0x98412f8125023e 0x121c624830d048a 0x11dc1ef84d50dce 0x9f65bd845b08ea))) (q (q (w 0x37a43958a7b02b5 0xaec0d981d70e6a 0x5f40bc864f0486 0xd74011826104c6) (w 0xfc5bd827d0246 0x135423b891b090e 0x1bea13ec45b08ea 0x9f4120897518ba)) (q (w 0x1b6a13ecc4908b6 0x1d411c46fb8c1a 0xd4c585407582fa 0x2c2e1818b7c94cb) (w 0x37a6120811f0aed 0x36ec13d80a304f9 0x37ae2fe857484fb 0x378c6f6c28910a5))))) (q (q (q (q (w 0x37a26f7c8df1892 0x28c6f74de9824a 0x9ee13d8dbb04fa 0x2e6437e8d5f0ee1) (w 0x9c413686570af6 0x130c67e84091b66 0x21414f8699122e 0x312402a883d108a)) (q (w 0x116c243803f15ee 0x21ea136c27b1236 0xb146e3427d9a9e 0x97c13e829f89ba) (w 0x48c08f830d048a 0x11d423b83df090e 0x21ea13ecb7b08b6 0x914121831d1b9e))) (q (q (w 0x2dec13e826104c6 0x246c243803f1892 0x116c23a847707be 0xc76144886084fb) (w 0x121c122825f053e 0x116c23a847707be 0x130c483427d84fa 0x137c1de429f8b8e)) (q (w 0xeec39c872d1b26 0x5e40be824303ae 0xfc091802304c2 0x11dc1ef891b090e) (w 0x9f21dec45b08ea 0xc341228261023e 0x9f614f8c49077a 0x10243b784dd0989)))) (q (q (q (w 0x245c2618cfd01da 0x378443d80ed8d32 0x25c4379829f060a 0x312401f80a5013a) (w 0xc34076831c861b 0x29404e86f312e2 0x121c01f8c4904fa 0x3b614f891b08b6)) (q (w 0xa7c07680a31bc5 0x3b6624827b04da 0x28bc05080fd12e1 0x121c01f80851892) (w 0x10f2136c91b08b6 0xf6460f8caf15de 0x14f40828b790802 0x28bc3b4877d08e6))) (q (q (w 0x2dec62486fd09ce 0x21422d8487007e 0x352a13dc26d1236 0x1cfc3b5820d0f36) (w 0x1b646e084090d42 0x9c40a684e30db6 0x5e42398b05167a 0x7c0148027173e)) (q (w 0x312402a826d04f6 0x2dec22d84871236 0xa8c36c405581da 0x27dc02a426d8d42) (w 0x1dd202ac0ed08b6 0xddc1be80ed8ed6 0x9f63ba865684f7 0xa7e10682030e71)))))) (q (q (q (q (q (w 0x15c2100c20b0401 0x5e2186c5f10b62 0x1ce410081d70472 0x1d5a1decc490de6) (w 0xe844c9443d858a 0xb1c35b475786fa 0x38c156477d8d3a 0x48c4ba40e381ce)) (q (w 0x37642394993814a 0x1d6624807495ef 0xaa613982a90cad 0x21ba5bcc10b01bd) (w 0xc3443b4cfd9bca 0x2dbc43d430d90ce 0x2dbe005882b0fce 0x2a1a6afc2431781))) (q (q (w 0x1b8c0c0c2bb0302 0x25ea6ddc5f1190e 0x30820c0c5f10302 0x3652610c34d06fe) (w 0xdc0bc4d958076 0x36566ca848b007a 0xb2c6a78d5f0649 0x241a6afc76b1b2e)) (q (w 0x237c47588ff1b76 0x13541a583df1abe 0x28c23a84771b6a 0x14542878c4908b6) (w 0x35ba6ddc0550a36 0x1bf46b7c3c116ea 0x2d4c6ca80a5013a 0x146c6dd81251722)))) (q (q (q (w 0x154624845b0a2a 0x371e0c08cfc9b77 0x373e37186e510d9 0x379c43b4dc79b8e) (w 0xc7443d4dc79b8e 0x13541a58dc7063b 0x143c051847508ee 0x1bcc3c74dc788b6)) (q (w 0x2dd41ae82451bbe 0x49423a847704c2 0x145428d8d6e96eb 0x2d4c6ca8b75193a) (w 0x116c6dd8dc7024a 0x357a5bac0551892 0x11dc25f8db507be 0x85457e819708ea))) (q (q (w 0x35be1f086329abf 0x31826ddc9d707b2 0xf02017c575005e 0x357a630caf31ade) (w 0x154624845b0146 0x47c3f94d5f96ea 0x371e02683aa9adf 0x195c12286fd1842)) (q (w 0x343c36686050226 0x259c2128dd986aa 0x21cc1e0876f0a9e 0x141c624845b10da) (w 0x378628d85150a1e 0x171c46f8c810c59 0x37644264c818b8a 0x214c2a784af084a))))) (q (q (q (q (w 0x32041e0876f0512 0x141c624845b1bc2 0x320628d85150a1e 0x17f465fccbf04bd) (w 0x1b5c0d6864f0d2e 0x19fc1778315062e 0x35bc0be4dd98016 0xb0c06e4d6f8c5e)) (q (w 0xeec10180571a3a 0x376407980b91ade 0xd541d284370216 0x141c6248d0f12ce) (w 0xf7c26a851b0a2a 0x1f9c22d847508ee 0x1f24287886f10e6 0xb5413143bb8a3e))) (q (q (w 0x90c32b4d6f823e 0x1b343028d1d0226 0x1c1c38c83bb0c1a 0x211c4398da90ede) (w 0x11d423b83df1ade 0x312428a851b08b6 0xeec3738dec8777 0x11dc26a83df1902)) (q (w 0x143c6af845b08ea 0xc740518b7500aa 0x91437e431d9abe 0x9841ae87dd0777) (w 0x49423a84770f4e 0x14744b8848a8e33 0x1c641ae8245080e 0x312422d847704c2)))) (q (q (q (w 0x4946ca80a3024a 0xc7602a845b063a 0x33c6f480ab0121 0x32b462e89930586) (w 0x116c23a824104be 0x2ac24540cf92ea 0x9dc0a68d1a8e33 0x35e4369858896eb)) (q (w 0x1b444e74c81829a 0x273e13b8275029a 0x312418e80a3019d 0xc762428b74819f) (w 0x33a186c30d10dd 0x2d424540cf94e6 0xdfc02683a896eb 0x2ab41d08da69abf))) (q (q (w 0x1bf40468da98916 0x36bc6c94dd986c2 0x2dd4624876b0e62 0x31243a5870d0a3e) (w 0xac01187471ae2 0x1cc43ac8dd90006 0x1dac3a483c10e4a 0x11dc1ef84bf1892)) (q (w 0x364a3a3c45b08ea 0x1c4401580230e5e 0x160c04680b512e2 0x101c206851d0916) (w 0x11dc3298c490e8e 0x1c946cd472f88b6 0x101c2018dc68e8f 0x1d1c3ae876b06c2))))))) (q (q (q (q (q (q (w 0x1cbc00280011b2a 0x11d423b84bf07be 0x20da397cc4908b6 0x1d1e429886d0502) (w 0x1525bac50f00a9 0x2162397c0cf0e5e 0x366e41e8d71850a 0x242397c72f019e)) (q (w 0x27a2048c0bb0152 0x2a1c0d286a5022a 0x24dc33f865b0d82 0xcaa054c00b1072) (w 0xa1442a40bb8206 0x112c2228bd893d3 0x2a1c351854f027a 0xa1442e85f1182e))) (q (q (w 0x375c005834b09aa 0xd2c26a80a913d2 0x1b8c42040a98636 0x40c41049e9906e) (w 0x1b8c142885c9043 0x2086109882097b3 0xf0437e80830151 0x2eaa054cc4907be)) (q (w 0x8245e085811b2e 0x364c0be81790916 0xc0158023016a 0x2f6425a4daf8e62) (w 0x11b434980a913d2 0xe7406785070902 0x1d2c3868daf13ae 0x146c22d851f0ed6)))) (q (q (q (w 0x2a61ef8c4900aa 0x9f6366860504f9 0xe943f981bd02f9 0x85413e8c690c5e) (w 0x211225acc5d0ed6 0x12d40548bd99a5a 0x1d2c3868daf13ae 0x312428f851b0ed6)) (q (w 0x12fc3978c5d019e 0x11d423b83df00aa 0x1d7439240a988b6 0xf41d58db906c2) (w 0x101c201848b006e 0xf424544b58002 0x1c941bf804d1b72 0x425a876b13ae))) (q (q (w 0x371e144882a9b5f 0xb9c6434dd99052 0x2154429885d108e 0x378e6ec82851bc3) (w 0x63c151805701b9 0x22c32586d7061e 0x122c2c1810b0292 0xe7c21b8da71b72)) (q (w 0x378c13e8d0f074a 0x1cc439286fd13ae 0x1c1c38d876b0eaa 0xf043a5851f0e92) (w 0x312462e83df1b5e 0x11dc25f847509aa 0xa046f0405788b6 0x122c21d89671bb2))))) (q (q (q (q (w 0xac1aa8023016a 0x1de438680570006 0xf7c6d7874b0a3e 0x11d426a8c4918ba) (w 0xe22d8477097e 0x2a40018d831089 0x12fc23a83df1b5e 0x33c3978c5d08ee)) (q (w 0x146c22d8c4900aa 0xe02a850f00aa 0x15e06d80d30655 0x145c28e8daf1a69) (w 0x1c943988da88117 0x36bc4eb80a9810a 0x1474014808b14de 0x1d5c245408b8a2e))) (q (q (w 0xa4624845b12e2 0x10ea28bcc1f0877 0xd346d7876b0152 0x2a6624845b0052) (w 0x314c2128ab70f55 0x2a423984d50a9e 0x21044f484af1062 0x20dc41e850708b6)) (q (w 0x31240548dba8a3b 0x15c2394707973e 0x20f428e82150e0e 0x146c28a851f08b6) (w 0x312405489d680af 0x12bc426451d8052 0x216442980a90e0f 0x146c28a851f050a)))) (q (q (q (w 0x1cbe04d8a628153 0x12bc3978d5f1099 0x3124142885910a6 0x1cba3aac45b08e6) (w 0x2a43aa47579abe 0x374202bc0570a36 0x1d566ec80a98522 0x33c02a8bd900ae)) (q (w 0xe02a850f0006 0x122c13a827b17ad 0xf0437e80ab0492 0x12bc41883550a36) (w 0x312441b883d1b5e 0x11d423b83df097e 0x166c2b6405788b6 0x259e2ab85f104f7))) (q (q (w 0x5f24ebc0ab1605 0x1bf4015802318ea 0x36bc3b583c10f36 0x275c59f89e98a36) (w 0x275a537c2fb091e 0x21da581c24917ae 0x25fc360886f0be2 0x9bc2454b3f8d06)) (q (w 0xd5401181790716 0x2c0c32b86fd0056 0x2f5e28d845b0eea 0x1bf4015802302f1) (w 0xa4443b4bd999f6 0x83459fcb3f1b9e 0x3474015802302fa 0x2c0c34b86a10dfa)))))) (q (q (q (q (q (w 0x5140a6877517ae 0x1d2c1e0876317b2 0x312422d8daf0ed6 0xa444394c758a36) (w 0x15c5378c751b07 0x11dc1ef84d5097e 0x15e624845b08ea 0x6cc105810b01b9)) (q (w 0xac011802502fa 0xaac4f486fd1a3a 0x1dd45eb8b030d42 0x1c5c5ec8145029a) (w 0x1d341e0871b0ec6 0x36bc28d876b0e96 0xf7c28f8057120e 0x116c23a8477097e))) (q (q (w 0x308468d40259892 0x7c1d640578052 0x27a601d8db88417 0x27a42454a6f8296) (w 0x1c7c37880b30296 0x2f5e2fe813e93d3 0x2f643b0814d0715 0xd84393875914de)) (q (w 0x1d861dc83bf1212 0x1bf2484c34d0715 0x275c62c82790296 0x2eb46844c5985f6) (w 0x216c0ff82091a96 0x2cc46986f30df2 0xa44f4879518b2 0x275c28d8c4908b6)))) (q (q (q (w 0x682469c48f05f6 0x234c23981a181b6 0xc012845b05f6 0x9ea5d6c055019e) (w 0x210433f827b8aae 0x31d641c883b126e 0x25020d6c00b0359 0x2c0e649418016)) (q (w 0x2b160058ac4839b 0x3a4e8c00b13a1 0x2c4c2400f8016 0x2bae0058aea930b) (w 0x6200ac00b0029 0x2c11640198016 0x328e0058ca2845b 0x5725dac00b1769))) (q (q (w 0x6c410e400b8016 0x91c3908b5d0402 0x32b46ca8a6f0ba6 0x27a43b180571842) (w 0x1daa0aec02908b6 0x2c0c3ba87671212 0x31d46c1815d000a 0x14541a58c4908b6)) (q (w 0xa7a0aec4850a36 0x29bc2e982470e42 0x3084484c763195a 0xa422d89e900ae) (w 0x145441e809b00af 0x17843174d098a36 0x44c39c829f0ed6 0x51436983030eea))))) (q (q (q (q (w 0x15c67d89d71606 0x116c0ae8d091b06 0x9428d85151892 0x312441e8a6280af) (w 0x298a0aec0b3010a 0x214059815d1b06 0x945d68c490916 0x11cc02a851b019e)) (q (w 0x116c0b686ab0006 0x298e123865682bb 0x1d9c39e83410d42 0xe2c5ae820d0ec6) (w 0x346a684c001173e 0x242668489e91212 0x34623abcc490ead 0x1a5c30a865704d6))) (q (q (w 0x1d9c59f83410f36 0xe2c0bc8b5d0ec6 0x400f8027173e 0x2d740d8873884d7) (w 0x29bc2e982470e42 0x346c3b18cad1b2a 0x1d5c484826b13d2 0x11cc26a851b1892)) (q (w 0x360c0ae848508b6 0x1aac0018025175a 0x26c0b68055019e 0x1aac00180cf004a) (w 0x20c20aec16d00aa 0x20dc41e84af0eae 0x9422d847302ba 0x146c35580cf0006)))) (q (q (q (w 0xa7a0aec16d00aa 0x18b4319827d048e 0x5cc5a5820084d7 0x8e662486f30472) (w 0xef410081b316f1 0x9bc32b86a10556 0x1bcc67f82391b72 0x1bb438e80070e2e)) (q (w 0x3440e042019892 0x5c402e873d00ea 0x1a843688273028a 0x1d662486f90cae) (w 0x5dc08e8b670619 0x706341823f04de 0x17406f80730215 0x5ec2bb81450372))) (q (q (w 0x1d435082ab02fa 0x9ac10081c10cae 0xf641a683e107c6 0x11c41a58d830782) (w 0x1c5c37c86f30dfa 0x31240148085000e 0xf641f0826a80bb 0x17441e8c750782)) (q (w 0x1be4384871b0ee2 0x2cc4f486fd0de6 0xa402b848b010a 0x312422d815d0696) (w 0x33c001851f004a 0x146c28a86ab175a 0x2a4202bc16d00aa 0x8fc18e82730da6)))))))) (q (q (q (q (q (q (q (w 0x47418682e704ce 0xf8411c826b02ee 0x360c1e083d9069a 0x14545d6845b0d06) (w 0x1bcc5ec834b0a36 0x1bb438e8db90df2 0x53467d8c490e02 0x33c012802900ae)) (q (w 0x5b4355800300aa 0xf041a68ac280bb 0x2f6402e8837107a 0x146c28a80cf1892) (w 0x15c0a6870100aa 0x1760b686ab0006 0x1cbc039cd831079 0x534380805d08e6))) (q (q (w 0x945d6851b00ae 0x3124067805508b6 0x15e0b686ab0006 0x15a02ec2470551) (w 0x15e0b680550a1e 0x4ca03ac16d16e9 0xa9439d410b837a 0x1c7439185550cae)) (q (w 0x13046468d570216 0x11c40018b310a3a 0x12d46ca80050052 0x116c0b68055019e) (w 0x195c1d08ddc8217 0x10ec04280870916 0xa40b680cf08b6 0x1d642aa86568267)))) (q (q (q (w 0x4cc67c8361010e 0x15422d851d0982 0x5b40018c49019e 0x25c2099c10b0052) (w 0x21d40aecc49010a 0x366c02a810b0266 0x116c0b680cf0052 0xf401b8db88217)) (q (w 0x365467f85d30916 0xc6d2810a8267 0x15428f847102da 0x116c0018aa102da) (w 0xdfc3b0410b82da 0x116c0598daf0916 0x5b462480cf00aa 0x80637e8dca8383))) (q (q (w 0x5b462480550382 0x5b402a809b0a36 0x15c69380290216 0x44c58141c188e2) (w 0x36bc1e0876f0dfa 0x70448385150a36 0x15462480cf08b6 0xa4085805702da)) (q (w 0x27c46e488e68217 0x15c085834d07c2 0x4ca085c47100ea 0x1d94050872f0eae) (w 0x33c1e0876f0e4e 0x116c23984b91892 0x11cc278816d00aa 0x15428d845b0216))))) (q (q (q (q (w 0x1a74531413382da 0x4cc27989068383 0x15c22d810b08e6 0x1a646d1851c8217) (w 0x11cc28f85150a36 0x33c02a845b09e6 0x2e64100413382da 0x4cc0a68cfb0e02)) (q (w 0x42c0b68c4900aa 0x1ce0b680cf00e6 0x2114085c29110f5 0x15c0b680cf00e6) (w 0x1faa039ca7100af 0x940014133801e 0x15402b850f00e6 0x145a001c16d019e))) (q (q (w 0x1ae41f0808b1b5e 0xb4c6cd84731aae 0x116c04d80a109e6 0x5b462480cf00aa) (w 0x85431940258006 0x944698aa080af 0x5b4067805508b6 0xbdc39e40258006)) (q (w 0x960128a7080e7 0xc012850f1759 0x2c42001c16d00aa 0x1a646e589f10496) (w 0x15422d8473166a 0xc0b68c49019e 0x96279892d0136 0x1aac01284f31a4d)))) (q (q (q (w 0x22e2798b30804b 0x5da100c5151ad5 0x8e61de8739028a 0x1bcc2ad85e50382) (w 0x1bcc11c424b9892 0xb6c35b42399892 0x1df42b282390c96 0x2846cc8d950496)) (q (w 0x29dc4ec84730136 0xc012845b09e6 0xa4441b40258116 0x8e61488dd48117) (w 0x1d1c11c8dd11055 0x5b406780550a1e 0x116c23980030ab2 0x53420382008473))) (q (q (w 0x140558cfb0916 0x3472100cc4908b6 0x91c13c81210612 0x2cc656814b1b2a) (w 0x146c3b786f30497 0xd741ac82010a2a 0x116c11c89d908e6 0xc0b68c4900aa)) (q (w 0x8e61488db28403 0x9ae0b680cf0ea9 0x1cba154c72f08ed 0x1d5c54e424b8496) (w 0x20dc25788311426 0x8042ac80cf0522 0x15428d80750006 0x374c00142ab82da)))))) (q (q (q (q (q (w 0x92a155c0750556 0x15428d82011892 0x116c155847702da 0x804278800304d6) (w 0x3c00c87a08403 0x116c4ec87068497 0x1d46eb82850006 0x33c22d89d91b8a)) (q (w 0x9ae03a816d0006 0x22dc5688d5f0551 0x312422d88e7095e 0x1d401280030ab2) (w 0x5b402a851b04d6 0x85441f83c8804b 0x5b40018c4900aa 0x1eb4629885c8557))) (q (q (w 0x1dac41082ab050a 0x141c6248dd709e2 0x9ac25c84d500ea 0x8040b680550a36) (w 0x314c3d5430d804a 0xaac3b588411042 0x94186883709e2 0x9ac26a84b90a36)) (q (w 0x1542838c49019e 0x9603a816d0402 0xd741ac8d7f18b1 0x146c28a80031892) (w 0x80417d89d700aa 0x11da03ac02502da 0xbec03a84730342 0x9622d8201004a)))) (q (q (q (w 0x2ea41a984af115d 0xc012850f11be 0x32b2001c16d00aa 0x5409940258482) (w 0xdc1d540558032 0x3c00c876c80eb 0x1a464f80f6819f 0x4ce5b28c9680d3)) (q (w 0x2f52100c64f04b9 0x6c4192426b8b42 0x562155c25d1a56 0xb2439e430d8afe) (w 0x804359431d857a 0xd061bf848a8403 0xd021aec5530acd 0x4e413543418166))) (q (q (w 0x8a40d6426b8d0e 0xc3432b43a18442 0xc5c18a81ac861b 0xef62a98c96862b) (w 0xaa21f1c69b0989 0x137c22d83771842 0x10ee1648d488553 0x92a067c015019d)) (q (w 0x81c194424b802a 0x7740ac44b585ee 0x147667d89d70a2f 0xc322aac003127d) (w 0x9d413b86d10612 0x1cbc37e8af6861b 0x190a2adc0a10136 0x210441c89370b66))))) (q (q (q (q (w 0xe2c15484728ba7 0x1d2c378876706b6 0x1040ac872b0e62 0x346413c858103c2) (w 0x203c154c45b0916 0xbec4eb851b0a2a 0x7c1d446b78006 0x3542380c35508ee)) (q (w 0x156c23b470786aa 0x12bc40987098e0e 0x146c28a880f08b6 0x2cc001850f1032) (w 0x262417d89d70d6e 0x56235bc0030aaa 0x10bc105471b8e66 0xd6c1c5861508ee))) (q (q (w 0x1d2c37887670f3a 0x56439587310e66 0x1a7c204858103c2 0x25b405586db0a72) (w 0x121c01f800305f6 0x2624105c91b08b6 0x1554001880f0d6e 0x145400182a886b7)) (q (w 0xbec4eb8c490a36 0x1ade30686d68553 0x1c221adc29306b5 0x155417d89d708b6) (w 0xc4c447098166 0x20dc3848ac28e47 0x143c28a851b0552 0xd6c41687230416)))) (q (q (q (w 0xaa6625820b8aaa 0xc921adc1bd04b9 0x153a2aac6d71a96 0x10fa384c6e3088a) (w 0x40c36983ab0c5e 0x122c06e8325006e 0x2fc0de81b10376 0x90c09887071842)) (q (w 0xb2c6a78263048a 0x143c105800308b6 0x1d2c3bc84710a3e 0xf04393874d0e2e) (w 0xcec28d851507be 0xc9205fc35306aa 0x365c68e80dd9672 0x183431741bb9b9a))) (q (q (w 0xac0dd83608e47 0x353c131864f0486 0x11c410580bf0596 0xf7c3a487590ed6) (w 0x27d419d85150a36 0xc22d82a912ba 0xb2c28240bf8416 0x121c01f833b1146)) (q (w 0x82c05f891b08b6 0x35dc154800312ba 0x27dc40c40bf8416 0x1dc46a28d488377) (w 0xc0c39a87dd0cae 0x1cac39981dd0da2 0xdf4186827704ea 0x2124120845b090a))))))) (q (q (q (q (q (q (w 0xe9a154c51b04d2 0x1c1c1e0836187b6 0x122c38080ab0dfa 0x116c01280030552) (w 0x82c05f82691092 0xe2a154c51b0a2a 0x1b443b386570afe 0xc3413b82750e62)) (q (w 0x353a186c51b090a 0xac69a43db8482 0x28c23b826107be 0xaa4186848b0156) (w 0x90400185150a36 0x9a4424845b004a 0x3702154c0bf0416 0x1bf437987390612))) (q (q (w 0x984136802b0372 0x226c23883df0a0a 0xaa44a4891b0156 0x212422d80250482) (w 0x2fc105889104d2 0x96105845b13ea 0x21ca05fc22d066d 0x172c36b82fb051e)) (q (w 0xc012881f0b8e 0x82e012883d1ae2 0x116c32b82411315 0x172c10580030b92) (w 0x10742ca4003804a 0x82e15a8590804b 0x20da154ca5311c9 0x15442ca430d8962)))) (q (q (q (w 0x4de09b8a2c883b 0x212a282c6190b21 0x14a4384457f8a52 0x1c9e30d86468e03) (w 0x156a38dc71b1741 0xf741d3455b8a2a 0x1d1e3718c168e77 0x15ba3abc6051535)) (q (w 0x6b23b0c5f10b66 0x7ac07b477d8bfa 0x1f762728c9083d7 0x15cc2b783f30c01) (w 0x5a608381688c03 0x1642410c45b18c9 0xdba41fc6d70c06 0x2ce4391487593ba))) (q (q (w 0xe1e1c3848a9137 0x182630481530b09 0x1b5a469c5dd17e1 0x342c691490983c2) (w 0xc0b689509293 0x7361b781cc92a3 0x262e1c1851b090d 0x14024f4c4b110a5)) (q (w 0x2c2824a63898e 0x2e33586a5035a 0x29be27b84fd00a9 0x372538ca7312a1) (w 0x29c448740dd85fa 0x81c3914a778006 0x2a7630185929537 0x292a550c37f1a69))))) (q (q (q (q (w 0x13744be4ac38482 0x2a142f54af789de 0x2c4618b827e9607 0x239a59fc4b111b5) (w 0x29dc4a884b10dde 0xd4c6254a7194e2 0x2a761ba8a9c94ef 0x14545a5c69f14f5)) (q (w 0x2ac23b870716bb 0x116c4c58aad0166 0x2dd6031807e96cf 0x9040b68d4f1269) (w 0x26360018951131a 0x4c25bcc6230dd5 0x143c472497392e6 0x11da5d6c8790dce))) (q (q (w 0x16e445a4bd58e0e 0x13f44254bf188b6 0xe5c2cc4c2189ee 0x1ce17880729897) (w 0x30924fac4d513e9 0x30c0d64c598862 0x94428281ac9923 0x1a3c18a827f0ce6)) (q (w 0x325e15a8c328a0b 0x2ac5eacc4917a9 0x1d844014c9f8166 0x138c23a4761822a) (w 0x33fe0918de899f3 0xe1a4afc12512bd 0x12c440c43878166 0x320664084869a13)))) (q (q (q (w 0xe5a68cc4b10ff1 0x108c4f34d45808a 0x29f230ec61d0842 0x7d40fc81fb1366) (w 0x1bbc66f4d498c3e 0xd2c2394cdf8536 0x355e21a8ab69aa3 0x35ae41d8b3b106d)) (q (w 0xa6c6b8c2951055 0x18746a44cdf99be 0x1a9458689848c3b 0xcdc57582230456) (w 0x2c3639f89ce8457 0x1e9a6a4c33b0e0d 0x4fa4c8c2631322 0x9046674d7f8392))) (q (q (w 0x494144885f199f 0x263441282911086 0x28c2dc4d838006 0x360e66f8d829b33) (w 0xc14886ef1085 0x7b419b4d9b99be 0x1a944a081ad01ee 0x135432d86c50bfa)) (q (w 0x19fc48d85071aee 0x17ec5e541ed8dce 0x1c1c32d86c507fe 0x11d423b84d509be) (w 0x116c0f680b30156 0x28c373867f100a 0xa2442f89310fae 0x18fc148884311e2)))))) (q (q (q (q (q (w 0x366c47289450146 0x210c1208c491b06 0xc144885f0522 0x2cc24441ed99be) (w 0x1c1e22d84728c7f 0x19fc2b68bd70ae5 0x2ed422086489797 0x15b4351822d06ca)) (q (w 0x2a9c3b9866b0ade 0x240a1b2c5f10cfe 0x7b666f81ed0006 0x16525dac98d1049) (w 0x14944994bd78416 0x23c26bbc0f701de 0x16c41b24d838cfe 0x1ca6228872886cb))) (q (q (w 0x1e126cdc941017d 0x368e00c800f002a 0x2b120c0c4d50301 0x1c126d2c6430c32) (w 0x369e1a989d909aa 0x21e26d4c7730459 0x7b666f81ed0006 0x190a66fc5f90359)) (q (w 0x29e2321c5f9038a 0x294c0f64daf844e 0x19226e0c9451b77 0x32542b783b30386) (w 0x33942d785571856 0xece2d785571856 0x70e64a81c30add 0x370254ec1431539)))) (q (q (q (w 0xc346dd8b3f14ee 0x15442c34b3f9b76 0xdf40a68d510ada 0xa3425888dd10a6) (w 0xecc26a845b0dde 0x19e42d785f10dea 0x26b2672c46d0dba 0x271c41b49ad84d2)) (q (w 0x20ec4d688290962 0x17c437a83b319ca 0x37040f6846d167e 0x6ea1d9c6dd0cf2) (w 0x116c1d988090962 0xaa615481ec8377 0x27d44bd43b38376 0x1b8c53b88f108b6))) (q (q (w 0x27d62cd8c28935b 0x266a593c45b164d 0xbb40e48a870696 0xc6c5938c170d4a) (w 0x29dc47885f103da 0x28c4d682bb0dc6 0x37040dd83b31086 0xece37c831c8377)) (q (w 0x26b61ff81d512f9 0x29de360866b1929 0x972593c2cb03d9 0xf743f94b3f99fe) (w 0x339601f815c9853 0xbb26a8c24312f9 0x50c4d842af855e 0x24c43e9861d0b22))))) (q (q (q (q (w 0x16742ab828d10a6 0x236c18d84810d16 0x24c66148c688c3b 0x23745b3828d10a5) (w 0x238c44488df0c3a 0x116c0f685b91b76 0x2c460b08b108c3b 0x3408a88751795)) (q (w 0x2d9e1b78bca90eb 0x15d230ec4b10c39 0x28c30e4bcb8392 0x30a60268a1e8c3b) (w 0x25f26e2c2151a5d 0x180c6974dc99a2e 0x85441088391866 0x21042998d6b03da))) (q (q (w 0x1874404830d08b6 0x5aa186c1bb1b82 0x47c12e416b8c0e 0xc3459388428c0f) (w 0xc7e18f85408c3b 0x11aa410c68f1621 0x3cc04ac095099e 0x8fc42586770a52)) (q (w 0x11b46a784f709fa 0xae2235c1ed0902 0x133e12889eb012a 0x6b4410823f1a9d) (w 0x11b436485fd099e 0x155c33f81ed0902 0x17ec2a586c0899f 0x3cc29485251096)))) (q (q (q (w 0x19fc2368677012a 0x2f2a04ac68f0aae 0x11dc176834b0bfa 0x11ac267809504a2) (w 0x19fc402831b0902 0x116c2dc88f10aae 0xbfc3eb82ef0d1e 0x23944858215064a)) (q (w 0x7b46e0861d1b76 0xc340dd8843104a 0x11ae026817a812b 0x24b426f84f10ed5) (w 0x20840d681af1b2e 0x1f5c04a866f0d4a 0x2274481832505fe 0x187410a8411100a))) (q (q (w 0x370441281bb1216 0x365a04ac30d03da 0xd343b585b71b6a 0x23ec489851508ee) (w 0x18744d2885f012a 0x2274481845b0822 0x20946e081ed1086 0x2560dd830d1216)) (q (w 0x133e18688430146 0x1ac03381fb1895 0x7ee0188b1880cf 0x2e022a5c68d170d) (w 0x46c3b0461d87be 0x1ca637187288ec3 0x2d3a496c33f1399 0xcec60f49cd836e))))))))) (q (q (q (q (q (q (q (q (w 0x2c463468bec93d7 0x31d24b8cc4912e1 0xcf468d4b198d56 0x2462318090867b) (w 0x234a008c01100d1 0x171411840698b8a 0x5ae2e3816a8463 0x33a2033c1f300cd)) (q (w 0x1428e48d382a6 0x2c9e1818baa8a3b 0x318250acb7b1429 0x2d4c68a433b8676) (w 0x1d8633f8760969f 0xcea008c3cd0021 0x13c69a433b95f6 0x1a7c4b64afb885e))) (q (q (w 0xa541864b819a92 0x196c3528cde861b 0x26341864b878d8a 0x2fb61778d789797) (w 0x307e331866f04fd 0x2522bfc5250afd 0x2f2c1544095931a 0x25662d88958931b)) (q (w 0x2fc4630c4af1319 0xa1404a4bf19796 0x217a63acbcb10be 0x32e430a4cdf850a) (w 0x190430c89d09973 0x4f41b7844b19c2 0x166c2ab89f50ada 0x33a62f886e30d06)))) (q (q (q (w 0x109422a8ab70f7d 0x11d426f8d489a2b 0x262c24580ab08ee 0x33a447d837d070e) (w 0x116c2368bf111e2 0x31d404a88051206 0x242c4c68c61116a 0x2ac5c040959796)) (q (w 0x116c23b891b0166 0x25445a84111206 0x2f2c0f68c7518c2 0x2e0622d8c9e931b) (w 0x275c13c814b17a9 0x116c4c685151702 0x104463a82fb1206 0x318445a809503da))) (q (q (w 0x2bec1d440959796 0x2545da498d874e 0x30c15c40959796 0x1cbe4c5872e8573) (w 0x2632154c30d0551 0x28c4184afb9a92 0x251422d8da69703 0x133c15488f10a66)) (q (w 0x7ac3234bb5861a 0x151c2a686bf00d6 0x274430c82a91842 0xc3440284cf176a) (w 0x151e68a854e83d7 0x1efc1ba80510751 0x19ac11381e90b32 0x17dc36086470cc6))))) (q (q (q (q (w 0x2094154857f0a92 0x7ac2a38619061a 0x14cc4a28353104a 0x274434182a911e2) (w 0xc3440284cf176a 0x23ec3978cda83d7 0xa1442f834103d6 0x133c44e890308b6)) (q (w 0x2541548533128a 0x337a0f5c30d11e2 0x1f5c28f891b0162 0x7ae18684cf03d6) (w 0x133c66f82fb10b5 0x209410a8095099f 0x151e48581ed061a 0x151a0f5c30d03d6))) (q (q (w 0xc3415481eb0dc6 0xe1c2ad891283d7 0x23ec142885f1316 0x116c23681bb19d2) (w 0x201444e8903012a 0x14cc4a2839d03d6 0x25c20ddc30d0552 0x7ae53a8589007a)) (q (w 0x6ec4858215099d 0xc34412809503da 0x7b60bf89228377 0x6ec4a880a30129) (w 0x23ac1a98562812b 0x1b6a0ddc5c50b92 0x143c4db8539153a 0xebc1f4836e8553)))) (q (q (q (w 0x2560018094861b 0x32521d7c2fb0551 0x7262ab89f50392 0x1b6a1f4c0c309a5) (w 0x19cc301827f05de 0x26dc1ba85950b26 0xeca267c50f0d1e 0x2c4c0d64547814a)) (q (w 0x1b122a4c68313a2 0xcf22adc66b0cba 0x4944c8433d8a36 0x365c37d873c8aff) (w 0x98c09688108bef 0x12ec24346bf9b9a 0x1cbe3b3876b195e 0x25e20adc03902b5))) (q (q (w 0x72464348118c4a 0x33a48dc59b0be2 0x26124c8c4f909fe 0xcda4c2c3370446) (w 0x135451b4a75844a 0x2a76165886e946f 0x28d2589c1110a85 0x2584230891f0812)) (q (w 0x2dfc68f8489091a 0x18946cf4a358a1e 0x36544b84bb58baa 0x249c19e848a9797) (w 0x3da19ec655048a 0x2fc62948bd580c6 0x308627b84fd1915 0x31862ab859f1369)))))) (q (q (q (q (q (w 0x18c07b841500fd 0x17ec1b5857498eb 0x13fc4254c9f8d02 0x8446cb4caf89f2) (w 0x307c50e859099b7 0x17e4364866b0d2e 0x9fa282c68f0a0a 0x1b5417786031242)) (q (w 0x143c267864d123e 0x187c62544cf8d1e 0xafc167873c9243 0xc9c66d832a943b) (w 0xd3c21783e69897 0x1a7c26243e78bb2 0x1cf266dc51508c2 0x260a674c2c305aa))) (q (q (w 0x260e0968cd306ae 0x322a68ac24304bd 0x82c53e4d1b888e 0x98c0d8832a8417) (w 0x169c1d74d6b8592 0xbec28786eb123e 0x369e16589a4875f 0x143c0c480d91835)) (q (w 0x143c48f82a89b77 0x9dc020848c8553 0x303c4d84dc18166 0x1a5c41f4c0f98f2) (w 0x362a41fc6630cd6 0x372e34b8b9d0cde 0x34a41ba860312c5 0x10bc31848839106)))) (q (q (q (w 0x21fe092887e92c7 0xf5400a80190685 0x133a694c36d06d6 0x2a826e6c5a702be) (w 0x2a861d683ab069e 0x258449584091749 0x5846e54ba5891a 0x12240f2891e9b97)) (q (w 0x4325d2cba512c2 0x17da6e9c125023e 0x17de62582cf057e 0xcac19382f51781) (w 0x21241208dd29bab 0x17e44624dd384d2 0x13e427f80549bb3 0xdc401880789bbb))) (q (q (w 0x8541038d2286e3 0x31e462189b10166 0x1ce43968c0e9bc3 0x2e946728486981f) (w 0x3396624851508c2 0x974591816f02b1 0x1bc439582cb10b6 0x26c417d82411892)) (q (w 0x18c42f08d5c9bc7 0x1dbc14f842f0c66 0x1bcc057892a853f 0x1786013825c815f) (w 0x2dc211ec4630479 0x2dc668f8543160e 0x27826aec0d115b5 0x2dc26f4c309028a))))) (q (q (q (q (w 0x2e9405986f31aba 0x26404f82410a1e 0x3576275897c974b 0x1be26f7c05f1aed) (w 0x5ec6cb8123009a 0x6b40a181af02ee 0x25c410827f0182 0x1a3c041846704a6)) (q (w 0x26cc02440c185de 0x28e2024c16500be 0x9fc36286c104a2 0x26437c4253983e) (w 0x1346cb83cf1473 0xb2c0bb817b023e 0x18c0774df185fa 0x13e427f89331a66))) (q (q (w 0x37c40a1827f04a6 0x30402487b1003a 0xc9408182ef0f6e 0xa2c40c8215112e) (w 0x1bac16588a30fa6 0x129c46f87f911c6 0x1a3c3408c490902 0x12604a89530636)) (q (w 0x129c060c28910d9 0x129c41b42538092 0x1e82129c2531267 0x1a5c65f4da79b4e) (w 0x33a265fc6d9132e 0x27c6f04df38df2 0x31e405582cb134a 0x37864718c490af2)))) (q (q (q (w 0x145436989631925 0x273c0ee873e92c7 0x2ac67d89d7047a 0x9045a18cff08c6) (w 0x273e4ba89a50372 0x273c592c0b31649 0x1be413e49cf8482 0x9d44eb814b0906)) (q (w 0xc0c6738bab04da 0x25d45a18123139e 0x336c14f4df58482 0x26406580db0de6) (w 0x31246fa82c3013e 0x904592841111be 0x1b64241827c8197 0xc0c3508bab04ea))) (q (q (w 0x9045928cff0df2 0x8f40b7896284fb 0x47c13e8cfb13ae 0x2b6c4d2825d004e) (w 0x312414b88190196 0x254c208824111be 0x3784471886d012a 0x94c253883710a6)) (q (w 0x17e441081ac8197 0x1b1432d866f0d4a 0x236c2ea887e84a7 0x2002410cc170d82) (w 0x34d24b1c68115ba 0xd3c6728d471b2a 0x98c32a82450052 0x31240928adb1002))))))) (q (q (q (q (q (q (w 0x2e6451c8bc099cb 0x237c282814302ee 0x357c12181c90ff2 0x4741a5826304ba) (w 0x17c44fa859b0ada 0xb2c67288db0aae 0x1a04624857901c2 0x254c13488df0c46)) (q (w 0x14161458819012a 0x141628288a30fa5 0x228c672896711b5 0x254c282847d0596) (w 0x188c3408579012a 0xa2c40c826911be 0x259e39f8bba8a0b 0x378a282c5050181))) (q (q (w 0x9044d2825d004e 0x275c05982cb1473 0x15e45ddc2fb18f2 0x366a6f0c50510a6) (w 0x1b1432d86a50bf2 0x26404f86f89b37 0xb0c67489cf1bc7 0x37a41208b2511be)) (q (w 0x236c2f889f49bef 0x37dc12e8adb023a 0x378443682971032 0x312428288530482) (w 0x24cc06584a70d02 0x173c4f745058956 0x19c3be45cf95b6 0x307c1288d770d92)))) (q (q (q (w 0x155c33f868f04fe 0x5dc0918df08efb 0x37bc0d289209267 0x24cc0a1827f0efa) (w 0x120408187b317e2 0xc6c3f888c11892 0xbbc10a88330d1e 0x155c17f87cf118a)) (q (w 0x254c28288bb095e 0x40c3d9477d812a 0x1df46108bf11243 0x173c19587cf117a) (w 0x85419282ef05fe 0x2314165828b102a 0x1414419868f1176 0x57419e477d812a))) (q (q (w 0xa45348d9519ca 0x2004327865504c6 0xdba0aecadb024a 0x70c27e80330e52) (w 0x166c48d89f50ada 0x24e445e867f0aae 0xa2c40a82cb02ba 0x1aac134877d0c46)) (q (w 0x20cc45d88c10af2 0x213a0aec0950a0a 0x20cc2bc815d1776 0x33a20aec0950a0a) (w 0x1df6592833d9bc6 0xa5c40a8df51bd2 0x3124144884f0482 0x25446288331182))))) (q (q (q (q (w 0x24ce2ea8a829237 0x275c11e83031619 0x47c13e84630156 0x269456d825d004e) (w 0xa2442782411bd2 0x230462488c51236 0x2544198297102a 0x2a0e460833c9237)) (q (w 0x22f4586c67f13e9 0x2d0c5ddc11d1272 0x35de31186ab12ea 0x2a0c56d8bbb04b9) (w 0x9046f48b251aee 0x246c3118289109e 0x5744348297102a 0x14144198c490d56))) (q (q (w 0x90456d415d812a 0x2a0e04f8cd29237 0x2d46131824516a1 0x7f46d48d6911e1) (w 0x166c0e44bbb900a 0x136c55041c98be2 0xeac29f835706ee 0x14fe02884351aae)) (q (w 0x105420980111ab5 0x1b0c32386630cd6 0xcdc4a083130bf2 0x121a550c6170512) (w 0x2b744fd4d578ca2 0x35a602883aa9ab7 0x22446bbc28910bd 0x133407b4de18fae)))) (q (q (q (w 0x13360308c7501de 0x23ec0e48adb11e1 0x143c34082bb18da 0xa5c41280951286) (w 0xa2442f824104ae 0x2eec5f683369bc7 0x1efc60488f09777 0x2a840fe82371b52)) (q (w 0x366c6578bbb11f6 0xa24412885f1bc6 0x1a0404a82971286 0x1f7a4a1cde1100a) (w 0x4ec1334bbb8522 0x1ee621c87b89813 0x206446d806d11b9 0x19b4410406d906e))) (q (q (w 0x356a410c68112c6 0x1b1432d866d0baa 0x208634088210576 0x378612e82411bd9) (w 0x9046f4877d12e9 0x237c4448de10efb 0x186c61783a69bc7 0x327c2ba8d330696)) (q (w 0x22a41be8de1023a 0x29dc33586a30b62 0xaec41b85f1182e 0x1fe4562833305d2) (w 0x327e34081c911ba 0x22a43db837d1ad1 0x191c21284410892 0x13e427f8d330c36)))))) (q (q (q (q (q (w 0xccc56288dd193e 0x1fe42f886810392 0x2fb446e44419032 0x378c08e89f5066e) (w 0x11046d4828910a6 0x17c440c87f90d02 0x1a0423f4441906e 0x1c242108646993f)) (q (w 0x8b43934421888a 0x22a384c2e1158a 0x11243db472784ae 0x7f410986471ad3) (w 0x2b7656e87049bc7 0x37be09383570acd 0x34ca5c3cac5170d 0x6b26f8c4f909fe))) (q (q (w 0x1a9409b83a118fe 0xe862d985f10cd6 0x23ba3cbc72d0f2d 0x31aa63fc82310fe) (w 0x305c4bd86f50cd6 0x2d022d7c5af0be2 0x2b6c5b4834f138a 0x31ae2a9812513ca)) (q (w 0x1f3c650c0b11941 0x37e667885489bef 0x5341be8a8d1901 0x3206181873c951b) (w 0x2f046fdcd950df1 0x195412182450052 0x2d4c56d880104c6 0x9c448f4dfd824a)))) (q (q (q (w 0x37fe0d586cb1226 0x206424088131492 0x26843e14e0192be 0x22445d287cc9c07) (w 0x380c0928b4316a6 0x2e945a147cd9892 0x3124456881d11ea 0x109c1e04ba58c46)) (q (w 0x34c66d853d085a 0x1bf43798b71018e 0x31244d2825d004e 0x380e1208dc1047a) (w 0x2a8408282370f51 0x366c26a89910a82 0x1f6c3408e030576 0x204c4068a49103e))) (q (q (w 0x31243be4e058902 0x49456d8b531c0f 0x188c3e68ba51c0a 0x57446e47cd8482) (w 0x1f3612b8e010f9a 0x2e9640582891019 0x1954230860f18d5 0x219a702c91319da)) (q (w 0x382e4268e098512 0x188c355850f1c0a 0x2ba706cba518be 0x13542bf8099013e) (w 0x15fe07e854116e2 0x15fc3e3c2890f8d 0x1f22707c4811422 0x284463d8e0f0afe))))) (q (q (q (q (w 0x382c0928b530902 0xa2442b457f974a 0x10d45d18aa09423 0x13e427f853d0496) (w 0x339415d8d9b09aa 0x188c3408a110512 0x2e940928b5301c2 0x336c5a04a118a1e)) (q (w 0x34406482d50f4e 0x14f42a0842d084e 0x339415d825309aa 0x1aac5088871108e) (w 0x317c07086230d02 0x143c5d2812516a6 0x94e2bf8e0d1c16 0x1f9c2bfc2890fc5))) (q (q (w 0xeec635425384a6 0xd5c1ddc5150782 0x27945548e0507c2 0x5741ff88dd00da) (w 0x206445488211be2 0x1f34129888911be 0x1b612b86230d56 0x1df413682d511c1)) (q (w 0x9046f4823d1c06 0x3794287888d11d6 0x236c455881b10de 0x7844b3406d80da) (w 0x247c36d89b70812 0x2dec17d89b116fe 0x904700843b0a1e 0x195421d815684a7)))) (q (q (q (w 0x1b2c48986111712 0x2dec4098abf19da 0x37f444b47cd96fe 0x1f343f1c1070596) (w 0x25e23e6c50f18aa 0x25f43ca843b0c2a 0x2c1c59e84270e96 0x41c44b85431a3e)) (q (w 0x188c4098b7f16f6 0x2f02410cc550a1e 0x2082470c4270ed6 0x94c3e68c550fc6) (w 0xc92129c06d0c46 0x33b416586d31bfa 0x22a40ae88dd1c0a 0x1aac12988891032))) (q (q (w 0x94e03682570c46 0x150c68f8b0711c1 0x143c5bf8107112e 0x2234455881b0f9b) (w 0x1b412988db11d6 0x94e49e880880db 0x1f8e418829110cd 0xa443e448219ada)) (q (w 0x29e43d548e18f8a 0x24f62a1853f084a 0x24f408284cd0f55 0x12045c382250626) (w 0x143c5bd823d0d02 0x8dc5ba493d8fbe 0x109421a87ab1423 0x13e427f853d00aa)))))))) (q (q (q (q (q (q (w 0x143c415893d09aa 0x2a866d787ae927b 0x150c29f8b75884a 0xd5c027802c8a7f) (w 0xdfc3b786f3024e 0x35c06984db06ee 0xb629e8cef09d6 0xb406bc42500fd)) (q (w 0x4143d7822700c2 0x1a0467885490a7e 0x89c03f453f8fce 0x2dbc56980789747) (w 0x1e63f381ad049e 0x2e8c03c85f9174d 0x10d430b87af00c6 0x13fc29e8b21084a))) (q (q (w 0x21c429f84d509f2 0x238449e86ab0522 0x20845bd823d1892 0x1b428782531342) (w 0x24229fc06d0fc6 0x2bc4958085011a 0x1b429f87548123 0x20dc393886c8a7f)) (q (w 0x14fe29f806d0e4f 0x2dc448981e11801 0x2cc48f86db0a72 0x29244e182fb020e) (w 0x28723aac481103e 0x33c42a48d3703aa 0x109c26a84db0ed6 0x41c2a185411a3e)))) (q (q (q (w 0x208650e8d368fc7 0x10b4470c4eb0a89 0x24f60ff83289257 0x36fa410c82105ee) (w 0x109c5b7cb070ed6 0x20f45d3c5431a3e 0x41c416850f16fe 0xe7c5334c019012)) (q (w 0x27340d885690aca 0x7544be8a1d0656 0x13543b58cf10a92 0x24ac2a18541084e) (w 0x29245bf8107160e 0x1aac40787db103e 0x2e9a1cfc6230902 0x2dfc083850f1892))) (q (q (w 0x30041cf850f16f6 0x2dba1cfc06d0a7e 0x347c533c5430222 0x143c5bf8107174f) (w 0x21f445788131803 0x2a521cfc53f073e 0x1e543788735009e 0x14e46a381e10c2a)) (q (w 0x8f4059891f0db6 0x2dfc6b689c305f6 0x206446f88891bae 0x26bc515817690fb) (w 0x310c15d8a1d028a 0x1fbc0be4a2b9782 0x49c0278569075a 0x1dac1a78d5f0df2))))) (q (q (q (q (w 0x28ac0c98b58869f 0xbec4eb834f0f36 0x146c46f88891ada 0x21f46eb834f8a2a) (w 0xe7c40c88a9106e 0x188c34086ab0a7e 0xa4441c439f80da 0x75450e832a8a7f)) (q (w 0x13543b58df91782 0x150c2a08b07084e 0x21bc0838b7f1a3e 0x206c41c850f0a7e) (w 0x23ac3fd888d1156 0x12a4036839f11b6 0xe7e1858ca080db 0x7842048cb90715))) (q (q (w 0x265c13989b70b02 0xbec059891f0db6 0x24f21c5c50f1962 0xdf462d47ef85fa) (w 0xd9c69488130e12 0x72423f881d0696 0x25ec33686a305ce 0x1f6c2f88681182e)) (q (w 0x18c224807e927b 0x1ea43e182371457 0x26442a0810501fa 0x2034287893d09aa) (w 0xc0c59f493d80da 0x2a561208b25047a 0x341259fc3330c8d 0x112420a854301ee)))) (q (q (q (w 0x2cfe59f84250832 0x21c44338bb30355 0x34a454a8b3f108e 0x95c64f81c906ce) (w 0x26745bd8c550d02 0x1a8c33686630be2 0x1b54301897b0576 0x305c34b86d905de)) (q (w 0x241462d4b3f8a1e 0x16c41a586471062 0x1f7c53b847f045a 0x1a0417382e90392) (w 0x1a94336897b0be2 0x1124694422d982e 0x1ebc113847f0c8e 0x2d543d74905820a))) (q (q (w 0x191c32082270b62 0x37e44828543084a 0x2cfc11687e71056 0x1a5c35186d50c06) (w 0x17c43408c170cda 0x2df467f422d8a1e 0x8f454a825d164a 0x92a320cb7b0482)) (q (w 0x13fc27c87090512 0x6c50887c08497 0x4c1ea810501fa 0x19041258017001a) (w 0x13e462a850f0576 0x41400d424b89fe 0x36a400b800d0026 0x1b543018647046e)))))) (q (q (q (q (w 0x17c41258aa70d2e 0xac4077401b8a1e 0x8bc077c2ed055e 0x1b52125c25700fe) (w 0x1dcc34b81ad1762 0x18c5d1824b154e 0x41407e87af0f92 0x17c400d87e71642)) (q (w 0x6e27f84f90a1e 0xb9c3ef870900a9 0x45413387de8497 0x1b5430186471b52) (w 0x92c553866f0d2e 0x13fc27c85f10d02 0x19bc60481ac8497 0x2e8c4e88aa70ee6))) (q (q (w 0x3f43d787c900c6 0x1f9c4158b21020a 0x14f4212801b0496 0x135427c84ff0a82) (w 0x6e2878681045a 0x19ac17482e71929 0x8b62f88c1712f6 0x6e036801b1279)) (q (w 0x105422480f70f49 0x2a3c323424b8832 0x180c083832b03fa 0x305c34b85f10daa) (w 0xabe287897b0576 0x6c15784d513d9 0xa44220401b80da 0x6b2157c01b00da)))) (q (q (q (w 0x1fc0e28227844e 0x109402887b700c6 0x22a41be83a70752 0xd2c1b38d290fa6) (w 0x72446e8c9f14d2 0x20643fc868104ae 0x19b400d82af10da 0x305c35186a50d2e)) (q (w 0x2fec3db42ed80da 0xc9408182ef0496 0x29a43e98de30656 0x327c0fd8d290c36) (w 0xbb441b8cf113a2 0x305c33686970d46 0x20643fc806d0be2 0xaec00d82af10da))) (w 0x105c211807e8497 0x7f41098de30f6e 0x2ed912e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8120885333),(3,1805979735667294212),(5,5132071149981424160061994871103650),(7,119860593524869),(8,122059683520647),(10,119860593524871),(12,119860593524883),(13,633901773564544892997450080343),(18,609136625549358436973267959942),(22,182602574571161999831032155205233702319345917871005714),(23,604186074244249544311061151885),(26,119989023840511190087385094),(33,119989097627488584571437060),(36,344406966260209354973598081684858397532213),(42,981897982156111924),(43,508966136890007593),(46,441397847418920998),(51,609136323133382041685091147919),(52,309519165997544756919495245870),(54,633901773564562913446293995607),(57,14905446628856175190060),(58,360328107061862407),(60,2542568099466912704768038993108273847477993524),(69,123158255108148),(72,119989355976491107170377732),(73,100067639189659),(74,16979255381),(84,12147228726),(87,982952804159415149939734495236),(93,35738154827793),(95,77380144655278989490208930),(96,123157584019520),(101,626472622134696130112364740695),(103,981897982156013608),(107,96766755192913),(110,67074571862063),(113,36874451373274902995132439),(118,262474119626695511910847709250),(119,7084401003601631371406),(124,67103426624814251013980302),(132,436884902143926289),(133,138550612820032),(134,1182075622925584638699248678375628351238979588),(135,9445818464106941382765),(136,436896998047211552),(137,218259904036963),(151,10773132750418941878276),(152,10773348923201055662084),(153,88859848212345678522023959),(154,35737685082148),(155,9335097462319832473769),(159,810742502202318980),(160,1026915284316102788),(171,262460819745340580137078677510),(172,10847144907794660253702),(173,10847144912193109417993),(174,1139537711398125655),(179,819750800968704134),(180,508960090045882433),(181,279808000370424893023302664236),(191,67627347927078),(192,633901773564567401644704571412),(193,53330676514864),(194,292763115588943889),(196,508960090381541449),(203,62129588150313),(204,1806001728584532012),(208,51131653275669),(210,105565801316527),(211,508963389520404553),(213,463922444504735782),(214,102266259734690),(221,125351506911305),(224,563003834994483255),(225,604186074354943536044875063464),(228,626471413245770012427306827944),(230,41875631369449486008200261808541991044),(239,30239925592079),(241,270245118056210477),(245,272377941692687487667261292548),(246,508967237945114662),(247,131957436039345),(251,105015105691788),(253,13221855373),(256,563000534983155748),(261,5050929130352703849243490825650342),(263,1248986025796747394734326425294449235749904430),(270,277330607695589446404865884176),(271,936844941103194257),(275,8892168410377017901201),(277,42540427918934314938566133290661855377),(278,5192923329948073403046525343899816),(280,279807395833728110513388732462),(284,12952453172),(286,51682885427219),(293,5192923329040751794985053636067415),(297,92363272126504),(298,53332622876752),(309,1040457421158785193),(310,6308732987),(317,9003096605238333579460),(318,153825244147664717502069400768077677871108),(335,8032114009534794968867087099314217),(340,8560329635047307460663),(341,16616688747296235092697038377055305734),(343,633901773564544892999128383575),(346,131957435981998),(347,9076897086833086128283),(348,75565944255605904046964895),(367,19647332235249081842475045),(370,68725987008577),(374,42540184510207194011476334020368080928),(377,562985691508899871),(386,6308716575),(390,954878033323925636),(394,860288145685758111),(398,14905446628856040955950),(399,3579091739246523310141),(412,80273342496835),(413,123314603001751481291939888),(414,32038969464754120205443078),(416,391858252457369607),(417,887298196832829572),(418,896305396087570564),(419,950348591616016516),(420,124804368744580),(423,22290397899143543888972127957530755732307064578089),(429,490925348289396781),(430,56631627382820),(431,11953868506667541897220),(432,418877101442646084),(433,11953940565911115702276),(434,633901773564567404400195633314),(436,3800484189480675614761),(439,954875284611965060),(440,68916446482412814499717262),(441,1026937276696404100),(450,4169428079253633032233),(451,463918595878346759),(452,12027664488512367419398),(453,4132507569508382679095),(454,12027736550504854511622),(458,56630687752199),(459,963883583378350214),(460,1035941177416278150),(461,25994340227052891329839108),(463,51682885427231),(464,633901773933556344464017268898),(471,42706479974168133111354932940650324023),(472,3394583752918373408805),(473,2150098845719558045365482201071620),(474,212945636062480596847296561156),(477,760201606302968950227500341032663995146805047238364020740),(478,88859848225856477404135430),(480,15053020595190753755202),(482,923326993851793540),(484,51131653275696),(485,932334193106534532),(487,262463237818372264576912883718),(488,986377388634980484),(489,103910358917182),(490,119860593524899),(493,46733606707253),(497,4612109407376003186714),(499,4169419074803425943564),(500,75566055071195379099197599),(507,563003285440045109),(517,4058707082415199346758),(519,53332153073696),(520,62128246087753),(525,9187550532977523703905),(526,9076843046385531273315),(528,633901773564598942793538855088),(541,454899300049502253),(542,68723436593188),(565,328789163828887559),(583,463918594737496105),(586,53332018733109),(589,508966136688746544),(602,508942495712141344),(606,722987208006830026910370938884),(607,52232909922324),(609,8389509214),(614,67707741960663479440629905),(615,8560329682331609342039),(641,138553499295956),(642,9335092949921024442455),(651,10847144917140509089798),(654,10847144930335655264275),(663,238717171281231877),(668,51681207705638),(671,125357278396468),(675,17613995112394178188941906138840055814),(676,77380587498728999716487330),(677,1071983720276877513),(682,906208985126926689974234890300),(685,1153060608063275196),(693,633901773675247879289155584181),(696,1062977070777794724),(699,144296340263207871467024375518977994047492),(702,4501505510174120886311),(703,12953346102),(710,1076488417469587590),(713,1071984270166769830),(715,55531042119757),(725,103908211408944),(727,633901773859782885566607753384),(730,30239120154646),(731,508942496182009897),(732,454910297112125460),(733,418867754385711137),(737,56631426015279),(742,9335115478367811158180),(743,609123930056802017665133969449),(744,2213848007116476194855),(745,5192886172401683367290121199845428),(752,270245118055981061),(755,13429788193594314358860),(756,13429788193594314358828),(757,13429734148748914294828),(758,13429788193594314162220),(759,13429788191944442740780),(762,73753367372096930460377261),(763,14905478176595635609632),(767,1080994217999302828),(768,623995533130310267332199809188),(771,270245118056177705),(772,508963389318815791),(778,13503521126143398363182),(782,3431418694817707868166),(783,131957436039342),(784,131407076245678),(799,423386199232012295),(800,28412966791683175514284073),(801,77380587593335931865112749),(813,1153060608667254972),(824,124809335447748),(830,1121531005711491109),(842,88255311515560969450618884),(851,74357940935341591244529842),(852,138555311210682),(858,68726725247036),(859,67077793103919),(863,2150185501824687082370019671310342),(867,463909248217432086),(869,463922444504735766),(879,1157564209166024768),(886,1751936540138848260),(887,53332153114677),(888,1769950938648330244),(889,1787965337157812228),(890,76473745654667421699965096),(891,1751958533056086060),(892,1823994134176776196),(893,62128715710511),(894,1842008532686258180),(895,486444291267928132),(896,9335137992517053178015),(898,77380587498732848476364868),(899,50583374045252),(901,3186967),(903,3252503),(905,139104663568468),(906,3350807),(908,391858252256043027),(909,144296673199048180279921125094338419023878),(911,3219749),(912,3252517),(913,62129655119919),(915,123151745286196),(916,9335137994716411928752),(918,3252519),(919,4516045199375589387113056489969447148821430278),(921,3350823),(922,1769972931565568044),(923,68726725025851),(924,1783483730447679532),(925,490934695480574020),(926,1819512527466643500),(927,1842030525603495980),(928,486444287844851717),(930,3350833),(931,9335178533710396661980),(932,14352044320389790793794),(933,14499618272979467206722),(934,14794766178158820032578),(938,415977172861075695010098634792),(939,67627549253702),(941,3252549),(942,3318085),(944,1139536611148849264),(946,3252551),(947,3318087),(949,14942340130748496445506),(950,756685010740740136),(951,14610298737421724516418),(952,224307217989731),(953,9445872508951535780027),(954,222108194734179),(955,2271892347914856037619194541916176),(957,3318097),(958,262469584900322204010221477924),(959,12950091770787864870978),(960,80273342496875),(961,1026900988382969956),(962,900800198816596040),(963,954843394345042004),(964,864771401797632064),(965,1134987379439861884),(971,3006759),(972,1080944183911415920),(975,963850593599782998),(976,819735405523927094),(977,1035908187637710950),(979,486444288650321940),(984,1008886589873487968),(988,8412363878087015538769),(989,62129319952422),(990,1080943079768596521),(995,106113475723294),(997,711649014467035166),(998,262472607989688540922607214633),(1002,67077122302031),(1006,4612122915425703501879),(1008,463922444504834121),(1009,23386847569624339596288502491958140168598075138089),(1010,9335097462319832539309),(1013,810728206269186100),(1015,35737282355232),(1017,307042076661112988414421516332),(1019,8781695141208258961583),(1024,454900949786730537),(1032,508966687585476659),(1040,14905446628855638204448),(1047,2150098844208105591415721020260358),(1055,1130531065322324030),(1060,1491011),(1061,1117012568181407864),(1069,35738289045525),(1074,463901001410486280),(1082,5132024103121443089838128984555683),(1086,37222055414097612243165014259772497985),(1087,486444289120182313),(1089,8523427186985136799831),(1091,5192923329040936262423042153939113),(1093,77380144857964065217847501),(1095,633901773896676373164203933900),(1096,47832447229983),(1097,19647332235249081842548777),(1098,35738154696735),(1099,35737685065760),(1101,67077793480751),(1103,1116972980930379896),(1105,4362510367),(1112,1744450652739608897727085804568580),(1121,995357646566121545),(1129,56628540219439),(1136,53331683287072),(1142,123615875086332472095555588),(1147,463906499438485545),(1152,414377899861377029),(1156,67074370428967),(1160,35738154885151),(1161,463922444504809545),(1162,2251609936497483573855380341899308),(1163,8389378110),(1164,68725986746399),(1165,454896551404675113),(1166,563009333223923780),(1167,6308913214),(1168,954842291477422113),(1169,67077793439806),(1170,67624126308374),(1171,51682885394454),(1172,34088551882774),(1173,53331481927712),(1174,32039670540121858879045636),(1175,8389361724),(1176,168798831569560897371252786711065411289129),(1177,9003042556540749717573),(1178,8053588008),(1179,8744567407048492089396),(1180,8744711522236567945300),(1181,9445872512251077689564),(1183,4295393320),(1184,869299742987010207),(1185,42540427928838136930901718446847483957),(1186,8053850184),(1187,98961684234292),(1188,2292164849161604518157858751168516),(1189,46733271146546),(1190,67626274054214),(1191,92365419872296),(1192,92914571714612),(1193,6443139144),(1194,6443155528),(1195,454910297179234340),(1196,76473561187226685007274180),(1197,105558754000960),(1198,4295409704),(1199,463926290647785513),(1200,60479448473622),(1201,626464158657740010554946658345),(1202,97311141396511),(1203,277332120402588641210264829996),(1204,8389509182),(1205,100061195862070),(1206,67076518060087),(1207,68725785501751),(1208,1992383480595044417540),(1209,262473513614020486333089488900),(1210,30240126828564),(1211,30240126607365),(1212,7382745139),(1213,9445872508951536042172),(1214,262470492037476332793191841836),(1215,9445872513898734166197),(1216,10773132750418941878293),(1217,454903698095767557),(1218,5192923329947298464133601450803345),(1219,62129319952446),(1220,3624304680),(1221,56630687973455),(1222,153825243944818340661019213899207897399302),(1223,8053768264),(1224,9335047913926496157736),(1225,382836208453361669),(1226,77380587593335931865440464),(1227,6308741171),(1228,9335052421375286984858),(1229,382843355748802580),(1230,1153060608667254963),(1231,8560329690577946525758),(1232,5838921759),(1233,35738154885152),(1234,32989040254996),(1235,68727664812085),(1236,8389492796),(1237,136903425425460),(1238,512560070679870683213390626860),(1239,35737819299878),(1240,35737819324454),(1241,8265105224756295360654),(1242,8560320698775009566884),(1243,53332153090118),(1244,45633759518740),(1245,13540387581146570522690),(1246,2271904730338006202848682145497134),(1247,563005484866117705),(1248,108307264643142),(1249,51681409032214),(1250,55531914371117),(1251,3800466176181140906025),(1252,35737349390367),(1253,53330676416543),(1254,37480832969660160073408558),(1255,262469584900308693211339366420),(1256,1139514621721690274),(1257,153825244025977693868251871259364050739241),(1258,32989040255012),(1259,47832917008403),(1260,454914145604223049),(1261,53332018855968),(1262,9335097462319832735908),(1263,495452588020785190),(1264,34088551882790),(1265,53330676531248),(1266,463926291520200745),(1267,8191219159922732425358),(1268,136901412257846),(1269,30225949719762040749342724),(1271,454892702644117542),(1272,8389492828),(1273,76473634987712128990462130),(1274,9003096605238333579428),(1275,53332018872373),(1276,109407917236309),(1277,486444289657053225),(1278,50583239688243),(1279,8412616123095850721344),(1280,1153027620231053373),(1281,563017031214440493),(1282,68725987065921),(1283,4612235519708495314993),(1284,508960090515308561),(1285,414377898519330836),(1286,8389402677),(1287,454910296508121096),(1289,8412616116498780954676),(1290,36876370028337545041420332),(1291,8412616117598292582454),(1292,563017029805252677),(1293,56630956449865),(1294,1819512527936528430),(1295,508960089106333704),(1296,508960089106333764),(1297,563009333223923732),(1298,67627213692996),(1299,563003285440069692),(1300,454910296977907782),(1301,1085481321462227089),(1302,9335097462319832473764),(1303,53332622876704),(1304,436895898602676292),(1305,1135012667535646775),(1306,262472607989657015174050349078),(1307,121502545141792),(1308,30830006747148843965628422),(1309,30240126844950),(1310,391851654179504150),(1311,8389402684),(1312,47833453846550),(1313,454892702174330888),(1314,68725651243059),(1315,563000534983155732),(1316,963862685744357416),(1317,68725181423666),(1318,463922444504735806),(1319,508960088569339945),(1320,292764215905927199),(1321,53332153114689),(1322,6510313503),(1323,563017031214735452),(1324,16710811732),(1325,508960090515742793),(1326,508960090515800137),(1327,1085481870748164238),(1328,68725987065936),(1329,1008928926910283980),(1330,633901768398830479986183807017),(1331,17614238570640713854437048814953373728),(1332,67076048298015),(1333,8389304373),(1334,59380406312996),(1335,9335065932723052249140),(1336,138549807210581),(1337,68725315903541),(1338,9445818439365111021743),(1339,42540427918933106160482617329886527656),(1340,936845491261661329),(1341,67077793439838),(1342,1121523316177813670),(1343,454910296507842580),(1344,4362469407),(1345,55528894382085),(1346,1643872141999194156),(1347,77380587570812985120686244),(1348,33551491928950896100589612),(1349,8389304380),(1350,3800421132487614701609),(1352,495452588557656105),(1353,2150098845719447346883892655210500),(1355,62129655570480),(1356,131398552305702),(1357,62129655259183),(1358,1026926274868125749),(1359,563017031214735420),(1360,72845455342103417342918672),(1361,563005484463439945),(1362,454917444138770437),(1363,9445872513900143747260),(1364,463926292795170823),(1365,1080990368634101844),(1366,463918595878494230),(1367,41211057936378048911392574108870181030),(1368,508946894630821896),(1369,8781690634858913120422),(1370,8892371100950437871782),(1371,360328106927792145),(1372,495452589698654246),(1373,8389304385),(1374,56631627399206),(1375,463926292795432998),(1376,9335151509363249086587),(1377,68725181440053),(1378,1139516821281816738),(1379,68725181661237),(1380,9076870068535266418886),(1381,9076838540037124833391),(1382,9261364533069014925476),(1383,1080990366486618164),(1384,9298185943824139460677),(1385,125355601207437),(1386,68723839262751),(1387,508966136420106257),(1388,7382507579),(1389,454896551270432809),(1390,5192923329947298554216589114646629),(1391,109414628065353),(1392,16040017982),(1393,1130530513351917630),(1394,508960089106317320),(1395,2150190453584585897409895756611588),(1396,1157561459784024129),(1397,869296994543485073),(1398,954849988058800183),(1399,508963389520142377),(1400,6510305342),(1401,123314603042287727034376258),(1402,508967237811044429),(1403,2535563671855448907461402672087084),(1404,508942496047636512),(1405,153825243944835673332837173212984465571846),(1406,62128782958640),(1407,7121280982050014674960),(1408,68725181653069),(1409,277331515939669825596911108140),(1410,53332421550148),(1411,6510305312),(1412,53332421550112),(1413,6308716599),(1414,9335137998565105508516),(1415,45633893752854),(1416,8560329703775375245478),(1417,436900846740561952),(1418,7674777876553733906572),(1419,123314603042287727302688800),(1420,76471790025011701868167220),(1421,463924642386993193),(1422,60479649619999),(1423,60479649538079),(1424,981897982156210240),(1425,3691388975),(1426,391843407506776071),(1427,7382458423),(1428,508960089911697440),(1429,138553766846531),(1430,16912310332),(1431,1153027620096835647),(1432,8389484636),(1433,68725651243067),(1434,8389361723),(1435,68727060865116),(1436,8187682863),(1437,463924093772251209),(1438,6308634671),(1440,307042983687519092713074475052),(1441,454893802491289620),(1442,307042983687532610109160570929),(1443,110621214004751794283593774),(1444,2271892346101135253292025345753104),(1445,62129319952475),(1446,2287643990610569142309),(1447,2292162378722577750530310229311524),(1448,1703910595355922367403968960954374),(1449,7181475876),(1451,110621214004751793209720878),(1453,463909248888660009),(1454,62129319927895),(1455,247725470584791078),(1456,563000535318634528),(1457,68725651284027),(1458,56631425687559),(1459,42041541452770861791971978035911262340),(1460,59380540940324),(1461,454917440850272261),(1462,59380540940356),(1463,2150175601931556113569525252038688),(1464,119687567288492760521785376),(1465,9482446177196128600118),(1466,72844864969723063644454928),(1467,1157493281471881280),(1468,1157561458710020209),(1469,876638),(1471,6308765755),(1472,900818887225442325),(1473,454917444139106381),(1474,134702322122836),(1475,633901773675301922483341738146),(1476,56631627014151),(1477,103908211408928),(1478,9445872513900345000045),(1479,67076518191183),(1480,454899300049428500),(1481,68723839295520),(1482,436892599463755784),(1483,108312969494662),(1484,22542538678277),(1485,1026940575633997924),(1486,12818792542),(1487,26391030702085),(1488,123314344747336099095494722),(1489,1085481871150817422),(1490,92363272142888),(1491,2150175606767665220397663560998944),(1492,7181475908),(1493,7382483003),(1494,77682819079699906169593920),(1495,5719867316400044381368080465543180),(1498,626471412470813042770484904017),(1499,2271899778577775274351287710793772),(1500,2271899778577775274351287710793789),(1501,12953346100),(1502,2150187984959095415146879673450502),(1503,68725651497020),(1504,14905446628855839596585),(1505,981902380337037398),(1506,2150168177918171692144604718940204),(1507,8389255239),(1508,9335151509363249086651),(1509,1764772674006149489206113163427844),(1510,9445818439365111021713),(1511,463926292258414633),(1512,116004651442244),(1513,936862533759131793),(1514,999912929481711761),(1515,74357793388417197140197542),(1516,1012661248817965633038679588870),(1517,68727664812097),(1518,14942340134597927993410),(1519,14610298741271156064322),(1520,8228216242957416915008),(1521,8855446076609772716231),(1522,563003286044188704),(1523,436900845800652817),(1524,14462706768234515324934),(1525,1108007568553951303),(1526,860244157368016937),(1527,4501446951832817950743),(1528,1013423728363823249),(1529,1080983771162443888),(1530,42041825443638678169279933591151755396),(1531,609136625549358428175966994566),(1532,7674638264415529607308),(1534,15089670863666976956420),(1535,563005485335814217),(1536,3911146640623465406505),(1537,463906499438460975),(1538,463901001544548359),(1539,56631426162767),(1541,17613609726801645310645872814238875652),(1542,563017030878896181),(1543,17614339965350921806653631394841198632),(1544,53332622876737),(1545,7674764365755724210308),(1546,563012083211083824),(1547,9445872513900143747292),(1548,130298906689604),(1549,508960090515644448),(1550,508963389319012425),(1551,138001461469350),(1552,9335065932723455115348),(1553,76473782561666368001245357),(1554,18777495608639855208526839753340338220),(1555,68725315878991),(1556,4169401049959085973511),(1557,1121526065091354820),(1558,55012323650662952535687302),(1559,9445818464107209556049),(1560,121502545199136),(1561,1121527164602982497),(1562,67077793366095),(1563,10810269458237556883522),(1564,454917444139032612),(1565,9445872506202488479932),(1566,454914145604149268),(1567,35737819299862),(1568,4612194980714980483113),(1569,35738154885168),(1570,8389402689),(1571,77380587633871627314798765),(1572,67),(1573,14905478176593689411616),(1574,563009333223759925),(1575,53330676514871),(1576,53330676473909),(1577,9335137992517187502225),(1578,6510272579),(1579,1472713363241877508),(1580,153825244086834827106400024754958344110124),(1582,7181320242),(1584,1040457422299799716),(1585,292768063391268881),(1586,454916894383292489),(1587,436884901674221599),(1588,508967236401635369),(1590,3800452665382795665449),(1591,563003285574262839),(1592,35737685082132),(1593,68723168157716),(1594,932349588282794129),(1595,77380144848956864553558185),(1596,35737819324438),(1597,6308945987),(1598,1062977070777794597),(1599,72543961648841679335555125),(1600,14905446627756126617644),(1601,53330676531260),(1602,9335137996365948010692),(1603,9335137994716412084412),(1604,968378385771675814),(1605,981901280825409620),(1606,68726725271643),(1607,589329584920792348176835461254),(1608,8080457625188819001499),(1609,262470492037476332793527459884),(1610,604186074354943536044875022504),(1611,75264487748623468070289505),(1612,4612235519709502054470),(1613,711647912471830561),(1614,15089819494550180372486),(1617,633901773896676362166604251298),(1618,170161456337575601869779096912309474443270),(1619,563017029805056045),(1620,68726724976693),(1621,563000534513369133),(1622,391858251249369095),(1623,9335169515514951745656),(1625,463924093772275785),(1626,35738289143839),(1627,68723839320095),(1629,1085491217066762382),(1630,84326745359715936150102082),(1631,626471413061252957868751495188),(1632,490936345016475718),(1633,121502545199184),(1634,62128917299217),(1635,1157557060663509113),(1636,68726859505751),(1637,9003042553245503996105),(1638,1031445275242807497),(1639,46732935602212),(1640,563012082606809141),(1641,454892702778163205),(1642,53332488675408),(1643,7084401001952498221200),(1644,604186074354943536047022768328),(1645,50583642497050),(1646,463901001544704022),(1647,136351589531702),(1648,1153060606586691772),(1649,995412079304810661),(1650,152464114720580451524143901129744285245470),(1651,33539064520742),(1652,1819512527668027438),(1653,495452590436966473),(1654,495452590638293065),(1655,604181237950080740354748391494),(1657,54432000286740),(1658,10846928735012546469897),(1659,508962288800735305),(1660,436895898602676244),(1661,47832447107091),(1662,125351036977206),(1663,2150098843603716500108249126813702),(1664,62128917241873),(1665,68726725287996),(1667,110016824881920224040419396),(1668,136900472733736),(1669,62127776063527),(1670,62128715882575),(1671,2515298598550835422096582739853378),(1672,563017029805154349),(1673,84023517582450822507380754),(1674,32989308690452),(1675,7382720599),(1676,16711442528),(1677,68010121088617062100770900),(1678,262472003526792244406432153644),(1679,53332622811168),(1680,14295171158),(1681,252559716987521837668862312452),(1682,17115798285296357108853676720672382980),(1683,16912310364),(1684,1031444175731146949),(1685,2028404386586195586886435954900998),(1686,138550612820022),(1687,508967237542551600),(1688,60479649800254),(1689,1008926177124515936),(1690,262470492037476332790507159556),(1692,495452587550883862),(1693,633901773675279406685503455420),(1694,454892702778335252),(1695,14161494171),(1696,1153051809688305837),(1697,67077793480783),(1698,963883583378350223),(1699,47834259382345),(1700,262470492295739760873408970758),(1701,13503521126143398363185),(1702,68725181481013),(1703,46733606690866),(1704,2150158270771006118239079124811820),(1705,68727060881470),(1706,68727664902229),(1707,54432134520902),(1708,8707908163813708046500),(1709,604181237950603169457804582953),(1710,2150175606465544500002193808932908),(1711,391853304319385607),(1712,563017030409134125),(1713,9076870068535266394151),(1714,68727060881502),(1715,508942496182009901),(1716,8892339564757392293904),(1717,292763115857379348),(1718,3800484190580187258921),(1719,29140078370836),(1720,136902083084340),(1721,4095641109555126394930),(1722,62129789599789),(1723,136352394838070),(1724,463904850171043881),(1725,17614238568165740802326436309092384812),(1726,508963389251854384),(1727,851279296895164548),(1728,436895898468458528),(1729,1139547061609234532),(1730,2535603288958688493228051057180703),(1731,47833118335007),(1732,20771439051508284711458845205685714988),(1733,1040435979809603750),(1734,262474118076930293647676858374),(1735,563017031214809165),(1736,52232104517700),(1737,88859811120683203371794438),(1738,391858250309730311),(1739,1819512527936544812),(1740,454910297112125493),(1742,62129319755838),(1743,76473561164703736517214302),(1744,68726724984891),(1745,981897982156275784),(1746,42540427911505465924779328036943560866),(1747,55011511845290072835792916),(1748,633901773564567400001813487778),(1749,1080924390957080656),(1750,1153027620231151665),(1751,1085481871150932113),(1752,67077591801911),(1753,106114952118324),(1754,292763115857453076),(1755,508966136889974829),(1756,88255274414892394825711620),(1757,508960090045882429),(1758,105561505751093),(1760,423386197420032007),(1761,62129655373895),(1762,4169459609948582846505),(1763,100617394061364),(1764,2231327525987026858256018952273964),(1765,1130530512345358430),(1766,8892371075658582597719),(1767,1157564208629153856),(1768,105565263495222),(1769,17614035657403322253988199937570127876),(1770,14905446628855973748768),(1771,123157449801782),(1772,9335119970968563220564),(1773,14905446623357811671084),(1774,9335047913926496256052),(1775,901257829432690471489281269780),(1776,8265010592530546728996),(1777,42540184515162581573765914115487178793),(1779,131954348261430),(1780,30240126918697),(1781,76473561133181838197891236),(1782,123158255108150),(1783,454917443333464069),(1784,9335061429123894853728),(1785,262463237855265752722788368388),(1786,2292174754797539080110049616797716),(1787,64078898034088837844025399),(1788,77380587593326032837787810),(1789,1002757728983297929059017834500),(1791,463922444504735799),(1793,262472608248006012197279293493),(1794,20605305819587981955209836703951265833),(1795,32039744228006315988164644),(1796,109963444289600)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2691904 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18c03f81c501dd 0x3ec3db87d30892 0x17c441b82ed0206 0x2e8a077c86d1032) (w 0xbb608187b70892 0x2a043e9806b0656 0x3bc4e8861b1bc6 0x17c415d824b1be2)) (q (w 0x21b440c87f900da 0x1742077c01b055e 0xdf467585890ca6 0x237432485b11152) (w 0x378c3018617082e 0x1fa125c32b03fa 0x2e8c0d68367845e 0x1edc3e9844900c6))) (q (q (w 0xb2c125810301f6 0x214a125c7f90be2 0x106617782fb04fe 0x1ac20c82ed0651) (w 0x29a40bb87d30286 0x4ec0d6861b1bc6 0x92c41b8267023a 0x198c33786971be2)) (q (w 0x3bc553877312f6 0x1fe440c82af10da 0x1a0403685f10036 0x1b65758bf88037) (w 0x41407e87a90f86 0x1f6c40682e1158a 0x1eac03687c481df 0xb84562810501fa)))) (q (q (q (w 0x2572036c82b0fbe 0x2fe43e1424b9342 0x2b143d48aeb0496 0x208c4068a0905c2) (w 0x22aa125c50f0fb6 0x21fc60d82af8952 0xbb628782bb18fe 0x2da40be815b02ed)) (q (w 0xc1439f8121041a 0x1f120adcb7b073e 0xf04398815b17f2 0x7545758b070ed6) (w 0x28241708ac50f56 0x210441c882b0fbe 0x150c088824b05da 0xfec1f683d70baa))) (q (q (w 0x2dec62a81d10bfe 0x190467e415b8a1e 0x315428782bb10fe 0xfec0ad80ef00da) (w 0x17540e885ff07da 0x163c0b1839680db 0x3be25485c10b22 0x203453d8ac5103a)) (q (w 0x56e24087db1046 0xbb44b1862511dd 0x92e28785430576 0xaec320896319f9) (w 0x2b3c0778ac485db 0x56c176882b0fbe 0x143c62a86d50c06 0x198c335866d0d2e))))) (q (q (q (q (w 0x1a04240806d0d82 0x306c4ad406d8d26 0x8f401640ef8a1e 0x3bc4ad80a90866) (w 0x21cc4318681012a 0x2034287886f10ee 0x1b600d806d05ce 0x1094054caeb17a5)) (q (w 0x28242a1815b8f52 0x17042c743ed8fb6 0x19403f84130886 0x4143d4841995d6) (w 0x29ec562881d07da 0x143c3ed8823101a 0x2b1405487aa87db 0x20ac3ef84250872))) (q (q (w 0xfb412585431082 0x19b428786d50c06 0x198c33586970d4a 0x1a4c34083c3111e) (w 0x41420c87aa8497 0x20ac3ef8acf158a 0x180c1f6824b05da 0x1a4c2878c550daa)) (q (w 0x1a5c336866b0cc6 0x1a041e1888f0d4a 0xdc45f1858e8497 0x19423f84a90b82) (w 0x21c407781050f5e 0x143c36a8a7b0c06 0xbac3f388770a92 0x19b434b824b05ce)))) (q (q (q (w 0xf0c44786630cd6 0x1a4c340809500da 0x4140ad406d8036 0x2b1452485410a7a) (w 0x1f6c406899105c2 0x2f2a077c4d50902 0x9041228927013e 0x2b6c07e82630caa)) (q (w 0x56e437882b024a 0x15456d881110fd 0x25c2125cb9b17e6 0x249c0148d9501ce) (w 0x98c32a8997048a 0x1904400812515b6 0xb840548ac485d7 0x10e43d587df05db))) (q (q (w 0x1ee21b8c4251082 0xbac3fd88ef05da 0x56c62a824b06e2 0x143c2a0853d084a) (w 0x6244ad424b8576 0x92c173887705db 0x135427c84ff01de 0x1b600d809500da)) (q (w 0x1a044c28cc50f51 0x1b6417788230fb6 0x292434086c50d2e 0xcbc03f40ef8902) (w 0x1ea43e1822b00c6 0x14f408280fd084a 0x3bc26a89910a82 0x12043ed880d1492)))))) (q (q (q (q (q (w 0x1a046ad40ef8d02 0x365404c86fc8497 0x1d041ec86510782 0x1e9c4fd8b530aca) (w 0x1514284850d024a 0x21fc3d380d10a82 0x17fc670847e86e3 0x143c36c82ef1a82)) (q (w 0x1b1434b866d0cb6 0xfb600d806d0d02 0x2bfa20ccd410bfd 0x4940be80711c0e) (w 0x143c5bd8c5505d6 0x8ac3d5407183fa 0x10e642087df0872 0x1fec477822b0f71))) (q (q (w 0x1b0c352843900e2 0x1c619b82890832 0x4941ec8c251081 0x8ae48f85650ac6) (w 0x6bc1158c5911dd 0x192c36185d50bfe 0x1b64578891f0d2e 0x8ae2878b7b18aa)) (q (w 0x14f411582ef00e1 0x13fc148850f0a82 0x3bc34083ed09aa 0x20aa038c01b00da) (w 0x1754336824b15ba 0x21bc340865b0d8a 0x62425488668457 0x1c443b822b09aa)))) (q (q (q (w 0x1b600d806d01de 0x312c3148d170ed5 0x2dbc41140718656 0x150c68f811100e2) (w 0x143c5bf8b7b18aa 0x6c03682bb020e 0x118401f89b680e3 0x28d46cb897d0e5e)) (q (w 0x362c0b081ad035e 0x25b4177881d1016 0x1a5c35286d914f6 0x4443628a9b0cde) (w 0x347c60d84d5176a 0x1f6c40785410a86 0x29240838b7f103e 0x3be34084811046))) (q (q (w 0x347c2fb8b070ed5 0x31545d380ee82c3 0x41c2878b7f16f6 0x1b600d806d00e2) (w 0x121a038c4a91099 0x1954493882f007e 0x97c6b785c703b6 0x14ec069862d0c66)) (q (w 0x71411d40ef98f6 0x8ae2548812838b 0x20244ae823b9c06 0x143c40f880d05ce) (w 0x19046f343ed8576 0x10662878c550576 0x3154320828900e1 0x106415d850f1836))))) (q (q (q (q (w 0x10661cf8db280e3 0x88c20c8a790f89 0x150c50484250f56 0x1c442087df158a) (w 0x1c617383ed0a1e 0x97c3f9864f1869 0x34c07784db1ade 0x3be62a850f09d6)) (q (w 0x18407780d70a79 0x143c08287ad15fe 0xaec35587c70512 0x379c07e8ac505c2) (w 0x143c62a86410afe 0x120426640d78576 0x10e634b8b8c8833 0x1f1411183130831))) (q (q (w 0x41407e8ac50f56 0xfb42ac80d70fbe 0x6c036807105ce 0x35e04a895a80e3) (w 0xbb2111c50f1836 0x156404a86ab01de 0x1c443b82230576 0x88e00d806d07da)) (q (w 0x11fc0a186670b31 0x13c1d6834b17b2 0x180c43886f30aae 0xf041ba837d06fe) (w 0x10446778d0f0ede 0x13ac26d84a910ce 0x218c2ac853d09aa 0x1066287823d10e6)))) (q (q (q (w 0x20ac4ad84331ba2 0x1a0404a86ab0446 0x6c1f6807110ee 0x1934489407180da) (w 0x381a1f6ca7b0447 0x31543208df504b6 0x15b2220c50f16f6 0x33fc70345498baa)) (q (w 0x9046e0823d04da 0x22642bfc50f0c82 0x21022e8c82311fe 0x21742e885f78522) (w 0x25046d645d18512 0x196c2ea85fd0c66 0x8ac219818909aa 0xa24405839f0f86))) (q (q (w 0x2cba320c50f0fb6 0x18cc36c870983fa 0x196c36285d50d2e 0x143c219818909aa) (w 0xa2404a896a8e5f 0x1a0432084410e5e 0x25414889468c83 0x174434086410e5e)) (q (w 0x1746038806d0036 0x211c4ad84330831 0x29ec0d688711b96 0x1b142fe86970d4a) (w 0x1a0404a86ab0cb6 0xbb220cc7e70a1e 0x21dc04a841909aa 0x6c03885d1101a))))))) (q (q (q (q (q (q (w 0x53469c406d80da 0xbb660d822a80e3 0x2dfc47f889916dd 0x143c2a181111a3e) (w 0x41c036801b1046 0x1a042b5441980da 0x150c21581608ad7 0x41c2878b7b18aa)) (q (w 0x3782036c06d0832 0x10e454b4161824a 0x332c2df441994f6 0x17543608a770cda) (w 0x1a4c3408579152e 0x17464488dec8873 0x3d44548d3f1999 0x1eec2c4850706fa))) (q (q (w 0x25040308de102de 0x85c3db85d10fa6 0x141446e86050872 0x20dc0b088db05c2) (w 0xba43fc8ac505ce 0x206400d88e30576 0x53c37e40f580da 0x35bc0bb8099013e)) (q (w 0xf741e087f3023e 0x181454b8d170c62 0x5bc55c88a885c3 0x19403f8de10886) (w 0xb840fe82170f6e 0xffc28288dd0c0a 0x20dc0b080f51be2 0x222435582e7158a)))) (q (q (q (w 0x238c40c87f911be 0x19615d801b00da 0x20dc4b186670b9d 0xc9442982ef050a) (w 0x206410a88db1886 0x106428d82e081eb 0x12446e41618d56 0x20dc621885302c2)) (q (w 0x237c44486930d02 0x3d42ac8819042a 0x238c15d806510da 0x375a024c06d0036) (w 0x85415d80491886 0x6c471806510da 0x1fa024c06d1032 0x3dc0d28415038a))) (q (q (w 0xc9442982ef050a 0x1edc3e980631886 0xaec195810301f6 0x2064471886d042a) (w 0x69628288dc82c3 0x19402481611be1 0x1f4a024c01b00da 0x40c07d87b7162a)) (q (w 0x19b4125808a80cb 0x1a0432d86c50baa 0x1b446d80491032 0xa457381a482c3) (w 0x98c2ed8243048a 0x222443f8adb1002 0x4944f7825711be 0x52468b8b4e838b))))) (q (q (q (q (w 0xb0c0d286050aa6 0xffc44489ef038a 0x3722125c12504ae 0x2b6c2ec86270486) (w 0x1066106820310fe 0x92c20c877d1bd9 0x21b446f8889024a 0xe3c2e0424b87fe)) (q (w 0x19ac33185990b22 0x37c4125808a871f 0x238c40c88db02c2 0x586036886d0036) (w 0x181421c87090dad 0x17f434b850511ba 0x238c340865b0d8a 0x92e024801b00da))) (q (q (w 0x214a20cc06d0a09 0x7f4144833717da 0xffc20c88dd05c2 0x1aac12b824b1be2) (w 0x238c40c88df1112 0x1564024801b00da 0x10e630280708497 0x21b40b0824b0e4d)) (q (w 0xb2c0e2416180da 0x20644718161042a 0x1c120e2c01b00da 0x1a5c4b68d1d07b2) (w 0x15c6eb86810d8a 0x175416782bf1536 0x237c444865b01ea 0x206447181610092)))) (q (q (q (w 0x236c0e288370036 0x109403240f580da 0x17fc02b81c703a6 0xe3a032c8e30baa) (w 0x47430181770286 0x19bc34b82670dae 0xca446e80650d86 0x85434082fb15de)) (q (w 0x375c46d881911c6 0x20dc07a84ff1be2 0x12434988db038a 0x196036801b02c2) (w 0x8542ea8a970349 0x95c40c88e302c2 0x237207ac01b00da 0x37c41ff841905c2))) (q (q (w 0x1aac12b80f50cb6 0x85402488df1112 0x206400d88e302c2 0x3d6032855900da) (w 0x336c4be842f12a5 0xca416782bf0192 0xffc46f8889064a 0xbec10a8a9b00ae)) (q (w 0x3da0d2cdd70baa 0x141c3db81f700d6 0x29a44b681030fa6 0x16c6eb82fb0652) (w 0x99c09d813d035a 0x1b0c33786970d4a 0x135427f8df1034a 0x25407a88370ad6)))))) (q (q (q (q (q (w 0x85402487f90d02 0x206400d88e302c2 0x8ea024c06500da 0x36ec1154065903e) (w 0x25742408a4900ca 0x12440686e51046 0x1ca035c2530a66 0x1b619583270422)) (q (w 0x365c0958a6d0875 0x225c19381d9139a 0x1d541c540f58596 0x3d44c44161901e) (w 0x188c088876b02c2 0x1bac5bf8d1f0a86 0x1a4c355850f160e 0x207c40785330092))) (q (q (w 0x1ac083831b1036 0x58621888e080d7 0x26404f80af19c9 0x1dbc6ef8e031c0a) (w 0x150c088876b0f22 0x2be583850f1a3e 0x27420d2c39f1ba1 0x59c2c941c59b5e)) (q (w 0x18c030805f072e 0x18d431b863900fe 0x185418486d8838f 0x71c3648d9f0d2e) (w 0x211c6b68871038a 0x20ac0d287c9050a 0xe7421a87af015e 0x1f9c03586810902)))) (q (q (q (w 0x1e6c212854109aa 0x2ddc2a181110ed6 0x21bc583850f1a3e 0x1b9443986ab0c46) (w 0xd7a0d2c5330092 0x377c40081d3813e 0x2540d2895a83ef 0x69629980490dca)) (q (w 0x27145b4864b168d 0xb740c68121037e 0x69413680db1bbe 0x1dac3a787910f36) (w 0x347c2a085430222 0x143c4398b77160e 0x21bc03586ab0c46 0x63629980490dca))) (q (q (w 0x502016ccc30059 0x2b4c0198081045e 0x19b4337847f04ce 0x50634081c50d92) (w 0x18c5d1836700f1 0x50427c84ff1642 0x21c40168425038e 0x2ddc240839d1ada)) (q (w 0x8f443987e710de 0x4143d78285108e 0x1b9434080fd0f92 0x1e635586230a1e) (w 0x2540ad82eb12b6 0x1aac311850f16ee 0x1b940c6886f00d6 0x20aa0a0c5330092))))) (q (q (q (q (w 0x1dac3c88ddf00f2 0x188c5bb842d084e 0x1b94439886f0d56 0xf745c78b4080f3) (w 0xb5469e87a70c9e 0x336c03c895a82b7 0x36406880c90a7a 0x143c04a818d0282)) (q (w 0x14cc02486e500d6 0x312405781f680f3 0x1d6c2fb8ddf01b6 0x4443b5876f0f22) (w 0x25435588ff11de 0x98a057c4db1892 0x446092880103a6 0x50625482911061))) (q (q (w 0xaec06d8bb50f4d 0x1dbc3ad81410222 0x3124340809516f6 0x306c21582af09aa) (w 0x136c68f806b015e 0x1bac03c85430a82 0x1e429980490d26 0x14f466d815a815f)) (q (w 0xbac06c80d10192 0x1aac47788770bee 0x2bc624807900d6 0x36406982628223) (w 0x2b6c5a8880082b7 0x131465e418d824a 0x19541228927016a 0x32469e8b430c9e)))) (q (q (q (w 0x5f401c818d01a2 0x10c4219862b13de 0x2d4c0ad853d06e2 0x69607e8c49024a) (w 0x1a04016823d0471 0x6940a08b7b1892 0x25403580af0222 0x14cc02486930dd6)) (q (w 0x5044ad402d80f2 0x2540d2802d0866 0xb608880af00d6 0xa2442a84410a7d) (w 0x1ac088802d10de 0xd5c572402d8a1e 0x8f44764079809e 0x249c6e040af98f6))) (q (q (w 0x8f463d86fd015e 0x10c4275853c815f 0x5065bf8a668223 0x6960838d1f16f6) (w 0x6920cbc19711fd 0xb4035850f18f6 0x41c2878140805b 0xb3c104832a80d7)) (q (w 0x120452482ec8283 0x12440686e51046 0x17841e741a58a66 0x19542318ce90de6) (w 0x244c3658149007a 0x180c32241c58356 0x155c0e481c31b3e 0x256a0e1c5f10b36)))))))) (q (q (q (q (q (q (q (w 0x20ac0e18871038a 0x2ddc0168681012a 0x188c28786e510e6 0x71e29980490d56) (w 0x5340e9c28516e5 0x25820fbc50f0356 0x13c30a817904e2 0x143c15480af0612)) (q (w 0x166c4fa811d03a6 0x12a443381f710e2 0xf043b58795038e 0x1a04583874b0ede) (w 0x2ddc01685f1034a 0x135458986e510e6 0x143c2a184250a82 0x14cc02486ab0c46))) (q (q (w 0x1b540f28614838f 0x92e326891f0477 0x31242bf828916e5 0x17dc47f86ab10ee) (w 0x12a4459425390ee 0xb76144884c855f 0x306c170c8310882 0x306c06b84a90522)) (q (w 0x13c1b142eb84a6 0xbb62198a1f074e 0x6940e3850f05d5 0x347a0d2c5330092) (w 0x24fa0d2c1a50a1e 0x25742408a4900ca 0x208c0c481a501b2 0x14cc024880d0dca)))) (q (q (q (w 0x71e372825280cb 0x5f46c9820d1925 0x1bf40278ae50056 0xf041f68463123e) (w 0x274a129c76b0e62 0xac5ec817d04e2 0xf04057804f15ca 0x94e20882530912)) (q (w 0x94c11c80d901dd 0x1d243ac82ed06fe 0x254355811109b6 0x10cc29e8b7b1892) (w 0x155c2df40ef8822 0x175408e85750ae2 0x2adc319817d0696 0x8e61ce821700a2))) (q (q (w 0xb42ac80ef038d 0x14cc0248065034a 0x1e6c12540ef8a1e 0x7dc67783770ed6) (w 0x34c275825f1056 0x312429e84d501b2 0x71e230865510e6 0x92c0fb81c51055)) (q (w 0x109c3b5876f0f36 0x312423081c7085a 0x2bc0e941c590e6 0x56c02783c11056) (w 0x14f41d684db09d6 0xaa20e3c8731892 0x50c267884704e2 0xd2c0e383a302f2))))) (q (q (q (q (w 0x155c4fa856d023a 0x244c24488710b36 0x21dc0e28d47090e 0x1a0435588770be2) (w 0x69401685330092 0x1d62032c0ef00ca 0x2de403241a58dda 0x3bc29980490d26)) (q (w 0x1b9441140658a1e 0x1b9415740ef901a 0x14cc024809512b6 0xa4417041c580ca) (w 0x19411581c50952 0x14cc663804880cb 0x1960e2862300ca 0xdf432881330919))) (q (q (w 0xa140e141c59226 0x1d5440581c5103a 0x1cc40358c490d02 0x109c3758b7b0ed6) (w 0x15042a184db084a 0xb429980490d26 0x24ac62480650636 0x1502016ca370a1e)) (q (w 0x1aa0e1c50909b6 0x204c28788af1a3e 0x12a40328c49005a 0xa5c016c065020e) (w 0x1ae06c85ba80cb 0x71e60d84330a7a 0x1c8a0e9c09f1305 0x4a467487f31646)))) (q (q (q (w 0x27c5418975134a 0x2c1c58b876b015e 0x347c589824116f6 0x21546e688e88253) (w 0x121c01f80b483ef 0x195412289270e22 0x34c26d825f0e9a 0x312408880fd01b2)) (q (w 0x21cc10d8896816b 0xf043a18191032a 0x347c11e80af0de6 0x37042a18435084e) (w 0x6462a084db0482 0x27c0e98a9d1349 0x2ea439e41918322 0x6c417886f91a56))) (q (q (w 0xc9c30e802703b2 0x9044d2825d0656 0x92e0b6893e8457 0x380a129c38b12b5) (w 0x2dec11e81d31be6 0xaa418482411b82 0xb443788710b4e 0x78460741d39bfe)) (q (w 0x26c417d82c90db6 0x74c5bd8b7f1472 0x5b41208dff1b82 0x8f40328c49005a) (w 0xb86125802c83a7 0x351c0ac87970c29 0x247c05981e11226 0xbec4e185390db6)))))) (q (q (q (q (q (w 0xb40b681d305c2 0x19404a82530c46 0x5b44ae41d38c46 0x3d40e281f684a7) (w 0x2c1c5b8876b0e5a 0x2dfc5bd862302da 0x1dba07acd1f1626 0x1934230872d0faa)) (q (w 0x7de5bd8913038a 0x94c624810701e9 0xb86149882881eb 0xb846e682931075) (w 0x5b46248d1f03ee 0x1aac07a8253020e 0x83a07ac1d3005a 0xb2c44b832703b2))) (q (q (w 0x31244ad8b7f160e 0x150c5898b7b0c46 0x5b44c441f79a3e 0x3d404a81f704a7) (w 0x74e016806503a6 0x74c0fbc10712b5 0x3d6032809501ea 0x6440e9c2931081)) (q (w 0x3124016816d1836 0x35a0c8c0f500ca 0x8aa170c19100ca 0x5b41208dc10596) (w 0x8f42a08c49005a 0x20c2115c2e10322 0x2872170c4a90526 0x1b63b5806d096a)))) (q (q (q (w 0x8ac170c2e10059 0xa2c42e41918322 0x64407a802d1836 0x12a4145884c8457) (w 0xb40c8822b05d7 0x21dc0e3824a8323 0x3d4032802d020e 0x41c4ae40f58322)) (q (w 0x3d4125c16d0457 0x7da07ac191005a 0x3d40c88065012a 0x6463728c7681eb) (w 0x27c65f830919d1 0x2bc0c8882b1c06 0xa4c5bd876b0782 0x347c62485b30be2))) (q (q (w 0x13542a18427084a 0x21da176c54109b6 0x1a04176835f852e 0xbb607a802d1836) (w 0xd9e165809f1349 0x297c10f80630c41 0x1eac11a83af0c8a 0xf0405783670f8a)) (q (w 0x17c4149888716f6 0x312429986930b66 0xd9c0e9421f8636 0x87c47f83c1015e) (w 0x135426d839f05da 0x306c2128427086a 0xb42a185411a3e 0x324a0e9c0f51892))))) (q (q (q (q (w 0x380c36d8d1705aa 0x10b421386450c06 0x8d4035853d084a 0x19443987af1056) (w 0xb42d985f10526 0x41408380f51892 0x71c49f421f83a6 0x41c10f806510ee)) (q (w 0x74e016816d03a6 0x87e5b9888310e1 0x352c10d897903c5 0xb2c44b832703b2) (w 0x1e540e2821f04a6 0xf043a587330e8a 0x136c0c8888716f6 0x1094213843509aa))) (q (q (w 0x1aac2a185411a3e 0x17c42d98c4902da 0xb412586230526 0x23e20f1c1d301ea) (w 0xf0439981c51106 0x109c26d885d11fe 0x150c2a08d1f1836 0x2d20e2cc4902da)) (q (w 0x121c1bb8d0f0b8e 0x444624825f0caa 0x14f426d80d901a6 0xa0c41540b58866) (w 0xd7c05a8065108e 0x1aac0f181c5020e 0x74c07a8559005a 0x17c40c8895a80cb)))) (q (q (q (w 0x4a441840b58b66 0xa441578c490d56 0x150c21280b501ae 0xb4032809501ea) (w 0x188c1c540b58952 0x2c5c1b380ae81af 0x2d406b82af05c2 0x19462484a9115e)) (q (w 0x2bc14b81f6815f 0xbac032802d012a 0x10a016c02d00ca 0x171c6d540438156) (w 0x8c1b140658b8a 0x1cd2057c3ab074e 0x118c38c40b585e2 0x8c02987030de2))) (q (q (w 0xdf41ca83a70756 0x58403640d79892 0xb6287802c81eb 0x15a2088c3750b11) (w 0x15b2094c0210046 0x129c00d41618ce2 0x2d6a0c8c02d1b9e 0x206442988a906fa)) (q (w 0x644253802d11ba 0x373c251801a8323 0x214a00dc191005a 0xb446e8819091e) (w 0x6e0c8801b0946 0x38141ab851b0775 0x2aa446f88891152 0x27940928b6907c2))))))) (q (q (q (q (q (q (w 0xe74165818c8323 0x2aa45b483e10322 0x254355812513ca 0x88a0c8c02d0c46) (w 0x25c20e2ca690a3e 0x74e48986cb08c6 0x7ac02f80830f61 0x1f4c17786d301ee)) (q (w 0x2a6432241e38a0e 0x78c19281fd02e6 0x13c02887b703a6 0x357c1d383a9084a) (w 0x7141be834b06da 0x17c434081611152 0x586016819111b6 0xc540d682b101e5))) (q (q (w 0x20403f81cf00c2 0x74c3db8507039f 0x357c1d4804f00a2 0x1f4c1be87f904d2) (w 0x974091897083c7 0x1954328846316ca 0x14ba0f5c9130d96 0x1d6c21f83630426)) (q (w 0xf643a5876f0ef2 0x73c3db41f78756 0x18ec0f181f700a2 0x188c04a81610c7a) (w 0x6443fc88df1112 0x146c28387d306fa 0x71415d81eb0a2a 0xb413488a91b9e)))) (q (q (q (w 0x6b402c8d32839f 0x20403f806100c6 0x1663fc80510f6e 0x162040c1f70751) (w 0x2040b0863d0c76 0x2540f5851b0a2a 0x64446f88890c46 0x22a40e287d306fa)) (q (w 0x1a8c165802d1b9e 0x1a040e786c90d4a 0x64446d85f104d2 0x1246e788371032) (w 0x8bc18a4059805a 0x1124031807f01ee 0x145404080510f6e 0xffc16581eb0a0e))) (q (q (w 0x188c04a80591be2 0x1fe446f888904d2 0x1f4c1be88190322 0x373c41b88a9038a) (w 0x254a02cc02d0092 0x25402c8081873a 0x287202cc285005a 0x16446e41618df2)) (q (w 0x6e253801b005a 0x206441b8a8d1bd9 0x16601688a910da 0x181402c8a911bad) (w 0xb4454837d1032 0x39c07586ca80b3 0x162075c32b064a 0x237402488e315d2))))) (q (q (q (q (w 0x129c349801b005a 0xa5c436401b8952 0x129c00d8059805a 0x1b3424186568323) (w 0x73e2a98ced149a 0x73a0f1cb0f1559 0x73e55f81e304de 0xb404a82fb12a6)) (q (w 0x7de145885283d7 0x64401688db03d6 0x10c60241eb8036 0xbc403987390df2) (w 0x7ae25381ea843f 0x181436b864b19d5 0xb417d81f68447 0x275c16582aa846b))) (q (q (w 0x15640b68241072a 0x6c01681f7046a 0x129c0c88c4903d6 0x64414988368323) (w 0x6e253802d0036 0x844164835b152d 0xb425388dc8323 0x95c06541eb8036)) (q (w 0x12437281eb0d26 0x21b4016808b005a 0x7aa02cc059005a 0x21f2045c02d02ba) (w 0x254c40c88db069e 0x188c34080950d56 0xc6c34980490dd6 0x32e01680590116)))) (q (q (q (w 0x32c42982850115 0xafc19340cb805a 0xa4c06541f785ea 0xbf419240cb8116) (w 0x32e25380ca846b 0x1da0b2c16504fd 0x30b2125c9d100c2 0x1a9441f81ad02c6)) (q (w 0x84c3db824b0d92 0x20643fc868103fa 0x514027816082c7 0x5dc0be832502c3) (w 0xd2c0fd8d5f02c6 0x15b43e989d7023a 0x268417d87e50ade 0x155c340859b0be2))) (q (q (w 0x237c44481eb0196 0x9a401688190116 0xc6c02486930dd6 0x375c01688a900b2) (w 0x5f20b1c02d0116 0x586621817702c2 0x7f41098d690c89 0x275c1a58d5f02c2)) (q (w 0x27d417d856d023a 0x22242ab859b0c2e 0x37c435d86eb11be 0x1a4c3408dd702c6) (w 0x22c02481eb0196 0x22a440c80590636 0xa4c045402d805a 0xb625484a7005a)))))) (q (q (q (q (q (w 0x21e2024c4ab1169 0x21da02cc6dd0dca 0x2eb41f6408b87da 0x16445a88fb1216) (w 0x21c404588668197 0x32c36f86e10a1e 0xcf456d408b80b2 0xb44a140cb9a7a)) (q (w 0x5841f6890a82c3 0x23ec42188790a1e 0x22c02484ab11ca 0x195412e4049805a) (w 0x4941658b3b0117 0x23c441288fb1086 0x12ac01688e5116a 0x143c1f640498092))) (q (q (w 0x126253804882c3 0x337a0b1c4ab1049 0x23941488879138e 0x12ac016804902c6) (w 0xa440b488788093 0x23ea0b4c02d1216 0x126024802d0956 0x1220f5c2f512f9)) (q (w 0x250c4214049894e 0x90409a41fb805a 0x4941bf8d928497 0x1cb404589b70746) (w 0x143c092854316e2 0xb4481889d0596 0x210c092824b0af2 0x41c01688b511e2)))) (q (q (q (w 0x209402481fb10f2 0x143c3f14049805a 0xb44028903113a 0x2094148887919be) (w 0xb445a8049005a 0x6240ad85428093 0x494045c50f0866 0x23c40b4802d1086)) (q (w 0x12401688251216 0x12601688b511ca 0x23920adc2910dd5 0x210c092890b0116) (w 0x20940ad802d11e2 0x22e024802d116a 0x365c3f78a1d064d 0x109c2168b070ed6))) (q (q (w 0x22740a08107081e 0x56e08388251206 0x22d20b4c2fb19bd 0x22c02c802d02b6) (w 0x12ac01688e50092 0x15c2b0817c8093 0x22e219821515ca 0x1220adc2fb1015)) (q (w 0x129c02441fb894a 0x1cd415e825c8093 0x564691872b025a 0x275c13a80b30876) (w 0x2932125c24113c2 0x192129c50f05f6 0x30e2032c8ff0866 0x125446f426f824a))))) (q (q (q (q (w 0x21cc24b88c1093a 0x21641428289107a 0x17242e385848507 0xac630b8ac8855f) (w 0x11d2141c28311a1 0x840bb42e19372 0xbb61698c4e85d7 0x278418ac1451815)) (q (w 0x13843b7434f8d3a 0xab21adcc490de6 0x100c6ab40bd817a 0x8bc0d6435f980e) (w 0x18c0788cbb0566 0xace2228daf17e2 0x16442c7804702cd 0x21a4016886a808f))) (q (q (w 0xdc6144884e86cf 0x253c0ae88bf151a 0x22e42998953052e 0x25fc2538833093a) (w 0x129c35184f710d2 0x15c149894e8717 0x5745c286c10baa 0x1a8c3558223117e)) (q (w 0x22e4299895309ee 0xe3e2538425093a 0x2e1436281031715 0x1ecc0e788bf02ba) (w 0x23143a38c53117a 0x1aac2a782fb071e 0x22e41c5853312a6 0x1a8c27b84a7093a)))) (q (q (q (w 0x5740e288be839f 0xaec65a438f8d06 0x14cc17f838f0d8a 0x74464880f2871f) (w 0x74635186c11946 0x2314321828b0b79 0x22f406181a7035a 0x74432f867f09a6)) (q (w 0x74645f87f10d46 0x30c0d38dd90359 0x197c33f84d3117a 0x18840e886c50cb6) (w 0x22fc3f886a3079a 0x18402887b28187 0xc5c14580f7129e 0x22fc1be83ab0186))) (q (q (w 0x153c212828502ba 0x73c427838f0f9e 0x12bc4a988b90716 0x14cc35184a7093a) (w 0x612061c69309ee 0x46c33b41858206 0xba432d41cf8232 0x20d2174c5f903a3)) (q (w 0x1e1a18bc833012a 0x1fd41c5c02d012a 0xe3e00b800d0026 0x1fc21cfc4a7118d) (w 0xd4c5b643af812a 0xdd43018aae8777 0x51c59c817a881f 0x106616a8130828f))))))))) (q (q (q (q (q (q (q (q (w 0x11065e180951915 0xaec221c0a31349 0x131632c893a8893 0x134e288860b0db5) (w 0x2a27cc2d70c0d 0x2fbc244400b8b4e 0x1a439c84bb0226 0x29ec585860b03ca)) (q (w 0x177c34c84c3122e 0x70424182748977 0x354c089873d048e 0x324c3b7876b0d6e) (w 0x1a6425d851b0972 0x2d2225dc5df07ca 0x213a102c205040e 0x21aa103c851012a))) (q (q (w 0x14161b384ff8006 0x30a11cc4370471 0x1e4c2f740c38a4a 0x10c457a45098e7e) (w 0x14962ce85728a3f 0x106e20d86031991 0x2cd4359869b00d1 0xb34192452f89da)) (q (w 0x25401688ba8a7f 0x45c08d85948ad7 0x15fe3fa868d0722 0x16ee41a802d062d) (w 0x30e42e4c4970f0d 0xd242c88ae10c96 0x45c347827f05de 0x6dc0bb45cf8232)))) (q (q (q (w 0x1e8a2e8c12116d2 0x45c55945e18c0a 0x167430045ef8236 0x1aac62087fb0cf6) (w 0x200c08d8115033a 0x45c64b8a7c833b 0x94c3fc45f78346 0xa343d042538962)) (q (w 0x17fe009800d002e 0x94c300c4b30fd9 0x181e255878684a7 0x1fd43c482530bfd) (w 0x5c00680130942 0x185c259839684a7 0x1a2c2d185950b22 0x46c08b82530ffa))) (q (q (w 0x94e00988050942 0x1db230ac29d1009 0x17fc17d86151af2 0x4c14a87eb0f12) (w 0x17fe4028017001a 0x46c08b85a917ad 0x82a30ac68b0346 0x1e1c30a81fb0b3a)) (q (w 0x1db40ce8807012a 0x17fc3fe868b053a 0x1fd414a87eb04a6 0x46c08b88050942) (w 0x3400b87890346 0x17c4586419d8026 0xc543258dee8417 0x10ec5708bab010a))))) (q (q (q (q (w 0xbec4d88c7912ea 0x4942e787a10482 0x1fa4009800d002e 0x1a342c886030ffe) (w 0x283a129c1170236 0x26bc3f88c3902e2 0x73c327864b08ca 0x164417d883f15c2)) (q (w 0x45c346859506ea 0xa143d045cf8236 0x94c3ef86830b9e 0xad410587830eda) (w 0x1a342c885950346 0x45c08d838b0f3e 0x4c0068017022a 0x119434081ce84a7))) (q (q (w 0x73c6a787f0839f 0x2b8432782930fd6 0xa2c3d082fb107e 0x1a342c8878504a6) (w 0x34403838b0f3e 0x45c08d8013002e 0x119617d87a084a7 0x5c2e7c2ef04fe)) (q (w 0x17fe009800d0232 0x25a230ac1170d1a 0x46c34685910c06 0x1ff41298615022e) (w 0x45c00980248c2b 0x107c07c40258236 0x141c6478593079a 0x45c4b489170c06)))) (q (q (q (w 0x5c00981a90236 0x18ae00187f08c3b 0xbec6c3861d0f95 0x9434787a10632) (w 0x68c12986150fea 0x343fe87890352 0x1fe2012c0170026 0x18562878253894e)) (q (w 0x201c0018787122e 0x4c00680170716 0x118425c84868c3b 0xd861ef83608c6b) (w 0xbbc17d8d8b0f41 0x45c08c861d0c6f 0x3400b87890ffa 0x172230ec7f50026))) (q (q (w 0x18e60098017001a 0x1e2408b81190b9d 0x3430e87fd0d1a 0xe9a31ec0170026) (w 0x85421986331266 0x166c33f876d1006 0x4c00680170b42 0x2f12320c11b022a)) (q (w 0xc9c19487ef0366 0x341c4ec853b0a6a 0x1dac2d387910eda 0x10cc21385970f32) (w 0x19043c18353074e 0x4c006801715e2 0x14ee40387ff0fd2 0x14ec320c49d0ff1)))))) (q (q (q (q (q (w 0x1dfc291464386ea 0x1a645ed86408a47 0x17bc31c87890c86 0x1e14012861d0ffa) (w 0x18f400b8013001a 0x173e2e789688c3b 0x4c0068119002e 0x18e62c58603022e)) (q (w 0xf543b183d70e95 0x3e401f8423071a 0x68c3d08319124a 0x5c3ff87e90352) (w 0x33e207cc013001a 0x1d8c3b4874b193a 0xc663ff87e9071a 0x8543fd8ab50f31))) (q (q (w 0xec020817b1486 0xa143b687eb0632 0x124423480f90516 0x14443f887c10a76) (w 0x2bc40e7864d0a26 0x45c57186d70db6 0x201c24e87f90902 0x1e143fe858b0c72)) (q (w 0x187430180250b1a 0x4c00680170f12 0x73e08b85fe81f3 0x73c36d850701f1) (w 0x1ff42c587890c06 0x4c006861d004a 0x173c40340f9802e 0x162c07c87f50716)))) (q (q (q (w 0x464012861d0c06 0x3400b8789022e 0x18da012c7fd0026 0x4c0068119002e) (w 0x1e244b480f9822e 0x1ff4009800d002e 0xc6624f879e839f 0x14ee40384238716)) (q (w 0x3400b8603039e 0x17ba0e7c0250026 0x178c4dd458b8722 0xc943588a9f1a96) (w 0x146c28a8c610f06 0xc48b878705a6 0x25a43ff87e9022a 0x201c34c87fd01f2))) (q (q (w 0x3400b80130716 0x73c3fe858b0fea 0x3400b8789004a 0x12a43c340258026) (w 0x5c00980f98006 0x4546ac41cf801a 0x18545e2458b8236 0x33b42f286110c1e)) (q (w 0xf942ea858b0f06 0x1a6449786b10c6a 0xb4c1be87ff0fd2 0xe2c40380030f0e) (w 0x162e00680170026 0x201a2c6c2710d95 0x5c009838b1352 0x1b4c0e945cf801a))))) (q (q (q (q (w 0x5cc02780eb064a 0x1e642d9876d029a 0xe41d3858b0c4a 0x17542ba834b0752) (w 0x46c08a82d30b9e 0xc3c387fb0d0a 0xe2c403802506fa 0x6740e787850f12)) (q (w 0x3ae00b8013001a 0x121c0b9c53504a5 0x160c32586510d66 0x17542ba834b074e) (w 0x46c08a82d30b9e 0xc3c387fb0d0a 0x5c009838b100e 0x1dda0e9c37d001a))) (q (q (w 0x121c02886350a6a 0x192c328876d0d66 0x3ac3cc85870b66 0xf741af81d30c4a) (w 0x15d41a583a70752 0x1fec34285cf0baa 0x1ffc3f4811b022a 0xc3c382d306fa)) (q (w 0x1e142c5838b100e 0x1e240ce8025039e 0x3ae009800d002e 0x1e1c16981730d65) (w 0x4c1c588070006 0x2f120b9c00d002e 0x1ac40b986350bca 0x1fa41af86990d66)))) (q (q (q (w 0x2ffc169837d0ffe 0x33b455f81e10aa6 0x5c009838b100e 0x368439e4173801a) (w 0x2642b0812b0df2 0x1afc1d3802313aa 0xe42de82930fd6 0x1a4c2ac81730756)) (q (w 0x1ffc1be858b0af2 0x2afc0f087e905a6 0x73c3c280eb19da 0x1e241c58807004a) (w 0x674009800d002e 0x122c23186f08257 0x4ac67a8d250e56 0xe414987eb0d7e))) (q (q (w 0x5cc1d583a70046 0x2afc2de81e102da 0x3ac2ac855319da 0x1e141be82d30b16) (w 0x1fa41c58807039e 0x3400b87890ffe 0x942bc86930026 0x17243cf4023833a)) (q (w 0x4c00b800d01d7 0x127462787f88257 0x4c00687a10f12 0x46413382bb002e) (w 0x1f7c011879f022a 0x46600b8013001a 0x1cc2dc808704e5 0x1dbc3b5892d0de6))))))) (q (q (q (q (q (q (w 0x1fa44df8bff0702 0x21e55e85530ffe 0x1744043849f0fd9 0x1db40a68aa5179e) (w 0x201c3c185530526 0x1e8408c86830d0e 0x3400b87890f3e 0x1f7c011812b0026)) (q (w 0x1f7c142819d004a 0x46623483d4810f 0x4c00b800d0631 0x19fc2f8857482e7) (w 0x16fc0e7c11b022a 0x148a0e9c11b10ea 0x28c4cd45618c1e 0x74c1a5858b8596))) (q (q (w 0xda43fd8a6b100e 0xa2c3b681730f0a 0x1e2401285790d26 0x11b4009800d002e) (w 0x1db20b9c2570256 0x1e843c4802511ee 0x5c009800d02e6 0x27405288b083a7)) (q (w 0x346d345bd8482 0x26c22e7c0170026 0x1fa418e86f902aa 0x2e2413b45d18ffe) (w 0x1c84379813102aa 0x17fe3ff87e90e72 0x16f42ff86a101c5 0x310c19381550362)))) (q (q (q (w 0x1fa417d8c791362 0x17444ea81d302da 0x300c2e7809d014a 0x4ac3c480250482) (w 0x8c04381730f42 0x5c009800d033a 0xd604e80348047 0x21e0aa83810b11)) (q (w 0x274071c45f08e9 0x14b406280f28257 0xbbc0d48017079a 0xb541a6897c818b) (w 0x127c4d2847b0f0a 0xc0c18480a309ce 0x5c06283d5096e 0x1ffc3f48013001a))) (q (q (w 0x11742e1897c818b 0x27dc3ff87e90ca2 0x269413082a30372 0x3141eb80a30482) (w 0x4c00b800d0f3e 0x1e7c24e87f90f82 0x3160068013002e 0x5ce6bc82970fb5)) (q (w 0x26d2062c023018a 0x6a608d81150b62 0x17220e9c10517cd 0x3400b879f018a) (w 0x2642ff40c58026 0x26944ea8cab166a 0x90454182d909da 0x1fe43c28abf02a6))))) (q (q (q (q (w 0x5c4af84a70952 0x6c4038013001a 0x170c1a741538af2 0x1acc695873d0c96) (w 0x1ffc2768cab166a 0x26404f86f90482 0x94c3f482d9134a 0x6c1ca8153100e)) (q (w 0x12ac402401b8af2 0x1e1200dc0c50036 0x12c43fc84b30fba 0x201c009800d002e) (w 0x31400d87f1012a 0x6c3f88003100a 0x12843cf401b818a 0x6e185801a818b))) (q (q (w 0x5ca0a9c30b1af1 0xe6200dc0230036 0xa243d041738826 0x4c00680170036) (w 0x6e0118bbb0046 0x3400b84c30a75 0x6c288860f0026 0x3400b8601113e)) (q (w 0x1f52129c7ed0026 0x94c1bc85830c96 0x3464129c01b0c1e 0x146c2618806869f) (w 0x4c00680170716 0xf5624e879e8733 0xd3c44f860f0732 0x3400b82530ff2)))) (q (q (q (w 0x25f200dc01b0026 0xc6c01142539b22 0xe4c08c8bf4869f 0x4c00680170b32) (w 0x1f9a08cc11b022e 0x5c3d0834f0512 0xeba1ccc013001a 0x6c3d141fb83f6)) (q (w 0x7ea209c5f7075f 0xe2c40282990bee 0x7ee009800d002e 0x1ff40fd8a61100d) (w 0x10cc1ce86230036 0x34075834f0fce 0x15d2075c013002e 0x7ee2fd83751382))) (q (q (w 0x3ae219825501d5 0x1e7a14cc4ed13e1 0x3ac28784b7892e 0x14ee0098017001a) (w 0x18b418183090461 0x3406245cf8dae 0x3ac2878013002e 0x33dc00f8d34818b)) (q (w 0x1fa44ec8c3d08be 0x3ac6c88b050ffe 0xd4c1d68a290076 0x4c00680170f06) (w 0x1746219853b0fe2 0x1dbc3b2801b0719 0xeb401d85d109c6 0xc5828a291b22)))))) (q (q (q (q (q (w 0x1e0c1a980c5113e 0x1fa4009800d002e 0x1fc407584330ffe 0x7ec08c40c58a76) (w 0x1ff434681198b32 0x144468786030c0a 0x201c04a867f0f3e 0x5c25c84e309ca)) (q (w 0x45c08a8013001a 0x3ac21987e90236 0x3142ac853b0fe2 0x45c08a811883f7) (w 0x180c2f0867f0236 0x156421987e91a1e 0x5c006879f018a 0x2fa208cc8070026))) (q (q (w 0x117c00f86f10036 0xe9c239847b0076 0xc3f48119069a 0x14ec3f8843303f6) (w 0x466075850b0a22 0x1e7c08c868d075d 0x4c00b800d0006 0x1a208cc53b0fe2)) (q (w 0x14444f883030612 0x1a343d18d530a16 0x1fa4009800d002e 0x1346a483a68ba3) (w 0x7043b6837508be 0x1a42c885a10b32 0x1adc3fe81130c06 0x1dbc6498d530dae)))) (q (q (q (w 0x27c434c85df0bba 0x45c009800d002e 0x15643ff87e90236 0xd342ee891c8bc3) (w 0x17fe28880ea8bef 0x17442ff850b0bc1 0x227c001879f0232 0x10cc009800d002e)) (q (w 0x14ec3f880eb0732 0x188c20981fb018a 0x314009800d002e 0x3400b84128233) (w 0xc44f41fb8026 0x3400b862303f6 0x31429d87f10026 0x15d432f849083f7))) (q (q (w 0x13942e889f10baa 0x314283811b022a 0xeb41a581fb0f3e 0x14ec3f883ab06ea) (w 0x5c00681190732 0x104e07584330026 0x343c30185ef075d 0xdd420384130a16)) (q (w 0x1fa41d683ab069a 0x14ec3f880eb0866 0x1e7c08c80c50ab2 0x4c00b800d03f6) (w 0x16a43458bd6818b 0x46c08b801b0ffa 0x108c3f640eb8346 0x5c006889f018a))))) (q (q (q (q (w 0x18ac2bf41178026 0x1ff408a859f18c2 0x3143f687fb0036 0x4c00b800d113e) (w 0x4642eb82988233 0x1fb40758117100e 0x3464062c623018a 0x4c00683ae81d7)) (q (w 0x2eec3f34117802e 0x27c208cc257069e 0x281c62141a38baa 0xe620fdc69905f6) (w 0x2a7c35986b10976 0x201c34c87ff0fd2 0x34075889f0716 0x1fac16c8013002e))) (q (q (w 0x227c1c588070232 0x4c00b800d01d6 0x1e7c062864081d7 0x4c00b800d01d6) (w 0xd1c1a28490818b 0x34ca08cc0c501d7 0xf2c1e8849d020e 0x119214cc0c5078a)) (q (w 0x306c3c2434f8d22 0xebe27785f68733 0x127424f83991a65 0xf441e583c50532) (w 0x104e2838399818a 0x1e1c24e8b291a65 0x101c24b821112fa 0x130460185830652)))) (q (q (q (w 0x248c5d5864f0c96 0xa6419c87810c0a 0x3141e883cb078a 0x1a343d087a30732) (w 0x31420980eb0d22 0xd3c20984908533 0x3141a383450532 0x1e1c52d87848533)) (q (w 0x127424b849f1a66 0x3141e283d10796 0x30745d0434f8a0e 0x10cc53d853d0c96) (w 0x15d40c385be8733 0x14442e78b9b0ada 0x1cfc1cc86d10a16 0x34bc31685d5036e))) (q (q (w 0x10cc18183090c0a 0x1e1c3c287a10f46 0x1964348868d1a66 0x12742508497093e) (w 0xd24311834f0922 0xd141a183390f02 0xf141e883cb068e 0x7d430f4187818a)) (q (w 0x1ea1a7c5950b1e 0x141c075405b80b6 0x1e8c346811881d7 0x245c2838d530733) (w 0xe62209c1870f16 0x1b6436b85070c0a 0xa3c3b64399830e 0x1a3413987a3029a)))))))) (q (q (q (q (w 0x141c14081190f42 0x193c0c382991642 0xf441e583c50732 0x14e43d04119818a) (w 0x166433b8143049a 0x1b6c3d186030d1a 0xe6434b8119130e 0x61c1a383450692)) (q (w 0x46606284130d06 0x269423a81b91af5 0x1e0458f85bd12ea 0x19345d584810672) (w 0x27840aa86090d3e 0x160c20381190fd6 0x1a443d086d70c96 0x1a343d18605130e))) (q (q (w 0xa3e24b8787030e 0xa3c1ccc49d1a65 0x3141e283d10796 0xa641448b20851f) (w 0x3141e883c50796 0x1b6c56587a28533 0x50c2488507130e 0x1fac14c87a113c2)) (q (w 0xd1c1a283490232 0x4661478187018a 0x227a0c3c4e50a79 0x4645e184b301f2) (w 0x3141e883c50796 0xf141e583d11b46 0xc3c340f9818a 0x95c4a88606851f)))) (q (q (w 0xf141e581191786 0x2e6a14cc0c507a2 0x104e2ea85d71856 0xd0c220878b1aaa) (w 0xf2c08c84ab0f0e 0x289406283d1078a 0x2fdc2ce878306a6 0xd0c1a4868b0826)) (w 0x1e2c07c8299068a 0xf141e881190882 0x12ac3c380c50796 0x413850e)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,8120885333),(3,1805979735667294212),(5,626473529050466815860102471842),(7,119860593524869),(8,122059683520647),(10,119860593524871),(12,119860593524883),(13,1335399),(17,1573027),(18,105564056002662),(22,139102516093015),(23,604186074244249544311061151885),(26,14647097636781151133702),(33,14647106643980540108804),(35,609138438975003871658447847592),(36,9335079439123485098071),(42,981897982156111924),(43,508966136890007593),(44,1157564208629350464),(45,62871669684270892730925188),(46,441397847418920998),(50,131948576776265),(51,609136323133382041685091147919),(52,309519165997544756919495245870),(53,51130982113313),(54,2292174755704676234238833056997408),(56,495452587550908438),(57,14905446628856175190060),(58,360328107061862407),(60,4169419077551936315397),(64,13489668180),(67,495452588758982663),(69,34155881083305463906639880),(72,119989355976491107170377732),(73,100067639189659),(74,16979255381),(84,62871780441304227248357521),(87,97926681115946059326627910),(90,118780872779649556926545964),(93,35738154827793),(94,4501284810151336230943),(95,77380144655278989490208930),(96,123157584019520),(97,77380587521267887567216724),(98,1335409),(101,262473816140654823666065154054),(103,981897982156013608),(107,31133049948873632766033936),(110,67074571862063),(113,50583239294995),(117,74356870735914802328141919),(118,262474119626695511910847709250),(119,9482765956958927716392),(122,2292174757820739149429402396712992),(124,657599221734449224),(132,436884902143926289),(133,138550612820032),(134,1182075622925584638699248678375628351238979588),(135,9445818464106941382765),(136,109408789782566),(137,218259904036963),(139,1884323),(140,968354193227153521),(148,59380405968901),(149,50583239565331),(151,10773132750418941878276),(152,10773348923201055662084),(153,88859848212345678522023959),(154,35737685082148),(155,9335097462319832473769),(159,810742502202318980),(160,35737148137504),(163,549464995813982215),(169,463901001746030623),(171,262460819745340580137078677510),(172,10847144907794660253702),(173,819747495520755752),(174,1139537711398125655),(176,508963389251969097),(177,117109263630376),(178,9076838520244908998791),(179,819750800968704134),(180,1116992221443792959),(181,279808000370424893023302664236),(185,1035942826683719814),(191,67627347927078),(192,633901773564567401644704571412),(193,53330676514864),(194,35737685008401),(195,563003286044188752),(196,508960090381541449),(198,250089278182088114108220383238),(200,4169428067157662908461),(203,131948576514089),(204,1806001728584532012),(206,12886237304),(208,51131653275669),(209,15905824860),(210,1463706163987136516),(211,508963389520404553),(212,1085493418573504675),(213,463922444504735782),(214,102266259734690),(221,125351506911305),(224,563003834994483255),(225,53332421566496),(226,463918595274448927),(227,4169401061504159506485),(228,626471413245770012427306827944),(230,41875631369449486008200261808541991044),(231,1139543212245418147),(232,9445872506202152771757),(233,53332622778385),(239,30239925592079),(241,3800421132488084480022),(245,2150158270771006118245676999884844),(246,508967237945114662),(247,131957436039345),(251,4362559520),(253,563012080190849079),(256,563000534983155748),(258,17614096561584327188257083269163917359),(259,1139528367697477686),(261,1139543212379906212),(263,1248986025796747394734326425294449235749904430),(270,277330607695589446404865884176),(271,1182079706313987707294388824990926874981056516),(273,508963388580765758),(275,8892168410377017901201),(277,53329938153505),(278,5192923329948073403046525343899816),(280,279807395833728110513388732462),(282,35738154827823),(284,5030641768988784073043443253059601),(285,110621214004751794283593791),(286,51682885427219),(293,144296673280162957671179105701973771796520),(297,17614197995914661580137761797780652076),(298,53332622876752),(309,1040457421158785193),(310,6308732987),(311,3726683702386955296809),(317,9003096605238333579460),(318,153825244147664717502069400768077677871108),(321,7181353014),(327,7822077086474584399959),(332,75262310753553959351255153),(335,8032114009534794968867087099314217),(340,8560329635047307460663),(341,16616688747296235092697038377055305734),(343,7181492262),(344,74357830281905344760897734),(345,72846082666527504676937873),(346,131957435981998),(347,9076897086833086128283),(348,75565944255605904046964895),(366,109964115378230),(367,19647332235249081842475045),(368,414377898989232148),(370,68725987008577),(372,9445872508950931841197),(373,216195324652363781),(374,68725986828343),(377,562985691508899871),(386,6308716575),(390,954878033323925636),(394,2150098843603716459575852614696964),(395,1139528367697461300),(396,905303798443966550),(398,14905446628856040955950),(399,3579091739246523310141),(412,80273342496835),(413,123314603001751481291939888),(414,32038969464754120205443078),(416,391858252457369607),(417,887298196832829572),(418,896305396087570564),(419,950348591616016516),(420,124804368744580),(423,74357793388417197140459718),(429,309517049787010576661472133124),(430,56631627382820),(431,463918595811434566),(432,51132458672198),(433,11953940565911115702276),(434,633901773564567404400195633314),(435,9335016377178527531072),(436,3800484189480675614761),(439,954875284611965060),(440,116561185243190),(441,1026937276696404100),(450,4169428079253633032233),(451,463918595878346759),(452,12027664488512367419398),(453,9334710100518767632471),(454,12027736550504854511622),(455,139102583545977),(458,56630687752199),(459,963883583378350214),(460,981902930092851296),(461,25994340227052891329839108),(463,136354542321748),(464,633901773933556344464017268898),(471,563012081533165641),(472,3394583752918373408805),(473,2150098845719558045365482201071620),(474,212945636062480596847296561156),(477,486445391383535689),(478,88859848225856477404135430),(480,15053020595190753755202),(482,923326993851793540),(484,51131653275696),(485,932334193106534532),(487,262463237818372264576912883718),(488,986377388634980484),(489,103910358917182),(490,1013390189500858454),(493,46733606707253),(497,4612109407376003186714),(499,4169419074803425943564),(500,75566055071195379099197599),(502,508963389050642505),(507,563003285440045109),(517,4058707082415199346758),(519,41211057936376537495746527605822447687),(520,62128246087753),(521,75264155482004525834862705),(524,88255274455431388676268036),(525,75264192600716634483335255),(526,9076843046385531273315),(528,633901773564598942793538855088),(540,508963386433019926),(541,454899300049502253),(542,68723436593188),(544,9335034403677772824780),(545,46733271162933),(548,103909553528885),(565,328789163828887559),(583,463918594737496105),(586,53332018733109),(589,508966136688746544),(602,508942495712141344),(603,959346993972412502),(606,722987208006830026910370938884),(607,52232909922324),(609,8389509214),(610,1153060609405583580),(614,67707741960663479440629905),(615,8560329682331609342039),(617,62128917176382),(636,562979093835259945),(639,963875881494421568),(641,138553499295956),(642,1139528366354800704),(644,307042076882518952194490089516),(651,10847144917140509089798),(654,10847144930335655264275),(655,508967237811183693),(657,2150173131189928875084353894891550),(658,75264635322576059558822052),(663,309519165997576282116886855726),(668,51681207705638),(671,562985691710398512),(675,17613995112394178188941906138840055814),(676,9003056068993060733037),(677,1071983720276877513),(682,906208985126926689974234890300),(685,1153060608063275196),(688,18445188631978360631351094354817597470),(693,1139533859148005463),(696,1062977070777794724),(699,144296340263207871467024375518977994047492),(702,4501505510174120886311),(703,1044962120633180246),(709,46733808115765),(710,31133308234815862628343847),(713,1071984270166769830),(715,55531042119757),(725,103908211408944),(727,633901773859782885566607753384),(730,30239120154646),(731,508942496182009897),(732,454910297112125460),(733,1139528365549494324),(734,1744497695670285838739836405719046),(737,56631426015279),(740,968354193227153492),(742,9335115478367811158180),(745,5192886172401683367290121199845428),(755,13429788193594314358860),(756,13429788193594314358828),(757,13429734148748914294828),(758,13429788193594314162220),(762,73753367372096930460377261),(771,1121476580557750356),(772,508963389318815791),(783,131957436039342),(784,131407076245678),(799,423386199232012295),(813,1153060608667254972),(830,1121531005711491109),(842,88255311515560969450618884),(851,74357940935341591244529842),(852,138555311210682),(858,68726725247036),(859,67077793103919),(867,463909248217432086),(869,463922444504735766),(886,1751936540138848260),(887,53332153114677),(888,1769950938648330244),(889,1787965337157812228),(890,76473745654667421699965096),(891,1751958533056086060),(892,1823994134176776196),(893,62128715710511),(894,1842008532686258180),(895,486444291267928132),(896,9335137992517053178015),(899,50583374045252),(901,3186967),(903,3252503),(905,139104663568468),(906,3350807),(909,144296673199048180279921125094338419023878),(911,3219749),(912,3252517),(913,62129655119919),(916,9335137994716411928752),(921,3350823),(922,1769972931565568044),(923,68726725025851),(924,1783483730447679532),(925,490934695480574020),(926,1819512527466643500),(927,1842030525603495980),(932,14352044320389790793794),(933,14499618272979467206722),(934,14794766178158820032578),(939,67627549253702),(941,3252549),(942,3318085),(944,1139536611148849264),(946,3252551),(947,3318087),(949,14942340130748496445506),(950,756685010740740136),(951,14610298737421724516418),(952,224307217989731),(953,9445872508951535780027),(954,222108194734179),(955,2271892347914856037619194541916176),(957,3318097),(960,80273342496875),(961,1026900988382969956),(962,900800198816596040),(963,954843394345042004),(964,864771401797632064),(965,1134987379439861884),(972,1080944183911415920),(975,963850593599782998),(976,819735405523927094),(977,1035908187637710950),(984,1008886589873487968),(989,62129319952422),(990,1080943079768596521),(997,711649014467035166),(998,262472607989688540922607214633),(1002,67077122302031),(1006,4612122915425703501879),(1008,463922444504834121),(1010,9335097462319832539309),(1013,810728206269186100),(1015,35737282355232),(1017,307042076661112988414421516332),(1019,8781695141208258961583),(1024,454900949786730537),(1040,14905446628855638204448),(1055,1130531065322324030),(1060,1491011),(1061,1117012568181407864),(1069,35738289045525),(1074,463901001410486280),(1093,77380144857964065217847501),(1097,19647332235249081842548777),(1098,35738154696735),(1099,35737685065760),(1101,67077793480751),(1103,1116972980930379896),(1105,4362510367),(1112,1744450652739608897727085804568580),(1121,995357646566121545),(1129,56628540219439),(1147,463906499438485545),(1152,414377899861377029),(1156,67074370428967),(1160,35738154885151),(1161,463922444504809545),(1162,2251609936497483573855380341899308),(1163,8389378110),(1164,68725986746399),(1165,454896551404675113),(1166,563009333223923780),(1167,6308913214),(1168,954842291477422113),(1172,34088551882774),(1173,53331481927712),(1174,32039670540121858879045636),(1175,8389361724),(1176,168798831569560897371252786711065411289129),(1178,8053588008),(1179,8744567407048492089396),(1180,8744711522236567945300),(1183,4295393320),(1184,869299742987010207),(1186,8053850184),(1188,2292164849161604518157858751168516),(1189,46733271146546),(1190,67626274054214),(1193,6443139144),(1194,6443155528),(1195,454910297179234340),(1196,76473561187226685007274180),(1198,4295409704),(1199,463926290647785513),(1202,97311141396511),(1203,277332120402588641210264829996),(1204,8389509182),(1206,67076518060087),(1207,68725785501751),(1208,1992383480595044417540),(1209,262473513614020486333089488900),(1210,30240126828564),(1211,30240126607365),(1213,9445872508951536042172),(1214,262470492037476332793191841836),(1216,10773132750418941878293),(1218,5192923329947298464133601450803345),(1220,3624304680),(1221,56630687973455),(1222,153825243944818340661019213899207897399302),(1223,8053768264),(1225,382836208453361669),(1226,77380587593335931865440464),(1227,6308741171),(1228,9335052421375286984858),(1230,1153060608667254963),(1231,8560329690577946525758),(1232,5838921759),(1233,35738154885152),(1234,32989040254996),(1235,68727664812085),(1236,8389492796),(1237,136903425425460),(1238,512560070679870683213390626860),(1239,35737819299878),(1240,35737819324454),(1241,8265105224756295360654),(1243,53332153090118),(1245,13540387581146570522690),(1246,2271904730338006202848682145497134),(1250,55531914371117),(1251,3800466176181140906025),(1252,35737349390367),(1253,53330676416543),(1255,262469584900308693211339366420),(1256,1139514621721690274),(1258,32989040255012),(1259,47832917008403),(1260,454914145604223049),(1261,53332018855968),(1262,9335097462319832735908),(1263,495452588020785190),(1264,34088551882790),(1265,53330676531248),(1267,8191219159922732425358),(1268,136901412257846),(1269,30225949719762040749342724),(1271,454892702644117542),(1272,8389492828),(1273,76473634987712128990462130),(1274,9003096605238333579428),(1275,53332018872373),(1276,109407917236309),(1278,50583239688243),(1279,8412616123095850721344),(1280,1153027620231053373),(1281,563017031214440493),(1282,68725987065921),(1285,414377898519330836),(1286,8389402677),(1287,454910296508121096),(1289,8412616116498780954676),(1290,36876370028337545041420332),(1291,8412616117598292582454),(1292,563017029805252677),(1293,56630956449865),(1294,1819512527936528430),(1296,508960089106333764),(1297,563009333223923732),(1299,563003285440069692),(1300,454910296977907782),(1301,1085481321462227089),(1302,9335097462319832473764),(1303,53332622876704),(1304,436895898602676292),(1305,1135012667535646775),(1309,30240126844950),(1310,391851654179504150),(1311,8389402684),(1312,47833453846550),(1314,68725651243059),(1315,563000534983155732),(1316,963862685744357416),(1317,68725181423666),(1319,508960088569339945),(1320,292764215905927199),(1321,53332153114689),(1322,6510313503),(1323,563017031214735452),(1324,16710811732),(1325,508960090515742793),(1326,508960090515800137),(1329,1008928926910283980),(1330,633901768398830479986183807017),(1333,8389304373),(1335,9335065932723052249140),(1336,138549807210581),(1337,68725315903541),(1338,9445818439365111021743),(1341,67077793439838),(1343,454910296507842580),(1344,4362469407),(1345,55528894382085),(1346,1643872141999194156),(1347,77380587570812985120686244),(1348,33551491928950896100589612),(1349,8389304380),(1352,495452588557656105),(1353,2150098845719447346883892655210500),(1355,62129655570480),(1359,563017031214735420),(1360,72845455342103417342918672),(1361,563005484463439945),(1362,454917444138770437),(1363,9445872513900143747260),(1365,1080990368634101844),(1366,463918595878494230),(1368,508946894630821896),(1370,8892371100950437871782),(1373,8389304385),(1375,463926292795432998),(1376,9335151509363249086587),(1377,68725181440053),(1378,1139516821281816738),(1379,68725181661237),(1382,9261364533069014925476),(1383,1080990366486618164),(1384,9298185943824139460677),(1386,68723839262751),(1387,508966136420106257),(1388,7382507579),(1389,454896551270432809),(1391,109414628065353),(1392,16040017982),(1394,508960089106317320),(1395,2150190453584585897409895756611588),(1398,954849988058800183),(1400,6510305342),(1401,123314603042287727034376258),(1403,2535563671855448907461402672087084),(1404,508942496047636512),(1405,153825243944835673332837173212984465571846),(1406,62128782958640),(1408,68725181653069),(1409,277331515939669825596911108140),(1410,53332421550148),(1411,6510305312),(1412,53332421550112),(1413,6308716599),(1416,8560329703775375245478),(1417,436900846740561952),(1420,76471790025011701868167220),(1421,463924642386993193),(1422,60479649619999),(1423,60479649538079),(1425,3691388975),(1426,391843407506776071),(1427,7382458423),(1428,508960089911697440),(1429,138553766846531),(1430,16912310332),(1432,8389484636),(1433,68725651243067),(1435,68727060865116),(1436,8187682863),(1438,6308634671),(1440,307042983687519092713074475052),(1442,307042983687532610109160570929),(1445,62129319952475),(1446,2287643990610569142309),(1451,110621214004751793209720878),(1453,463909248888660009),(1454,62129319927895),(1455,247725470584791078),(1456,563000535318634528),(1457,68725651284027),(1458,56631425687559),(1459,42041541452770861791971978035911262340),(1460,59380540940324),(1461,454917440850272261),(1466,72844864969723063644454928),(1471,6308765755),(1472,900818887225442325),(1473,454917444139106381),(1474,134702322122836),(1475,633901773675301922483341738146),(1477,103908211408928),(1480,454899300049428500),(1481,68723839295520),(1482,436892599463755784),(1483,108312969494662),(1484,22542538678277),(1486,12818792542),(1487,26391030702085),(1488,123314344747336099095494722),(1490,92363272142888),(1492,7181475908),(1493,7382483003),(1495,5719867316400044381368080465543180),(1499,2271899778577775274351287710793772),(1500,2271899778577775274351287710793789),(1502,2150187984959095415146879673450502),(1503,68725651497020),(1504,14905446628855839596585),(1505,981902380337037398),(1507,8389255239),(1508,9335151509363249086651),(1510,9445818439365111021713),(1512,116004651442244),(1514,999912929481711761),(1515,74357793388417197140197542),(1518,14942340134597927993410),(1519,14610298741271156064322),(1520,8228216242957416915008),(1522,563003286044188704),(1525,1108007568553951303),(1531,609136625549358428175966994566),(1534,15089670863666976956420),(1536,3911146640623465406505),(1537,463906499438460975),(1538,463901001544548359),(1539,56631426162767),(1542,563017030878896181),(1544,53332622876737),(1545,7674764365755724210308),(1546,563012083211083824),(1547,9445872513900143747292),(1548,130298906689604),(1549,508960090515644448),(1551,138001461469350),(1552,9335065932723455115348),(1553,76473782561666368001245357),(1555,68725315878991),(1556,4169401049959085973511),(1557,1121526065091354820),(1559,9445818464107209556049),(1560,121502545199136),(1561,1121527164602982497),(1563,10810269458237556883522),(1564,454917444139032612),(1565,9445872506202488479932),(1566,454914145604149268),(1567,35737819299862),(1568,4612194980714980483113),(1569,35738154885168),(1570,8389402689),(1571,77380587633871627314798765),(1572,67),(1574,563009333223759925),(1575,53330676514871),(1576,53330676473909),(1577,9335137992517187502225),(1579,1472713363241877508),(1582,7181320242),(1585,292768063391268881),(1586,454916894383292489),(1587,436884901674221599),(1588,508967236401635369),(1590,3800452665382795665449),(1591,563003285574262839),(1592,35737685082132),(1593,68723168157716),(1594,932349588282794129),(1596,35737819324438),(1597,6308945987),(1598,1062977070777794597),(1600,14905446627756126617644),(1601,53330676531260),(1602,9335137996365948010692),(1603,9335137994716412084412),(1604,968378385771675814),(1605,981901280825409620),(1606,68726725271643),(1609,262470492037476332793527459884),(1610,604186074354943536044875022504),(1612,4612235519709502054470),(1613,711647912471830561),(1614,15089819494550180372486),(1617,633901773896676362166604251298),(1618,170161456337575601869779096912309474443270),(1619,563017029805056045),(1620,68726724976693),(1621,563000534513369133),(1622,391858251249369095),(1623,9335169515514951745656),(1625,463924093772275785),(1627,68723839320095),(1632,490936345016475718),(1636,68726859505751),(1639,46732935602212),(1640,563012082606809141),(1641,454892702778163205),(1642,53332488675408),(1643,7084401001952498221200),(1644,604186074354943536047022768328),(1645,50583642497050),(1646,463901001544704022),(1649,995412079304810661),(1651,33539064520742),(1652,1819512527668027438),(1653,495452590436966473),(1654,495452590638293065),(1657,54432000286740),(1659,508962288800735305),(1661,47832447107091),(1663,2150098843603716500108249126813702),(1664,62128917241873),(1665,68726725287996),(1667,110016824881920224040419396),(1668,136900472733736),(1669,62127776063527),(1670,62128715882575),(1671,2515298598550835422096582739853378),(1672,563017029805154349),(1673,84023517582450822507380754),(1674,32989308690452),(1675,7382720599),(1677,68010121088617062100770900),(1678,262472003526792244406432153644),(1679,53332622811168),(1680,14295171158),(1681,252559716987521837668862312452),(1683,16912310364),(1684,1031444175731146949),(1685,2028404386586195586886435954900998),(1686,138550612820022),(1687,508967237542551600),(1688,60479649800254),(1689,1008926177124515936),(1692,495452587550883862),(1693,633901773675279406685503455420),(1694,454892702778335252),(1695,14161494171),(1697,67077793480783),(1698,963883583378350223),(1699,47834259382345),(1700,262470492295739760873408970758),(1702,68725181481013),(1703,46733606690866),(1704,2150158270771006118239079124811820),(1705,68727060881470),(1710,2150175606465544500002193808932908),(1711,391853304319385607),(1712,563017030409134125),(1713,9076870068535266394151),(1714,68727060881502),(1715,508942496182009901),(1717,292763115857379348),(1718,3800484190580187258921),(1719,29140078370836),(1720,136902083084340),(1721,4095641109555126394930),(1722,62129789599789),(1723,136352394838070),(1724,463904850171043881),(1726,508963389251854384),(1727,851279296895164548),(1728,436895898468458528),(1729,1139547061609234532),(1730,2535603288958688493228051057180703),(1731,47833118335007),(1732,20771439051508284711458845205685714988),(1734,262474118076930293647676858374),(1735,563017031214809165),(1736,52232104517700),(1738,391858250309730311),(1739,1819512527936544812),(1740,454910297112125493),(1742,62129319755838),(1746,42540427911505465924779328036943560866),(1748,633901773564567400001813487778),(1751,1085481871150932113),(1752,67077591801911),(1754,292763115857453076),(1755,508966136889974829),(1756,88255274414892394825711620),(1758,105561505751093),(1761,62129655373895),(1762,4169459609948582846505),(1763,100617394061364),(1769,17614035657403322253988199937570127876),(1770,14905446628855973748768),(1773,14905446623357811671084),(1774,9335047913926496256052),(1780,30240126918697),(1781,76473561133181838197891236),(1782,123158255108150),(1783,454917443333464069),(1787,64078898034088837844025399),(1788,77380587593326032837787810),(1789,1002757728983297929059017834500),(1791,463922444504735799),(1796,109963444289600)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2691904 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e8420983850f45 0x2f0c14c876d050e 0xf441e283cb0232 0x1faa143c0f9018a) (w 0x2543c5828714e6 0xf141e581191786 0xa1e30380c507a2 0x25f214cc60519d5)) (q (w 0x138416382db1136 0x121a209ca9f09ea 0x2f0a211c461191a 0xf141e581190312) (w 0x13b407c80c507a2 0x4645e1838b0f16 0x3141e883c50796 0x34ca07cc287113e))) (q (q (w 0xc3c380f9094e 0xf141e581191786 0xa1c44f80c507a2 0x466344847e81f3) (w 0xa1e57e860b0985 0x1cfc03482db0d61 0x27c46a184128717 0x2ef2209c5d70d32)) (q (w 0x28a45728dc30076 0xd4c27184d70866 0x97c052813088cb 0x12ee15e824304ba) (w 0x11ca260ca4515b5 0x14343b544d792ae 0xac61c982b08a77 0x5da2c1c14d1475)))) (q (q (q (w 0x85429f459f842a 0x66e0cd861e8a7f 0x16a63b7835b177d 0x2ea2e7c3d906c5) (w 0xd2c0c040bb85a6 0x14920c0c47708ea 0x360a292c67b0aae 0xb4c4d145d18cf2)) (q (w 0x139458085448bc3 0x17de5ee873c8bdf 0x131c20a83eb00a9 0x1d2c5ef8b4a898f) (w 0xc5a2ffc7630eca 0xc5e42284810956 0xc5e18b84a11069 0x18062a18b2917bd))) (q (q (w 0x14de36d85370651 0x2b94303c04d0719 0x2f7a30ac4331452 0x20ca30ecdb90e42) (w 0x12c44218003094e 0x18d630184c28c57 0x18ae315849d1069 0x148a31bc3810751)) (q (w 0x6c45b4463981d2 0xc5231ec5db152e 0xa6c4214641848e 0x197e219862c8c87) (w 0x20e2106c20d0c65 0x1344354463394ae 0x36a215bc2b70cee 0xac2112c225158a))))) (q (q (q (q (w 0x1a4424842b18d1a 0xfac24b85008ccf 0x19c62dd8533079a 0x16ec338849d106d) (w 0x1b942fc8d3a8ce3 0x124424f865908ae 0xd2c1a98b188cb3 0x5cc1d386230af2)) (q (w 0xdd4212883108ae 0x25045628659093e 0x3c4079805f00c2 0x41c3e287ab1056) (w 0x1f7c2a280fd020a 0x16ec26384d5084a 0xfac02a84c90996 0x29bc41b8ddd1066))) (q (q (w 0xc5413b41738ce2 0x140a263c65508be 0x5ce24b854d02e6 0x10940b98cd51069) (w 0x5ce2a6883709aa 0x140a264c54d106d 0x132429986ab0956 0x5ce0b98843062e)) (q (w 0x14e2264c75b015d 0x184c542454d829a 0x8c2309cb410bda 0x6f430984d30c1a) (w 0x3012309c5630ace 0x127c2dd465996ca 0x19c635583171086 0x2b3a112c6e50449)))) (q (q (q (w 0x74233bc6030a96 0x12742dd41d18bfa 0x1a761a68a308cf3 0x952158c59b0561) (w 0x20b45a08511084e 0x1aac33888310c46 0x4bc05b8cdc84ab 0x1c943868829071a)) (q (w 0x1be437886670ed2 0x144c01d83750dfa 0xeb41d380270a0e 0x116422f847b0a7a) (w 0x2e0c27185970caa 0x158c0de8255076e 0x16ec240882d1872 0x210c3388831160a))) (q (q (w 0x1b62097c6ab062e 0x10241d3423b8476 0x95628884270daa 0x284c097865118c9) (w 0x4be33888311072 0xe9c1d6803b0719 0x1444213853c8d53 0x147c593897c8d77)) (q (w 0x18142a9863d0c12 0x154e0dc85688a3f 0xca22b4c5c30dad 0x147c68745c38366) (w 0x2b3c2198d5309a6 0x20ec41e882d1082 0xbec084451f95e2 0x155c2d081368213)))))) (q (q (q (q (q (w 0xc41fa836e826f 0xd7e200835e8063 0x2632304c50f1625 0xff231ec46108c6) (w 0x1944099402f805e 0x21a2099c48d090e 0x82c40143fd85a6 0x22ea35fc115018a)) (q (w 0x1afc40346c38006 0x17d634385f48d7f 0x200a368c0f90f31 0x11a44f946df818a) (w 0x59634781648dc3 0x1bae40a8095102d 0x1c16343813b1bd5 0x1c26031844700f5))) (q (q (w 0x22da38ccd290ad9 0x20d2393c8a51496 0x1cb641988430006 0x235a38cc6850e31) (w 0xba397c8c7012a 0xfe41fd83f507de 0xfd61a986fe805f 0xfe622e84dd07c5)) (q (w 0x189c20684b91379 0xc9436c86d703b6 0x30341f286ab165a 0x76e166892f0d32) (w 0x1ae40ec83dd12f9 0x2d845b1832b064e 0xec01c8a3c87f7 0x9ec671820a89bb)))) (q (q (q (w 0x24ac4be46278be2 0x193c4d741f783ee 0x15541f289ba8d73 0x12e434c892f0d62) (w 0x245c20686990d66 0x4a41d6455592d2 0x19541a0412986ae 0x17c42d885cc8683)) (q (w 0x314401811b022a 0x9d428b82768237 0x173616985548a2f 0x1be44f883510e75) (w 0x1844544873d06c2 0xc940db86b086a3 0x35cc0e0473b85a2 0x14541a88483048e))) (q (q (w 0x171c48b89d703c6 0xe541be82691092 0x244c23083508383 0x70418186d3047a) (w 0x21242e3837d072a 0xd5c1d341c184d2 0x1dac20884050bd6 0xedc6c441e38b8e)) (q (w 0x1cfc3c9873d03c6 0x4a405747418b8e 0x27c41b0876b080a 0x1cf43ae86f90e82) (w 0x120c1a889170612 0x9a442485c70166 0x3302094c4630006 0xd461b089f107ba))))) (q (q (q (q (w 0x78c20280750de5 0x121c230846312fa 0x34743c984c3091a 0x1d639e873f0e72) (w 0x245c0f1c1e50985 0xbec169832486c3 0x31606287608e83 0x6720e7c1cf0dbd)) (q (w 0x6a436f4025804a 0x6a627d8c20833b 0xe821b2c6e506c9 0x19fc0e440c5818a) (w 0xe863728b868393 0x142227dc67b0b5d 0x198c00545098b8a 0x16be2e389668017))) (q (q (w 0x8b2210c6e30841 0xd4c26b422d8dca 0x24663d809089af 0x812159c5290565) (w 0x16f2102c20f032a 0xcfc263420f9892 0x3d608380f4898f 0x8e21fdcb3107f5)) (q (w 0x310c435423982da 0x175463e45bd90a2 0xd2c2388c4d0402 0x7a40234471859a) (w 0x195a322c6450b22 0x2752076cc5d01da 0x1b7e16b89a9037a 0xe2e1e086990715)))) (q (q (q (w 0x1aca3a2c4e50d65 0x22f23a3c69b0972 0x36023a7c8cd012a 0x13fc4344755885a) (w 0x5da3aec87909ff 0x10142d7476196be 0x14f454481e50c4a 0x9d2312c9170986)) (q (w 0x2a9a152c2a50546 0x19fc37285f1159a 0x1de63718c3a8edb 0x4f409c830d0c89) (w 0x27d42ab868d0b1e 0xc36343859b04f6 0x22fa322c10318c5 0x24ba3bec095005a))) (q (q (w 0x130a3bfc0d101a6 0xcaa3c9c4050806 0xb440a4797859a 0x7942c44799904e) (w 0x173c1d4479b83ba 0x146c6a445cf8756 0x53436347a58a2a 0x1ea627384d68f4f)) (q (w 0x12c43d6c003121d 0x1f0625987ac8f73 0xad403381f91365 0xf0c00481cc80cf) (w 0x27e42ab834f17ee 0x11b433d859d0f82 0x239c3d6868b04d2 0x10445d041cd8f72))))))) (q (q (q (q (q (q (w 0x10cc23b8c9d0a7a 0x228448388b715a2 0x1ee4473850f08b6 0x188c3d681cd0966) (w 0x239c287863f11fa 0x736422845b0f72 0x2415ac39717ed 0x584473439786de)) (q (w 0x1f0445b463f8f72 0x87a0e6c1cd0c7e 0xc0c2bb421f9806 0x47c12089071af2) (w 0x2ac4508123024a 0x116c120838719ba 0x21121c3c845104e 0xe1e1c38577999e))) (q (q (w 0x185c1f984b3072d 0x30cc2ab89f50a4a 0x47433e812511e6 0x23f434585a30aee) (w 0x21140e6890d070e 0x1ee4473846d0902 0x73613488270f5a 0x7321c3c315135d)) (q (w 0x1eb20e6c7ad052a 0x7360e68861051a 0xdc26e439794e2 0x275419e897487e7) (w 0x149625388e689bb 0x150c25c84eb0a75 0x70c4be453b8a8a 0xafc29d81ff084e)))) (q (q (q (w 0x504410892b0652 0x241c51981071906 0x2364696887b1142 0x22dc2928291092e) (w 0x14ee14988270952 0x23241cb849f11b1 0x127447345778a76 0x117422f8d488b47)) (q (w 0x236231fc47b08ea 0x19f64648397093a 0x14443f7814103ed 0x2bc40fbcc11020e) (w 0x2284483849d11ce 0xa4c413839711b2 0x22dc17d853b1192 0x42e696810b0aee))) (q (q (w 0xf0464987151a25 0x14ee32a845d08be 0x26a22bbc4971065 0x24ba3d6c5e5138a) (w 0x136466d85410192 0x143c1b047b98a1e 0x10244968c648f83 0x176424b88331452)) (q (w 0x1e402b8c69009a 0x20c441e84330116 0x210c42285bb0ce2 0x18ac41b408b862e) (w 0xa24415808b0f8f 0x210c24b85ba8117 0x210c33c88448fc7 0x1a3420e4679862e))))) (q (q (q (q (w 0x5340b8883b0ace 0x5ac30a441d8286 0x1dbc496876500ba 0x5d42ae8d2f0812) (w 0x20f42ec85db0f52 0x1e45828481105a 0xe9c1ba841d009a 0x19e441b8ae50866)) (q (w 0x22c414883106a6 0x19c42e088430b76 0xc5c3118559108a 0xeec232405d82da) (w 0x19e441b805d0dfe 0x16ec240882d107a 0x2114338883106a6 0x16ec2bb83171086))) (q (q (w 0x17642283171086 0x174416883d0825 0x1e61bb8b9480bb 0x89a045ca4104e9) (w 0x194c58d416b845e 0x8be2728706844f 0x1a4c32182e51055 0x20d42588837062e)) (q (w 0x1a144fa43178942 0x1a6416987448813 0x119641987c7083b 0x20c40fb8107160d) (w 0x119442281f78ce2 0x1f1c419882d107a 0x20b441e81f688cb 0x19fc61141f79066)))) (q (q (q (w 0x11962328dc68acf 0x21141448a051055 0x125c41a85bb0a1e 0xc5c42187c708ca) (w 0x1194134898888cb 0xc5c254872c88cb 0x185621385428aef 0x1b22321c49f1061)) (q (w 0xd7c1e046618cc2 0xfee1fd854486bf 0x1aba33cc4ed05a6 0xf76274853d07ba) (w 0x1c1e18b84810e59 0x20d205fc6e5017d 0x10b429d47a9893e 0x2a1c1a58473075a))) (q (q (w 0x21940bc81b1023a 0xbc02a47c7829a 0x1eac0308c7500ee 0x1f144a087c700a2) (w 0x20a4416883d0fbe 0x120441984651012 0x74433f86711062 0xc2c289854c805f)) (q (w 0x20ec27387d5005e 0xe8433586970d46 0x8944bd8c170392 0x1f7c097867f0be2) (w 0x119440488331052 0x26c1cd402f8dca 0x53431f8d391732 0x180c41d8b1f010e)))))) (q (q (q (q (q (w 0x89435d86470c4e 0x13540b9867f0be2 0x1b94418802f025e 0x20b441e87df0ce2) (w 0x119440488331052 0x14ec4ec402f8902 0x3241f14087976e 0xf7451780870a76)) (q (w 0x1acc35781bf1232 0x5ce27286bb0d32 0x17bc1a680d108f5 0x21c0e8c4e50393) (w 0x190c35d81730a16 0x1204311882d107a 0x1abc0df88291232 0x139423286990d66))) (q (q (w 0xbc4228833106e 0xbe18b872d106e 0x11643288beb0b0d 0x20ac20e883282e7) (w 0x20240fb88448737 0x20dc017882b0736 0x195422f8d12805f 0x52c026861c83ef)) (q (w 0x11ec31f834d06aa 0x1194414882d107a 0x52c0268db88737 0x20a441687210de6) (w 0x91c15643e388ca 0xa7c156c6a10606 0x26c05080c707c6 0x14f4285839b01a2)))) (q (q (q (w 0x20b441e84e70d76 0x10cc232805d1052 0x210441b88091066 0xe344c6439b805e) (w 0x9241f1800106aa 0x1b4c36681f701da 0x1c3c3b28d0f0c0a 0x1804289851109ca)) (q (w 0x306c58487550a8a 0x20b441e84330736 0x20cc001805d1052 0x202441b802f1082) (w 0xe6e18b884308ca 0x130c1848d8f0bed 0x139434c89f10bbe 0x19dc4228969164e))) (q (q (w 0x20f41cd88310ce2 0x1cb44198829105a 0xbc420805d1072 0xc5c2328809106e) (w 0x1762ef820c805f 0xfcc027823d0349 0xddc03c850d015e 0x6962768cd480f3)) (q (w 0x324a106c4970aed 0xe6e219860b00ba 0x123409487ad00f1 0x351c1bb84270ca2) (w 0x20c41cd8c6d137a 0x245c58583dd041a 0x143c3e08cc90f72 0x20f424b8699106a))))) (q (q (q (q (w 0x210c41b8829105a 0x11b423283171012 0xc5c3f14079805e 0x4a403c88448253) (w 0x834383402f805e 0x20f404340798f52 0x1aec4198481105a 0x125c4f881bf1232)) (q (w 0x119441486990d66 0x1e4418862303a2 0x125c34c86b31066 0x358c6734087906e) (w 0x1a434685570b42 0x210456786330c1a 0x27c44b48603010e 0xbc41686990d66))) (q (q (w 0x2bc403c88310d76 0x21e2328829106e 0x155c2c78adf0ad9 0x4a63018acf0d1a) (w 0x74636b864d0d39 0x156433f81291a1e 0x2bc424b8833105a 0x4a64208433108a)) (q (w 0x17644ec85db0a75 0x20a4416883d1072 0x1aec419848108ca 0x2104219853d0a26) (w 0x147a106c4971062 0x4a42d08acf03a2 0xbc2328829041a 0x20c424b86bb1066)))) (q (q (q (w 0x1754043883700f2 0x4be097884483a3 0x17a43c6870b03ed 0x1b9411985d2841b) (w 0x6dc0df8c431056 0x1b5c2898603041a 0x1204017864d123e 0x4bc2ac8623108a)) (q (w 0x1194414808703a2 0x83641b84971066 0x1a743a4878d0bcd 0x188c0978559041a) (w 0x20cc416883d03a2 0x2bc403c88310d76 0x4be0438837092e 0x7460428b651a91))) (q (q (w 0x9d40aa82491a91 0x15b42a881d104f2 0xd2c2d9867f1632 0x11d42398839126e) (w 0x1194414883d13b2 0x188c4228833005e 0x10b400f892c83a3 0x20ea106c3a70752)) (q (w 0x50c1ba8581156a 0x18fc1fa820d1072 0x9d436b803d1a92 0x1954326845f04e6) (w 0x1aec419883d03a2 0x125c57880791062 0x21c2328829106e 0x8fc37041d1825e)))))))) (q (q (q (q (q (q (q (w 0xe4c0a1805504e6 0x4a42c785910bf6 0x1a342ab85a10cfe 0xfd43018acf1072) (w 0x74442084330c5a 0x20a40438845025e 0x1aec419802f08ca 0x20dc03c8831092e)) (q (w 0x20ac14b802e80ab 0x154232882905f6 0x20dc24b883309ce 0x324c6db89a8805f) (w 0xc2420883dd00d2 0x10cc48b87b90606 0x20c4416883d1082 0x119441486990a1e))) (q (q (w 0x21e2c681aa80ab 0x20d42dd81a51089 0xc5c4218837005e 0x332404389bd084e) (w 0x245c3dc830907ba 0x143c418882d107a 0x188c23288290d32 0x210c2dd884500aa)) (q (w 0x1e40178835062e 0x41c33c402f906e 0xbe315802e80ab 0x1e6301810f13e1) (w 0x324a043c2d303f5 0x247c36a82d5080a 0x193422e83d9134a 0x14f405189f708f6)))) (q (q (q (w 0xa44435410f89ce 0x42094c8cb1822 0x1dc1f78457082a 0x2652008c05f00fe) (w 0x6cc48a40778dc6 0x2bc41828d1f0a86 0xca444a8b1d167a 0x1d8203fc2ff0202)) (q (w 0x129c45c412f828a 0x13dc27e8bc2834b 0x746173802e8357 0x1b5a106c3df1431) (w 0x8ce17d814d0d72 0xb9e2ab859b0be9 0x22f2182c3411649 0x18fa18bc02d0006))) (q (q (w 0x343464943418d76 0x1d5c53d439b923e 0xf8e12486408753 0x116c04a8ac7072d) (w 0x23641cb88c887df 0x10162878be487e7 0x23120f3cb2303cd 0x151220ac02d012a)) (q (w 0xa04017441d8806 0x116616c89a88503 0x322a232ca6b1171 0x15fa27ecbc30006) (w 0xc45f451f8b4a 0x11745db454d919e 0x49423a847b041a 0x288c3598a0b037e))))) (q (q (q (q (w 0x127445345778d32 0x12bc25388a50006 0x189407283f88aff 0x245c136854107ba) (w 0x27c40df86990a26 0x6f413140e589ca 0x1892136c2d71352 0xb1c3dc89f107ba)) (q (w 0x13b434c892f05b6 0xb6e5708646858f 0x232a1fcc77d119d 0xc5c466456b8ad6) (w 0x1cd43a8830e862f 0x2c3138c168b1b 0x1284103400b826e 0x128442841378956))) (q (q (w 0x155c20d89e88b4b 0x214409b88610b3a 0xc746ea41378942 0x105c22b431d8fde) (w 0x4de1468136882f 0x17cc12886a7001d 0x94664a81ad027e 0x303220dca6b1175)) (q (w 0x12c447344578c9e 0x174e04a88ca8b77 0x116c2598aa31099 0x4dc42a8095072e) (w 0x12ac42741378b4a 0x115c12f4137826e 0x169625088d488af 0x9be137865108ed)))) (q (q (q (w 0x232a0c3c433030d 0x12ac45d45d98942 0x4de14681368bb7 0x1d2137c35304dd) (w 0x1be21bbca1506ee 0x10ec03980b3004e 0x9dc67d825d04be 0x904134884913c2)) (q (w 0x17a601e820e8bbf 0xbec63c89b104c2 0x17a413945f58482 0x151a2f4c24104ea) (w 0x31e412e8261015a 0x90413488490bea 0x26c40a18b108a8f 0x174e2e988ba8bef))) (q (q (w 0x180625584b10942 0x212413a83e304f1 0x1243e743e384d2 0x2a2c45d461d812a) (w 0x90444946258956 0x21b416986248c57 0x2542ed46258536 0x8c424d45d98bb2)) (q (w 0x183430589c512fa 0x1b6436d864b0d3e 0x126e13488491616 0x16ea2e9c4ab0ba5) (w 0x1d022ddc6250bb2 0x13cc59b45d9842a 0x16ee25885ba8bb7 0x21240978b250195)))))) (q (q (q (q (q (w 0x32e092824104d2 0x21a404a87dd0399 0x12cc255886b10ce 0x16ec14e81370942) (w 0xbb42dd41cd8536 0xc92176c137039a 0xb4c513462583ae 0x7346e285ba8c67)) (q (w 0x143c4c746418c06 0xbec34986410db6 0x180c2dd81cd026e 0x1b6c2508a488c83) (w 0x180c2dd81cd05f6 0x1906320829d026e 0x1ec02d81cb1459 0x169203dc1fd0f7a))) (q (q (w 0x185c32086db0a1e 0x73409b82fb0c06 0x12ac3a741cb8b76 0x30cc2d2c8f30942) (w 0x72e2dd82ed0396 0x22e22d2c2ed0b49 0x180c0e682fb1a62 0x12ac09b85bb1866)) (q (w 0x66a320c5a50942 0xa5433d8c950dea 0x11042fd8c2b07e2 0x72c176829d07e6) (w 0x1694619859d0aae 0x1284320846d0b76 0xca40338c9a8337 0x105c022805b00f6)))) (q (q (q (w 0x1f942f8834f03de 0x1bac1b78b671856 0xad400484ab07e6 0x14cc134868b0966) (w 0x4dc17d82ed053a 0x66c1e383cd039a 0x1694619859d0aae 0x732004c4a10b76)) (q (w 0x49409b8241026a 0x204c1a98814808b 0x229c13788b880b7 0xbec4e585e880cf) (w 0x1ec0ff854680f7 0xbc033809d024a 0x2452c88d1052a 0x128425583f30dd6))) (q (q (w 0x73409b829d05da 0x11437540678b76 0xbb425084ab07e6 0x2544d58009053a) (w 0x128425583f300ce 0x209a004c4b305da 0xb4c435404585a6 0x21a404a886a80cf)) (q (w 0x18640d48df880f7 0x194c6f7409d8c2e 0x363209ac27507c6 0x33dc4964137857a) (w 0x72e14d88668337 0x97a0e6c34d1925 0x9042f0892f01a6 0x14ac1f441ef85a6))))) (q (q (q (q (w 0x128440b42b588d2 0x34ac2f1876e85db 0x26404f8cad0de6 0x269435a864d0d36) (w 0x90416c8cab0d66 0x10ac286853c869f 0x1acc200894c878f 0x20521f4c2d9069e)) (q (w 0x39449744178006 0x127c40b40e589ca 0x151e2a489f08857 0x127c2a4c003102d) (w 0x11622cec29b104a 0xc241c545a58bae 0x25a45938d8f0a36 0x16ee34c8d170986))) (q (q (w 0x27c22f0c5491029 0x13941a887451772 0x185e288850b0d32 0x14d43a587950475) (w 0x144c03f4641884e 0x190e001879880ff 0x12b425184171049 0x128e16989a8882f)) (q (w 0x2032338c49d102d 0x185233bc29b020e 0x101441346798a1a 0x128440b84ab102a) (w 0xb3452344058cee 0x35ac6a8825e8cef 0x766193832b03b2 0x19ee3068b390c61)))) (q (q (q (w 0x1a2e483802d1181 0x137234dc29102b9 0x1b9417446f59bd2 0xa46148802e85d3) (w 0x34c448f8581136d 0x11362268d1a8b03 0x1c1e106842f0759 0x18f4076808d0915)) (q (w 0xe8c1d286f30f36 0x19ec14f8d8f182a 0x6543068b390d6e 0x13c02684110d32) (w 0x129c46f41959892 0xe9631188c100ca 0x27c41d284f50715 0x3124208819500d2))) (q (q (w 0x15c2eb8112832b 0x1d4c046830f0cae 0x66437c80910086 0xe8c02e873d0e72) (w 0x245c1f683610912 0xefc2308515090e 0x13c0268699032a 0xa5401740579892)) (q (w 0x44e133802e8123 0xba0cac683005d 0x1a1c01741998d12 0xa4e149802e84cf) (w 0xba142c285005d 0x93c017424d849a 0xa56171802e849f 0xba09cc139005d))))))) (q (q (q (q (q (q (w 0x4f4017413b8276 0x4fe12b813e827b 0x24a132c265005d 0x2744017409384ae) (w 0xc3e5c2802e85c7 0x2e02135c26b005d 0x95c0ae436184ae 0xe966fc802e82bb)) (q (w 0xba0b4c169005d 0x95c6bf41198232 0xfb6382802e877f 0xba186c30d005d) (w 0x4a4017410b8216 0x94612b82508253 0xba12bc2e7005d 0x2445f402f813a))) (q (q (w 0x85c0be409d918e 0x4c4101846a85cf 0x1db4392815111aa 0xd34466876b12fa) (w 0x2214468863f06a6 0x11ec1a5802b023a 0xb0c4aa847508ba 0x282c22181b90576)) (q (w 0x6ac1ff82910146 0x22e4103853309aa 0x19446cc41518512 0x22e418b83530ac6) (w 0x17542578291114e 0x11860a886e70cb6 0x8e43da84470151 0xa5c22081ad102e)))) (q (q (q (w 0x235436286a30d4a 0x11844bd867f0bfa 0x12bc45387f50d26 0x2a60a886e70cb6) (w 0x196c05485fb08c1 0xa4422481510dce 0x2a614482071172 0xfca0a8c40d0a45)) (q (w 0x111e054829108ca 0x2dc18083070e79 0x1e00386f90e22 0x15c2180c4bf0a45) (w 0xeac32e8143081e 0xd2c08e85d50c62 0x2b5c21b823902f6 0x85c0288ab105ce))) (q (q (w 0x5b41ce86230d26 0x8e6253844680a3 0x3592173c30319fd 0x8e4465430797ba) (w 0x103e25888d68473 0xd3a11cc8cb0472 0xfa429e434f89da 0x1acc2e5834f0a1a)) (q (w 0xb64134884909da 0x177c0398624869f 0x1f3c04a87d087d3 0x27404a88ce886f) (w 0xc5423586f8813b 0x118634c8d848893 0x25a448b84e10ac1 0x13d44974489925e))))) (q (q (q (q (w 0x2292244c2d30912 0x12c446344bf9226 0x89e11382728a1b 0x148e0a688a506fa) (w 0xbec43485330d35 0x14cc34d88b88ac3 0xb641004625917e 0x18c664989688403)) (q (w 0xb4103828906cd 0x1494464463d8902 0x124c46c45258c7a 0xd9a31ec8c911ce) (w 0x197614488690926 0x1974427849310a1 0x232c24b88ba8927 0x149431e84930cbb))) (q (q (w 0xe5e04a83968927 0x1496236867d11cd 0x37b4236849d0151 0x2a62498525072e) (w 0x1ec31ec49d10d9 0x124c054846d0a4a 0x1a054c2fd0612 0x117c13b82730cb2)) (q (w 0x53411344938caa 0x149624e88e4844f 0x19660a580ad04ed 0x11d423d83e10a75) (w 0x1a0e1f285ea8cfb 0x235a343c4a71195 0xa3446b4689853a 0x1a6c47b88508d37)))) (q (q (q (w 0x205c46b8009119e 0x11c451346898d12 0x11c62728677059a 0x7aa33bc2bb189d) (w 0x41c64187ef0282 0x235c344809083d7 0x1a2414d886a8d13 0x7944f0468991ae)) (q (w 0x12a4453469b83c2 0x1b9e07d87d08d8b 0x9e401f8249016d 0x1c3c0a68227135e) (w 0x1c1617d87390b5e 0x10f465481250d05 0x13b45234683831e 0x136c6ae471185b2))) (q (q (w 0x1cb628782c68e43 0x203c25382c71031 0x1a641bb42c78c86 0x1d0601d86fc8c87) (w 0x129c40c850f058d 0x2f740f18af0858f 0x1e343c88bb70dee 0x78e35685eb0d76)) (q (w 0x205a2f5cd4312f9 0x18b2163c2c7092e 0xb1c0b146f795e6 0x10c42ff838882c7) (w 0x18143168dc30866 0x1b244fb81d0858f 0x127440c82c70baa 0xea434b864d0082)))))) (q (q (q (q (q (w 0x203c40f87bb14f6 0xb1e40b8163102a 0x32240ab81910499 0xbbc0ad82fb0082) (w 0xea40a181dd0c9e 0x1eec5bf8a7b0db6 0x55e40b8605103e 0x84412e81bd0c5d)) (q (w 0x55c40641918592 0xe5c413867f058e 0x55e6b28163102a 0x13ea0eec2bd1a29) (w 0x101468442118dba 0x55c4118211049b 0xb1e00186708423 0x20941d4c163102a))) (q (q (w 0x139418f86d8880b 0x1a6420288190e8a 0x205218fc163102a 0x2062218c1631822) (w 0x205c21884fb893a 0x2054108831f072e 0xa6c202421182c6 0x202a18fc211101a)) (q (w 0x25ec14481d1021e 0x2054407881f01de 0x10c6406882302c6 0xf7415181bf03c5) (w 0x245c3a284e513e2 0x10c441343dd8d32 0x204c18f881907ba 0x55c108880d0b3a)))) (q (q (q (w 0x58c40a880f103e 0xbf437d41578ab2 0xc7e371854e8423 0x55c40e80090809) (w 0x209c6088430880b 0x207c202881907ba 0x20544098559101e 0xa12202c62302c6)) (q (w 0x10c60b1881514d6 0x20620d8c1b113a9 0x208c2f0849d14b6 0x58c40a8813080a) (w 0x55c40e8009104a 0x153e24f86ea880b 0x18d42a545ff82c6 0x20942f085ff104e))) (q (q (w 0x207420281630012 0x56c4b4415782ae 0xa12202c603104e 0x2054202854b88e2) (w 0x209a202c82702c6 0x20340b188150a96 0x17fe51088228a97 0x17542b6830d0696)) (q (w 0x152c238826713e2 0x2034202858f06ea 0x127c409868d0aae 0x58c40a882709ca) (w 0xc4c0f980f6880b 0x10c42ab8591008e 0x25a40e48c92808f 0x10c440580470c06))))) (q (q (q (q (w 0x27c43e18745037e 0x144c34c850b0a22 0x207c41384e5080a 0x1a340ab8507101e) (w 0x58c40a849f1026 0x17541eb8cd8808f 0x208c219862d1a1e 0x203c116850b0a22)) (q (w 0x58c40981570ab2 0x179a0e4c67f0d56 0x1fcc3c681b71a5e 0xcc1b783d70e92) (w 0x15642ea856d0ade 0x15e424086a883e7 0xf5c3a587630696 0x15b4105803306de))) (q (q (w 0x7cc32f88230be2 0x207c40786ab0a16 0x155c24f881302c6 0x55c28880470cfe) (w 0xa140d78250845b 0x193436b815b1b2e 0x2f74116853508e6 0xcc1a5836f07ae)) (q (w 0x18642f8820b0ada 0x7cc32f88230562 0x1f6c40f850b0a22 0x204c3468157101e) (w 0x19fc3558163102a 0x11c30181c9101a 0x17fa019c557093e 0x11ec0518285061a)))) (q (q (q (w 0x19fc2b6834b09ce 0xcc2ab858f06ea 0x127c409868d008e 0x202a0d7c163102a) (w 0x6b436987f704e6 0x1a8c15a865f047e 0x17c406788230dc2 0x6bc2ea85fd0bf6)) (q (w 0xe4c0a185130f86 0x19fc019858f0b22 0x155c0ab87db008e 0x13ec24f88130d1a) (w 0x127424a88188067 0xa140b18815101a 0xc6c134895c808f 0x144407a4047808e))) (q (q (w 0x203c40f88190a16 0x1274406882302ae 0x11c40580330b36 0x33c18d893e819f) (w 0x342c38d863e819f 0x144c2f484330a22 0x278401e84fb13c2 0x203c40f80cf1252)) (q (w 0x208c2bc848102ae 0x127c40980330b36 0x11c4058163102a 0x3d63b186a8819f) (w 0x6dc6878735069a 0x144432f8d2f00d2 0x127440c84330a16 0x33c36983090606))))))))) (q (q (q (q (q (q (q (q (w 0x166c41180471016 0x15e424f88130066 0x58c40a880f103e 0xce24081570ab2) (w 0x7c037838100a5 0x1c0c23d8ae5074e 0x1cd4271834d0eaa 0x34bc03481b71a1e)) (q (w 0x10cc28585110cbe 0x58c40a880f103e 0x55c27d881d0c0a 0x2eaa023c0330ab2) (w 0x2e92029c81d0c0a 0x14e029830305ea 0xa8c153894b0501 0x2c9c5d5880d1016))) (q (q (w 0x1be0b1881515b2 0x10cc33d8d0b02fd 0x11c27d881d0c0a 0x202a023c03300a6) (w 0xe82029c3090512 0x14c4b488270cfe 0x75402388230fb6 0x14e019881d0c22)) (q (w 0x17c436481d70b55 0x209c34b817f0cfe 0x203417e89690dae 0x1844023882300a6) (w 0x1b22029c033103a 0x1b5c34b80cf87a6 0x2e427380de835f 0x1d544be81b501e6)))) (q (q (q (w 0x2054407881f0642 0xaec0c182ef02c6 0x199c0a181108173 0x2e4364866d183e) (w 0x1bc0d782ef02b6 0xe9a037c7c3103a 0xc9a05cc34d085a 0x2e44be81070b86)) (q (w 0x203c40f849106ea 0x142c0b188150a0e 0x19b433186d30a22 0x7dc2be89ae81bf) (w 0x63c25d8989048e 0x2f7c392870f01be 0x12441ba80b917ba 0x203c40f86630cda))) (q (q (w 0x205440e84810a0e 0x1b4c366851302c6 0x141c03786d3019e 0x1be28985110a16) (w 0x744067c0a305c1 0x3bc4bd84e70576 0x55c2ac806f101a 0xcc0298163102a)) (q (w 0x11c41185f10cfe 0x353c32a818080a7 0x14c27d406f8146 0x2edc068875480a7) (w 0x27c41c081bf0c7e 0x144427287450c2e 0x13ec06fc6990a16 0x207c0238053104e))))) (q (q (q (q (w 0x15640b18815101e 0xce019881d02ae 0xce019849f1025 0x11e2b68b970add) (w 0x1522029c3b900a9 0x3be0b188150066 0x1bac077824d1049 0x2092019c1630066)) (q (w 0x58c40a84b1058e 0x1cf4308896881df 0xd3461b41119b2e 0x55e015813108ba) (w 0xf64f0803d1251 0x78a0adc64f1955 0x34440298111060e 0x1a6449789f10d76))) (q (q (w 0x29462b405396c6 0x2b94354845f0076 0xd3434e80b908f6 0xd431f40a58866) (w 0x11ec35d81568303 0x282c17081b913ee 0x1564407881f0146 0x3bc40c803309aa)) (q (w 0x55e0b188151026 0x55c3aa8107127d 0x205440980ef1032 0x55c49f418382c6) (w 0xca45918a1c831f 0xbec6278bdd035f 0x60c0c781071822 0x55c407881f1312)))) (q (q (q (w 0x58c40a80ef1032 0x58c2a7850282af 0xce29981570066 0xcc40c841702ad) (w 0x60c24c88168307 0xce019881902ae 0x2ff207ac74b01e9 0x11ec1e0802704b6)) (q (w 0x178c2f284d7160a 0x13944f8892f0d76 0x16c407881f104e 0x205440980331036) (w 0xec376415782c6 0x165c05c871d075a 0x192c60c86c88173 0x6fc2a941838d2e))) (q (q (w 0x7261d884d6831f 0x1d8c32586410d51 0x2d043a583bb0ac6 0xd43c741d189c6) (w 0xe9c2b1837b0bda 0x74412a84270c96 0x2e434a403589c6 0x15745a0802708be)) (q (w 0x1bfc35d847b13b2 0x190407a40b9960a 0xfd432584e304aa 0x3d658283bb0ac6) (w 0x7461d68401141d 0x24ba0f1c5e11049 0xe5c2798095008a 0x78a022c163102a)))))) (q (q (q (q (q (w 0x58c022880d0536 0x78e17680458902 0x2c140de80551681 0x1514213842d09ae) (w 0x203c409805b07ea 0x205427380331036 0x10aa02ac10702c6 0x206402a81f3808a)) (q (w 0x2e202ac62301de 0x135c61e81bd0146 0x16c0ab80f50d56 0x154406859d1026) (w 0x207c077881909ce 0x206c0b18815101e 0x15631180450066 0x209421983a91031))) (q (q (w 0x2e602a882303c6 0x30f423980a10335 0x127440c84e70d76 0x2e41d383ad0076) (w 0x11440b8163102a 0x208c40f80331036 0x7cc409403b80aa 0x7cc02d403b8076)) (q (w 0xcc40d81630076 0x11b404a84468067 0xca01dc095081e 0x1b4c4894045852e) (w 0x148c5488b1b0ca2 0x18941be82970066 0x127401d8447114a 0x1cba01dc4a7095e)))) (q (q (q (w 0x14cc01d849d0c02 0x254286403b894e 0x12c4253872e80ab 0x2e60dd88ae80b7) (w 0x9a442484490e79 0x55e09084d681df 0x10601c8041141d 0x58e01d83db0a09)) (q (w 0x2d20cdc03d1a45 0x145c494872b05ee 0x161208005010a 0x16c14981630349) (w 0x9c42318aac816b 0x58e1348849043e 0x40c10d862901ad 0xc9c19280430e86))) (q (q (w 0xdf467681630116 0x22e13488491806 0xf412586f907d1 0x22c1fc80050ac2) (w 0x26944ea85df025a 0x90421d82691092 0x1a2c016803b0a0a 0x2d416580950d56)) (q (w 0xa4c02d83170a0a 0x152002c16d0076 0x141ce840f0092 0x10c1ab898c8093) (w 0x36bc4f34055890a 0x25f40ea89e680b7 0xb3c15f8cdb07ce 0x16dc19480c901aa))))) (q (q (q (q (w 0x18c02d88c5042a 0x11346c3861d0a52 0x6a432283ff0f66 0x9a442484d509ee) (w 0x1aac345839d0076 0x16e04a80330ac2 0x4d414f80b300a9 0x9a442482cf057e)) (q (w 0x104424d851513ae 0xec28282150b6e 0xfe42b086ab0d16 0x1401983171ada) (w 0x37da02ac0950092 0x314c22a85071b5e 0x1b8c1d286450f66 0x141402d8055082a))) (q (q (w 0xfe42b0803b0046 0x1401983171ada 0xfe40ae80950092 0xc5c01985331ada) (w 0x283a02ac049000a 0x1be40ba84c7007e 0x208426b89d90892 0xb3c06882bf01b6)) (q (w 0x28404d82691092 0x7442cb843e80b7 0x1dec37c804d075a 0x2d3426b408b86a6) (w 0x2f0403980d3048e 0x824109808b1042 0x28404d82691092 0x16c29982690b7a)))) (q (q (q (w 0xcc282831711a2 0x1ce024803b000a 0xbdc178815701dd 0x2be410a85b701a6) (w 0x26c050805b00e6 0xc5c019803b0a0a 0x16e02488d1000a 0xf2417b82f101dd)) (q (w 0x2d140ba81d080e7 0x158c0908073042a 0x117c22e8aa51872 0x16c2dc847b0ca2) (w 0x15446888b906a6 0xc5c35582691092 0x12400280330a0a 0xfe2002c4a70076))) (q (q (w 0x1b8c22a8647005e 0xc8420a89390a46 0x1fc435581fd042a 0xec04a8367005a) (w 0xaec11f8112805f 0xfe42b0832504ea 0xbc0be8865023a 0xec04a8367005a)) (q (w 0x33742b083f88093 0x25401682411252 0x40c02487b280ab 0x19fc2ac839d00aa) (w 0xec04a8367000a 0x10bc4be4049805a 0xac2088cdb075a 0x32416782bf0df2))))))) (q (q (q (q (q (q (w 0xc944628a1d01b2 0xfe40a282710416 0x5f4432817b023a 0xb400282691092) (w 0x2541b386ab0d16 0x12405980ab0076 0xbc16f84dc80ab 0x1540ff83230642)) (q (w 0x15641ce82691092 0xd9c355868b000a 0x124059803b012a 0x2541b3802d1242) (w 0xdf4548402f8076 0x1924301859b07f2 0x1ecc37184550c8e 0x85410984151272))) (q (q (w 0x142ac86ab03fa 0xec04a8367005a 0x25417d83668093 0x51425e40558076) (w 0x5743928a1d059e 0xfe4027804d0df2 0xca41928523005e 0x2124024805513ae)) (q (w 0x15641ce853304d2 0x1aac345802d000a 0xbe01d809506ce 0x14cc024c15d0525) (w 0x2a9c06281a880b7 0x2312039c6e3190e 0xc9415d80731b3a 0xcc02d83f906fa)))) (q (q (q (w 0x2541b38005005e 0xd9c17d802d0076 0x1102045c03b012a 0x277401880c30e12) (w 0x361c09c826b086e 0x231410c87b302ba 0x14cc2ab85a10016 0xd9c01687f10cfe)) (q (w 0x2e0fe803b012a 0x9a442482410555 0x2c1fc83950526 0x275c1918559073a) (w 0xbc019808b0642 0xec04a8367000a 0x88c02483f88017 0xc8400586e3118a))) (q (q (w 0xcc01685330116 0xec04a8367005e 0x1cc11188c48017 0xfe402a83270576) (w 0xbc019800b00b6 0x1401d802d06ce 0x24244f0400b812a 0x1f741cb402f8612)) (q (w 0x2b6417e8d1c8093 0x18146a98d651b1e 0x132202ac6991406 0x102a02dc76f0eee) (w 0x1ce3c9860f0a36 0x1d02045c60503d9 0x7e1d683a7003e 0x27c06682ad0219))))) (q (q (q (q (w 0x1b7c01789a513aa 0xb641208699125e 0x30e17d81da816b 0x32618486df1901) (w 0x2142068c4e7109d 0x1ed206ac84f0006 0x1a2206bc7b3012a 0xf3428040db8d26)) (q (w 0xa24428410d8786 0x3d209ac03b0243 0x7a413f40f586a6 0x191c2d9816b19ae) (w 0x1c045e1844b1116 0xbbc17f86030fa2 0x1a8c35286d90daa 0x305c262899d0d2e))) (q (q (w 0x21ac37185f10fea 0x14a43734157826a 0x4d443581570356 0x186c17141638a0e) (w 0xcac0fe864700de 0x21ac3fa81ab088a 0xaec37185f1026a 0x7f44e487d082fb)) (q (w 0x4d443584210e02 0x25b442841bb8be2 0xc7c283815703a3 0x1a8c0dd8bc30896) (w 0x22e40be8c170d2e 0x129c371813510d6 0x141c0b181d082af 0x4d4435844b063e)))) (q (q (q (w 0x1b8c60b869702ae 0x1f4407f87b482c7 0x2f0c210870102d6 0x305c35186a502c6) (w 0x4d443586e30fea 0xb8a07fc1570be2 0x1f443da8daf019e 0x6ac22280fb0206)) (q (w 0x129c45c80ff09aa 0x4d443587f502ae 0xa1442840ff8576 0x1ed432282fb02af) (w 0xc41f641638066 0x5ac0d6807d0e52 0x1bc0b18daf00c6 0x1dcc09a886b0fea))) (q (q (w 0x6ac06284450cd6 0x22e43718aa7190e 0xc62f880ff0ef2 0x3ec17f896505b5) (w 0x1a5c22280310fa2 0x3fc6438aa70356 0x4d443586e30be2 0x12bc2dc88a68063)) (q (w 0x28c4668d4f0caa 0x1be01884a71172 0xc4453800502ad 0xca037c4af00de) (w 0x24643e5407d8272 0x3ee2738340818b 0xe5a07fc4e71149 0x176c4784139845e)))))) (q (q (q (q (q (w 0xf1c2974163918e 0x20120bec4ed0d6a 0x6c3fe8009051e 0x6ee00188e48357) (w 0x273a0e8c2d91a05 0x17544d48ca904b6 0x21241be88dd13ea 0x236c08e88df04d2)) (q (w 0xb9c4f041e3824a 0x7a63ac85cf02e2 0x78c24580ab0dda 0x48c09288db0d0a) (w 0x22ec46f82691092 0x13720f6c241164a 0x237c1348849025e 0x7a20f9c241164a))) (q (q (w 0x118c34286ed03c6 0x48c09281ed11b6 0xc45d8b2503e6 0x90446f82691092) (w 0x11bc0e4880083c7 0x726532835304de 0x9bc01941e98066 0x14b42958d3283db)) (q (w 0x7de2fc8c4683e7 0x36c4109c40d0b5d 0x86e32789970433 0x1ec2054c0a90d6d) (w 0xc3cf421f820e 0x11442d880768447 0x2144016820680ef 0x17a401e863e845b)))) (q (q (q (w 0x92e2d98c84845f 0x2004582818f0069 0x1e140f6835309ae 0x1e7c07c8125093e) (w 0xd601987810672 0x25620c7c1e90f09 0xdf432141e98cfe 0x6aa03acb7f00ea)) (q (w 0xd0c24e879f094e 0x7b618c83728357 0x6ac3d8834b0271 0x8a09cc1ed0f0e) (w 0x12dc09c41ed852e 0xcc16c8800849b 0xa441a5878303da 0xa6c44f802d0f16))) (q (q (w 0xd0c0118139049a 0x17544fa81168273 0x45a126c4e5123a 0xd0c09c82518d7e) (w 0x99c16c8a2684d7 0x1b443c3826b049a 0x6ac3d88b970696 0x7a126c3430272)) (q (w 0x9641e080ed0112 0x26a427484d90c82 0x1a6412a85d513e2 0x8c08b82910812) (w 0x3e436885590036 0x2e5c1a583390f02 0x1ec4126819d0f0a 0x2261a181390356))))) (q (q (q (q (w 0xe9c3e087650c0d 0x19044be876f075a 0x27c465484e909b2 0x1a6413682550baa) (w 0x7b414884090066 0x22400d8023022e 0xce43c080f90da2 0x6743c28b970696)) (q (w 0x1ec409c8343049a 0x4e41a182510356 0x227c24b838e8113 0x8c3c587f10536) (w 0x7b428f818e8273 0x73c3c18291022e 0xe5c36886e50112 0x4e63c580230272))) (q (q (w 0x1e7c01684ab1095 0xf141e883cb092e 0x11020c7c78b0272 0xf141e8818f093e) (w 0x6763c581390796 0x1a5c05f80eb1739 0x1b4437281f70cc6 0x1e2c1e8818f0882)) (q (w 0x67c09c83cb078a 0x2fc24a8788817f 0x17c42ba83bf027e 0xd24368824b0cfe) (w 0x1e2c0c787870112 0x1e1c1cb8034817f 0xd605f8783031e 0x2fe0c784950f0d)))) (q (q (q (w 0xd405f82970f11 0xf440c784410732 0x4e41e583c50f16 0x2fe1cb868a806b) (w 0x27209cc0170271 0x149c0f9409d87f2 0x46e08d8364827f 0x2c0a0cfc67f0c4d)) (q (w 0x240b441ab8b8a 0x73e2e389bc82d3 0x115a0f6c5c5176d 0x1a6406e41f3859a) (w 0x1ce1c1807281bb 0x1a0fbc1231ba5 0xcfc1cd40079892 0x93614e80328497))) (q (q (w 0xca114c2290065 0x168401942518b66 0x9662d3803284ab 0xca135c5ad0065) (w 0xa2c01942218442 0x57e0af803284e3 0xca145c2930065 0x5b40b340338316)) (q (w 0x62e0b685c082cf 0x184a0b6c16d0b7d 0x127422042939752 0x4e41e283cb07a2) (w 0x304214bc78b031e 0xf44220869101d6 0x1e2409c83c50796 0x63c3c380350522)))))))) (q (q (q (q (q (q (w 0x1a74149429d8f16 0x247c5bf86db0c96 0xa4e17d835312da 0x6f45a0821f0ea9) (w 0x3ac34687a306ba 0x1e8407a82931b22 0xa5c6998b05053a 0x6743c4878506a6)) (q (w 0x3e419c87810522 0xf442208095006a 0x1e2c09c83c50796 0x3ae0c787870f06) (w 0x2a4a07ac0350521 0x9e413980a7048e 0x91c382413985f2 0xbec4d78539080e))) (q (q (w 0x13409c8b5b0466 0x5e410488d3009e 0xce43c0814d02ee 0x7a43c2809501f2) (w 0x3d43c48575023a 0x1e1c13d87a304a2 0x1b442f8856d031e 0x1e2c0ca83490112)) (q (w 0x1e8204ac0eb006a 0xd601a8095050a 0x25628383dd027d 0xf2c1e8849d0a61) (w 0x1a441a383450922 0x12740628d3281d7 0xf441e280eb0f42 0x14a062c0350796)))) (q (q (q (w 0x1e0424e8d3309ca 0xf2c1e883c50672 0x1e143c38559006a 0x1b442cd87a30b62) (w 0x34cc06f83dc80a7 0x3e419c8781093a 0xf2c1e883c5006a 0x1e1c561803481bf)) (q (w 0x14c3c482910f42 0x14c04a866680a7 0xd1407c83390f02 0xd42ac83c5068e) (w 0x1b442d887850f0e 0xd2029c497018a 0x37c2e44095941a 0x141c26140c58ab2))) (q (q (w 0x180c0fa81670cce 0xd2434685950b1e 0x14c1a38345006a 0x3ae24f878481bf) (w 0x31606f87a3018a 0x1f6133807d0ae5 0xd2404485470069 0x3d60d1857081bf)) (q (w 0x1f423880450f11 0x1f601a83490112 0xd1c06f84d508fd 0x1f43c380890d0a) (w 0x12743d8405380a6 0x15a2029c0c500a6 0x114012407d8c22 0x129c3d8401b8036))))) (q (q (q (q (w 0x31bc3d04025812a 0x1e7c25387b1050a 0x941488789092e 0x127427e4025806a) (w 0xa3c1ea40958f62 0xd4c31940c5804a 0x1e7c06287b101d6 0xd40128787051e)) (q (w 0x88a06fc2910f12 0x8c06f878300a6 0x8e01287870522 0x45408b859b01e9) (w 0x1394001879f00a6 0x1e1c01a80890da2 0xf52044c783004a 0x1e1c04487b10006))) (q (q (w 0xdc0034089804a 0x139426b80ea81bf 0xa3c3cf80c50f62 0x1e1c01a8089024a) (w 0x30f2044c023004a 0x139426b8a2704b6 0x3ac029878306a6 0x943c38223006a)) (q (w 0x254044801b0046 0x6c1e283d10796 0x1e1200dc0250112 0x1284259879f1966) (w 0x12c43d884ab0f0e 0x6c44f80090f46 0x194c35685648037 0x3652011c26104c6)))) (q (q (q (w 0x9612e818d0caa 0x9e412381e10435 0x1d1c1fd403584ea 0xd2029c5450806) (w 0x1a6417d8db11ac2 0x1204005856a806b 0x25619d8ae48113 0x1c8a062c1990225)) (q (w 0x2447a40eb8406 0x19ec4be40f59206 0x2414d887081f3 0x8a411081ac822b) (w 0x63602c897a822f 0x6400a800f0035 0x564d488d8801f 0x24bc00cc4e100d1))) (q (q (w 0x2292034c2d908b2 0x9c098418f805a 0xb14121843d04be 0x359a013c71f0e6a) (w 0x174c47341318592 0x12ac05188ba832b 0x2b9c2c341998122 0x194c12282430246)) (q (w 0x22246da825f04c6 0x2446e837d11be 0x66412684b31152 0x24414d886d059a) (w 0xa120cac481032a 0x16a0cccb630d06 0x4445e08d610176 0xd443b587910332)))))) (q (q (q (q (q (w 0xc34c837d1436 0x237c444805500e6 0x15ac473848f10a6 0x239400189530902) (w 0x1e5c14240bb832a 0x44644481ed036e 0xa841d58117185d 0xef43018a890072)) (q (w 0x1a6455f8ced1ac2 0x40c088403986fa 0x26a42ea803900b6 0xc6c37487f905a6) (w 0x286c1e0873304d2 0x254c1be835100e6 0x222402a88e30176 0x15ac473800311be))) (q (q (w 0xe6240819511ca 0x36c439d81c112a5 0x1a6401c885305f6 0x12042b588e70006) (w 0x21b201cc19511ca 0x16e01c8055808a 0x22a205dc0390181 0x12a437c8179009e)) (q (w 0x35e467d80c905ce 0x2ec429814d072a 0xe4436829100b6 0x237c44480031176) (w 0x654472856b11ce 0x167c47140398902 0xdb42ba827b023a 0x175436185570d0a)))) (q (q (q (w 0x9fc0a18699181a 0x21b40ed82ef0d1e 0x9c444482850512 0x2394240856b11ce) (w 0x16e01c88dd032a 0x25a05dc1950375 0x22ec3428467056e 0x155c02d801b0176)) (q (w 0x76c17781650d1e 0x2224142828910da 0x15ac473803911ba 0x16e0ca88e50902) (w 0xc68e80750049 0xf940928c411ac2 0x1a6416686b3181a 0x8541438068804b))) (q (q (w 0x16c11f84f90356 0x3741f2802511b6 0x76c60682f50d66 0xa14144886d059a) (w 0x1a6446f888904e2 0x654472856b11ce 0x3292012c0390902 0x2c2c18182c513ae)) (q (w 0x104403482410d32 0x22240f1830511c6 0x94429802f11be 0x23942b588e70d32) (w 0x2d202dc481032a 0x16c013872b0a3a 0x237c44486df005e 0x239c01288530d32))))) (q (q (w 0x65447284810ad6 0x12a445480390ab2 0x7ec2aa40279176 0x1a6169805b85f6) (w 0x2224013829110da 0x94429803911be 0x2394240856b11ce 0x6544728003032a)) (w 0x4f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,8120885333),(2,9335079445721493610551),(3,2150148362716445149295238034014212),(4,2040039),(5,76472860089295311148228663),(7,14631420108),(8,72543814219039465530335367),(10,1135024761089998908),(12,309519165997558267718377357358),(13,9798992004),(15,123615616863447787264712722),(17,4612140933120600080404),(18,123157584019543),(19,125909114552407),(22,139102516093015),(23,67073900716079),(24,9335137994716412035158),(25,1044931881714614312),(26,37783064393052364340650006),(28,123152215310423),(29,139103321989175),(30,34088551882759),(32,454910296507867143),(33,14647106643980540108804),(34,1581096),(35,73753182904656193364574342),(36,436896998315597879),(40,74357387060083135437152273),(41,309514329777766464941046857760),(42,123151745286184),(43,309519165185860993329194672137),(44,1157564208629350464),(45,37782843032104238372585527),(46,563012081197359145),(50,131948576776265),(51,963875881762865213),(52,4612163456067411910711),(53,51130982113313),(54,2292174755704676234238833056997408),(55,9335137992516649533505),(56,495452587550908438),(57,68726389661775),(59,9335137999664482885833),(60,77380144830929266333835356),(61,1139528367697559616),(62,67077122310191),(63,477434891244937247),(64,13489668180),(67,68727060570167),(68,9334597489634342150199),(69,62129319690278),(72,2039860),(73,100067571884085),(74,1010193227790348134743839997960),(78,1139537163924963430),(82,153824579472831981679306806722807531585589),(84,4575342035962545569839),(87,97926681115946059326627910),(92,125357748215893),(94,4501284810151336230943),(95,68177841971287),(97,4612145421877625937973),(98,959370086669647924),(101,3911164655021236592681),(103,50583239622709),(104,954863183070994486),(106,963886880704634934),(107,1139528367697166352),(109,16711860310),(110,68723839303727),(111,2150148362716445149295238034038788),(113,50583239294995),(114,563003285440053279),(117,62129655111721),(118,2474706541639984282934696663859250),(119,17613751703668870946134825588492484612),(122,8053940326),(124,20273019110475671811813285494050471980),(125,3911146639524423172102),(127,954873078675644488),(132,436884901674164241),(133,16912449588),(134,123160135106767),(135,32040113311523071429369909),(137,1098981675118133300),(138,16710942784),(140,990909030104334388),(141,9335137994714801250492),(144,117660696887350),(148,8265105167024954974260),(149,50583239565331),(151,247725470450524196),(152,508942496181952557),(153,88859848194340626935234600),(154,1139534415145738326),(155,17614339910880350967769306588158156806),(156,17613609744132805971308148656397402116),(157,125905692565556),(158,125905155432500),(159,1004420928095117408),(160,35737148137504),(163,549464995813982215),(168,2251609938311388875172779078991902),(169,463901001746030623),(171,117653515976756),(172,10847144907794660253702),(173,563017579560869933),(174,1139537705760907317),(175,127005875298344),(176,508963389251969097),(177,9150611997831600210033),(179,819750800901324841),(180,1040397488982843444),(181,1085469776657268881),(182,9150666052579047833641),(185,9076798001586788524070),(190,37783101264014817108656174),(191,67627347927078),(192,8052379083746471807875246555832326),(193,76473561092628545931092036),(194,35737685008401),(195,4612194978517903646793),(196,508960090381541449),(197,9150666052578913615913),(198,76473450452714096868393024),(199,9334953287748799856712),(200,4169459592355054501933),(202,136904230830167),(203,131948576514089),(205,16948995738812707946740435164724346884),(207,76473450461726246140805320),(208,51131653275669),(210,123709420126292),(211,508963389520404553),(212,1139534415615606868),(213,33853944789819433645621292),(214,102266259734690),(215,122105418783589237803900960),(216,270246217769164845),(224,37783027504060120504393772),(225,53332421566496),(226,463918595274448927),(227,4169401061504159506485),(228,77380586962747860722294825),(229,136902620020800),(230,17614096571487847391846150227083321388),(231,277332120254960645426268094510),(232,68726725287989),(233,53332622778385),(236,17614096554156082120668584334258864148),(238,35738087759892),(239,30239925592079),(243,4058562949632722518030),(245,2150175605558407404426254113800233),(246,277331515718263861816842534956),(247,68723839262773),(249,563009331411722260),(251,2150150837085366486082543937691666),(253,563012080190849079),(256,68725651185700),(258,152464114477142015958780081212701322723377),(259,1139528367697477686),(261,1139543212379906212),(262,68727664648261),(263,212951378718396210411173224454),(264,62128715735087),(265,33854018585813373099032620),(268,2474731301045417291216056138186796),(270,277330607695589446404865884176),(274,9335137994714264248482),(275,463909248687333417),(277,53329938153505),(278,1139528365683712054),(279,17614137138785050578427537208484732958),(280,279807395833728110513388732462),(281,495452588222111785),(282,35738154827823),(284,117660696969302),(285,13503566162689428013134),(286,51682885427219),(293,279806488881108985259024113708),(295,12550823988),(297,17614197995914661580137761797780652076),(298,128108608659496),(299,1085494519158644788),(300,132506789404712),(306,12684927028),(307,16443547700),(309,128108608430120),(310,68723033874452),(311,3726625148993387438100),(312,1499176),(317,9003096605238333579460),(318,153825244147664717502069400768077677871108),(320,12953509940),(321,7181353014),(322,1499188),(323,68727060684848),(325,426024),(328,1581108),(330,139100906020916),(332,508963389319077961),(335,8032114009534794968867087099314217),(338,33539064520726),(340,8560329635047307460663),(342,32989308706842),(343,7181492262),(344,1085494519158989007),(345,8892344067254488653969),(348,75565944255605904046964895),(365,77380144848943668265959486),(366,109964115378230),(368,414377898989232148),(369,1139514621251829812),(370,68725987008577),(371,2150098845114873774626535595196422),(372,1139543211641413805),(373,216195324652363781),(377,562985691508899871),(384,17614218290706688381977924330357768212),(390,4888650045273899197649841059971124),(391,134698496589876),(394,2150098843603716459575852614696964),(395,1139536064412590180),(398,14905446628855503986720),(414,32038969464754120205443078),(423,4612122915423690072104),(424,68724644716614),(429,309517049787010576661472133124),(431,1010191112391524742975638306882),(432,900766659550552085),(433,11953940565911115702276),(435,9335016377178527531072),(436,3800484189480675614761),(439,954875284611965060),(440,116561185243190),(443,766339071902945662925369673117646375598877518547474825260),(450,4169428079253633032233),(451,17613609744133712887074324208645455876),(452,12027664488512367419398),(453,2535581006945192283979031268245550),(454,12027736550504854511622),(459,8322211925),(463,136354542321748),(464,76473561187221734990135458),(471,563012081533165641),(473,2150098845719558045365482201071620),(474,212945636062480596847296561156),(480,15053020595190753755202),(483,508960090381541455),(487,262463237818372264576912883718),(493,46733606707253),(494,2535578531065482733678245460910146),(497,32038821863774984626946052),(503,5839167541),(505,138552828133500),(506,486444291267928137),(507,563003285440045109),(508,1139537163924217958),(510,954868682508107837),(516,8892393620049025999012),(520,62128246087753),(521,563012082942648386),(522,1139542655241158743),(524,88255274455431388676268036),(525,1008922873152929845),(526,436901396831920160),(529,563009333156831302),(539,1139528367697281054),(540,508963386433019926),(542,68723436593188),(545,46733271162933),(547,8301998720050741059670),(556,8389492789),(560,309516142465402516294041174047),(562,963886876879142965),(565,328789163828887559),(580,2535563674878169320896394707845150),(583,463918594737496105),(585,144296839372812731837691380616004783882244),(586,53332018733109),(593,8389492801),(602,508942495712141344),(607,64080447601127274584899666),(608,4612140932571314167849),(609,8389509214),(614,67707741960663479440629905),(615,8560329682331609342039),(617,62128917176382),(619,454914145604149284),(622,32038969437732522441342982),(636,562979093835259945),(639,963886881375723584),(644,37480722248663321169739820),(646,123709286187092),(658,136353871233120),(667,4058720596511609569328),(668,51681207705638),(669,17614015441850944126937938658496708638),(671,4612194960923569856553),(678,1035945576267456614),(682,309518863655463425418335862844),(685,1153060608063275196),(691,9335178527112722612397),(693,1139533865389334624),(696,1062977070777794724),(699,20771459326486016259859031747656491028),(703,15100485704),(704,3800466180030908055591),(705,463901001746030614),(709,46733808115765),(710,262462633466165444101101944862),(713,1071984270166769830),(715,55531042119757),(721,138552894521440),(722,68727060865077),(724,65799321355020657353726916203624054788),(727,33854018585804027250196524),(730,30239120154646),(731,508942496182009897),(732,454910297112125460),(733,37783101322572059034271799),(742,37783064411067312673136702),(743,97926681115942210632744964),(744,139104663568484),(748,563012080190808105),(756,25995041347460474903707669),(757,20273019115432268041159133887186976812),(759,563003285440143392),(762,25995041360971273785868318),(763,574474001885821943890972172341),(772,53332153065504),(778,436900846203641888),(783,131957436039342),(784,131407076245678),(789,2398355985748178935849),(792,2535573579304956571697381873475628),(795,463910898357043207),(796,17614218290707897344691027106951602199),(798,118210385674304),(799,32039928803546089866297350),(812,247725470047789063),(813,1153060608667254972),(814,123151745466452),(815,508967238280945737),(816,9335178530961013309619),(827,103910358917175),(828,436896997912944672),(830,148380726114667955120609724848413004251156),(835,117662039146582),(836,14362280022),(845,61026586763311),(851,74357940935341591244529842),(852,98531217821736868141146180),(858,68726725247036),(859,67077793103919),(860,67624327634982),(861,53332488609865),(866,117662039064648),(867,463909248217432086),(869,463922444504735766),(879,68723168157741),(880,76473634987712128990503090),(887,53332153114677),(888,1769950938648330244),(889,1787965337157812228),(890,32038969437732522105798662),(891,1010193228270044560848354754626),(894,1842008532686258180),(895,486444291267928132),(898,1248992834102643217118120634384007391632236574),(899,4612235519709502054408),(901,3186967),(903,3252503),(904,68725986730004),(905,139104663568468),(906,3350807),(908,71335183677961896652873934),(912,262472608211071987804788867116),(915,9298113886226611609650),(918,68725987008578),(919,1139547059529613432),(921,3350823),(922,1769972931565568044),(923,68726725025851),(924,1783483730447679532),(925,563017027993190445),(926,1819512527466643500),(927,1842030525603495980),(933,14499618272979467206722),(934,14794766178158820032578),(935,1139536064413335652),(938,436895898267099168),(941,3252549),(942,1117010369560707136),(946,3252551),(947,3318087),(949,14942340130748496445506),(950,76473450452700903064961188),(951,14610298737421724516418),(952,224307217989731),(953,9445872508951535780027),(954,222108194734179),(958,1139537157682937943),(959,8388878357),(978,262472003526832780652107153414),(979,463909248217456662),(989,62129319952422),(998,262472607989688540922607214633),(1008,463922444504834121),(1015,35737282355232),(1017,307042076661112988414421516332),(1024,454900949786730537),(1040,14905446628855638204448),(1055,1130531065322324030),(1060,1491011),(1061,1117012568181407864),(1069,35738289045525),(1099,35737685065760),(1105,4362510367),(1112,1744450652739608897727085804568580),(1121,995357646566121545),(1147,463906499438485545),(1152,414377899861377029),(1160,35738154885151),(1163,8389378110),(1165,454896551404675113),(1167,6308913214),(1172,34088551882774),(1173,53331481927712),(1174,32039670540121858879045636),(1175,8389361724),(1176,168798831569560897371252786711065411289129),(1178,8053588008),(1183,4295393320),(1184,869299742987010207),(1186,8053850184),(1188,2292164849161604518157858751168516),(1193,6443139144),(1194,6443155528),(1198,4295409704),(1199,463926290647785513),(1204,8389509182),(1206,67076518060087),(1207,68725785501751),(1208,1992383480595044417540),(1209,262473513614020486333089488900),(1210,30240126828564),(1211,30240126607365),(1213,9445872508951536042172),(1214,262470492037476332793191841836),(1216,10773132750418941878293),(1218,5192923329947298464133601450803345),(1221,56630687973455),(1225,382836208453361669),(1228,9335052421375286984858),(1231,8560329690577946525758),(1232,5838921759),(1234,32989040254996),(1235,68727664812085),(1236,8389492796),(1238,512560070679870683213390626860),(1239,35737819299878),(1240,35737819324454),(1241,8265105224756295360654),(1251,3800466176181140906025),(1258,32989040255012),(1259,47832917008403),(1260,454914145604223049),(1261,53332018855968),(1262,9335097462319832735908),(1263,495452588020785190),(1264,34088551882790),(1265,53330676531248),(1268,136901412257846),(1269,30225949719762040749342724),(1271,454892702644117542),(1272,8389492828),(1274,9003096605238333579428),(1275,53332018872373),(1278,50583239688243),(1279,8412616123095850721344),(1280,1153027620231053373),(1282,68725987065921),(1285,414377898519330836),(1286,8389402677),(1291,8412616117598292582454),(1293,56630956449865),(1294,1819512527936528430),(1301,1085481321462227089),(1303,53332622876704),(1311,8389402684),(1319,508960088569339945),(1320,292764215905927199),(1321,53332153114689),(1322,6510313503),(1324,16710811732),(1326,508960090515800137),(1329,1008928926910283980),(1333,8389304373),(1338,9445818439365111021743),(1343,454910296507842580),(1344,4362469407),(1345,55528894382085),(1352,495452588557656105),(1355,62129655570480),(1360,72845455342103417342918672),(1363,9445872513900143747260),(1365,1080990368634101844),(1366,463918595878494230),(1373,8389304385),(1376,9335151509363249086587),(1378,1139516821281816738),(1386,68723839262751),(1389,454896551270432809),(1394,508960089106317320),(1395,2150190453584585897409895756611588),(1398,954849988058800183),(1400,6510305342),(1403,2535563671855448907461402672087084),(1405,153825243944835673332837173212984465571846),(1406,62128782958640),(1410,53332421550148),(1411,6510305312),(1413,6308716599),(1425,3691388975),(1426,391843407506776071),(1427,7382458423),(1428,508960089911697440),(1429,138553766846531),(1433,68725651243067),(1446,2287643990610569142309),(1451,110621214004751793209720878),(1453,463909248888660009),(1454,62129319927895),(1458,56631425687559),(1461,454917440850272261),(1466,72844864969723063644454928),(1471,6308765755),(1477,103908211408928),(1480,454899300049428500),(1481,68723839295520),(1484,22542538678277),(1487,26391030702085),(1495,5719867316400044381368080465543180),(1507,8389255239),(1508,9335151509363249086651),(1510,9445818439365111021713),(1512,116004651442244),(1514,999912929481711761),(1515,74357793388417197140197542),(1518,14942340134597927993410),(1519,14610298741271156064322),(1520,8228216242957416915008),(1536,3911146640623465406505),(1539,56631426162767),(1544,53332622876737),(1545,7674764365755724210308),(1555,68725315878991),(1556,4169401049959085973511),(1560,121502545199136),(1566,454914145604149268),(1567,35737819299862),(1569,35738154885168),(1570,8389402689),(1572,67),(1575,53330676514871),(1576,53330676473909),(1577,9335137992517187502225),(1587,436884901674221599),(1588,508967236401635369),(1591,563003285574262839),(1592,35737685082132),(1593,68723168157716),(1594,932349588282794129),(1596,35737819324438),(1601,53330676531260),(1609,262470492037476332793527459884),(1612,4612235519709502054470),(1617,633901773896676362166604251298),(1618,170161456337575601869779096912309474443270),(1619,563017029805056045),(1623,9335169515514951745656),(1627,68723839320095),(1640,563012082606809141),(1641,454892702778163205),(1651,33539064520742),(1652,1819512527668027438),(1657,54432000286740),(1659,508962288800735305),(1663,2150098843603716500108249126813702),(1664,62128917241873),(1667,110016824881920224040419396),(1669,62127776063527),(1671,2515298598550835422096582739853378),(1673,84023517582450822507380754),(1674,32989308690452),(1678,262472003526792244406432153644),(1680,14295171158),(1683,16912310364),(1687,508967237542551600),(1693,633901773675279406685503455420),(1694,454892702778335252),(1695,14161494171),(1697,67077793480783),(1698,963883583378350223),(1700,262470492295739760873408970758),(1702,68725181481013),(1703,46733606690866),(1711,391853304319385607),(1712,563017030409134125),(1719,29140078370836),(1720,136902083084340),(1722,62129789599789),(1723,136352394838070),(1724,463904850171043881),(1726,508963389251854384),(1734,262474118076930293647676858374),(1739,1819512527936544812),(1746,42540427911505465924779328036943560866),(1751,1085481871150932113),(1752,67077591801911),(1754,292763115857453076),(1758,105561505751093),(1773,14905446623357811671084),(1780,30240126918697),(1789,1002757728983297929059017834500),(1791,463922444504735799),(1796,109963444289600)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2691904 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x178c2eb8d1d0475 0x116439f879d0d32 0x1b7c01388db11be 0xe44448699005e) (w 0x654472856b11ce 0x1d601288530902 0x10c669812d16d5 0x146c5e38651091a)) (q (w 0x237c39c8075184e 0x90436f802711b6 0x214c4448699005e 0x23942b588e7004a) (w 0x3292021c481032a 0xb1428d89d7007a 0x9040218b0b0606 0x214c34c88df1112))) (q (q (w 0x12042b588e7004a 0x73a021c19511ca 0xb0439b81fb0bc6 0x1d634c8db10326) (w 0x36c40fd80dd0b5d 0xb4c17d86990e76 0x25b428a851b00ea 0x236c021829110da)) (q (w 0xe40128853004e 0x15ac47388890d32 0x960ca88e50902 0x9e015802912e9) (w 0x872015c2c51a29 0xc544f781790096 0xb5416184dd0132 0x246c0928d3d025e)))) (q (q (q (w 0x282a01cc2411506 0x10e09280a309ce 0x1d8c2c383b70711 0x1bc43288ae713d6) (w 0x48c4fb847b01c6 0xb8416a82c31416 0x46c0cf404b8146 0x166c2f88da512f6)) (q (w 0x5344ef4075844a 0x2d601d82dc812f 0x2ee434803b06e1 0x3062f882850619) (w 0x241a064c0251195 0xc400241039b7a 0x2b40aa86c68223 0x25dc57241178702))) (q (q (w 0x6ac0f9411b804e 0x19cc089402b8056 0x6a091c2670ade 0x3600b800d0026) (w 0x4da009c1070385 0x75c193803d0366 0x294408082f918ce 0x46c2198948802f)) (q (w 0x1b200dc2691092 0x21242738c11083a 0x30a2036cb2904d2 0xdec1d541018702) (w 0x1a9a096c429009a 0x2e7c480412f849e 0x92422f8656826f 0x596175817a82ab))))) (q (q (q (q (w 0x9da0c9c291108d 0x6aa0cac249010a 0x66635986b109de 0x13e20cec04d1a91) (w 0x6fc35741a38482 0xb1459941b38d66 0x6ee148886e836f 0xb4c50284ed00a5)) (q (w 0x3f43e44053820e 0x11443440fd820e 0x70e0228866837f 0x30f4505841905c1) (w 0x14d40c080010146 0x1dac5ef872513b6 0x142c28887551892 0x36c402288728003))) (q (q (w 0x42e585c70506 0x342000ca2f0902 0x73e1658c4f04e2 0x6d45d741d78a8a) (w 0x14d417a8d970132 0x225c0eb832703b2 0x1c5c02288690596 0x2f7428885130e9a)) (q (w 0x2c1c49588811182 0x6fc0e78540836b 0x70a000c001036a 0xd844fb865518e2) (w 0xa0a000c001114a 0x6d62e585c71b62 0x70e184869b0db5 0x1c3423d80270de1)))) (q (q (q (w 0x312401e8d130bd2 0x1aa20e7c12b0482 0x9843b387710abe 0x21439887330cae) (w 0x181400d8159011e 0x342c12086a1164e 0x23e11580008037 0x23a0acc1070001)) (q (w 0x732035c00100d6 0x8bc23d845d05aa 0x1aec05189f70886 0x3f4433887301c2) (w 0x14ea07ec2691092 0x11407e41cd869a 0x4047815900d6 0x41c0df406b8902))) (q (q (w 0x3e2000c00100d6 0x193422e82c3069a 0x27dc170847b0d76 0x10cc05184e71ade) (w 0x1f44be406b9892 0x193422e82c3069a 0x1aec170847b19e6 0x139c0518d6f13ee)) (q (w 0x1ae624806b11f2 0x1814328814f0b09 0x22cc45689f70096 0x31242ac806b01fe) (w 0x12e00084810506 0x1ae08080a301f5 0x23ba03ec04311d1 0x22aa035c36900d6)))))) (q (q (q (q (q (w 0x12c03e806b0086 0x12e24082830002 0x117405282c301f1 0x27dc35d82e10c9a) (w 0x10cc27380a31ade 0x120414180011892 0x21da025c04b0af2 0x12c42e84950512)) (q (w 0x213424a8e088097 0x6741d5404b8096 0x35245e8406b874e 0x1340a7817880fb) (w 0xe0403e8490811f 0xaec3b6407d86ea 0x25f2052c34b023a 0xd34161804d028e))) (q (q (w 0x11ec170863f0c9a 0x142c0518d6f13ee 0x1b540f2858c81f3 0xb84326891f0586) (w 0x28c6b789f714aa 0x120414186bb01f2 0x462484e7092a 0x22dc052886681f3)) (q (w 0x11ec50582e11156 0xd840218a6b092a 0x402580f901fe 0x18ac01e83b28097) (w 0x3e60da8de905f6 0x35bc4fb81cd08f5 0x3ee52a86bb0146 0x110c4ba80a508f5)))) (q (q (q (w 0x2e469388730146 0x4ac07c80fb00ca 0x264c624848109ce 0x22ca032c0010096) (w 0x19f41ec876d0c5a 0x1b4c5ee811d0696 0x219c0e782bb0a22 0x33a44ba847b1156)) (q (w 0xf6c221810f14aa 0x1c9c6f480431ade 0x19445780ff06c2 0x3124240804b0482) (w 0x80c697404b8002 0x19bc33040658c1a 0x2e62408d20814b 0x3ee27380f9918e))) (q (q (w 0x3ec273848114b1 0x3ec250852481f7 0x21b4272887a81f7 0x4ae273886881fb) (w 0x79a07ec0fd10d1 0x51e18481df1a16 0x7b20acc21d02f5 0x11ec357845d069a)) (q (w 0x29ac463419d88ea 0x6b600681ac837f 0x2b120e6c00d1281 0x3417141d7801a) (w 0x77e0068ca283b7 0x26120f1c00d0741 0x3415941e5801a 0x7a6006822483cf))))) (q (q (q (q (w 0x1d20b5c00d02d5 0xb0c4b9400d801a 0x110c130802f05aa 0x11ea03ac2410146) (w 0xb54051897d069a 0x14f428585110586 0x3ec6f484330886 0x35dc45a889d1206)) (q (w 0x7d613788f083e7 0x242c47281f301f1 0x6fa0f9c879126a 0x7ca05cc90f0172) (w 0x3ec2a241bf893e 0x22d40df8433020e 0x127424f88e51216 0x18840fc8336837f))) (q (q (w 0x34ec08683eb0c8e 0x17440f485f1031a 0xb64487410d80b2 0x33c15d810d031b) (w 0x11b449a836911e2 0x22d40df80fb01f2 0x7d2067c8fb10f2 0x3e423680a3001a)) (q (w 0x21e445a81bf00b2 0x2e606789350172 0x2e2067ccaf05d1 0x27c45840b9893a) (w 0xb8207cc2410132 0x125c46380a30596 0x2e624f80fb0172 0x1bca07dc2171af9)))) (q (q (q (w 0x213a056c0ad014e 0x128405c410d851a 0x26cc20f8d448173 0x8f417389d4837f) (w 0x143c120837f04ea 0x2e446b828910be 0x143c246889d1206 0x21e405c88d7116a)) (q (w 0x243c39784a9126a 0x12a439741f38172 0x28340f941f5921e 0x2e437788d683e7) (w 0x235a0fcc4a9118e 0x212a0fdc0b91a02 0x159c2fd81ad0572 0x166433186690d92))) (q (q (w 0x187c2c9818b0aae 0x31d40b381d7195e 0x1c4c3978011099a 0x6fc46b8397121e) (w 0xcd446181e4837f 0xa2429981bf0666 0x23ec1cb890f0e26 0x22d448588d702c2)) (q (w 0x17f40c58bd6837f 0x77c32d855b0cc6 0xcbc00881671186 0xc4c19881cd065a) (w 0x14cc0fd87bf037e 0x217c05887d7126a 0x1c4c43c81f30512 0x58447d8397121e))))))) (q (q (q (q (q (q (w 0x22d448580b911ae 0x2f3426681d68023 0x28ac0674167846e 0x8dc3978167039a) (w 0x143c0e987bf019f 0x243c29988d7116a 0x1f5c00880590172 0x21e4144885f0162)) (q (w 0x2e446b890f03e6 0x2e4487872f0952 0x3642a14011947e 0x242c00884330a1e) (w 0x62405c88d7116a 0x2e446b88b51216 0x78c0e68a748163 0x2e4067416785d2))) (q (q (w 0x33c0e987be819f 0x1f5c45a850f00b2 0x14cc144885f1342 0x2c443c80b911ae) (w 0x2e40fa8011031a 0x3144008c01105b2 0x164138885e80b3 0x240c44e87cc80b3)) (q (w 0x16405c88d7116a 0xe7a008c1f90022 0x239405c88d707de 0x286c6a440118022) (w 0x98202cc45b08e6 0x2c60fb825d067a 0x21a2067c7f301d5 0x24c454b40eb8536)))) (q (q (q (w 0x62610a860516ba 0x420c5c75b0b9d 0x12ac075418d8956 0x314408640eb8022) (w 0x3ae00880eb031a 0x2445f89c70219 0x63625488b6821b 0x4407584b10191)) (q (w 0x2e434483ef0172 0x90434d81468023 0x3ae01e8d8c8173 0x23120a3c3e10d51) (w 0x7c3b441bf8096 0xfe447e401f8d52 0x36c401d8872839b 0x172c2e38283120e))) (q (q (w 0x4d609a886a8077 0x2322067c0cf12f9 0x4d446c40bb8176 0xe040a78588826b) (w 0xf3c32780a8829f 0x16e20ebc01104be 0x3a448b41df8c9a 0x10bc31c40e781ce)) (q (w 0x12d40e18afd0d3e 0x4459180a90172 0x269406383268387 0x70c6c682bd055a) (w 0xbec61f8131007a 0x22e2063c241135e 0x133a098c8bb0002 0x12c45f415f82be))))) (q (q (q (q (w 0x78e02588c88387 0x79616b85e51351 0x21820f9c04b109d 0xd9c43d41f5845a) (w 0x566573815883ef 0x2c1c5ee86150ed5 0x6e44ba41f99256 0x41c0fc41fb934a)) (q (w 0xb240d88c42842f 0x1a6468e83768363 0x33606682ac8437 0xd4403981c10c61) (w 0x1ad2039ca1b06fa 0x10b427483a707c2 0xbd41f2821a8383 0x15544d4892f01ba))) (q (q (w 0x2bc211835e8437 0xdf400880030356 0x702057c73f0ebe 0xdf462480af05b2) (w 0x66e0cd89e0815f 0x70612182c304bd 0x22ea10ec1351195 0x3ac4d8421f8176)) (q (w 0x48443540eb85f6 0x50c283899e8243 0x88617d89b10bee 0x2292111c04b1149) (w 0x2342112c8a7072e 0x2d445440bf817e 0xec46f40b590ce 0xc01680ba8077)))) (q (q (q (w 0x229a114c56b043a 0x56c653418f831e 0x8ae223886a82b7 0x42015c26d0055) (w 0xbbc0e7422d8afe 0x1bc10e422f89aa 0x30a11bc0c911b2 0x30c428423b9892)) (q (w 0x8aa11fcc4904e2 0x8dc11f824d894e 0x93e00880c911aa 0x312445180f918e1) (w 0x94617d803d0482 0x214a127c49d049d 0x93c02a827104a2 0x9c41288850849f))) (q (q (w 0x23342d2821d04bb 0x97e24e821d849e 0x22a41c8826b0441 0x33441388853018e) (w 0x237c10e824f1892 0x31e12f88db11ba 0x94a10ecc490825 0x33dc22e824b0152)) (q (w 0x7ec0e085b90c9a 0xd4c0088c490146 0x97c06380548153 0x31e138885080ab) (w 0x127412e824d0021 0x7432680748443 0x15cc1a5836f08ee 0x28c4ba811d13ba)))))) (q (q (q (q (q (w 0x29ac473867f0ab2 0x9c442984971176 0x237412a849f0aae 0x15411080c911be) (w 0x1562538024803b 0x9c406a4221803a 0x4400e84810442 0x8ec0ae83f28497)) (q (w 0x1d7211dc01d0902 0x92c110823b008a 0x4400e84810d26 0x884253854c8443) (w 0x4400e8481004a 0x31e24b80c6803b 0x57e0af8a0d03e9 0x15e400e848104aa))) (q (q (w 0x86a110c011018e 0x7d416681e519a2 0x8841388855109a 0x15e408184811892) (w 0x4418d80c7005a 0x86c135815e8437 0x15e400e80c70902 0x5c00e40c78022)) (q (w 0x15e4628801c802f 0xd3c43d40c7818e 0x114008801d005a 0x31c4ae8579018e) (w 0x86e24b886a82bf 0x31e022815f018e 0x31bc434804910cd 0x12411f886a8093)))) (q (q (q (w 0x1260638579003a 0x82c01781df1199 0x17d40ee811d01d6 0xaa401e8131041e) (w 0x1ec17d807f0362 0x1241f98225017e 0x742998c4904b2 0xbe00880c70af2)) (q (w 0x275c08d82110335 0x7462484150a1e 0x25f20afc2fb0022 0x134c00d84e30172) (w 0x4c446a81cf0866 0x26bc01e8af102be 0x1fc17d81b118f2 0x1241f98225017e))) (q (q (w 0x904624802f09fe 0x31c2bc801d0a66 0x30c27f401b8022 0x14da017c0111892) (w 0xcc07581fd03c2 0x17a40e7811d03ba 0xaa40a188b90bea 0x5c17d81b1135e)) (q (w 0xbc1f980bf00f6 0x15e400e801b04d6 0x5e0088241018e 0x5c000c49f0001) (w 0x1140638579003a 0x211c1fb884e802f 0x74063801704e2 0x6e06383f30af2))))) (q (q (q (q (w 0x5c00d8271040d 0x1b940064017818e 0x402280168037 0x62bc801d018e) (w 0x1d2a00bc4a70191 0xd44099872b1436 0x2134261837d0c1e 0x143c1a7885710b2)) (q (w 0x5c017c0011892 0x1262878dfe8067 0x7340fa88b7002e 0x4401680010066) (w 0x1a1a019c2710952 0x21aa05cc033141a 0x7e2019c03304a2 0x11401940c3820a))) (q (q (w 0x31e13881f48067 0xce00880b90066 0x8940fa80490111 0x12600883f3039a) (w 0x1b7c46080731149 0xbc00e80d50006 0x40198c490092 0x7bc3ae401d8022)) (q (w 0x44019869301aa 0x143c2c08538805f 0x7d403d808105f6 0xbc1f981cd072e) (w 0x7401980110002 0x1192000c271008a 0x22e200ec0010066 0x31c019800107b6)))) (q (q (q (w 0x1ea000c011003a 0x400e83f3008a 0x144c08740018066 0xbe24b8000803b) (w 0x942019c49d10a5 0xcc024c0010902 0x12424a884e80e7 0x312400e4049805e)) (q (w 0x211c017886910e6 0xd6403a401d8092 0x11ec326853b004e 0x139c4fb81fb0a22) (w 0x312400e80a3021e 0x211c00088730902 0x76017804910d2 0x7431e800100e6))) (q (q (w 0x125c20d40018002 0x114000401d893a 0x3144434400184e2 0x21b2013c04b109e) (w 0xbe240885304a2 0xbc24b849f004d 0x41c0fc831c804f 0x21a4017c0011892)) (q (w 0x8d2022c04b0446 0x2372024c00103fe 0x238c1d5820b180e 0x112039cd4306f6) (w 0x127c01382690506 0x18da022c481092e 0x1340394075809a 0x137c46d850912fa)))))))) (q (q (q (q (q (q (q (w 0x239c1a683cf023a 0x194c1218db51722 0x12413182e10c9e 0x353c0518a6b0b16) (w 0x22ec0008c490596 0x125c022886d12aa 0x120401382690506 0x1160c28000804f)) (q (w 0x33fc35082c30179 0x196413a86f5014e 0x462482410616 0x9e24e802680e7) (w 0x237442981530fa5 0x1b4c37b40818002 0x142c0e7873f0cfa 0x139c0fd81c10a22))) (q (q (w 0x37a462480a3021e 0x2bb46bc40b98002 0x127c00081c30096 0x20624e8081092e) (w 0x7a405eca010885 0x3ae0e188dc818f 0x127424f81e311cd 0xe040c5410f892e)) (q (w 0x47c67f873901be 0x26944ea8099013e 0xc0c0f483370576 0x257c46088bd05de) (w 0x70c02585831af2 0x127c2408c490446 0x9c37280011bd2 0x236c17780c68263)))) (q (q (q (w 0x237445d83691af2 0x43c372813112aa 0x9c240849d092e 0x183c54840c78002) (w 0x23a098c001178e 0x2bdc2bb818104b6 0xc0c39c81990262 0x237c46e83691af2)) (q (w 0x125c50689551176 0x31246f48699093a 0x31c0d186230902 0x1cfc04a40c78002) (w 0x7ec0e0817102de 0xf457880f909ba 0x37a462484d313c2 0x20c023403d8002))) (q (q (w 0x3dc2ea855100be 0x35d43d980070cfe 0x22f4283865f0b0a 0x3ec08084330236) (w 0x88c02587bb0c0a 0x160c24f8481037e 0xbbc0a682af12be 0xc02023c0011af2)) (q (w 0x1944051847509e2 0x1814548858506f2 0x255410f88e30f76 0x31240a682af008e) (w 0x1274000831b0902 0x43c01380e1092e 0x127424f80ea808f 0x53c0c0405f892e))))) (q (q (q (q (w 0x22ec4718af70c0a 0x4c439c8a0d12aa 0x11c15783030346 0x20402f814d1af2) (w 0x31246f4849d092e 0x4063816d0902 0x11e24f80110d26 0x125c429849f03e5)) (q (w 0x11e023805f893a 0x22f2040c0730fb1 0x6fc372800d0072 0x230402380011892) (w 0x127c02580270636 0x51c2844083892e 0x197c6ba87650462 0x144428586d3053e))) (q (q (w 0x10cc01e81c70606 0x120462488c90106 0x37a411180470af2 0x12c46080730002) (w 0x12e506849f092e 0x1274471801b11b5 0x238c37281c88037 0xc6c24e80b50036)) (q (w 0x11c000849f004e 0x20200dc04b092e 0x12c10f801b120e 0x20e013831b092e) (w 0x1b6c34f860b053d 0x46248b0b0db2 0x14641c68afa812b 0x1bf43b480950a42)))) (q (q (q (w 0x196449480a7015a 0x127405a87d30616 0x15e424f8c490102 0x264c2408241008e) (w 0xc6c24b804b043e 0xec0418001004e 0x168a040c4810096 0x125c025821f0036)) (q (w 0x266200dc0270636 0x1b8404980f3045e 0x38424084690a56 0x193422e85ea8107) (w 0x14242ba834b08ee 0x19fc62483d70bf6 0xc4469f80f08127 0xe4c5ea80630922))) (q (q (w 0x20c049813f001e 0x19fc028811d0f6e 0xb5416189750aae 0x2a422180a311b6) (w 0x6c087849d016a 0x87c6f4803b0102 0x127c013831b0902 0x11c34680110002)) (q (w 0x7200dc04b092e 0x6e02f801b0096 0x6e00d8289004d 0x443e8802d0fb1) (w 0x7dc008401d8036 0xb2c31540278036 0x9c000803b85f6 0x4400d81f508da)))))) (q (q (q (q (q (w 0x6c05f8072804f 0x8f405840478022 0x3124592850f1616 0x904008801b017e) (w 0x2d5a025c0011bd2 0x1a5c3ca86bb1af2 0x2a9c39a84d505de 0xb541618167066e)) (q (w 0x1b940008de90576 0x30c0ac405183d2 0x35e406f83030e7a 0x47c10581cd0b06) (w 0x275404c809f023a 0x12a44538051134a 0x312446a8039062e 0x37a4023801d017e))) (q (q (w 0xc6c02588d90d02 0x7600d80110002 0x2b94026817509b9 0x35d411880cf07c2) (w 0x142c3698d2f0cbe 0xf40e383030a22 0x7425488a70866 0x46248de90096)) (q (w 0x11c008801b017e 0x9c008801b03ea 0x7400d8016803b 0x7600d8017141a) (w 0x9e62482d902f9 0x1bd404c809f04f9 0x9045928c4918e6 0x1bcc2d440398002)))) (q (q (q (w 0x1cc06a403d9892 0x4400e801b017e 0x27408e820a808f 0x22e400088f70bea) (w 0xbbc05e404d8036 0x7a400681cd1af2 0x4026807b0dca 0x6c45c83f30022)) (q (w 0x340218316801b 0x35400088b911aa 0x7400d83f30022 0x32406a80470096) (w 0x2834008801b003a 0x2352006c01b0192 0x11e00d8043846e 0x8a447b809d02ba))) (q (q (w 0x14cc06a800107e6 0x6c008801d001a 0x3540f7822a809b 0x6c008801d001a) (w 0x33467f400d809a 0xb6437a8099125e 0x9045928c4918e6 0x35400680031182)) (q (w 0x7400d804d0002 0x2344039400d8022 0x4400d801d01aa 0x3405c80d4809b) (w 0x7445c88d10192 0x136026801b0022 0x3240268a0d0095 0x4400d801d01aa))))) (q (q (q (q (w 0x12c128822a8097 0x4400d801d01aa 0x401d821e809b 0x32c01c403b8a66) (w 0x134001803b1182 0x7406a800d0096 0x3600880010036 0x6c468802f0d89)) (q (w 0x22e400682690242 0x6c0d2801b0192 0x1254144807a803b 0x11b446c800d0192) (w 0x33a017c01b003a 0xb8409683df09be 0x75c25782250b16 0xb2c1218b911b6a))) (q (q (w 0x8ac0238d4f0146 0x74236802f0a66 0x234400880011892 0x5c622801d8036) (w 0x283400e402f8036 0xbc00d886b0472 0xbc6a688b8805f 0x7600d801d05b2)) (q (w 0x4400e802d0319 0xbe00d80c9141a 0x1bf456d83631abd 0x1d6c04f80990486) (w 0xf043b781d912fa 0x24ac0a0867903fe 0xb2c0838103112e 0xc624831b0026)))) (q (q (q (w 0x6c064802d0002 0x4e0178011003a 0xdf405781490b0d 0xbc43b840910e2) (w 0x17540db815b0206 0x4744d3864b03a2 0x13b4260886f0402 0x416c801b0192)) (q (w 0x4400e802d10f6 0x11ac01e40398026 0xf1c2ee8d0b0406 0x26401c8433004e) (w 0x13b438881d1013e 0x443d810305b2 0x7400d80c9005a 0xa24009802f0022))) (q (q (w 0x2e4c0d54013801a 0x13d401580d30282 0x422c892f01ba 0xbd400c402785b2) (w 0x116449780dd050e 0x85429f82d91892 0x129c00940198002 0x182439085408027)) (q (w 0xb2c08380490282 0x143c5bf88c11892 0x4c000801b0192 0xae008801d0006) (w 0x31c45b2809f12e1 0x1b2c32a865108c6 0xe740068269097e 0x740018013038a))))))) (q (q (q (q (q (q (w 0x79c0d4402f8022 0x35c017850718a6 0x15340e28437008a 0x232400d822d02ba) (w 0x740018013118a 0xbe01585330022 0x64201cc22d0055 0x2aac14c81890ca6)) (q (w 0xe40ae84110a9a 0x400d8c490ab2 0x7400180131192 0x14cc01786230022) (w 0x69c2a6403b8056 0xec45e803902ba 0x2324017802b0a66 0x7400180130036))) (q (q (w 0x1564013402b8022 0x9146fd40278056 0x10f439e80290caa 0x7944008adb0046) (w 0x3744608c49024a 0x4c34c82cd0d66 0x44000801d0006 0x6401340018056)) (q (w 0x4c0158001117a 0x6008801d0006 0x4c000828909fd 0x600d8011001a) (w 0x1bc2006ca1d03d5 0x1c14386820902ca 0xe04123808d016e 0x2d6c30889af04f2)))) (q (q (q (w 0x3124119860f029a 0x7c45ea401185f6 0x25b438c81ad0a0e 0x1a5c35186a5107e) (w 0x9ec132847d0d92 0x166c2ab82570416 0x1f443da8011039a 0x99c17d807f0212)) (q (w 0x188c0fa80bf1892 0xd9c14285f1046e 0x12a4236818f0522 0x125c085802d0516) (w 0x293c46a40138002 0x11b41b3802d0033 0xa140fa8013002e 0x125c08582910516))) (q (q (w 0x414540138002 0x760838c308037 0x136c16782bf1359 0xc9c42581ad09d6) (w 0x1b2435186a50a82 0xdac083801d0cee 0x312447d825704f6 0x3d417d85f10a1e)) (q (w 0x400d8267138e 0x9e00082848047 0x12ac011828510bd 0x5a44f140238002) (w 0x242c10a816111f6 0x8c00d84a9116a 0x5c34484ab0002 0x5c6b88878802f))))) (q (q (q (q (w 0xa4408584970026 0x409740138002 0x312403f8010802f 0x414a87728047) (w 0x86c62280128053 0xac24b86868057 0x9a4424872c8057 0xae01580550026)) (q (w 0x9a442486050b75 0x9d424180ec805f 0x9a4424838b048e 0x15a01cc5150d32) (w 0x1c1c4d48485054a 0x245c01c85dd1932 0x1834208802f0d32 0xe613488490b76))) (q (q (w 0xae00082910055 0x9e413a81451bb5 0x2e4c10c896e8077 0x55a01ec6990fde) (w 0xac24b80458002 0x312439680c88057 0x129c009802b0902 0x22cc083806c8027)) (q (w 0x4029810a8057 0x1c543b440479092 0x9245b28389016e 0x26bc13c860f0af6) (w 0x534119802316b6 0x2082011c1b505f6 0x22b4024c107042e 0x1fc31180230097)))) (q (q (q (w 0x2f240d6404d836a 0x95c30c826500a3 0x99c0cf80c10416 0x14e00085f10026) (w 0x24ac58387ef0019 0x8a006c107042e 0x8e0a682af00fe 0x17c413389f50099)) (q (w 0x23d4025404d8002 0x76c02840238046 0x8c0cf80c10c32 0x11c2f8804d0276) (w 0x4c311884904ce 0x32011c001093e 0x216442680d10d76 0x2124009849f0046))) (q (q (w 0x1e44b440238036 0x14cc08586e909ca 0xf5c609404b8002 0x2f7409d813d03fa) (w 0x41c41081230652 0x12c2f881db0252 0xbec2d884531b5e 0x1f4442881090f6a)) (q (w 0xc6c00d88d100fe 0x212400988b90a66 0x229a025c0010046 0x2144468804b0092) (w 0x8e00d88490046 0x62025c21513c5 0x66011801b093e 0x4c0cb80491149)))))) (q (q (q (q (q (w 0x134024802a809b 0xbec57881971092 0x66011801b0032 0x2134697860b0019) (w 0x11442e8215093e 0x6c424801910b2 0x449f400d8046 0x4c148812a8033)) (q (w 0x1dfc2f740238002 0x6cc285819d03da 0x3f41ee86bb13e2 0x1564434886710e6) (w 0x4c08586990a66 0x12600082910002 0x193c0bf86cf04e5 0xd2c0b98472809b))) (q (q (w 0x2942ba83f114c6 0x99c08986690ce6 0x24b2028c0010026 0x1f45cc8be107ae) (w 0x11ec2398b0500ea 0x15441a581550b0e 0x99c2b785710cca 0x534439801310d2)) (q (w 0x10d455040558002 0x41488057884a 0x3c26886c080bf 0x36bc51580f10c76) (w 0x4143d7816b00c2 0x4148805f0a8a 0xa4402b886680bf 0x113c6d740578002)))) (q (q (q (w 0x15c2a281050f5e 0x4148886700be 0x14f40e98b7480bf 0x41488a550f92) (w 0xb6c227850080c7 0x3dc07882ef0996 0x4143d7816b00c2 0x17c35e80570a8a)) (q (w 0xa5402a80630a0e 0x534026805103b6 0x14cc13389f510e2 0x1aec52a87c90be2) (w 0xa4443488670046 0x14f2026c0010026 0x9e43d386d30746 0x1bc438680b700e2))) (q (q (w 0x5e431f804f032a 0x14635d814d011e 0x474028805310e1 0x21cc0118a55009a) (w 0x124148886910ce 0x188c00d8193093e 0x12600088490026 0x136000829110d5)) (q (w 0x1c3c04282471a25 0x19f44be8c930076 0x1aec5ee8bdf0a16 0x3940c389f100ba) (w 0x14cc08580fd075e 0x21a4032843310e6 0x654003403b8002 0x25c6ba863f1732))))) (q (q (q (q (w 0x1814080814d0872 0x7a003c6bb0866 0x9e200fc47b0136 0x1bcc035814b007e) (w 0x1dd436686d302aa 0xd343b58d0f17be 0x142c003801f06aa 0x1aac01186bb14ba)) (q (w 0x127c43384330076 0x21a443988770032 0x64c42485590522 0x3402680490026) (w 0xa4443c40078002 0x123c154877c801b 0x271c3be859b05f6 0x12040098c6f07e6))) (q (q (w 0x6c240801301aa 0x12c20a4023800e 0x4c63782fb07e6 0xc427403b8902) (w 0x1c011801b0076 0x294c46340238026 0x8e00380130046 0x4c240829109fd)) (q (w 0x3401180070002 0x404880010046 0xbec0a6808a800f 0x8e1cb80da801b) (w 0xbec65b848f0911 0x22424e81108077 0xec0858077114a 0x212400d82330c06)))) (q (q (q (w 0x21a400388bb1182 0xee00080130522 0x1dc037800b0449 0xa40d686190182) (w 0x95c009810b0dc6 0xff42aa400b8002 0xec17d88bf0016 0xa4443484b1118e)) (q (w 0x4c46088c51176 0x2e00080071092 0x76a014c00104cd 0x4187403b8002) (w 0x12e00082808093 0xc32028c0010231 0x408540538002 0x15e000825680ab))) (q (q (w 0x30202ec0010521 0x44c0405f8002 0x18e00080c480c3 0xca2000c0010375) (w 0x19617d8c4301b2 0x28432a84f108f1 0xafc139897d06aa 0x146430882090272)) (q (w 0x14e41bc8a811222 0x89c00883810466 0xbec0a688df1152 0x8dc424849f093a) (w 0x6c003800b072e 0x1c02e82370c7a 0x2352035c00b072e 0x1ac471806f893a))))))))) (q (q (q (q (q (q (w 0x1ae0058397000e 0x26bc6a48af713f9 0x39c053873b05e6 0x183c08b85b50a32) (w 0xbec00889170c22 0x237c0a682330d32 0x94436849f1152 0x2c00388490192)) (q (w 0x4602e801b00d6 0x1bcc1068b9908f1 0x1c1457b873908c2 0x55432a8247007e) (w 0x15ec4d782790e76 0x8cc5ad86110c1e 0xc3ae869905f6 0x960a68693055e))) (q (q (w 0x11dc2778b9906b5 0x2ac24387a500b2 0x2ab4481837d0166 0x53425889451316) (w 0x94003868908b6 0x1274009884900ba 0x2c035801b0022 0x1b5c01d8ac08023)) (q (w 0x17c0cf86030c32 0xee00980290be2 0x16bc00b81d50359 0x17542f98737001e) (w 0x1cec301840d00a6 0x15434c896912de 0x21b424f82fb0076 0x15c02e82b10d1a)))) (q (q (q (w 0x237447180c90aae 0x4400380130052 0xe5c24e8030801f 0xb44109401780aa) (w 0x155448b89690582 0xc624e800e8053 0x234417d80670aa9 0x1a4c00180310eba)) (q (w 0x3c00b88490026 0xc602e800b0022 0x3c0058abb002d 0x17401884b110f2) (w 0x2b41f14017801e 0x242c001806e8063 0x3c00b88f90012 0x1b62005c00b0022))) (q (q (w 0x1d72007c69f0972 0xca008c8710012 0x217a00bc00b000e 0x4c00b80d50962) (w 0x2e003800b10a6 0x120400bc00712a9 0x38c32a83868077 0xb3c15f813708ea)) (q (w 0xec2db806510b6 0x22ec424801b042a 0xbec00588df0026 0x324003805d10da) (w 0xfe24e803b800e 0x31a2029c4b11169 0x1ada02bc4290c16 0x16617d81450d72))))) (q (q (q (q (w 0x4c45284ad118d 0xfcc011872e80bf 0x1be003895280d7 0x5e0378003002d) (w 0x6c02f85d900d5 0x5c00580130076 0x1743ae405f807e 0x12b402f803f0026)) (q (w 0xec00b80530076 0x216c032863e802f 0x9240dc80ee80a7 0x26bc0bb8ce7009e) (w 0xbec029404f82f6 0x16dc027814b00a7 0x85402b805905f6 0xec115801b0016))) (q (q (w 0x4c01f88b911a2 0x17e01f88d7002e 0xe400886d312d9 0xbc02e86990b76) (w 0xc04488c107e6 0x1c42480130ab2 0x5c005801b007e 0x1742ec88788023)) (q (w 0x17c008872f07e6 0x2c00d803f0026 0x2ec006809c8023 0x36c00483f3072e) (w 0xec01f801b0022 0x2a006c0130016 0x452006c00d010e 0x4406d800d070a)))) (q (q (q (w 0x2c01f80170036 0x3600380330017 0x3406a89e910bd 0x9c00580070026) (w 0x85c0d78c82800f 0x2294005c2fb020e 0x125c460884f093e 0x2c453400d9092)) (q (w 0x214445c88d10952 0x21a2006c849001a 0x9c32e800d0436 0x2c24f88aa801b) (w 0x165c1024011800e 0x30442a283290a22 0x41c6278013857e 0xbec578846d01fe))) (q (q (w 0x6d4008849f0016 0x4a008c00d1092 0x139c0838c4f0016 0x11ca009c2fb15e2) (w 0x1e4424f8a171a0e 0x151428885970ed6 0x3440838b071822 0x4442a80470d56)) (q (w 0x3442481b508da 0x49c53f4011800e 0xafc39c80310142 0x2a044888b230412) (w 0x212400d849f1152 0x214c17d88df11b6 0x36c200bc0070fa6 0x16e4326891f02a2)))))) (q (q (q (q (q (w 0xbec278800f0342 0x344c385871c801f 0x195422f81bd00c2 0x11cc23d86ff09ae) (w 0x127c454800f06a6 0x38417d88df11b6 0x2d3442d402f800e 0x11cc23d84d70caa)) (q (w 0x127c4548353001e 0xbec00b80e1005e 0x4446d885311be 0x3e003800d1092) (w 0x188c24f800b0055 0x212417d8af1036a 0x2132005c00d001e 0x41c2a28433093e))) (q (q (w 0x3c236800b01a2 0x104029400b801a 0x127c4548057009e 0x6c10a80590b6e) (w 0x2c46d885305f6 0x1c007800d036a 0x7c0b884928017 0x157429d8597075a)) (q (w 0x276435d81bd024e 0x219c4ff83f509ae 0x139c00c8a55093e 0x21cc423886f1092) (w 0x1c006800b10da 0x1b4009400b804e 0x23444668885020e 0x3443582fb15e2)))) (q (q (q (w 0x114003800b1196 0x217a005c05d0016 0x12cc0e5400d804e 0x474031400f8fc2) (w 0x175402885650cea 0x192c0c186c90696 0x41c17d8b8b0d2e 0x124287801d12da)) (q (w 0x2c016839711e2 0xb443c800d000e 0x3002006c00b00aa 0x3443488c11102) (w 0x36005801b072e 0x340058c490e59 0x432008c4ab001b 0x4417284810046))) (q (q (w 0x4e005801b001a 0x4c434800f10e1 0x143c00680090022 0x23ca004c05d0016) (w 0x3600388f1062e 0x352007c02710a9 0x240644011804e 0x1274004c00b0902)) (q (w 0x4e00388cd0017 0x120400684a50e9d 0x1c00488f30026 0x14cc56a8488801b) (w 0x3417d88eb111a 0x173400380010012 0x23ac446800105f6 0x1c0078007001a))))) (q (q (q (q (w 0x3625380088003 0x2400184a71179 0x60038001001f 0x23c400bc4b10011) (w 0x10a000c0070002 0x6600485330016 0x26bc01080370769 0x514074817b02ee)) (q (w 0xa401e80350646 0xbec012896f00b6 0x1a646b0831b1892 0x400d81b50032) (w 0x44006800b1172 0x1a22000c00d0016 0x60048001093a 0x4004849d0099))) (q (q (w 0x174253875c8003 0x21e200cc4810012 0x231c1cb805d1576 0x89200ec001001a) (w 0xb42408005095e 0x7e003800900aa 0x120400f802703e9 0x1a2010c001003f)) (q (w 0x23040088001091e 0xc2408c49001a 0xe000801b0042 0x2008c05d10e5) (w 0x5c00e80030032 0xe25780088003 0x2c0038005114d 0x2c42840058012)))) (q (q (q (w 0xe02a8003000a 0x23342eb80670029 0x400186ab0016 0x9c003831b0007) (w 0x240058134800b 0x1c0014005800a 0x44209400380ba 0x1410e80128017)) (q (w 0xc13482830002 0xa002c01f0007 0x128a007c007001e 0x14000800f0bae) (w 0x212400580048023 0x2e008800f0002 0x3c3558b2b0825 0x160038001000a))) (q (w 0x2c002804b10e5 0xe5c28640058022 0xe00280030012 0xc00281630001) (w 0xb8007001a 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  intro h12 h14 h28 h44 h52 h58 h59 h63 h64 h76 h92 h108 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u108 (R u92 (R u76 Z601 76) 92) 108)
  have u74 := (R u108 (R u92 (R u76 Z607 76) 92) 108)
  have u80 := (R u108 (R u92 (R u76 Z610 76) 92) 108)
  have u68 := (R u108 (R u92 (R u76 Z611 76) 92) 108)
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
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2691904 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4008,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1188,(R u37 Z1959 37),Z2803⟩,⟨⟨(R (R Z405 u68 68) u80 80),Z4081,(R (R Z405 u68 68) u80 80),(R (R Z405 u68 68) u80 80)⟩,(R u92 Z1421 92),Z2170,(R u121 Z2978 121)⟩,⟨⟨Z787,Z4155,Z787,Z787⟩,Z1565,(R Z2377 u78 78),Z3351⟩,⟨(R u92 Z1020 92),Z1775,Z2613,Z3756⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4029,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1215,(R u101 Z1998 101),(R Z2858 u127 127)⟩,⟨⟨(R u14 Z477 14),Z4099,(R u14 Z477 14),(R u14 Z477 14)⟩,Z1447,(R u108 (R u76 Z2259 76) 108),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z896,Z1614,(R u63 Z2402 63),Z3491⟩,⟨(R u85 Z1064 85),Z1822,Z2677,Z3866⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4046,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 Z1239 57),Z2043,Z2906⟩,⟨⟨Z656,Z4118,Z656,Z656⟩,Z1504,(R u37 Z2290 37),Z3205⟩,⟨Z932,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3545⟩,⟨(R Z1102 u150 150),(R u37 (R Z1888 u5 5) 37),Z2699,Z3962⟩⟩,⟨⟨⟨Z334,Z4063,Z334,Z334⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u57 Z2076 57),(R u121 Z2934 121)⟩,⟨⟨Z724,Z4136,Z724,Z724⟩,Z1530,(R u14 Z2339 14),Z3303⟩,⟨Z980,Z1735,Z2560,Z3642⟩,⟨(R u21 Z1142 21),(R u37 Z1911 37),Z2769,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4017,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1193,(R u37 Z1970 37),Z2813⟩,⟨⟨(R u1 Z415 1),Z4085,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u92 (R u76 Z1426 76) 92),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2982 121)⟩,⟨⟨Z797,Z4159,Z797,Z797⟩,(R u63 Z1571 63),Z2383,Z3384⟩,⟨(R u92 Z1033 92),Z1787,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3773⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4034,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1221,Z2017,Z2869⟩,⟨⟨Z525,Z4105,Z525,Z525⟩,(R u21 Z1462 21),(R u108 (R u76 Z2264 76) 108),(R Z3155 u127 127)⟩,⟨Z900,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2417,Z3498⟩,⟨(R u85 Z1069 85),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2681,Z3900⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z4051,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,(R u57 Z1251 57),Z2047,Z2911⟩,⟨⟨(R u14 Z674 14),Z4122,(R u14 Z674 14),(R u14 Z674 14)⟩,Z1511,(R u101 Z2307 101),Z3209⟩,⟨Z943,(R u101 (R u65 Z1704 65) 101),(R u108 Z2466 108),Z3559⟩,⟨(R u85 Z1107 85),(R u101 Z1892 101),(R u37 (R u21 Z2719 21) 37),Z3966⟩⟩,⟨⟨⟨Z344,Z4068,Z344,Z344⟩,Z1341,(R u121 Z2102 121),(R u121 Z2938 121)⟩,⟨⟨Z731,Z4141,Z731,Z731⟩,Z1541,Z2343,(R Z3313 u127 127)⟩,⟨Z984,Z1753,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3651⟩,⟨(R u85 Z1156 85),(R u101 Z1932 101),Z2775,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4021,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1197,(R Z1983 u167 167),(R u63 Z2824 63)⟩,⟨⟨(R Z429 u137 137),Z4090,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u92 (R u76 Z1432 76) 92),(R Z2222 u75 75),(R u121 Z3041 121)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1582,(R u63 Z2390 63),Z3427⟩,⟨(R u21 Z1048 21),Z1799,Z2642,Z3816⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4038,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1225,Z2025,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z531,Z4109,Z531,Z531⟩,(R u85 Z1481 85),(R u108 (R u76 Z2268 76) 108),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z906,(R u92 Z1639 92),(R Z2432 u127 127),Z3505⟩,⟨(R u21 Z1077 21),(R u108 Z1849 108),Z2685,Z3905⟩⟩,⟨⟨⟨Z160,Z4055,Z160,Z160⟩,(R u121 Z1274 121),Z2054,(R u57 Z2926 57)⟩,⟨⟨(R u14 Z683 14),Z4127,(R u14 Z683 14),(R u14 Z683 14)⟩,Z1515,(R u101 Z2322 101),(R u63 Z3227 63)⟩,⟨Z953,Z1725,Z2488,Z3608⟩,⟨(R u85 Z1111 85),(R u101 Z1898 101),(R u101 (R u85 Z2745 85) 101),Z3971⟩⟩,⟨⟨⟨Z371,Z4072,Z371,Z371⟩,Z1358,Z2135,(R u121 Z2942 121)⟩,⟨⟨(R (R Z772 u75 75) u80 80),Z4145,(R (R Z772 u75 75) u80 80),(R (R Z772 u75 75) u80 80)⟩,Z1554,(R u14 Z2347 14),Z3319⟩,⟨Z992,Z1761,Z2590,Z3666⟩,⟨(R u85 Z1166 85),(R u101 Z1936 101),Z2790,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4025,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1202,(R u101 Z1988 101),Z2839⟩,⟨⟨(R u14 Z465 14),Z4095,(R u14 Z465 14),(R u14 Z465 14)⟩,(R u92 Z1438 92),(R u108 Z2254 108),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1601 u127 127),(R u63 Z2398 63),Z3469⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1814,Z2646,Z3823⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4042,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1229,Z2031,Z2900⟩,⟨⟨Z618,Z4114,Z618,Z618⟩,Z1496,(R u37 Z2278 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z924,Z1659,Z2444,Z3521⟩,⟨(R u21 Z1081 21),(R u37 Z1875 37),Z2691,Z3910⟩⟩,⟨⟨⟨Z289,Z4059,Z289,Z289⟩,Z1294,Z2064,(R u121 Z2930 121)⟩,⟨⟨(R u14 Z687 14),Z4131,(R u14 Z687 14),(R u14 Z687 14)⟩,(R u14 Z1519 14),Z2332,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨Z959,Z1729,Z2541,Z3632⟩,⟨(R u21 Z1131 21),(R u37 Z1906 37),Z2765,Z3979⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u80 80),Z4076,(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2142 u58 58) u170 170),(R u121 Z2973 121)⟩,⟨⟨(R Z776 u75 75),Z4150,(R Z776 u75 75),(R Z776 u75 75)⟩,Z1559,Z2361,Z3325⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1771,Z2594,Z3690⟩,⟨(R u85 Z1170 85),(R u101 Z1940 101),Z2794,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4010,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1189,(R u37 Z1960 37),Z2806⟩,⟨⟨Z406,Z4082,Z406,Z406⟩,(R u92 Z1422 92),Z2183,(R u121 Z2979 121)⟩,⟨⟨(R u14 Z791 14),Z4156,(R u14 Z791 14),(R u14 Z791 14)⟩,(R u63 Z1566 63),(R Z2378 u78 78),Z3352⟩,⟨Z1022,Z1782,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3765⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4030,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1216,(R u101 Z2000 101),Z2859⟩,⟨⟨(R u14 Z478 14),Z4100,(R u14 Z478 14),(R u14 Z478 14)⟩,(R u21 Z1449 21),(R u108 Z2260 108),(R u121 Z3137 121)⟩,⟨Z897,Z1620,Z2404,Z3493⟩,⟨(R u85 Z1065 85),Z1825,Z2678,Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4047,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u57 Z1242 57),Z2044,Z2907⟩,⟨⟨Z660,Z4119,Z660,Z660⟩,(R u14 Z1506 14),(R u37 Z2296 37),Z3206⟩,⟨Z936,(R u101 (R u65 Z1692 65) 101),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3547⟩,⟨(R u85 Z1103 85),(R u101 Z1889 101),Z2700,Z3963⟩⟩,⟨⟨⟨Z335,Z4065,Z335,Z335⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u57 Z2080 57),(R u121 Z2935 121)⟩,⟨⟨Z725,Z4137,Z725,Z725⟩,Z1533,Z2340,Z3304⟩,⟨Z981,Z1737,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3644⟩,⟨(R u21 Z1143 21),(R u37 Z1912 37),Z2770,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4018,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1194,(R u37 Z1971 37),(R u63 Z2814 63)⟩,⟨⟨(R u1 Z417 1),Z4086,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u92 (R u76 Z1428 76) 92),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3027 121)⟩,⟨⟨(R Z802 u12 12),Z4162,(R Z802 u12 12),(R Z802 u12 12)⟩,(R u63 Z1572 63),(R u63 Z2385 63),Z3422⟩,⟨(R Z1038 u68 68),Z1788,Z2625,Z3774⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4035,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1222,Z2019,Z2875⟩,⟨⟨Z528,Z4106,Z528,Z528⟩,(R u21 Z1467 21),(R u108 (R u76 Z2265 76) 108),Z3158⟩,⟨Z901,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2421,Z3500⟩,⟨(R u85 Z1073 85),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2682,Z3901⟩⟩,⟨⟨⟨Z147,Z4052,Z147,Z147⟩,Z1256,Z2051,(R u57 Z2923 57)⟩,⟨⟨(R u14 Z677 14),Z4124,(R u14 Z677 14),(R u14 Z677 14)⟩,(R u14 Z1512 14),(R u101 Z2311 101),Z3210⟩,⟨Z944,Z1712,(R u108 Z2467 108),Z3560⟩,⟨(R u85 Z1108 85),(R u101 Z1894 101),(R u37 (R u21 Z2720 21) 37),Z3968⟩⟩,⟨⟨⟨Z346,Z4069,Z346,Z346⟩,Z1352,Z2112,(R u121 Z2939 121)⟩,⟨⟨Z734,Z4142,Z734,Z734⟩,Z1544,(R u14 Z2344 14),(R Z3315 u127 127)⟩,⟨Z985,Z1755,Z2586,Z3661⟩,⟨(R u85 Z1157 85),(R u101 Z1933 101),Z2776,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4022,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1199,(R u101 Z1985 101),(R u63 Z2826 63)⟩,⟨⟨(R u65 Z449 65),Z4092,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u92 (R u76 Z1434 76) 92),(R u108 Z2250 108),Z3052⟩,⟨(R u21 (R u1 Z849 1) 21),Z1587,(R u63 Z2392 63),Z3428⟩,⟨(R u21 Z1050 21),Z1808,Z2643,Z3817⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4039,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1226,Z2028,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z532,Z4110,Z532,Z532⟩,(R u85 Z1487 85),(R u108 (R u76 Z2269 76) 108),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z908,(R u92 Z1643 92),Z2435,Z3506⟩,⟨(R u21 Z1078 21),(R u108 Z1855 108),Z2686,Z3907⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4056,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u121 Z1277 121),Z2056,(R u57 Z2927 57)⟩,⟨⟨(R u14 Z684 14),Z4128,(R u14 Z684 14),(R u14 Z684 14)⟩,(R u14 Z1516 14),Z2325,(R u63 Z3231 63)⟩,⟨Z954,Z1726,(R u57 Z2490 57),Z3610⟩,⟨(R u85 Z1112 85),(R u101 Z1901 101),(R u101 (R u85 Z2746 85) 101),Z3972⟩⟩,⟨⟨⟨(R Z376 u136 136),Z4073,(R Z376 u136 136),(R Z376 u136 136)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2943 121)⟩,⟨⟨(R (R Z773 u75 75) u80 80),Z4146,(R (R Z773 u75 75) u80 80),(R (R Z773 u75 75) u80 80)⟩,Z1556,(R u14 Z2348 14),Z3321⟩,⟨Z995,Z1762,Z2591,Z3668⟩,⟨(R u85 Z1167 85),(R u101 Z1937 101),Z2791,Z3997⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4026,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1205,(R u101 Z1995 101),Z2842⟩,⟨⟨(R u14 Z466 14),Z4096,(R u14 Z466 14),(R u14 Z466 14)⟩,(R u92 (R u76 Z1439 76) 92),(R u108 Z2255 108),(R u57 Z3111 57)⟩,⟨(R u85 (R u65 Z875 65) 85),Z1606,(R u63 Z2399 63),Z3470⟩,⟨(R u85 Z1060 85),Z1817,Z2674,Z3824⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4043,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1230,Z2033,Z2902⟩,⟨⟨(R u14 Z619 14),Z4115,(R u14 Z619 14),(R u14 Z619 14)⟩,Z1500,(R u37 Z2281 37),Z3198⟩,⟨Z927,(R u37 (R u1 Z1666 1) 37),Z2450,Z3522⟩,⟨(R u21 Z1082 21),(R u37 Z1879 37),Z2693,Z3913⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4060,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1305,(R u57 Z2067 57),(R u121 Z2931 121)⟩,⟨⟨(R u14 Z690 14),Z4133,(R u14 Z690 14),(R u14 Z690 14)⟩,(R u14 Z1520 14),(R u14 Z2333 14),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z962,Z1730,Z2547,Z3635⟩,⟨(R u21 Z1133 21),(R u37 Z1907 37),Z2766,Z3982⟩⟩,⟨⟨⟨(R Z402 u68 68),Z4077,(R Z402 u68 68),(R Z402 u68 68)⟩,(R u92 Z1369 92),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2974 121)⟩,⟨⟨(R u14 Z780 14),Z4151,(R u14 Z780 14),(R u14 Z780 14)⟩,(R u63 Z1560 63),Z2367,Z3326⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1772,Z2606,Z3694⟩,⟨(R u85 Z1171 85),(R u101 Z1941 101),Z2796,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4012,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1190,(R u37 Z1961 37),(R u63 Z2811 63)⟩,⟨⟨(R u1 Z408 1),Z4083,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u92 (R u76 Z1423 76) 92),Z2188,(R u121 Z2980 121)⟩,⟨⟨(R u14 Z792 14),Z4157,(R u14 Z792 14),(R u14 Z792 14)⟩,(R u63 Z1569 63),(R Z2381 u78 78),Z3359⟩,⟨Z1028,Z1784,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3767⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4031,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1217,Z2011,Z2862⟩,⟨⟨Z479,Z4103,Z479,Z479⟩,(R u21 Z1452 21),(R u108 Z2261 108),(R u121 Z3138 121)⟩,⟨Z898,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2412,Z3495⟩,⟨(R u85 Z1066 85),Z1831,Z2679,Z3897⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4048,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u57 Z1245 57),Z2045,Z2908⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z4120,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,Z1507,(R Z2299 u173 173),Z3207⟩,⟨Z941,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3551⟩,⟨(R u85 Z1104 85),(R u101 Z1890 101),(R u37 (R u21 Z2710 21) 37),Z3964⟩⟩,⟨⟨⟨Z336,Z4066,Z336,Z336⟩,(R u92 Z1325 92),(R u121 Z2093 121),(R u121 Z2936 121)⟩,⟨⟨Z727,Z4138,Z727,Z727⟩,Z1537,Z2341,Z3305⟩,⟨Z982,Z1750,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3645⟩,⟨(R u21 Z1144 21),(R u37 Z1913 37),Z2771,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4019,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1195,(R u37 Z1972 37),(R u63 Z2815 63)⟩,⟨⟨(R u1 Z420 1),Z4087,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u92 (R u76 Z1430 76) 92),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3039 121)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4163,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u63 Z1573 63),Z2387,Z3424⟩,⟨(R u21 Z1044 21),Z1791,Z2626,Z3810⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4036,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1223,Z2022,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z529,Z4107,Z529,Z529⟩,(R Z1470 u157 157),(R u108 Z2266 108),Z3178⟩,⟨Z903,(R u92 Z1633 92),Z2426,Z3501⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2683,Z3902⟩⟩,⟨⟨⟨Z151,Z4053,Z151,Z151⟩,(R u121 Z1265 121),Z2052,(R u57 Z2924 57)⟩,⟨⟨(R u14 Z678 14),Z4125,(R u14 Z678 14),(R u14 Z678 14)⟩,Z1513,(R u101 Z2317 101),(R u63 Z3225 63)⟩,⟨Z945,Z1723,(R u108 Z2472 108),Z3561⟩,⟨(R u85 Z1109 85),(R u101 Z1895 101),(R u101 (R u85 Z2736 85) 101),Z3969⟩⟩,⟨⟨⟨Z353,Z4070,Z353,Z353⟩,Z1353,Z2117,(R u121 Z2940 121)⟩,⟨⟨Z736,Z4143,Z736,Z736⟩,(R Z1547 u78 78),(R u14 Z2345 14),Z3317⟩,⟨Z989,Z1758,Z2588,Z3663⟩,⟨(R u85 Z1158 85),(R u101 Z1934 101),Z2777,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4023,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1200,(R u101 Z1986 101),Z2829⟩,⟨⟨(R u65 Z450 65),Z4093,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u92 (R u76 Z1436 76) 92),(R u108 Z2252 108),(R u108 Z3095 108)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1591,(R u63 Z2394 63),Z3430⟩,⟨(R u21 Z1052 21),Z1811,Z2644,Z3820⟩⟩,⟨⟨⟨Z88,Z4040,Z88,Z88⟩,Z1227,Z2029,Z2887⟩,⟨⟨(R Z533 u12 12),Z4111,(R Z533 u12 12),(R Z533 u12 12)⟩,(R u85 Z1490 85),(R u108 Z2270 108),(R (R Z3182 u64 64) u190 190)⟩,⟨Z920,(R u92 Z1650 92),Z2437,Z3517⟩,⟨(R u21 Z1079 21),(R Z1867 u68 68),Z2687,Z3908⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4057,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1282,Z2057,(R u57 Z2928 57)⟩,⟨⟨(R u14 Z685 14),Z4129,(R u14 Z685 14),(R u14 Z685 14)⟩,(R u14 Z1517 14),Z2329,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨Z956,Z1727,Z2511,Z3611⟩,⟨Z1129,(R u101 (R Z1904 u69 69) 101),Z2753,Z3976⟩⟩,⟨⟨⟨(R Z377 u136 136),Z4074,(R Z377 u136 136),(R Z377 u136 136)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2944 121)⟩,⟨⟨(R Z774 u80 80),Z4148,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u63 Z1557 63),(R u14 Z2349 14),Z3322⟩,⟨Z1001,Z1765,Z2592,Z3670⟩,⟨(R u85 Z1168 85),(R u101 Z1938 101),Z2792,Z3998⟩⟩⟩,⟨⟨⟨⟨Z35,Z4027,Z35,Z35⟩,Z1206,(R u101 Z1996 101),Z2851⟩,⟨⟨Z469,Z4097,Z469,Z469⟩,(R u92 (R u76 Z1440 76) 92),(R u108 (R u76 Z2256 76) 108),(R u57 Z3112 57)⟩,⟨Z883,Z1608,Z2400,Z3488⟩,⟨(R u85 Z1061 85),Z1818,Z2675,Z3825⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4044,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1231,Z2034,Z2903⟩,⟨⟨(R u14 Z621 14),Z4116,(R u14 Z621 14),(R u14 Z621 14)⟩,Z1501,(R u37 Z2284 37),Z3200⟩,⟨Z929,(R u37 (R u1 Z1672 1) 37),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3524⟩,⟨(R u21 Z1083 21),(R u37 Z1880 37),Z2697,Z3914⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4061,(R Z326 u5 5),(R Z326 u5 5)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u57 Z2070 57),(R u121 Z2932 121)⟩,⟨⟨(R (R u14 Z692 14) u142 142),Z4134,(R (R u14 Z692 14) u142 142),(R (R u14 Z692 14) u142 142)⟩,Z1522,Z2335,Z3301⟩,⟨Z969,Z1732,Z2548,Z3639⟩,⟨(R u21 Z1140 21),(R u37 Z1908 37),Z2767,Z3983⟩⟩,⟨⟨⟨(R Z403 u80 80),Z4079,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u92 Z1372 92),(R u108 Z2154 108),(R u121 Z2976 121)⟩,⟨⟨(R u14 Z781 14),Z4152,(R u14 Z781 14),(R u14 Z781 14)⟩,(R u63 Z1562 63),Z2369,Z3327⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1773,Z2607,Z3696⟩,⟨Z1182,Z1957,Z2797,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4014,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1191,(R u37 Z1969 37),Z2812⟩,⟨⟨(R u1 Z414 1),Z4084,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u92 Z1424 92),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2981 121)⟩,⟨⟨(R u14 Z793 14),Z4158,(R u14 Z793 14),(R u14 Z793 14)⟩,Z1570,Z2382,Z3372⟩,⟨(R u92 Z1030 92),Z1785,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3769⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4032,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1218,Z2016,Z2863⟩,⟨⟨Z524,Z4104,Z524,Z524⟩,(R u21 Z1458 21),(R u108 (R u76 Z2262 76) 108),(R u121 Z3150 121)⟩,⟨Z899,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2415,Z3496⟩,⟨(R u85 Z1068 85),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2680,Z3899⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4050,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 Z1248 57),Z2046,Z2909⟩,⟨⟨(R u14 Z672 14),Z4121,(R u14 Z672 14),(R u14 Z672 14)⟩,(R u14 Z1510 14),(R u101 Z2304 101),Z3208⟩,⟨Z942,(R u101 (R u65 Z1703 65) 101),(R u108 Z2462 108),Z3557⟩,⟨(R u85 Z1106 85),(R u101 Z1891 101),(R u37 (R u21 Z2716 21) 37),Z3965⟩⟩,⟨⟨⟨Z343,Z4067,Z343,Z343⟩,(R Z1339 u74 74),(R u121 Z2100 121),(R u121 Z2937 121)⟩,⟨⟨Z730,Z4139,Z730,Z730⟩,Z1539,(R u14 Z2342 14),Z3306⟩,⟨Z983,Z1752,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3649⟩,⟨(R Z1154 u151 151),(R Z1931 u166 166),Z2774,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4020,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1196,(R u37 Z1974 37),(R u63 Z2823 63)⟩,⟨⟨(R u1 Z421 1),Z4088,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u92 Z1431 92),(R u108 Z2201 108),(R u121 Z3040 121)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4165,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1574,(R u63 Z2388 63),Z3425⟩,⟨(R u21 Z1046 21),Z1797,Z2641,Z3813⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4037,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1224,Z2023,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z530,Z4108,Z530,Z530⟩,(R u85 Z1475 85),(R u108 (R u76 Z2267 76) 108),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z904,(R u92 Z1637 92),(R Z2429 u127 127),Z3503⟩,⟨Z1076,Z1845,Z2684,Z3903⟩⟩,⟨⟨⟨Z157,Z4054,Z157,Z157⟩,(R u121 Z1268 121),Z2053,(R u57 Z2925 57)⟩,⟨⟨(R u14 Z681 14),Z4126,(R u14 Z681 14),(R u14 Z681 14)⟩,(R u14 Z1514 14),(R u101 Z2320 101),(R u63 Z3226 63)⟩,⟨Z946,Z1724,(R Z2485 u80 80),Z3603⟩,⟨(R u85 Z1110 85),(R u101 Z1896 101),(R u101 (R u85 Z2742 85) 101),Z3970⟩⟩,⟨⟨⟨Z370,Z4071,Z370,Z370⟩,Z1355,Z2124,(R u121 Z2941 121)⟩,⟨⟨(R (R Z771 u75 75) u80 80),Z4144,(R (R Z771 u75 75) u80 80),(R (R Z771 u75 75) u80 80)⟩,Z1553,Z2346,Z3318⟩,⟨Z990,Z1760,Z2589,Z3665⟩,⟨(R u85 Z1159 85),(R u101 Z1935 101),Z2778,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4024,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1201,(R u101 Z1987 101),Z2838⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4094,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,(R u92 (R u76 Z1437 76) 92),(R u108 (R u76 Z2253 76) 108),Z3105⟩,⟨(R u85 (R u65 Z868 65) 85),Z1596,Z2395,Z3446⟩,⟨(R u21 Z1057 21),Z1813,Z2645,Z3821⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4041,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1228,Z2030,Z2896⟩,⟨⟨(R Z534 u12 12),Z4112,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u85 Z1493 85),Z2276,(R (R Z3183 u58 58) u190 190)⟩,⟨Z922,(R Z1656 u80 80),Z2439,Z3519⟩,⟨(R u21 Z1080 21),(R u37 Z1873 37),Z2688,Z3909⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4058,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1288,Z2058,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u14 Z686 14),Z4130,(R u14 Z686 14),(R u14 Z686 14)⟩,Z1518,Z2330,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z957,Z1728,(R u121 Z2516 121),Z3613⟩,⟨(R u21 Z1130 21),Z1905,Z2764,Z3978⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u80 80),Z4075,(R (R Z400 u68 68) u80 80),(R (R Z400 u68 68) u80 80)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2945 121)⟩,⟨⟨(R (R Z775 u75 75) u80 80),Z4149,(R (R Z775 u75 75) u80 80),(R (R Z775 u75 75) u80 80)⟩,Z1558,Z2358,Z3323⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1770,Z2593,Z3689⟩,⟨(R u85 Z1169 85),(R u101 Z1939 101),Z2793,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4028,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1214,(R u101 Z1997 101),(R Z2856 u127 127)⟩,⟨⟨(R u14 Z476 14),Z4098,(R u14 Z476 14),(R u14 Z476 14)⟩,(R u92 Z1442 92),(R u108 (R u76 Z2258 76) 108),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z894,Z1609,(R u63 Z2401 63),Z3489⟩,⟨(R u85 Z1062 85),Z1819,Z2676,Z3854⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4045,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1235,Z2035,Z2904⟩,⟨⟨(R Z644 u5 5),Z4117,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u14 Z1503 14),(R u37 Z2287 37),Z3204⟩,⟨Z930,(R u37 (R u1 Z1677 1) 37),(R (R Z2457 u44 44) u176 176),Z3525⟩,⟨(R u21 Z1085 21),(R u37 Z1885 37),Z2698,Z3915⟩⟩,⟨⟨⟨Z331,Z4062,Z331,Z331⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u57 Z2074 57),(R u121 Z2933 121)⟩,⟨⟨(R (R u14 Z695 14) u142 142),Z4135,(R (R u14 Z695 14) u142 142),(R (R u14 Z695 14) u142 142)⟩,Z1527,(R u14 Z2336 14),Z3302⟩,⟨Z971,Z1734,Z2551,Z3641⟩,⟨(R u21 Z1141 21),(R u37 Z1910 37),Z2768,Z3984⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u80 80),Z4080,(R (R Z404 u68 68) u80 80),(R (R Z404 u68 68) u80 80)⟩,(R Z1393 u75 75),(R Z2168 u74 74),(R u121 Z2977 121)⟩,⟨⟨Z785,Z4154,Z785,Z785⟩,(R u63 Z1563 63),Z2372,Z3328⟩,⟨Z1016,Z1774,Z2610,Z3752⟩,⟨Z1187,Z1958,Z2802,Z4007⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
