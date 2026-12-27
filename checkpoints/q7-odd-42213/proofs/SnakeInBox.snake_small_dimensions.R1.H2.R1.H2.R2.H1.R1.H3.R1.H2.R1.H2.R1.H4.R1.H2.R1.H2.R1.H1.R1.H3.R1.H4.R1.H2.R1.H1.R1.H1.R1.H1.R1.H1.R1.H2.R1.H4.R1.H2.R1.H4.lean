import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2696166 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12080021539) (lf 57349) (lf 57349)) (lf 483373) (lf 43985364631560) (lf 9150666052578913616040)) (node (node (lf 110510650499207) (lf 125356540198966) (lf 110510650499207) (lf 110510650499207)) (lf 106114751783057) (lf 14966972615) (lf 1007667)) (node (node (lf 3691175955) (lf 15301697636) (lf 3691175955) (lf 3691175955)) (lf 106115288719541) (lf 119311441748119) (lf 2040049)) (node (lf 55528894275589) (lf 565315) (lf 1827037) (lf 3260747))) (node (node (node (lf 1335443) (lf 15301640227) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 647245) (lf 62129722466349)) (node (node (lf 96217938927759) (lf 16107700336) (lf 96217938927759) (lf 96217938927759)) (lf 3959873587) (lf 14027448465) (lf 16712130791)) (node (node (lf 963857191810515078) (lf 136355548954736) (lf 963857191810515078) (lf 963857191810515078)) (lf 4228341811) (lf 136903762043081) (lf 3227913)) (node (lf 8412526040113556504708) (lf 55531042021381) (lf 59930162274341) (lf 3342691))) (node (node (node (lf 13221601413) (lf 11274838056) (lf 13221601413) (lf 13221601413)) (lf 15906349229) (lf 1679437) (lf 7584211047)) (node (node (lf 3025491222364862709779) (lf 1925315) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 103916265447589) (lf 102157552558725185994768402) (lf 16980599003)) (node (lf 761883) (lf 8389107765) (lf 16846151899) (lf 3309863)) (node (lf 127005875314855) (lf 8412670172895966150788) (lf 60480052543558) (lf 1179715))) (node (node (node (lf 10134610055) (lf 109963242962996) (lf 10134610055) (lf 10134610055)) (lf 16040468655) (lf 15906480269) (lf 62129856946225)) (node (node (lf 434197) (lf 117661971955796) (lf 434197) (lf 434197)) (lf 34088551759894) (lf 121510330785941) (lf 16980484285)) (node (lf 303139) (lf 106115691405471) (lf 14832804045) (lf 3309887)) (node (lf 26391030841352) (lf 118210990497927) (lf 128108608659625) (lf 12215107638)))) (node (node (node (node (lf 155655) (lf 1572899) (lf 155655) (lf 155655)) (lf 876603) (lf 128106595147973) (lf 876643)) (node (node (lf 110512261111941) (lf 131953610063926) (lf 110512261111941) (lf 110512261111941)) (lf 132503030833321) (lf 14966972559) (lf 67076786634802)) (node (node (lf 5838921751) (lf 138553766936676) (lf 5838921751) (lf 5838921751)) (lf 136902151184567) (lf 135804653068439) (lf 138555110064320)) (node (lf 99517413531813) (lf 1614019) (lf 1810641) (lf 3211601))) (node (node (node (lf 1409359877) (lf 876579) (lf 1409359877) (lf 1409359877)) (lf 4094009381) (lf 876635) (lf 110016824881924623630434348)) (node (node (lf 113810124955783) (lf 13423370312) (lf 113810124955783) (lf 113810124955783)) (lf 12550840499) (lf 14027432081) (lf 16577781943)) (node (lf 172041) (lf 16845873339) (lf 16711885001) (lf 3277079)) (node (lf 30239321546759) (lf 117111747322053) (lf 59380406452260) (lf 3211631))) (node (node (node (lf 7231862348606289805445) (lf 117659019165736) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288719399) (lf 6241755205) (lf 7584210991)) (node (node (lf 14161191059) (lf 16644595832) (lf 14161191059) (lf 14161191059)) (lf 846777897163571364) (lf 14698602707) (lf 2072701)) (node (lf 761877) (lf 139100906021045) (lf 9224371956933029675162) (lf 3244331)) (node (lf 127005338427527) (lf 56630687899719) (lf 131407277777063) (lf 14362476630))) (node (node (node (lf 13355901063) (lf 126455917625396) (lf 13355901063) (lf 13355901063)) (lf 12819226767) (lf 6376005711) (lf 62129789829168)) (node (node (lf 5704687637) (lf 15772319828) (lf 5704687637) (lf 5704687637)) (lf 105015777091735) (lf 990910679573217428) (lf 8255168575)) (node (lf 1351843) (lf 105015911309471) (lf 1826911) (lf 3195205)) (node (lf 128104984289447) (lf 127007486173319) (lf 136904835915945) (lf 13423067208)))) (node (node (node (node (lf 9518817198302440767492) (lf 1335363) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1532077) (lf 128107668906181) (lf 1925347)) (node (node (lf 900812293645844612) (lf 1597632) (lf 900812293645844612) (lf 900812293645844612)) (lf 132503030800529) (lf 62127843434569) (lf 2023603)) (node (node (lf 100615985488019) (lf 136354877866086) (lf 100615985488019) (lf 100615985488019)) (lf 136901614280873) (lf 9076770979996205891734) (lf 3227907)) (node (lf 125906229469349) (lf 1613893) (lf 6913040483) (lf 3342675))) (node (node (node (lf 4630683653) (lf 16107044899) (lf 4630683653) (lf 4630683653)) (lf 11879686309) (lf 1794253) (lf 132507057823917)) (node (node (lf 936828446616682632) (lf 14362894422) (lf 936828446616682632) (lf 936828446616682632)) (lf 1482805) (lf 16174948497) (lf 16711884985)) (node (lf 120407194820755) (lf 16845856923) (lf 6241869907) (lf 3195173)) (node (lf 56628540137479) (lf 117111478853765) (lf 1062977070778040484) (lf 3252619))) (node (node (node (lf 4764803079) (lf 15771959336) (lf 4764803079) (lf 4764803079)) (lf 3154436111) (lf 14027432133) (lf 132507192058063)) (node (node (lf 14161240211) (lf 117661166649416) (lf 14161240211) (lf 14161240211)) (lf 846777897163456660) (lf 1744981) (lf 68727664902204)) (node (lf 87421577519247) (lf 139100905971885) (lf 8389369947) (lf 3178801)) (node (lf 8486322024707295297670) (lf 56630687883271) (lf 9076870068535266394278) (lf 1925264))) (node (node (node (lf 2751537159) (lf 136351522422836) (lf 2751537159) (lf 2751537159)) (lf 1450033) (lf 5302181903) (lf 132507192107217)) (node (node (lf 46732801122309) (lf 125358687682646) (lf 46732801122309) (lf 46732801122309)) (lf 135802505322647) (lf 1761367) (lf 8188051518)) (node (lf 1351717) (lf 106115691421873) (lf 14967070935) (lf 3162439)) (node (lf 6789194545579406164104) (lf 8486466154191170060422) (lf 136904835899593) (lf 15436333158)))) (node (node (node (node (lf 1597573) (lf 14227767331) (lf 1597573) (lf 1597573)) (lf 1925295) (lf 8560226109437932765320) (lf 62129722662989)) (node (node (lf 112711552868493) (lf 15302393956) (lf 112711552868493) (lf 112711552868493)) (lf 1466419) (lf 14027448521) (lf 1859795)) (node (node (lf 118208171532423) (lf 16643981419) (lf 118208171532423) (lf 118208171532423)) (lf 1116998273120764072) (lf 119311441764553) (lf 3318163)) (node (lf 125905692565637) (lf 46734143692805) (lf 1876069) (lf 3342687))) (node (node (node (lf 11074084997) (lf 16912769148) (lf 11074084997) (lf 11074084997)) (lf 12684992677) (lf 1925327) (lf 139104127393965)) (node (node (lf 936845489248239752) (lf 15436636262) (lf 936845489248239752) (lf 936845489248239752)) (lf 32988906012692) (lf 5704933395) (lf 8389615707)) (node (lf 119859250970779) (lf 68723570860085) (lf 6376087579) (lf 3162407)) (node (lf 100617059377319) (lf 125907840311429) (lf 1892455) (lf 1335440))) (node (node (node (lf 9597689991) (lf 100067638165556) (lf 9597689991) (lf 9597689991)) (lf 4058562945784431820814) (lf 15906480325) (lf 1080995317913796782)) (node (node (lf 3556941843) (lf 15772221512) (lf 3556941843) (lf 3556941843)) (lf 34638307581975) (lf 50583239802900) (lf 16980599021)) (node (lf 999903581552459918) (lf 4228341815) (lf 8389369933) (lf 3277107)) (node (lf 26940786663433) (lf 118211393167559) (lf 9076870067985174806694) (lf 1294371))) (node (node (node (lf 4899020805) (lf 13087719478) (lf 4899020805) (lf 4899020805)) (lf 1369155862660497452) (lf 14027448519) (lf 16175145137)) (node (node (lf 116558232961156) (lf 131955757547606) (lf 116558232961156) (lf 116558232961156)) (lf 9076653869361651925142) (lf 51682885648454) (lf 16980582593)) (node (lf 29139809902597) (lf 12953559217) (lf 14966972575) (lf 3342663)) (node (lf 8560118009301034123400) (lf 40136939708425) (lf 136904835670185) (lf 16644292728))))) (node (node (node (node (node (lf 155653) (lf 12080930868) (lf 155653) (lf 155653)) (lf 385059) (lf 43985364615176) (lf 1925227)) (node (node (lf 110512261111943) (lf 126456051843126) (lf 110512261111943) (lf 110512261111943)) (lf 132503030849681) (lf 16040714439) (lf 811091)) (node (node (lf 5838659603) (lf 15772450916) (lf 5838659603) (lf 5838659603)) (lf 101717107974313) (lf 119311441649815) (lf 16712081601)) (node (lf 88253503491431971867082756) (lf 581699) (lf 1827033) (lf 3293515))) (node (node (node (lf 1597587) (lf 15302156388) (lf 1597587) (lf 1597587)) (lf 3288703013) (lf 745549) (lf 68726792429645)) (node (node (lf 113810124972175) (lf 16644571256) (lf 113810124972175) (lf 113810124972175)) (lf 3691405331) (lf 132505178595473) (lf 16712130775)) (node (node (lf 963870385950048390) (lf 138554572243056) (lf 963870385950048390) (lf 963870385950048390)) (lf 4501284810151336230938) (lf 14564368585) (lf 3326217)) (node (lf 1368103) (lf 97926090784102505085681668) (lf 59380406698052) (lf 3178861))) (node (node (node (lf 11074183301) (lf 13087604776) (lf 11074183301) (lf 11074183301)) (lf 15906218125) (lf 5436448837) (lf 62129856897103)) (node (node (lf 10134659219) (lf 16107044931) (lf 10134659219) (lf 10134659219)) (lf 103916265447573) (lf 14430150867) (lf 16980598971)) (node (lf 4093861909) (lf 8389107757) (lf 14967070875) (lf 3326247)) (node (lf 127004935774343) (lf 1630279) (lf 60480052543526) (lf 1597584))) (node (node (node (lf 11208351879) (lf 116560312827956) (lf 11208351879) (lf 11208351879)) (lf 12819226791) (lf 8707854109071898083468) (lf 62129856716849)) (node (node (lf 696341) (lf 125358553464916) (lf 696341) (lf 696341)) (lf 101717107957927) (lf 117112149942421) (lf 1139548160517701820)) (node (lf 319523) (lf 106115691372719) (lf 16980353237) (lf 3326271)) (node (lf 26391030824968) (lf 127007083520135) (lf 132506789404873) (lf 1573022)))) (node (node (node (node (lf 286727) (lf 1573027) (lf 286727) (lf 286727)) (lf 10994736881380318609442) (lf 110514274869385) (lf 1007723)) (node (node (lf 110512261177481) (lf 136351656640566) (lf 110512261177481) (lf 110512261177481)) (lf 106114751766673) (lf 16040714383) (lf 2056439)) (node (node (lf 47832446984211) (lf 15435915366) (lf 47832446984211) (lf 47832446984211)) (lf 136901614297257) (lf 9076798002144061571270) (lf 3162371)) (node (lf 95119098552453) (lf 1630403) (lf 1777873) (lf 3244369))) (node (node (node (lf 2483101701) (lf 1925155) (lf 2483101701) (lf 2483101701)) (lf 7315234853) (lf 12175328519692063703106) (lf 110016824868412175078228012)) (node (node (lf 113811198828687) (lf 14227767363) (lf 113811198828687) (lf 113811198828687)) (lf 12148170899) (lf 16174948553) (lf 16577650871)) (node (lf 1476558856) (lf 12819325083) (lf 1117012018962530504) (lf 3293463)) (node (lf 56628540153895) (lf 125907840344261) (lf 128108474179749) (lf 3285391))) (node (node (node (lf 1105927) (lf 125355600674856) (lf 1105927) (lf 1105927)) (lf 4228259887) (lf 7315497029) (lf 7449927759)) (node (node (lf 10403111059) (lf 16912449603) (lf 10403111059) (lf 10403111059)) (lf 846777897163571348) (lf 14430134419) (lf 68727732019293)) (node (lf 499725) (lf 106115557138605) (lf 1810525) (lf 3260715)) (node (lf 127005875298439) (lf 47833655336967) (lf 128108608413863) (lf 15302000740))) (node (node (node (lf 13356032135) (lf 12080472116) (lf 13356032135) (lf 13356032135)) (lf 16040583343) (lf 7449747535) (lf 62129789599792)) (node (node (lf 3556941829) (lf 131955623329876) (lf 3556941829) (lf 3556941829)) (lf 101717107859607) (lf 972894631594852500) (lf 7449862207)) (node (lf 1368227) (lf 105015642808479) (lf 6376087639) (lf 3227973)) (node (lf 128105521160359) (lf 127008023044231) (lf 128108608430249) (lf 14228373588)))) (node (node (node (node (lf 1106053) (lf 1597603) (lf 1106053) (lf 1106053)) (lf 1925293) (lf 119310502109321) (lf 2056427)) (node (node (lf 1155085) (lf 13423345736) (lf 1155085) (lf 1155085)) (lf 132504104607889) (lf 62127843418185) (lf 2056419)) (node (node (lf 118208171532435) (lf 138553901154406) (lf 118208171532435) (lf 118208171532435)) (lf 136902151184553) (lf 9076798002144061472918) (lf 3252619)) (node (lf 125905424130181) (lf 46734412161093) (lf 106993846205060452603936802) (lf 3211615))) (node (node (node (lf 4630814725) (lf 16107462768) (lf 4630814725) (lf 4630814725)) (lf 12685025453) (lf 1925325) (lf 139104127590605)) (node (node (lf 7674638247921714299016) (lf 15301640259) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 33538661834789) (lf 1728595) (lf 1121531562716496056)) (node (lf 120409073901723) (lf 9224227824150620029082) (lf 8255152219) (lf 3227941)) (node (lf 88858040197222780681601030) (lf 125907571875973) (lf 1044961022799544484) (lf 3187075))) (node (node (node (lf 2617434119) (lf 131952670539816) (lf 2617434119) (lf 2617434119)) (lf 7449468967) (lf 14832771277) (lf 132507192058031)) (node (node (lf 7748434236364146507923) (lf 125357748158536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1499191) (lf 51132995624981) (lf 68727664771132)) (node (lf 855771350710796430) (lf 1135012671898730668) (lf 68725718556749) (lf 3211569)) (node (lf 1384489) (lf 98530627489893313900199942) (lf 8781695141208057757862) (lf 16107307120))) (node (node (node (lf 4899020807) (lf 138550545711156) (lf 4899020807) (lf 4899020807)) (lf 62125695688745) (lf 7449862223) (lf 16175194321)) (node (node (lf 117110136283283) (lf 126458199326806) (lf 117110136283283) (lf 117110136283283)) (lf 135801968320663) (lf 52232641470535) (lf 7382745150)) (node (lf 29140078370853) (lf 12953575613) (lf 14967070879) (lf 3211591)) (node (lf 8560118009301034123428) (lf 8486466157489704943750) (lf 136904835899561) (lf 1294443)))) (node (node (node (node (lf 1204359) (lf 14228414548) (lf 1204359) (lf 1204359)) (lf 1532067) (lf 8560262138234951729288) (lf 62129722662957)) (node (node (lf 112711552835717) (lf 15436611686) (lf 112711552835717) (lf 112711552835717)) (lf 3691421747) (lf 132505178595529) (lf 1859763)) (node (node (lf 118209782210711) (lf 16644923512) (lf 118209782210711) (lf 118209782210711)) (lf 1531963) (lf 136903762043093) (lf 3326211)) (node (lf 125906229436549) (lf 55530236715013) (lf 59930162520133) (lf 3195235))) (node (node (node (lf 13221568645) (lf 98967321215016) (lf 13221568645) (lf 13221568645)) (lf 11611185293) (lf 1794243) (lf 8855504637150434525356)) (node (node (lf 1204243) (lf 876611) (lf 1204243) (lf 1204243)) (lf 29140413874196) (lf 6107619411) (lf 8389615675)) (node (lf 119859250946194) (lf 8389107771) (lf 4501428942933745877018) (lf 3211559)) (node (lf 96218610196615) (lf 125908377182341) (lf 61029808365639) (lf 11275468840))) (node (node (node (lf 10134560903) (lf 12886376500) (lf 10134560903) (lf 10134560903)) (lf 11879702695) (lf 13758931085) (lf 1080995317913600174)) (node (node (lf 5704425491) (lf 131954818023496) (lf 5704425491) (lf 5704425491)) (lf 34088551858214) (lf 46734747664404) (lf 16980598973)) (node (lf 999903581552427150) (lf 4228309039) (lf 14832853205) (lf 3309875)) (node (lf 26940786647049) (lf 127007486189767) (lf 132506789404901) (lf 1335454))) (node (node (node (lf 4899282953) (lf 109963377180726) (lf 4899282953) (lf 4899282953)) (lf 106114751783081) (lf 14966989007) (lf 8892402629997261095088)) (node (node (lf 116560313360530) (lf 136353804124246) (lf 116560313360530) (lf 116560313360530)) (lf 9076626847213796245654) (lf 51682885648406) (lf 2072817)) (node (lf 55528894308389) (lf 12953526449) (lf 122610245099679) (lf 3162443)) (node (lf 8560118009301034107016) (lf 44535120453641) (lf 9150666052579048063176) (lf 16912728188))))) (node (node (node (node (node (lf 286725) (lf 12214255651) (lf 286725) (lf 286725)) (lf 483375) (lf 114912455614661) (lf 893035)) (node (node (lf 92918464454789) (lf 12214689846) (lf 92918464454789) (lf 92918464454789)) (lf 106114751766697) (lf 13893165199) (lf 811059)) (node (node (lf 3691175943) (lf 131956697071716) (lf 3691175943) (lf 3691175943)) (lf 136901614297269) (lf 135804250415255) (lf 2040001)) (node (lf 88255274378863047984037892) (lf 680003) (lf 1827025) (lf 3342667))) (node (node (node (lf 873787397950718084) (lf 15435874339) (lf 873787397950718084) (lf 873787397950718084)) (lf 4094042157) (lf 745551) (lf 68726792429613)) (node (node (lf 113811198713999) (lf 16913006716) (lf 113811198713999) (lf 113811198713999)) (lf 92484965266054652776169490) (lf 14027432137) (lf 16712130743)) (node (node (lf 1543675913) (lf 138555109113976) (lf 1543675913) (lf 1543675913)) (lf 12819341499) (lf 16711885013) (lf 3293453)) (node (lf 30239724216359) (lf 97926681079912863791333380) (lf 59380406698020) (lf 3309933))) (node (node (node (lf 13221666949) (lf 109962437656616) (lf 13221666949) (lf 13221666949)) (lf 8707709976289488437388) (lf 6241787981) (lf 62129856897071)) (node (node (lf 10403094675) (lf 16107724912) (lf 10403094675) (lf 10403094675)) (lf 101716973625493) (lf 14698586323) (lf 16846119099)) (node (lf 172045) (lf 106115557187765) (lf 14698569883) (lf 3162411)) (node (lf 100617059360903) (lf 47834058006599) (lf 56631426072614) (lf 13422952520))) (node (node (node (lf 13355835527) (lf 117659824472116) (lf 13355835527) (lf 13355835527)) (lf 11745419407) (lf 1695823) (lf 62129722499121)) (node (node (lf 3556941829) (lf 126458065109076) (lf 3556941829) (lf 3556941829)) (lf 101717107957911) (lf 121510330671253) (lf 8255299679)) (node (lf 417827) (lf 106115691372703) (lf 16980353229) (lf 3350935)) (node (lf 97318121824421) (lf 127008023109831) (lf 132506789404841) (lf 1294403)))) (node (node (node (node (lf 548871) (lf 548899) (lf 548871) (lf 548871)) (lf 1433773) (lf 128107668906183) (lf 1941739)) (node (node (lf 756683911430455428) (lf 138550679928886) (lf 756683911430455428) (lf 756683911430455428)) (lf 106114751733905) (lf 8781650092566125265038) (lf 2023651)) (node (node (lf 47832446984199) (lf 15772467302) (lf 47832446984199) (lf 47832446984199)) (lf 106115288703145) (lf 8191327264458147414166) (lf 3187075)) (node (lf 125905692598437) (lf 1728707) (lf 122060556402896) (lf 3342673))) (node (node (node (lf 4630585349) (lf 1335403) (lf 4630585349) (lf 4630585349)) (lf 7315365933) (lf 1695949) (lf 139104396091621)) (node (node (lf 927837190414786694) (lf 14228676692) (lf 927837190414786694) (lf 927837190414786694)) (lf 12550856883) (lf 14027399313) (lf 2039929)) (node (lf 1269787) (lf 16845889723) (lf 1794139) (lf 3326231)) (node (lf 56627600613383) (lf 112713432342661) (lf 130307497435301) (lf 3309935))) (node (node (node (lf 1543577607) (lf 126455112319016) (lf 1543577607) (lf 1543577607)) (lf 7449485359) (lf 7315628109) (lf 7449927727)) (node (node (lf 14161207443) (lf 16913031292) (lf 14161207443) (lf 14161207443)) (lf 828761849185206420) (lf 14698569875) (lf 68726792364093)) (node (lf 761917) (lf 139101174472885) (lf 68725718605909) (lf 3309867)) (node (lf 6715398561535624495238) (lf 56629748359175) (lf 131407143297191) (lf 15436218470))) (node (node (node (lf 7305658333200028598407) (lf 15772057652) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040452239) (lf 6375989319) (lf 62129655382064)) (node (node (lf 5704425477) (lf 136353669906516) (lf 5704425477) (lf 5704425477)) (lf 100617327796375) (lf 990909030104334484) (lf 8188182622)) (node (lf 1466531) (lf 864796144299327662) (lf 6376054863) (lf 3293509)) (node (lf 128104984289445) (lf 7896134315035445444742) (lf 132506789388489) (lf 14362591318)))) (node (node (node (node (lf 1204357) (lf 13422362659) (lf 1204357) (lf 1204357)) (lf 1433763) (lf 8560262142083443769540) (lf 1941613)) (node (node (lf 1207006484530044932) (lf 14228652116) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 8855301943827497320616) (lf 1513254010252525640) (lf 2056403)) (node (node (lf 118209782145171) (lf 16107044971) (lf 118209782145171) (lf 118209782145171)) (lf 1116994424628740264) (lf 9076798001593970114710) (lf 3260675)) (node (lf 99517413499013) (lf 55530505183301) (lf 15504023779) (lf 3293535))) (node (node (node (lf 9463472261) (lf 16644333688) (lf 9463472261) (lf 9463472261)) (lf 11879686285) (lf 1695939) (lf 139104127590573)) (node (node (lf 936845489248256140) (lf 15302418532) (lf 936845489248256140) (lf 936845489248256140)) (lf 33538661720085) (lf 5839167571) (lf 2056315)) (node (lf 102265185853586) (lf 1548349) (lf 6376087635) (lf 3309861)) (node (lf 88859811084653856798556166) (lf 125908377247941) (lf 1062975421309026468) (lf 3219847))) (node (node (node (lf 4764917767) (lf 136350717116456) (lf 4764917767) (lf 4764917767)) (lf 4228243471) (lf 15906513101) (lf 131407143362735)) (node (node (lf 1220629) (lf 126457259802696) (lf 1220629) (lf 1220629)) (lf 34638307680295) (lf 51132995510293) (lf 563017030879117372)) (node (lf 999886538786652302) (lf 1135011022429913260) (lf 6241820749) (lf 3326257)) (node (lf 26940786663461) (lf 98531217785703672605851654) (lf 9076843046387410583718) (lf 16644178040))) (node (node (node (lf 40134925950983) (lf 12886392886) (lf 40134925950983) (lf 40134925950983)) (lf 62125695672361) (lf 7449731087) (lf 16175194289)) (node (node (lf 117110136283269) (lf 14362173526) (lf 117110136283269) (lf 117110136283269)) (lf 7010591510958326464662) (lf 52232641470487) (lf 67077592039486)) (node (lf 24741763391493) (lf 12953575609) (lf 14967038159) (lf 3227975)) (node (lf 8560081976655523119240) (lf 1646665) (lf 128108474212521) (lf 1925278)))) (node (node (node (node (lf 1335431) (lf 14362001443) (lf 1335431) (lf 1335431)) (lf 1925307) (lf 8560262142083443769480) (lf 68727060930637)) (node (node (lf 112161729912964) (lf 1572971) (lf 112161729912964) (lf 112161729912964)) (lf 3959857203) (lf 114912858284177) (lf 1728691)) (node (node (lf 118209782145159) (lf 16912449643) (lf 118209782145159) (lf 118209782145159)) (lf 4228358203) (lf 14564384969) (lf 3350935)) (node (lf 6641602578041397330052) (lf 55531042086981) (lf 59930162520101) (lf 3228003))) (node (node (node (lf 10000375941) (lf 100066832859176) (lf 10000375941) (lf 10000375941)) (lf 15906218149) (lf 1925339) (lf 9298240007368015970476)) (node (node (lf 1543675923) (lf 1925187) (lf 1543675923) (lf 1543675923)) (lf 32988905898004) (lf 5839151123) (lf 1007707)) (node (lf 221205) (lf 4094074925) (lf 16846135515) (lf 3227943)) (node (lf 127005338443943) (lf 7822338331541218279556) (lf 56631493189671) (lf 12080775220))) (node (node (node (lf 11208302727) (lf 12080144436) (lf 11208302727) (lf 11208302727)) (lf 12819243183) (lf 15906611405) (lf 1974385)) (node (node (lf 46732801122323) (lf 136352864600136) (lf 46732801122323) (lf 46732801122323)) (lf 34088551858198) (lf 50583239688212) (lf 139105067180253)) (node (lf 8191210140077751713934) (lf 1432179320012849198) (lf 16980353243) (lf 3211583)) (node (lf 26391030841380) (lf 113812943986823) (lf 136904835916005) (lf 11275583528))) (node (node (node (lf 9740205152082650513412) (lf 116560447045686) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 97318524493969) (lf 16040730831) (lf 1007715)) (node (node (lf 116560313360516) (lf 138552827412566) (lf 116560313360516) (lf 116560313360516)) (lf 9076653869361651826838) (lf 47834259308566) (lf 16980517057)) (node (lf 55528088969221) (lf 869299194305118384) (lf 122609976598687) (lf 3195211)) (node (lf 385069) (lf 43985364631620) (lf 9150666052579048063144) (lf 11274616867))))) (node (node (node (node (node (lf 548869) (lf 12215148598) (lf 548869) (lf 548869)) (lf 876591) (lf 119310502125765) (lf 909419)) (node (node (lf 110510650499205) (lf 15772074038) (lf 110510650499205) (lf 110510650499205)) (lf 97318390276241) (lf 16040845519) (lf 679987)) (node (node (lf 5838659591) (lf 136354743648356) (lf 5838659591) (lf 5838659591)) (lf 106115288719529) (lf 118211661586583) (lf 1974465)) (node (lf 88255274414894044026257412) (lf 811075) (lf 1810649) (lf 3178833))) (node (node (node (lf 1089541) (lf 15436374118) (lf 1089541) (lf 1089541)) (lf 7315267629) (lf 876623) (lf 110016382146554406048989228)) (node (node (lf 96217938911367) (lf 13422362691) (lf 96217938911367) (lf 96217938911367)) (lf 12282405043) (lf 132505178579145) (lf 16577781975)) (node (lf 188425) (lf 12685107355) (lf 136903762026697) (lf 3162391)) (node (lf 56628003282983) (lf 97926681115943859833552900) (lf 55531914428452) (lf 3342701))) (node (node (node (lf 13221798021) (lf 116559507521576) (lf 13221798021) (lf 13221798021)) (lf 1433647) (lf 7315529805) (lf 7584211023)) (node (node (lf 12013707411) (lf 16643981379) (lf 12013707411) (lf 12013707411)) (lf 103915996881045) (lf 14295916691) (lf 1135045110511911098)) (node (lf 499733) (lf 139101174472891) (lf 16846119067) (lf 3195179)) (node (lf 127005875364007) (lf 56630151028807) (lf 60480052314150) (lf 14228258900))) (node (node (node (lf 11208417415) (lf 125356405981236) (lf 11208417415) (lf 11208417415)) (lf 16040452263) (lf 5436465223) (lf 62129789829200)) (node (node (lf 5704425477) (lf 14227955796) (lf 5704425477) (lf 5704425477)) (lf 105015777091751) (lf 990910679573217476) (lf 8255299647)) (node (lf 811043) (lf 106115691307167) (lf 139103053717709) (lf 3178821)) (node (lf 101716705222823) (lf 118211393151111) (lf 136904835915977) (lf 1597598)))) (node (node (node (node (lf 286739) (lf 1597475) (lf 286739) (lf 286739)) (lf 1417379) (lf 119310502125705) (lf 1958123)) (node (node (lf 900799099506311300) (lf 1572931) (lf 900799099506311300) (lf 900799099506311300)) (lf 132504104607913) (lf 1712209) (lf 2023635)) (node (node (lf 10256777044238822162438) (lf 131956831289446) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 136902151184565) (lf 9076798002144061571222) (lf 3195139)) (node (lf 99517145063557) (lf 1859779) (lf 1859683) (lf 3277139))) (node (node (node (lf 2483200005) (lf 1925283) (lf 2483200005) (lf 2483200005)) (lf 3984766962290204639244) (lf 1679555) (lf 132507057823949)) (node (node (lf 792713258540826760) (lf 14362001475) (lf 792713258540826760) (lf 792713258540826760)) (lf 12282388627) (lf 132505178546321) (lf 16712016057)) (node (lf 102815008776339) (lf 12550824091) (lf 6376104027) (lf 3178789)) (node (lf 56628540203047) (lf 125908377215173) (lf 1062977070778040516) (lf 3342703))) (node (node (node (lf 2617319431) (lf 11275165736) (lf 2617319431) (lf 2617319431)) (lf 4228243495) (lf 3984911095072614285324) (lf 110620845065368920025317422)) (node (node (lf 12013756563) (lf 116561655005256) (lf 12013756563) (lf 12013756563)) (lf 846776247694688404) (lf 8043744303020015894674) (lf 68727664902236)) (node (lf 414364152811913228) (lf 139101174472877) (lf 6241869909) (lf 3326251)) (node (lf 8486285992611741450374) (lf 56630687948871) (lf 9076870068535266394310) (lf 1179755))) (node (node (node (lf 1122313) (lf 131953475846196) (lf 1122313) (lf 1122313)) (lf 8781505959783715618958) (lf 7449731143) (lf 16175194349)) (node (node (lf 5704687637) (lf 138552693194836) (lf 5704687637) (lf 5704687637)) (lf 105015642742935) (lf 990910679573102740) (lf 8188182590)) (node (lf 1859747) (lf 864796144299262110) (lf 1576312102422495310) (lf 3342661)) (node (lf 101716168319113) (lf 8486430125394151096454) (lf 132506789388457) (lf 15302115428)))) (node (node (node (node (lf 1335429) (lf 13423108168) (lf 1335429) (lf 1335429)) (lf 1532079) (lf 7969930299079227113608) (lf 68727060930661)) (node (node (lf 95117487743109) (lf 14362869846) (lf 95117487743109) (lf 95117487743109)) (lf 8855234388183685070992) (lf 1513271052884099148) (lf 2056371)) (node (node (lf 100615985488007) (lf 16108052592) (lf 100615985488007) (lf 100615985488007)) (lf 1116998273120780456) (lf 14564384981) (lf 3293443)) (node (lf 125906229502117) (lf 55531042054213) (lf 8634112179769926238370) (lf 3318163))) (node (node (node (lf 10000343173) (lf 16912449571) (lf 10000343173) (lf 10000343173)) (lf 15906250925) (lf 1794255) (lf 130307497500845)) (node (node (lf 936845489248256136) (lf 15435874371) (lf 936845489248256136) (lf 936845489248256136)) (lf 32988906012708) (lf 6107603027) (lf 1024123)) (node (lf 119857371898002) (lf 4094124085) (lf 8255168603) (lf 3326245)) (node (lf 88859811120685952352403462) (lf 117111747289221) (lf 1062977070777794724) (lf 1179683))) (node (node (node (lf 4765048839) (lf 138549740404776) (lf 4765048839) (lf 4765048839)) (lf 7449600047) (lf 14832738501) (lf 1080995317913796814)) (node (node (lf 172051) (lf 13422649416) (lf 172051) (lf 172051)) (lf 34638307680279) (lf 50583239802948) (lf 68726725247036)) (node (lf 999903581552459926) (lf 1564735) (lf 8389369941) (lf 3227955)) (node (lf 22542605918217) (lf 98531217821735768159698950) (lf 9076870068535266164902) (lf 16912613500))) (node (node (node (lf 2751537157) (lf 12214362166) (lf 2751537157) (lf 2751537157)) (lf 1369121227842879528) (lf 4058707078566841466894) (lf 16175177905)) (node (node (lf 98966046916740) (lf 15772336214) (lf 98966046916740) (lf 98966046916740)) (lf 9076653869361651925158) (lf 52232641372183) (lf 2072825)) (node (lf 55528357437477) (lf 12953575601) (lf 14967038111) (lf 3293511)) (node (lf 8560118005452542083208) (lf 44535120453701) (lf 132506789159081) (lf 16107421808)))) (node (node (node (node (lf 1597575) (lf 14362632278) (lf 1597575) (lf 1597575)) (lf 1053944579064430754) (lf 8560262142083443753096) (lf 68727060930605)) (node (node (lf 87420906365063) (lf 1925312) (lf 87420906365063) (lf 87420906365063)) (lf 3557187603) (lf 16174948559) (lf 1126035161941164210)) (node (node (lf 819742003734659206) (lf 16913358972) (lf 819742003734659206) (lf 819742003734659206)) (lf 4094124083) (lf 16711885015) (lf 3178761)) (node (lf 8412490009117514285188) (lf 46734412128261) (lf 55531981545509) (lf 3309923))) (node (node (node (lf 11074117765) (lf 12886278184) (lf 11074117765) (lf 11074117765)) (lf 12684992653) (lf 1053962173398220994) (lf 1957999)) (node (node (lf 3422724115) (lf 1597547) (lf 3422724115) (lf 3422724115)) (lf 101716973740197) (lf 6107586579) (lf 1007675)) (node (lf 499739) (lf 68723570810925) (lf 14832853147) (lf 3260711)) (node (lf 100616656707719) (lf 8412634141899923931268) (lf 61029808136231) (lf 1573008))) (node (node (node (lf 13355786375) (lf 13087703092) (lf 13355786375) (lf 13355786375)) (lf 11879702671) (lf 14832738445) (lf 62129856946257)) (node (node (lf 172037) (lf 138551887888456) (lf 172037) (lf 172037)) (lf 30239925518358) (lf 121510330785989) (lf 139105067180221)) (node (lf 1335331) (lf 106115691405495) (lf 139103053766869) (lf 3277119)) (node (lf 22542538801160) (lf 127008023060679) (lf 128108608659657) (lf 12080889908))) (node (node (node (lf 92918464454791) (lf 117659958689846) (lf 92918464454791) (lf 92918464454791)) (lf 132503030849705) (lf 14027448463) (lf 1007699)) (node (node (lf 1237015) (lf 126459138850916) (lf 1237015) (lf 1237015)) (lf 9076653868811560468630) (lf 51682885550102) (lf 2072769)) (node (lf 55528894341157) (lf 1597507) (lf 14967087313) (lf 3244363)) (node (lf 368675) (lf 40136872591368) (lf 9150666052579047833768) (lf 11275624488))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbf2493c3c909f1 0xbe217ac2f50d22 0x1adc37842fd854e 0x24ae25a84fa9253) (w 0x24b6367867f09ad 0xae2497c67f0de1 0x24ce14d893181d2 0x82c1ad81a505b5)) (q (w 0x1c4c3978749030a 0x4438587110e1a 0x1a4434d85d0926b 0x24e634384fa926f) (w 0x136249dc29b05b9 0x1a3c289493d896a 0x15d41ec850d8a1a 0x24fe1d884ea8a27))) (q (q (w 0x38415c494181ea 0xabc156813a9287 0x1cfe3d5873e928b 0x251e37b87051149) (w 0xd861b08367043d 0x22524a4c5910b81 0x252e45188930a4e 0x22624a6c7b50ef9)) (q (w 0x253e41f88a30be6 0x20fc44985f51131 0x254e1ef85d492a3 0x14424aac6ab05f1) (w 0x1adc376495787be 0x256e33f86ec92b3 0xea4273495d89f2 0x258625a84da92bf)))) (q (q (q (w 0x87a4b1c6b70ddd 0x5a40c481911206 0x259e1f0850c92cb 0xb2a4b4c189043d) (w 0xa1410f496b8d22 0x25be14d82ba92db 0x94612a825105b5 0x1caa12ac3a909dd)) (q (w 0x64416447198e32 0x1d343cb87828e57 0xbea4b8c20b0856 0xaac1654973837e) (w 0x11d44ae497581e6 0xf84012447188e2 0x25761ab82f888eb 0x1d3e105871d0e9d))) (q (q (w 0x25de1b281bf05e9 0x169a4bcc2af05f1 0x1904379497b8d0a 0x106c228841c92fb) (w 0x1cb638e872c92ff 0x924c0c231043d 0x175a464c8351192 0xbd24c1c1c10d52)) (q (w 0xe2c23a49858372 0x5a40b581f688eb 0x26262b88966930f 0x262e347869d05f5) (w 0x15224c6c6810de1 0x3140a9498f8d82 0x264e34384da9323 0x7e23a6c74d0415))))) (q (q (q (q (w 0x924cac5eb0386 0xbea3f3c7db0fce 0x5b440389978d56 0x1adc369499982d6) (w 0x267635b86d09337 0x86410b85410d8d 0x268622c863c933f 0x1a7a4d1c3af0b65)) (q (w 0x25343d449a58d8a 0x1c424d3c64f0856 0x443a489a98f62 0x16cc11e863c9357) (w 0x8f40fd49ad8b5e 0x87a4d7c63d046e 0x1dfa4d8c34906a2 0x26a621580111352))) (q (q (w 0x26b24b4c9690599 0xa6c15b49b38776 0x26de3d8877e936b 0xb324dcc67d0b49) (w 0x18cc2d749bb854e 0x26fe34282da937b 0x169a4e0c29b05b5 0xcac1b649c382f6)) (q (w 0x1c6a1b6c15b02aa 0xaac069471b8e3a 0x8dc33b89a08e3b 0x6442d881fb0b66) (w 0x1a0c2d149a18622 0x87a4e3c4d7138b 0xb3416583690472 0x1a7a4e4c2a705fa)))) (q (q (q (w 0x32c09149cb855a 0x273e0bd81dc939b 0x1b3a4e8c2ad043d 0x1a0c26d49d38d6e) (w 0x275e360869e93ab 0x16a24ecc0ef09b1 0xe5c44949db82f6 0x79c0e649dd9132)) (q (w 0x187c36841e784b6 0x278603d840093bf 0x1b3a4f1c39709ad 0x279e2d889e58c2a) (w 0x1c4638987110021 0xaec389c68709b1 0x27ae1cb83fe93d3 0xffa4d2c4c91349))) (q (q (w 0xe5c43349ed80f6 0x112c36749ef90c2 0x71c4e882f893e3 0x38c26e49d182d6) (w 0x27d606a84dc93e7 0x1a7a4fbc2a70591 0x6f410f49f9865a 0x27f61ab86ee93f7)) (q (w 0x27fe138866106fa 0x82a500c0e912dd 0xc144dd49ab9356 0x1d263a4820a9407) (w 0x281626c867f0d9d 0x281e42281c110f5 0x10aa504c67d0b45 0xd1410f477f8efe)))))) (q (q (q (q (q (w 0x1a5c19489689417 0x19fc36949698c26 0xff2507c4d7141b 0x264c15d4a11872e) (w 0x285607184d89427 0x24250bc0430595 0x8e41654a198072 0x287607482ba9437)) (q (w 0x1eea50fc30513ed 0xc1417e4a2180f6 0x289631a85b09447 0x1c2e386870b0021) (w 0xdf2386c07b03bd 0x79a513c271066a 0xa6c16f41e782d6 0x28ae29386b29453))) (q (q (w 0x28b627e868705bd 0xd4a517c3bb0b65 0x1b3a518c2410652 0x5ec0ef4a338c2e) (w 0x28de34086d2946b 0x1ec51a4a398572 0x131c157869e9477 0x5644e6815a947b)) (q (w 0x21d40e0883e947f 0x1b5635b86d49483 0x552521c0ff05bd 0x130c2874a45818a) (w 0xcc4197869e948f 0x187c19f86d0865f 0x10ac4a687928663 0x282e1a58a0a929b)))) (q (q (q (w 0xd4a11cc23906a5 0x1632524c20d042e 0x11642d84a4b8aee 0xe442774a4d8b66) (w 0x294623c858c949f 0x107a529c6150b61 0x130c2754a558072 0xd042ab86d294af)) (q (w 0xaec34285a494b3 0x29762ab893c94b7 0x1ec0f04a5f81de 0x8400e812094c3) (w 0x13f434185c094c7 0x299e0718a5c94cb 0x2da534c55709b1 0x19043764a6b8142))) (q (q (w 0x106c25585fc94db 0x1752537c51d082e 0x29c635085dd0b2a 0x29ce00a80130241) (w 0x287a53ac5750a15 0x295a50bc2a7142e 0x15c42854a778a2e 0x132c2884a798992)) (q (w 0x1b3a53dc6ab022a 0x29fe2d18a7d8cfa 0x1f12540c0e314d1 0x247c50547c580f6) (w 0xe442da4a83869a 0x2a1e4ee84da950b 0x2a261e486410b8d 0x1da2545c5910b85))))) (q (q (q (q (w 0x17c435947698f6a 0x67c1644a8d8a52 0xbea547c2110552 0x196a548c06900d6) (w 0x19344b84a938906 0x155c4cd4a958c96 0x171254cc33b152f 0x16542e84a9b8d06)) (q (w 0x14a42f386b2953b 0x2a860d585c6953f 0x19045454aa38c82 0x2a9e32085c2954b) (w 0x19a2554c6410b81 0x185c3684aab8c82 0x2abe1e185d8955b 0x2ac635085dd0d65))) (q (q (w 0xb3416583250471 0x2ace050826e8473 0x13f255ac1c705ed 0xf2427f4a9b9536) (w 0x2ae614580b6956f 0x169a523c517148d 0xe41684abb8722 0x23420e4abd806e)) (q (w 0x23ac32088e4957f 0x260612e89809583 0x16ca561c05f0ba9 0xde45354ac58076) (w 0x2b1e34d82c894d7 0x42564c69b0599 0x15c4286471b8e36 0x2b360e582fa9597)))) (q (q (q (w 0x56a567c3c90b8d 0x27c05b4ad18142 0xdbe192836e95a7 0xbda56ac19b0599) (w 0x98c17d4ad784ce 0x87c56cc2a705fa 0x2ad256dc68b0d86 0x1aa417e4add8d52)) (q (w 0xbf456c836e95bf 0x2b861f1841c86df 0xbd250dca1b0599 0x1a7a571c1a306ae) (w 0x9940ad4ae58652 0x2ba61b582f515cf 0xf24575c5910b89 0x2bbe118829495db))) (q (q (w 0xb2c56c89c906dd 0xcd454b436f854e 0x2bce051848c95e3 0xb3427583af033d) (w 0x12ac2f1841c95eb 0x2be600980f895ef 0x158c2744afb8036 0x18bc1d585ae95fb)) (q (w 0xd3c1a3821e95ff 0xd3e2ca85ce868f 0x105a580c36505e9 0x26dc3b54b038786) (w 0x18744dbc3a50856 0xe5c4844b058c2e 0x8ec0cf4b0791be 0x1b1a584c169007e))))))) (q (q (q (q (q (q (w 0x183c32b46c78c26 0xfce1c583f28caf 0xfba32cc60f0cb1 0xe3c2cb43ef8716) (w 0xfb61c583ec8b2f 0xf02267c38d099d 0xe241de43c18712 0xefe1c483be877b)) (q (w 0x732289c51d0a25 0x5ac0e841cd82d6 0x73e0b581ce83a3 0x196a1f8c38b07e1) (w 0x183431d465b8c1e 0x18f6306863c8c77 0x6720cfc169033d 0x5a40d0419d82d2))) (q (q (w 0x288e3528a228343 0x2602518c6df1461 0x183c549498182d2 0x18ae302862a9527) (w 0x189a314c6050c51 0x58c0d946278c0a 0x6de0b181b68367 0xa920dac1630369)) (q (w 0xe1426042a582ca 0xe9e1c083a68983 0xf4a1d2c3810749 0xe0c1eb43d38706) (w 0xf561c183d487af 0xe8a0c1c1610305 0x181c32743a38702 0x164e30485928c9f)))) (q (q (q (w 0x61a0c2c1610309 0x45c4bb418782c2 0x2656041899492ef 0x2a7a50bc305142d) (w 0x1aa44e84a9f8d42 0x26be30689ae93a3 0x11c2547c21b151d 0x181458244718ada)) (q (w 0x2a563038a94960b 0x24d24e4cad91391 0x1c5c008493582c2 0x1c3e38780108e2f) (w 0x82a008c7150021 0x1d1c10547158e8a 0x82e3a5820a8e8b 0xa923a3c7570549))) (q (q (w 0x1d6c152474b8eb2 0x1d5e3bd842a854b 0x10aa3acc77d0855 0x1e0c215475b8f02) (w 0x10ae3c2842a8ef7 0x13023bec78f0981 0x1e742c944c18f22 0x1e0e3d085928f03)) (q (w 0x164a3c2c79b0b25 0x1ecc39345938f3e 0x1ce63d987388e4f 0x1c523b8c7b30ee1) (w 0x1ecc3ab47158f66 0x1cc63da87308eaf 0x1d12387c7b50e1d 0x1ed43ac47458f6a))))) (q (q (q (q (w 0x1e163da87848eb3 0x1cca390c7b10e41 0x1ec439e47338f62 0x1dae3d8876a8e7b) (w 0x1d1a3bac7b10ee9 0x1ec43c047478f62 0x463d580108f03 0x1d6a105c7ab0415)) (q (w 0x1e5c392475b8f56 0x1db63cb876c8e4b 0x1e523bbc7970eed 0x1e5c38b478f8f2e) (w 0x1dee3cb877a8e2f 0x1cda3b1c7650ec5 0x1d943a147378eca 0x1c8e3b287228e87))) (q (q (w 0x923aac7650ea9 0x10d401247659182 0xe361c68024886b 0x921c4c3890049) (w 0x22fc0124791901e 0xdfe1bf80248f2b 0x921c5c38b0049 0x10bc012438f871e)) (q (w 0x10ee21d8024885f 0x923cbc8430049 0x22a4012479b916a 0x1e7e45680248f3b) (w 0x923d0c8910049 0x231401247ab919a 0x1ece45880248f63 0x923dac8790049)))) (q (q (q (w 0x217c012480f9172 0x963e180249087 0x10fa011c023087d 0x6421f47c39026) (w 0x7e00f843e8033 0x1d9221fc82f0f85 0x5bc2cb4765905e 0x1e460af87908b2f)) (q (w 0xdfa3cac82d0f29 0x5bc1c7437f9022 0x1f0e1838976871f 0x164a3c1c1670f05) (w 0x59c3c2459382ce 0x1e060b387808f0b 0x1e6a3cbc7ff0f2d 0x205c3ce479b9046))) (q (q (w 0x1e7e40d879e8f3b 0x1eaa3d0c80b0f41 0x20cc3d847ab9072 0x1ece40f87b28f63) (w 0x203a3dac8070f69 0x200c421480f904e 0x963dc80249027 0x2c123dcc9d105e9)) (q (w 0x17cc4d0482f8702 0x217e0bd8a5a9087 0x21e60bd897b056d 0x13bc26383b10719) (w 0x26aa448c56309d2 0x5e4454c29f053a 0x107a456c2bd0572 0x22c625585ed075e)))))) (q (q (q (q (q (w 0xb3450d8039033d 0x7c01188c8916b 0x175245cc91b0032 0x23060e088bf8d52) (w 0xb32462c29b0571 0x1072466c1910556 0x21a24bbc4ab0bee 0x1c424d0c8610792)) (q (w 0x13ec27f84bd0796 0x21bc320886893a3 0x2c160c782cc94b7 0x6fc1c64b0b854e) (w 0x7042e84b0d9316 0x2c460bd82b6961f 0x2c42589c39109d9 0x1bba58acaad0d02))) (q (q (w 0x1a4c35a85d90c7e 0x2c6602182c8962f 0x1692547ca8f0552 0x12dc4d44a7d94fa) (w 0x5c42d34b1b8972 0x135c06a868305a2 0x8f431d4b1d89ba 0x2c864c982b8963f)) (q (w 0x26ae0d381ad1355 0x2c8e0b881a303b9 0x2a3e1548a8f0595 0x2c961458281043d) (w 0xdf2593c1010e21 0x6ac2e14b2986ae 0x1442595c5910c82 0x6ac5454b2d8d2a)))) (q (q (q (w 0x18143038668965f 0x58c0b081dc9663 0x246c59287d49667 0x38c26d4b35906a) (w 0x1ca259cc381166f 0x18aa394c10f0022 0x136259dc77b0f4a 0xa8c16e4b3d896e)) (q (w 0xbe25a0c101167f 0xa9c180811b06ca 0xc044fb4b438d56 0x2d1e34382dc968b) (w 0x1a225a4c63f0cd5 0x116c04e459b8b36 0x2d360d585c49697 0x2d3e07980f506fd))) (q (q (w 0x13a25a8c56712bd 0x16445544b5381ea 0x7c01187a096ab 0x1a0416d4b578032) (w 0x1ec1cb840296b3 0x2d760d482de96b7 0x1362569c08115a5 0x1afc1ae4b5f8a96)) (q (w 0xdf25b1c76316c3 0xc0417c4b658602 0x2d961b28b6496cf 0x2da630286070ccd) (w 0x5840b385a51041 0x2c9e0828b2696d7 0x259a5b6c11b0fc5 0x185c2d149678232))))) (q (q (q (q (w 0xe1c45988cb16df 0x1b4448e4b718702 0x2ab25b9c6050c16 0x23bc4718b758d6e) (w 0x2de630586ce96ef 0x2dee19d86bb0da5 0x13aa5bec61f13a5 0x185c4e94b7f81aa)) (q (w 0x44c08c88c89703 0x92c12686ee9707 0xe141c084d6970b 0x92c12686f2970f) (w 0xb3c15383169713 0x2d645c24b8b85a2 0x1d425acc24b0492 0x1e1a5c6c2790e2a))) (q (q (w 0xd6416d4b8f8eae 0x1a9c1ef850a9723 0x2e461508b909727 0x2e5615383010595) (w 0x27b25cbc36b1565 0x16925ccc3830702 0x4543d54b9b8c12 0x92c16d4b9d823a)) (q (w 0x2de63028b78973f 0x2e860b1816103bd 0x2e8e311839d138d 0x29fe311844314fd) (w 0x16925d2c0550b89 0x11cc2e04ba78b22 0x2eae1a68b949753 0xb725d2c0531749)))) (q (q (q (w 0x16442d14bad8d0a 0x2ec64d882ce975f 0x2ece180834d13ed 0x1bb25dac2d903bd) (w 0x1bc25dbc60b0c0e 0x11342d14bb98d7e 0x2ef61ef85ce9777 0x16925dfc4c309d9)) (q (w 0x18145cd4bc18b1e 0x2f0e50486d09737 0xe225b3c2a716cd 0xbc0ef4bc5808e) (w 0x8c00f879a978f 0x1dc0f14bc98032 0x14644ab4bcb82fa 0x75c16f4bcd8986))) (q (q (w 0x2f463558b66979f 0x2a0a5e9c0f50f55 0x24a2541c34d1072 0xd5c3784bd58ad2) (w 0x2f160b48bc497af 0x14325ecc11b05fd 0x227c5ab4bdb8ad2 0x2f7634e850e96af)) (q (w 0x271e2218447138d 0x2f6e07f83c317b5 0x2f7e30286090b45 0x2d25f0c6bf0ddd) (w 0xe2a5f1c0a30946 0x111c4964be58046 0x1e943134be78886 0x1ebc3274be98ef6)))))))) (q (q (q (q (q (q (q (w 0x194c0e385d097d7 0x6400f87b297db 0x2bd25f7c8f70046 0x250415580f31436) (w 0xf8408e851095eb 0x12dc26b4bf18d56 0x2fd61cd83fe97e7 0x2cba5fbc1ab03bd)) (q (w 0x2e4a5fcc2e10dd6 0xf4a5fdc5190986 0xf0c2864bfd8ef2 0x115c1df4bff81fe) (w 0x3cc600c4e909d6 0x194c2eb4c03802a 0x301e00c83be980b 0x302627484eb08ae))) (q (q (w 0x302e261851b09d1 0x30362bd857d16ad 0x303e0b681690591 0x283a608c2d70d11) (w 0x2f92507cb1d066a 0x1ec258ec3d907c2 0x2f9648b8023003e 0xe2a609c4430b45)) (q (w 0x130c4a04c1581e6 0xeb61d6841e982f 0x17542e782670399 0x165e30885969833) (w 0x306e20e803b0829 0x13aa1e0c3c10829 0x2c641654c1d81e6 0x307e02d84169633)))) (q (q (q (w 0x19a2610c53d0d8d 0x308e2d28a8b03aa 0x30961f0811d0a19 0x2ad2613c4cb0719) (w 0x13941674ab586d6 0x16443208c229853 0x30ae23e865a9847 0x60a616c3c71751)) (q (w 0xf0c2854c2f8e66 0xff403983d69863 0x15c1e94c338806 0x1e963b687a4986b) (w 0x1c5c59381b105bd 0x170261bc74d0e92 0x1e8261cc46b08ce 0xff261dc07f010a))) (q (q (w 0xff44534c3d8786 0x2d261fc3830702 0xbda620c0b7006a 0x39c26e4c438372) (w 0xcb43634c458742 0x312606684ce988f 0x67a625c7a30c4d 0xd404e4c4d875e)) (q (w 0xbd201ac0b5016e 0x9a40564c4f81fe 0x10dc2b9815702aa 0xf422f809c84d3) (w 0x314605880b7046a 0x13ba629c48107e5 0xe5c5074c558ac6 0x2b363548acc941f))))) (q (q (q (q (w 0x27aa62bc3270275 0x1745614c598792 0x99c2e681ce9587 0x12041f74c5b80d6) (w 0xf1c2e04c5d8a1e 0x16ac0cf4c5f8c86 0xec46264c61808e 0x1c2c3b383a4989b)) (q (w 0xb3450d819e98c7 0x319e31a86e298cb 0x31a631881970b61 0x16ba635c5950b61) (w 0x2b5a636c5dd0b2a 0x45c3cb4ad784d6 0x130c2884c6f8222 0x31ce62684ee98e3))) (q (q (w 0x27ca63ac1cb14e1 0x19c0e749f3872e 0x31e632386ec98ef 0x274408181070e35) (w 0x11da63dc77f0856 0x191c1e2847188e2 0x31f62c88b6e88ef 0x48263fc7330efd)) (q (w 0xf7c20a4c8180c2 0x130c2734c838a42 0x321e592837c990b 0x572644c03f015d) (w 0xebc273415d8276 0x148c6394c8b8a46 0x2602646c2cd18e7 0x27ca4c0c9f706be)))) (q (q (q (w 0x4746384c8f8aae 0x126460f85129923 0x156c2728561003e 0x12642c64c1f87c2) (w 0x14d426c4c938aea 0x59416d4c958a5e 0x42427e4c9782c6 0x326e1c283831933)) (q (w 0xe041c280e909b5 0xe041c28b36993b 0x1bfc35b88ca993f 0x328e2ca869e9943) (w 0x13a2652c6b70d11 0x223a653c4e7008a 0xaac5e24ca98e0a 0x13b4655c2d10596))) (q (q (w 0xe041c183fe995b 0x2e1e2ab8b86995f 0x32c61c383851949 0xe1c1c28ca10d11) (w 0x32d607789609967 0x145c65bcc9b115d 0x22ac5a784e91973 0x32ee29f8545193e)) (q (w 0x2174659c29b1965 0x168a65dc8771976 0x185c65ec3870702 0x32ee65d888e997f) (w 0x4ea660c3db0b9d 0x1632661c2a90556 0x331e61f8cc5891e 0x2ef2528c57514a1)))))) (q (q (q (q (q (w 0xe0c27e4cc98d4e 0x7942e84ccb870a 0x33362d388b283cb 0x270a667c6a70a21) (w 0x6724e1c3870702 0x1a9c4ab4cd1847a 0xe1c1c18b4c92af 0x64418682d099a7)) (q (w 0x335e2d684ec99ab 0xd3465d8cc3059d 0xe1c1c085a69987 0x13aa66cc8b302e2) (w 0x177c60c4cdb875e 0x22dc2ca86a707be 0x2e6445788a719a6 0x336466a88411936))) (q (q (w 0x330e43b834d1986 0x1a9c34f832f0d8d 0x32ec66988b70b2a 0x32dc66cc84110ee) (w 0x6441bf80d1019e 0x333466188770336 0x33361c3838102e2 0x14741ef84ab1835)) (q (w 0x22bc45b88a70bc6 0x32646698b991186 0xb44186884116e2 0xe141c1837f18ae) (w 0xc342fb81f299bb 0x230c42081a3051e 0xe0c5b88cd315d6 0x14744ab4cdf9166)))) (q (q (q (w 0x22da66fccdf116e 0x7c42f281a315d6 0x1bc147830d03f6 0x2e641ff88c31082) (w 0x22cc1c0838316e2 0x229c66f8cb699c3 0x337406880cb19c2 0x132c62b82ce99bb)) (q (w 0xa646524cdf8d3a 0xe1c1c28c57059e 0x32ec6618ccd1196 0xb341868cd899c3) (w 0x337466f8ce1019e 0x21dc65d8cc3199a 0x22aa067c877196e 0x3545a78cbb89b6))) (q (q (w 0x33e1c08385019e 0x33c42e8cb310ed 0x32ce64c88ae819f 0x223a1e0cc1b0781) (w 0x2cdc45540cf819e 0x2cde1c083850a2e 0x32da661c3af0b6d 0x327c4554ccd8986)) (q (w 0x143c240851099b3 0x1a8c28d850e99bb 0x338618782ca99bf 0x338e274845709d5) (w 0x231a672c29b0d11 0x1a42874ce79952 0x15dc09b4ce98a16 0x33b622c863a99d7))))) (q (q (q (q (w 0x33a261fc48f187d 0x33be35184c30a36 0x173c0e484870cb5 0x132400f4cf18baa) (w 0x25fc288850d08f6 0x19c3518521083a 0x46428a447b80ba 0x14343808cf092ff)) (q (w 0xfac2ea80670a3e 0xef42d94cf38d46 0x33de615841c99eb 0x2aa61c383831551) (w 0x33e6009801b01ed 0x2d4267dc3af0b5d 0x22da5a8c4c30a32 0x1a0416e4cfd8b8a))) (q (q (w 0xe1c1c28ce499ff 0x340e1a082b89a03 0x34162a2853f09d1 0x13aa683c0f719b5) (w 0xa6434f4d0981ee 0x150e2a18cea9a17 0x259a675c6ff111d 0xa6c6814d0d8aee)) (q (w 0x22bc08c87e49a07 0x343e43b80cf1936 0x32da688c561003d 0x150c4b349899312) (w 0x262409b8c9b115e 0x21dc067801b1a1e 0x2626252858c92cf 0x3442687c64112c5)))) (q (q (q (w 0x331c1f388ab0a7e 0x4642a1850d170e 0x6c45e8c9b115e 0x33ac46589670fca) (w 0x32da067c877019e 0x2cdc295453f8a3a 0x33c65c853f0a87 0x21da067c8771952)) (q (w 0x32e42a1453f8a7e 0x14fe29f88770d5a 0x223a2a1c0d512c1 0xebc27749678e0e) (w 0x22dc6698840966f 0x18f25c3c5df0bea 0x131c66d4ca98486 0x32e62ca85b2996f))) (q (q (w 0x32cc2618c1f09cd 0xe1445e8383169e 0x1a645c389ac983f 0x13bc66d8c550ac2) (w 0x327c45583af183e 0x259c29f8877117a 0x331e2bc858c970f 0x333457e8cbf1195)) (q (w 0x263a666c8b31186 0x2d5445b498f8ae2 0x263c00f857517f6 0x326c65f88af1196) (w 0x307c1d484e509c6 0x22f41c18ccd169e 0x22cc29f8877019e 0x33644b388c3170e))))))) (q (q (q (q (q (q (w 0x2bf42618cb2819f 0xe141c18c9f1156 0x223a4c7c8770a7e 0x152c4cd833519aa) (w 0x210466c84c309d2 0x326c5cc8b71115e 0x14fc43b898f1196 0x259c46180cf114e)) (q (w 0x7c403180b68a7f 0x30fc447830d051a 0x1bc42087c10322 0x1b245b88caf1732) (w 0x33ac46547c1914e 0x35465d8b4f0f82 0x259c46180cf0a7e 0x223a067c381070a))) (q (q (w 0x33c42e8d011942 0x61c0f140cf90ee 0x1f06120863c8a7f 0x1aca067c0cf19cd) (w 0x1adc52c48778bd2 0x306423d85d492cf 0x11ee2f383df0d46 0x10524c7cb99114d)) (q (w 0xf6424d85ed075e 0x2e1e1d78c84969f 0x266a60fc4c90a1d 0x33442d74c3f8682) (w 0x7da642c6990b66 0x1aac17f4ca18382 0x32ee34e82f89967 0xbea65fc56309cd)))) (q (q (q (w 0x15a42c64ccd8382 0x334e2a586e299a3 0x33f266ac23b0339 0xe1c1c181a30382) (w 0xc0c1654ce7819e 0xc0c0c889ba99d7 0x340655488c299fb 0x3fc17a83650fc9)) (q (w 0xe141c184fd19ce 0x22ba673c0cf060e 0x2e644208ce70a2e 0x148c4534ce7911e) (w 0x105a66cccd919ce 0x24e416f4ce7810e 0x64011879e9a23 0x309a689c8e9003e))) (q (q (w 0x1a9c286850f07d6 0x3456130865a984f 0x345e0c882a90591 0x7e24b6c27b12d9) (w 0xbda68cc1bd04fe 0x12d427e4d1b8d52 0xf240eb83fe9a3b 0x14bc2154aed95da)) (q (w 0x1a9c5e64d1f889a 0x272e35489ca979b 0x34861ac835b12e1 0x6ca691c0470339) (w 0x34962e085c504a6 0xff2693c5951181 0x187424986cf0892 0x2bce24e8af29a53))))) (q (q (q (q (w 0x34ae11b82430169 0x34b626380f30e39 0x87a522c0c31489 0xdac1b489b118ce) (w 0xcae195813a9a5f 0x34c624c84a5003d 0x424699c93905b9 0x245c00c8be49a6b)) (q (w 0xbc38d8d1e97cb 0xadc36982b90da2 0x10c01b81f09a3f 0x22a645482b89a6f) (w 0x7d2195c32b02a9 0xa1e042818b050e 0x349a69cc6370b69 0x15844af4d278bc2))) (q (q (w 0x4345ae818492bf 0x1d343a487170e66 0xb7c02b84fc9a77 0x119c1ea4d3d821a) (w 0x350615587909a7f 0x1e426a1c4b30d11 0x20226a2c2cb0186 0xd943ec4d4786c6)) (q (w 0x45c3ec4d499012 0x35361198d369a97 0x310a6a5cd4b0f21 0x1c144044d4f86c6) (w 0x58c1e485c49aa3 0x185c2d24d5382ce 0x20c455388249aab 0x58c2f685df1aaf)))) (q (q (q (w 0x152c4cd4d5982ce 0x5840b1870c9ab7 0x17842f78d569abb 0x356440a8d5d0ffa) (w 0x29ba6abc16702c6 0x77c1e1806f0722 0x178c3fe88250b8a 0x185c40a88310bee)) (q (w 0x20845b585a7072e 0x1a2425a881d1aae 0x59c0b0816502c6 0x12ec1e94a6f8d6e) (w 0x170c2e2864b0eae 0x1d9c2f18771104a 0x188c30b83a31062 0x1a244108b6b0b4e))) (q (q (w 0x140b281631aae 0x20340b381610016 0x29bc1fa86b71052 0x3d458247719aa2) (w 0x2b644b482ca9ab3 0xc0c153811501e6 0x4744b949698d56 0x35644b4879112e7)) (q (w 0x354c40e86ab0d3e 0xc0c2f288250b2e 0x12cc30b87fd1062 0x1a244108d5d16d6) (w 0x20643b888151aae 0x57c0b286b714de 0x1dc66a882a702ce 0x169a4b4c519182d)))))) (q (q (q (q (q (w 0x59c0b08a6f872e 0x351658c8d44982f 0x20243b886ff106d 0xc0c6a482fc8ee3) (w 0x63c01b81f69a93 0x1dc41778d4b9a96 0x2c626a8c0c30606 0x6e43c888091416)) (q (w 0x30c6a882f700ce 0xa9c415815f1a92 0xbcc6a54d498606 0x352418187710186) (w 0x19ec25787b685e7 0x18fc3208831051e 0x354c2e18615102a 0x352e0b3816316d6))) (q (q (w 0x1aac40e87710322 0x35266a486a9104a 0xb2450583631309 0xa9c415815f1a92) (w 0xbce40482f30606 0x7ca55dcabb09d9 0x45412e8791031e 0x1dc40dc8ad905ee)) (q (w 0xa9c355830312e6 0x57c50582ca92e7 0xbcc18182a71056 0x352c4124d499012) (w 0x6e44b98d1b103a 0x33f44048d4906c6 0x1dc4153830305e6 0x152c62684ec85e7)))) (q (q (q (w 0x1ff46ae899b102a 0x2eac41b8a971032 0x25ce19a82f31012 0x25ca54ec1c71539) (w 0x2eac41b86b71a86 0x59416582cd1012 0x25ce0b382a7041a 0xa9c3548ab50fb1)) (q (w 0xdc05787b69a87 0x96c0e28791007a 0xa9c6a382f704ca 0x35264b98ad90186) (w 0x1edc1378b971901 0x2ccc2e182710c7e 0x59c0b182f10186 0x1ff46a1882512e6))) (q (q (w 0xbc66a486ab05e6 0xbc61788d4705e9 0x1edc20c84af1061 0x20541c883c30c82) (w 0x136c2e285c300de 0x58c25a81df1aba 0x1e42257c16702c2 0x12bc40c80f501e6)) (q (w 0x1aac40e82f1038a 0x3546a188251a92 0xbcc3fe877112e6 0xbc4180880885e3) (w 0x12be4ad84fa85e3 0xe441d785a71041 0x12d440c8523083e 0x20da40cc16702c2))))) (q (q (q (q (w 0x12b440c86ff194a 0x1dc4404816702ca 0x1edc6ae881500de 0x1ff40b0816303be) (w 0x4746a2481985e6 0x65c10f835f16ce 0x20241808a0b168a 0xbc4153882b02be)) (q (w 0x147420f42f18d56 0x20842d38391095a 0x1edc40c881d05e2 0x77c0378d5d102a) (w 0x1dc40b3816102c6 0xb32178c2f30ffa 0x58c16f42f38d3a 0x1bfc404477182ca))) (q (q (w 0x1cae186872a9033 0x336a4adc1971449 0x1b8a4b9c4c30a32 0x122c32d4b97866a) (w 0x1dc2640c15b04da 0x16545de47718212 0x329622583fc977b 0xef26a1c75b0ef9)) (q (w 0x351e01d8d4588b2 0x2a9a6a4c56914d9 0x87a553c16702c6 0x7cc0de8a0b1a2e) (w 0x20ac0af828f0c62 0x6442d88809061a 0x23a6a5c5e10b2a 0xd2c561803b190e)))) (q (q (q (w 0x352c31e89af0422 0x6442d885b308b2 0x20ac0af85950bc2 0x325c1ab83f50d4e) (w 0x20646ae87fd061a 0x352e40482f1100a 0x282c1648abd1a81 0x7cc0fd81c3037a)) (q (w 0x2024186882b02be 0x35461be88089a83 0x9bc02f80a1011d 0x6f43298d190bae) (w 0x35040c78d511416 0x185c418828f0bca 0xc346a5882116d6 0x325c6ae83570ffa))) (q (q (w 0x20ac0af83f50fb2 0x1a9c4048819106e 0x3012137c2f1100a 0x325c4024c05837a) (w 0x282c4048b2905e2 0x20ac0af828f180a 0x202418683df0d4e 0x301613788150bd6)) (q (w 0x20dc410861716d5 0xa1431e4d199032 0x16c42d98d410756 0x20c468c85950322) (w 0x202440c85eb180a 0x2da602c26f102a 0x2ccc13887b71856 0x30641338ac300c6))))))))) (q (q (q (q (q (q (q (q (w 0x16542ef85d50b9e 0xbc435388311a32 0x1ff4137881507be 0x1bc5d047b7980a) (w 0x1ff43db851d15ee 0x9bc40a83df180a 0xbc43b8880484df 0x9be137881d0ee3)) (q (w 0x345a3dbc4c715e9 0x209240ac30d068a 0x1e4240ec26f154e 0x1e424c8c0371322) (w 0x1744668ac9158a 0x20c42f781f303f6 0x57c40a896d103a 0x644404830d1056))) (q (q (w 0x30c4c887d8919b 0x99446680370f22 0x7cc02e81d104c6 0x207441885ef03f6) (w 0xc340c8881512da 0x2024178882b02be 0x2a9c13c415f84de 0x11bc1e987790eaa)) (q (w 0x58c59985c30b8a 0x80c0ff81670016 0x20940af87fd0ee2 0x57c3fe8d5d04de) (w 0x1a242988d4282bf 0x354419a86b71336 0x1ff4237830d051e 0x305c2e185c506ae)))) (q (q (q (w 0x2e9c3118c971aba 0x584007816502c6 0x20dc414880d02ce 0x20843b888091032) (w 0x3464418826f104a 0x3e0af82f1100a 0x1da43ac84b70745 0x188c23783d30ee6)) (q (w 0x2dac2d385c30b8a 0x5940b186b70d12 0x59c0b0800b000a 0x206441b8829101a) (w 0x20940af88210ee2 0x1a22002c00f04de 0x120c1f6400b896e 0xaea0afc5d1001f))) (q (q (w 0xebc276416381c2 0x7fe0af88c082cf 0xbda101c4550b5d 0xc2c3594263855a) (w 0x59415d426f8d4a 0x586002880102c2 0x5820b2c0d5149d 0x1aa454e416181c2)) (q (w 0x130c28b8afc85e3 0x140b088008ed3 0x5861c38592800b 0x1e0a2c9c3870f01) (w 0xe1c3c24771870e 0x1e0e2308ca88f03 0x34323c2c4c319bd 0x14645c347918a3a))))) (q (q (q (q (w 0x1ff629188b08fb3 0x2ad2400c3031615 0x147464948058d52 0x20363508ca29013) (w 0x2d3a40cc6ab1921 0x148c448481d8a32 0x1ede01087b69043 0x2cea412c5531745)) (q (w 0x1a2c58b48298c0a 0x11de2b684769057 0x3f2418ca1b1919 0x175a07dc0fb002a) (w 0x300a07ec5d30d1a 0x11144e345d3898e 0x20de2228a7e8baf 0x11da448c55317cd))) (q (q (w 0x5ec4b744778922 0x14444cc8b0c9163 0x21d2466ca7b0d56 0x1dc4344499196da) (w 0x271e0c082ba9333 0x29fe0d6807103bd 0x1a7a54ec00518c5 0x15945ab4aa78b2e)) (q (w 0x12f408184fc956b 0x1d3257ac3c9158b 0xa7437687170c92 0x168415d8681053e) (w 0xb6a57bc0050c36 0x170a585c31d063e 0x26fe126824b137e 0x16ae02385ab077d)))) (q (q (q (w 0x2c4a586c3c90b81 0x4240954b138966 0x2cce4818bc8962f 0x6ca59dc68309b1) (w 0x40c27d4b4f809e 0x40c1e789a896d7 0x26a6002892b09f2 0x168a5c3c3c909f9)) (q (w 0x2e8634183950c32 0x13a25d1c0f51829 0x101e5d184ed080e 0x2f2608582a305bd) (w 0x2f9e2a989f109ad 0x3442601c223030d 0x26e45564c058212 0x8c01249b98c2e))) (q (q (w 0x30563e8801f0032 0x136426e83991635 0x305e00286cd0c3a 0x318e1b2830705e9) (w 0x323612482530cd5 0x32fa63cc67f18f1 0x3a442f4c918a2e 0x19ac11388289927)) (q (w 0x14d43be4c978cce 0x32a61538cea8efb 0x337e033806b0a19 0x33ae02d805f0a19) (w 0x542bb8113184d 0x186c4b84d0d8042 0x142d385a50896 0x1a9c1ef8a789a2f)))))) (q (q (q (q (q (w 0x339e1d88ce69a33 0x350635e856b0dd9 0xf526a1ccff0ddd 0xe7c26d4d4b8ef2) (w 0x15ac2b68970873f 0xa744984d51800a 0x12a425080189aa7 0x2a560028a949aaf)) (q (w 0x26aa456c0051159 0x1438549ab800a 0x4600280108e17 0x2c6a387c0050e1d) (w 0x1438d4b1b800a 0x1c4600287108e37 0x1d3238bc0050e2d 0x143a7474d800a))) (q (q (w 0x1d2600287488e9f 0x1d1238ac0050e29 0x141054745800a 0x274600289d08417) (w 0x25c2394c0050e51 0x145c64971800a 0x2c9e0028b26971b 0x31ea61bc005186d)) (q (w 0x146904c7b800a 0x22a600288a89a43 0x34ea68fc0051a3d 0x17cc1374005800a) (w 0x25c41ca85a29a77 0x191c325890e9abb 0x1c5c3a081b49abf 0x2ef62ef8bbc9ac3)))) (q (q (q (w 0xbea6b1c7410365 0x17842e84d65926e 0x87a6b3c5950382 0x1a5c36182fb0372) (w 0x1c2c38f4d698d16 0x1c5c39a471f80fa 0x6ca6b6c1851ad7 0x1bca6b7c7490e7a)) (q (w 0x1c6c2154d718ada 0xb7c34285c29ae7 0x6bc1ad89c09aeb 0x1aac08a850e9aef) (w 0x5ec15d4d798996 0x7e401c81f29af7 0x27ee0b589fa9afb 0x35fe06885450275))) (q (q (w 0x360661383ef0a19 0xadc15c802f1ad9 0x258c12989c09adb 0x154c2a68d2112e2) (w 0x199a6c1c33f0672 0x361632386ed08d2 0x361e2b683c509f1 0x17526c4c30313ed)) (q (w 0x362e35381c307d6 0x33326c6c3931ae5 0xdc20b4ccd8d52 0x35626c7c3b109de) (w 0x68c5574d918606 0xa6c08482dc9b27 0x365e0e085d89b2b 0x359a6ccc1cd0bb1))))) (q (q (q (q (w 0x177c67d4d9b8d52 0x245a6cec6110c1a 0xfb26cfc7d10526 0x1aa45874da180be) (w 0x368e1468c14961f 0x3696219843d0872 0x10cc60ac2931829 0x245a6d3c43d0872)) (q (w 0x7b40f24c15982a 0x173a0f2c6110c1e 0x31840f6c5d100d6 0xaac2758bc503ca) (w 0xb4416586910d3a 0x796308860f0426 0x36a6308860f03d9 0x23626d5c07b162d))) (q (q (w 0x1dd41ea4dad80f6 0xfac4bf4daf8efe 0x36c63488b1892ff 0x27626d9c17b1665) (w 0x183467d4db5896a 0x17c42d84cfb8c22 0x774530817111b2 0x2a126dbc6110c1a)) (q (w 0x78c2018db982e2 0x1d926ddc6110c1a 0x3a40954dbd94f6 0x6ac17b88869b7f) (w 0x190c5fe4dc18346 0x12e42e185c50e36 0x258403884db0d06 0xb444364bfd917a)))) (q (q (q (w 0x23a45fe80d501de 0x1ab42ff83f5075e 0xe4448b88510b72 0x2ff46db891a97fb) (w 0x5c401585b10b6a 0x184430681dd03c2 0x36b44284bfd90a2 0x2fbc08e8dbc9b6f)) (q (w 0xecc47480ef12c2 0x36dc1d784090822 0x84c6308b4510da 0xe4421e84390866) (w 0x33ec4b088e88823 0x1ec35588d911ee 0x2e5415380d51b82 0xe4420885b11a46))) (q (q (w 0xbd4308860d0426 0x68c42881ab110e 0x1d9408b87f48823 0x84c0ce8b950186) (w 0x21440d5888705ea 0x2e3c24a4c618346 0x35042b684471b6f 0x190455584af0cd6)) (q (w 0x3fc6dec8bd0c06 0x58a6e1c8f705ea 0x370c3558dc10532 0xfd4630819b10da) (w 0x68c42881ab110e 0x75c20885b51b5a 0x214448b86110c1a 0x16e438285fe82c7))))))) (q (q (q (q (q (q (w 0xebc6df88e88823 0x16d45a2886d0822 0x58c0f181710b62 0x6ac44382f501fe) (w 0x18341388bfd0346 0x240c6d383770c22 0x58e1bd837910a2 0x16c42da83af0bfd)) (q (w 0x25c2208c6110c1a 0x6ac6024bfd8c3e 0x369e0d581e098c3 0x17f420e83c316a9) (w 0x236414984ad122e 0x16e4037807b0fa2 0x36b60b1859910a2 0x370635582a71b81))) (q (q (w 0x21b46e08da7110d 0x370e0f181e102f6 0x1ec46c851d1b59 0x370c6d6c8510d5a) (w 0x2fbc428837704e2 0x58c2198439087a 0x5ec180886c9b87 0x36b46d381e3110e)) (q (w 0x2fbc0b1885104e2 0x370c2198439087a 0x370e08d87f49b5b 0x68c0d5888705ea) (w 0xddc138817b03ba 0x10f45f7885102c6 0x37161bd84330872 0x37060d58dc1110d)))) (q (q (q (w 0x37043818aa5122d 0x10cc21c843d17de 0x1c0c6e2886c8e07 0xdec0b1885106ee) (w 0x367a381cdad1236 0x246e0b18ba70c2e 0x23a4576852311b1 0x3543688a5d0b42)) (q (w 0x1adc16482cd066a 0x31dc17b4aed82e2 0x247a63bc2a716ce 0xa9c0b88aed1766) (w 0x2ecc6d8819e95db 0x2bb448d891f1506 0xddc10c821318ee 0x58c38185990b72))) (q (q (w 0x1bac170491b90a2 0x31840848bf895db 0x214448d88870356 0x305248dc1630e06) (w 0x10f421c84331656 0x2fe6428888702c6 0x152c2ab8ca711d1 0x36c419a8a831336)) (q (w 0xb2260ac68f0432 0x31dc60a819f06f2 0x84c48d8bf9054e 0x16642dc83770432) (w 0x36f448b491b82c6 0x9c403d87d10526 0xbd407f870310a2 0x9c40ee81e30346))))) (q (q (q (q (w 0x21440b1817b06ee 0x772149c91b10da 0x5ec14988870356 0x58c138891b10da) (w 0x10cc6d1837b10a2 0x1fd20b1c43d0872 0x2b451f429382a6 0x10e410c81cd051a)) (q (w 0xf0c07e470386ee 0x3641ac80049237 0x2fe638d8d4a800b 0x1ec0f18db907fd) (w 0x1ec6dd4c158c02 0x352e19a8b7498ef 0x18443068c1511b1 0x2dfc15d4c1590a2))) (q (q (w 0x2ccc68e817b11d2 0x177c206840911ee 0x36944288c1507be 0x1a7415380ff10da) (w 0x346c17a83c30532 0x184430782710bb2 0x1c141bb867906f6 0x1aa42198439087a)) (q (w 0x21b2204c163121a 0x2ccc4e78b7f93ee 0x29840b888d90bbe 0x68c0f4885103ba) (w 0xdec1bc82710812 0x10e421e8163121a 0x15346db41e98866 0x2814204c8bd0c06)))) (q (q (q (w 0x19a433685d708d6 0x2ccc37f891f0c2e 0x367e21c8433087a 0x176403380630525) (w 0x3d43b2813b07c6 0x1a440638d9f11d2 0x21b416880d50592 0x874307817102f6)) (q (w 0x10f459983f50c22 0x1762149c4390866 0x67c1f182c90d22 0x84c07980f50eca) (w 0x17626d1c6110c1e 0xb2c0f28691081a 0x177c308860f1b46 0x103607088b083cb))) (q (q (w 0x2ccc42881e510da 0x10e4219843d0bbe 0x23a40718d9e83cb 0xa4c0ee81a303ca) (w 0xde413883f50bbe 0x58c486891706f6 0x21440f4888706ee 0x5e400241e58cf2)) (q (w 0x365458b829b02e6 0x1a9c16488f710da 0x30541e185d90d22 0x68c0d281e302e2) (w 0x1804530807b0b32 0x9c442881e511b2 0x22f430886030c1e 0x243433c837b06f2)))))) (q (q (q (q (q (w 0x1c140f4888702c6 0x36cc43640059b4a 0x5c449b82c90b62 0x1ec0f081e30346) (w 0x183c1388da510a2 0xdec1bc86110c1a 0x24342198439087a 0x19a20f2c00502c6)) (q (w 0x1bac48f89170c2e 0x1a1c16e86ff0e0e 0x33ec59984ff09fa 0x221c0848d1d11d2) (w 0x174407e86a90786 0x236466488f704e2 0x183c308800503ca 0x10e421e8163121a))) (q (q (w 0x5ec43641e98866 0x2ccc0cf82c903ba 0x10e421e821304e2 0x68c1bd83790866) (w 0x1aa40e680130d22 0x7a410c8163121a 0x150c165429390a2 0x16bc474819d0722)) (q (w 0x4c1498d9d0b62 0x84c34886a9039a 0xdec1bc860d0432 0x79446c8cc911ee) (w 0x24343078611000a 0x16c2149c1e902c6 0x21b414c8a1d02e2 0x347407f8b6705f2)))) (q (q (q (w 0x23dc3068d9d11d2 0x183c2e783c31992 0x5ec5bf45438c22 0x150c59981dd02e2) (w 0x68c1498da9039a 0x864138885103d2 0x23641bb837b06f2 0x58c486800503ca)) (q (w 0x7a62198439087a 0x221c149c1091459 0x173c0d181c10786 0x184466488f70ba2) (w 0x15a438144338c1e 0x4240d181c31a22 0x10cc35488870fea 0x236466488f703d2))) (q (q (w 0x183c308800503ca 0x28fa21ec163121a 0xf8c27f80ad0ad2 0x1fd421e80fd0786) (w 0x221c084828d0432 0xddc0f484330d52 0x79446c8cc911ee 0x24343078611000a)) (q (w 0x2362002c43902c6 0x348c2d740ad977a 0x12f434441638b62 0x7a608584fa83cb) (w 0x2a0a219c0670399 0xe2a21ec335152e 0x2c3a2a1c045018a 0x326233cc6110c1e))))) (q (q (q (q (w 0x28fe0848703968e 0x2c3e28f852907d9 0x329a5a3c4c31921 0x365a5bfc5630986) (w 0x3246308860f0d52 0xbda002c005113d 0xbc0c14cfb854e 0x347625d84f88307)) (q (w 0x348e114822d0b49 0x365e14e829f1355 0x2a6e1e8810d1535 0x1b3a6cfc7330e91) (w 0xb226d1c6b90a9a 0x1ec0f14da58d22 0x313e1ab8c4e9b53 0x25c26d6c74f0f5d))) (q (q (w 0x1c5c3a04db18c8a 0x227a692cd251b67 0xd0458a4db98e0a 0x36f61e48b549b77) (w 0x25c252cca5910d9 0x18644b84dc1863a 0x5343674dc58c36 0x372603283ee9b8f)) (q (w 0x5ec6aa4dcb82b6 0xe5c26d4d558b22 0x373e59387489b9b 0x6725eac35717a9) (w 0x27c3b24dd18086 0xcfc4d54dd38176 0xadc01380d90672 0x5c40ce81df0576)))) (q (q (q (w 0x214445e86030426 0x2c6c26c49ab90da 0xade14e82b69bab 0x227a5c6cb911719) (w 0xe9a48bc9170e0e 0x16325c8c71b0ede 0x35ca6ebc5770a2e 0x15345f94dd98ad6)) (q (w 0x13e26eec3971bb7 0xf246efc4bb0ad6 0x378e38a87a29bc3 0x1c6a5c7cb8f092d) (w 0x1dc03880b71ba6 0x374e00288bd00de 0x40c6f2c0db0255 0x5f41d085a69bcf))) (q (q (w 0x6b41e88aea9bd3 0x37b62b6842a9bd7 0x292a6f7c0e91641 0x31e427c4a4b8a3a) (w 0x5345564df188ce 0x37ce35b86170d9e 0x245c44f86ff123e 0x37de28e858c9beb)) (q (w 0x367463bcc7711b1 0x25c425b8a149bf3 0x23a454b831d0d9a 0x19b430f861d1bf2) (w 0x192449488bd0c06 0x245c35b86ed0c8e 0x78c03d84089bf7 0x180c2a689710452)))))))) (q (q (q (q (q (q (q (w 0x1b42204c445117a 0x197c6fec6cf029a 0x247c35b86ed1bf6 0x214448b889f0dfe) (w 0x37ee4868df51206 0x5c44b0812903c5 0x16bc2d888f70722 0x183430785df1992)) (q (w 0x37e44748c770c22 0x1bfc54b891e92c3 0x3a429f4c77913e 0x325439780310252) (w 0x180c4b8871517e6 0x4a46ea453f917a 0x93c0f0807700e2 0x19a430f86cd0a7e))) (q (q (w 0x22f430186eb063a 0x12d42b7453f922e 0xc7c0b087930d12 0x14bc204877b0eb2) (w 0x258c324865f0d9e 0x180c4488c770a7e 0x258423486b7117a 0x1bfc48f8903121a)) (q (w 0x1a22204c917113e 0x1c6c0b088918546 0x13cc017877b0856 0x221c47b8b170ad6) (w 0x15c2ec86a90d4e 0x5c42d88c150786 0x1ec24981a303c6 0x23a46ce88d914c2)))) (q (q (q (w 0x37ec4b084690812 0x1834301860f121a 0x1adc32e88bd0c22 0x36e444f86ff123e) (w 0x37d44818851122e 0x247c29f8c768813 0x14fe234889f0dfe 0x2e43c6803f1ba5)) (q (w 0x1bc03d87d1092a 0x23a4208817103c6 0x123c23487f50a7e 0x29b43358d0f0c3a) (w 0x10242dc86411556 0x247c35b865d000a 0x245c6dc889f0dfe 0x10266fa890310a2))) (q (q (w 0x1b442a685531b81 0x1bb432386610d9e 0x1adc45e86031252 0x1f460718c948a7f) (w 0x22f4301831d12e2 0x258c3308dc692c3 0x14fc35b8a9712c2 0x1bfc48f827304ea)) (q (w 0x2b260ac917113e 0x11b447b89e10d4e 0x1b3a056c60f0ada 0x305463bc61d0aa6) (w 0x247c35b853f015a 0x9cc481889f0dfe 0x2b6486891704ea 0x13b42a581471335))))) (q (q (q (q (w 0x23dc58b853f81aa 0x1a3c35486a7110e 0x5c40ef81a30bb2 0x100c1e183910b6a) (w 0x367446c807b13c2 0x183c48680ad11d2 0x1bfc48f86110c1a 0x2a5a056c903113e)) (q (w 0x227c37f891f12c2 0x258648b827504e6 0x28744438b4310d9 0x171c34281d50356) (w 0x15b423688f70b82 0x343c3fa864112c2 0x1bfc48f86b714da 0x27824b0c917113e))) (q (q (w 0xb1c41888d90792 0x21b45b28301054e 0x1e4c44388ad0ade 0x14bc3ac8d210292) (w 0x22f4301899b0a96 0x23a43fa8851000a 0x77c03d83d2982b 0x1d741ae81ab0b8e)) (q (w 0x1d3c6a887450ef2 0x22f43018c15063a 0x21440b88a7f113e 0x221c1638b6494ff) (w 0x7640d58cdb1356 0x130c28b88d90d0a 0x23dc4f085c10b8e 0x104453f856d08da)))) (q (q (q (w 0x18743fa896111d2 0x19045368d0f0cce 0x197400280ad0b72 0x227c37f891f0d6e) (w 0x9cc6fa89031b72 0x245c428840904ea 0x2b43328dfc815b 0x1bfc48f86b70812)) (q (w 0x1362056c917113e 0x155c36741438286 0x1026323866a83b3 0x1ec201441188d2) (w 0x2586256858c90a3 0x1c424d5c24f03c1 0x25c253fc7490352 0x1b3a60ac6bd0d7e))) (q (q (w 0xaea6cec6b90a5e 0x41c38d4db99272 0x1dc3884dc18206 0x374e18e86d09b8f) (w 0x25c435d83390da1 0x247c37f889e9bab 0x37d63248748923f 0x25c217ec30305f9)) (q (w 0x1a41f64df9844a 0x70464885eb05ea 0x29b221cc4390cf2 0x10e448686798d6e) (w 0x245c48f80ad060e 0x236221cc89f09e2 0x17ac3ac89031742 0x6d407e873b0bc2)))))) (q (q (q (q (q (w 0x183c5368c79121a 0x74c48b88bd0c06 0x12ec33f81a3015a 0x13ec12780570786) (w 0x221c0848d1109fe 0x247a21cc3570872 0x10e621c8c919252 0xcd444f830706f9)) (q (w 0x24346b38903155a 0x2b4002860f14da 0x1aac1ab86b7122e 0x24a448f843911ee) (w 0x187c690460f923e 0x266c36885530a9a 0x37ee35b88bd0c06 0x1d3c25b861d0855))) (q (q (w 0x360c19f84d90d9e 0xdf4186886d01d2 0x22f43018dfb066a 0x245c1ab80ad000a) (w 0x360e1ac835b0d6e 0x37ee4cd854b194d 0xdf4186834110d9 0x33a43b28dfb066a)) (q (w 0x23a426185171a1a 0xd5c05680051b06 0x191c3538577113e 0x29b437687f5121a) (w 0x245c21c88f70d6e 0x10e63078887123e 0x291c07f8d0b05b9 0x183e30886130986)))) (q (q (q (w 0x184e48189650b69 0x199a21cc4391921 0x32463358965844e 0x1f24efc33513bd) (w 0x28b2390c77f0e42 0x28b60848051009e 0x2fcc30b83910c25 0x87410c852f1b3a)) (q (w 0x10e405686110c1a 0x247a306c917123e 0x26e2308c8f714ce 0xb3419a890302e2) (w 0xc0c1538ca919fa 0x184e48b891f015a 0xdf24dcc7450e75 0x180c1ab8d2113be))) (q (q (w 0x1adc48b8005117a 0x15c0da49df923e 0x343c4b182e10c92 0x10ac3a189df147e) (w 0x2b40e988bd0c06 0x15ac2b68917123e 0x1f0c44f4d0b8872 0x364407987650fea)) (q (w 0x184e05682a70c26 0x1adc685861d1bf9 0xc340848917123e 0x184c443889f015a) (w 0x23dc436861111d2 0xd941aa837c8c23 0x1b3c222866686ab 0xcc469046138c3a))))) (q (q (q (q (w 0x15b42b586eb0c26 0x10e445e86030d6e 0x221c6ca8917123e 0xc1c1aa87f48ecb) (w 0x1410e8213113e 0xac448f86c9015a 0x23dc30887650c22 0x8765a187f48427)) (q (w 0x1d6210cc2190879 0x191c2b7879318ee 0x8641be83570dde 0x1445e86030c1a) (w 0x2b418689170872 0xff210cc91f0d6e 0x123c1c8835588da 0x375c27389df11b2))) (q (q (w 0x152c29789030fb2 0x184c19a899b155a 0xd5c375837d0fea 0x1adc48b8439000a) (w 0x162618517123e 0x343c30786a71219 0x15a410c88e9000a 0x2b418684f10872)) (q (w 0x84c44f821d110e 0xd52002c917123e 0x26e40da40ad88d2 0x152c06a84e88433) (w 0x87648f86d30572 0xd5619a82990571 0x247c35b800514b1 0x1aac6e18a46887b)))) (q (q (q (w 0x10e647484390ad2 0x221c14d83410439 0x23a428b84c30872 0x84c48f86b7087a) (w 0xbfa002c00510da 0x5cc45642138d52 0x68c2e3421d857a 0x10f60d182e08873)) (q (w 0x29b4301c67d0b85 0x524462460d8c82 0x18460d88a9a8c1f 0x1d9612782570b85) (w 0x1c423fac69d0a29 0x11bc335486d81e2 0x1dcc69f83d5110f 0x13e408181070e1e))) (q (q (w 0x4aa44fc4b51256 0x78245ec071020e 0x23661ea805100ae 0x23643b9854f0eb1) (w 0x236659884b509f2 0x13e446c8467110d 0xf4427e4887896a 0x2fca46ccdc10e36)) (q (w 0x2eec26b48e98a5e 0x1d2c344439d873a 0x2ea23a5c60b0412 0x256247bc9a9079e) (w 0x15b427c890388de 0x1d2c47b877e921b 0x23de25a80110e22 0x240a48bc4ab0831))))))) (q (q (q (q (q (q (w 0x1ec62c491f88da 0x1d2e304874a9373 0x35ca4efc6b90da5 0x6ac5978bc90c0e) (w 0x75c5cd875894b3 0x2fe41ea8bc90ee6 0xe5c1d08a2d14b2 0x136c58b8c950892)) (q (w 0x32642368c9b09b2 0x2966084892b096a 0x263254dc5fd0831 0x14cc34482a50642) (w 0x24ac08182b109b2 0x23dc07184b50b22 0x16446f4839d0e2e 0x41c08182b1096a))) (q (q (w 0x1bec4504ba99256 0xd745c4889f1777 0xd945b3489f8de6 0x1bfc44f4c598d52) (w 0x1c3c3ae86ed0d7e 0xe5c1d08bf908de 0x24ac081810709b6 0x227e25a84f91752)) (q (w 0x22344528c590ff5 0x227c4ac8c599226 0xe5c1d08bf908de 0x3fc25a84f909b6) (w 0x2ea449581070206 0x78c12481b6913f 0x38c44f4ba983be 0x1bec2568a9a913f)))) (q (q (q (w 0x3e263bca870f7e 0x342e5d58bb30086 0x229263bc6ff18ed 0x1c1c54d4d8394ba) (w 0x29a446f87d7095a 0x1bc1e18c771b06 0x23dc0818de709fa 0x1ab426d8c950722)) (q (w 0x16e444f85990562 0xe746f489b91bd6 0x23da4dcc4b50b22 0xe744dc80db0ad6) (w 0x12d42c88deb1bd2 0x4aa1cec89f0562 0x370438d88f780e2 0x13f400483d49373))) (q (q (w 0x1d646e089b90ee6 0x227454dc56d0856 0x136426d8449192a 0x5c45d94c77896a) (w 0x31dc54d8b9b110a 0xe5c26c8449192a 0x31de25a84db0742 0x24726e1c35712c5)) (q (w 0xe8463b8a9b14ba 0x136c64a8449072e 0xe7407184b509b2 0x38c52c439d913e) (w 0xe7625a8b39073a 0x215a44fc6ff10ad 0x296641f86ff14ba 0x1c821cec0e3073a))))) (q (q (q (q (w 0x11241cb83a1145a 0x136426d8b17192a 0x24ac25a8c9908da 0x80415247218212) (w 0x14cc5d48689030e 0xf1463d873b0e6a 0x1c3c38b877100f6 0x40c0848dc1153a)) (q (w 0x112427c8383020e 0x177c0d185d4854b 0xb4019889303be 0x1aa42ca82a50732) (w 0x12d427c83c31136 0x42443a889d1132 0x125464b8bba8a67 0x1b242a787570f0e))) (q (q (w 0x77c2df83cf113a 0xf2454e802d0066 0x41c08182b10a66 0x13e41c184d90892) (w 0x2a6e49584b509b6 0x16fc54d89591149 0x2a74016803303be 0x40c15885330792)) (q (w 0x13e41c1892b020e 0x12d426c84db0892 0x443a582a48a67 0xe0c08381030212) (w 0x1aec36842a589f2 0xe7407185329537 0xa941e48a9c8a67 0x13e41c181070206)))) (q (q (q (w 0xc0458042a58892 0x2974580c88d0ff6 0xb401981df0346 0x136426d86ff054a) (w 0x24ac08480ff0562 0xe7429980e3096a 0x2784234842a8a67 0x37040088a9d0e96)) (q (w 0x13dc08181090702 0x22742b687568023 0x12543208c969673 0x2ce437d87871142) (w 0xe0453488a50ada 0x22f422480110732 0xac41ce84db192a 0x1e1e29984b509b2))) (q (q (w 0x1cfc3a5856d0eb1 0xe043c38ba90e76 0xb401981030212 0x22f426c84490022) (w 0xac41ce8533192a 0x2c023a5c4b509b6 0x68c3a58a690dfe 0x44016803303be)) (q (w 0xe7415880ff0212 0x112445e8533192a 0x1d2e25a84d909b6 0x17b43c3c6671229) (w 0x12b43c58419092a 0x240446b87cf0ed6 0x26dc1d286050c0e 0x11b4037807b00ee)))))) (q (q (q (q (q (w 0x1d2c27e812b0786 0x32541c883810892 0xe7425a84d909b6 0x7821cec0e30a66) (w 0x2a72299c1df1806 0x26da3a5c02d07f2 0x4ac236802d07f2 0x24ac64a89b789fa)) (q (w 0x12d426c84db0892 0x38c1ce8a589673 0x5ec36682bc873b 0x240c2154a599926) (w 0x296652c886b1207 0x1a0417c83570de9 0x226c50e86a90532 0x10ac4d4817b08de))) (q (q (w 0xe0c44e885b10ea 0x3fc2a784b509f2 0x41c26c84490212 0x40c27c83831372) (w 0x2eee25a84db1256 0xe0c2a7889d18f5 0x2a7425a84f9078a 0x24ac08381031776)) (q (w 0x136c22484f90706 0xaf25ddc4b509b2 0x136442d8c03829a 0x136c5dd8033096a) (w 0x3a442d4bbb896a 0x1ab41ce83191776 0x31de37f88729777 0x153c13989a9110d)))) (q (q (q (w 0x8b414e86290e9a 0x5ec50e82bd0c0a 0x1e9c1cb8c771926 0xe0c08187171b82) (w 0x1124495810709f2 0x18a625a84d909b6 0x81c303835d0de9 0x53463d8d530c16)) (q (w 0xa9454e83c50a9e 0x1c3c3ae81090c52 0x41c27c83830206 0x136426d84491256) (w 0xe0c52c42a5896a 0x2562314c54d0892 0x2a741e28c7b0c0e 0x1124152854d0c52))) (q (q (w 0x41c08184d909b6 0x13e41c1892b1b82 0x153448142a5896a 0xa92314c86b0706) (w 0x300c63b42a581c6 0x25642df8ba88deb 0x12d427c86290e86 0x11bc4b8462983be)) (q (w 0x221e1c18959176e 0x287415e829d067e 0x92437a854d0c52 0x112401981df03c6) (w 0x39c03b84d909b6 0x4240838bbb054a 0xe7425a892b09f2 0xa7c4dc8dec854b))))) (q (q (q (q (w 0x324c0bd8a1d0c0a 0x11241c08c950c53 0x216c25a84d909b6 0x21ac00889b68deb) (w 0x10aa008c381117a 0x2a744f08469113a 0x22f408184f71b82 0x136c2248381192a)) (q (w 0x1a22481c4b509b2 0x1d2c3058609053e 0x1d2e27e812b1672 0x22f437a80111206) (w 0x136c2248381192a 0xe7415284b509b2 0x27842958cc48deb 0x40c27b8a9d07ea))) (q (q (w 0xe0445e856909e2 0x22f426880110e96 0x11241c0854b192a 0x4625a84d909b6) (w 0xe0464a862918ed 0x12d426c84db0892 0x1bd452e86ad0022 0x4607182a5073a)) (q (w 0x39c42d8a5d18ed 0x3542295c011073a 0x17045d44629913a 0x25c43a284730e76) (w 0x1bd60ef81e30492 0x17041b282131215 0x1bd430388850fe6 0x1a1414e82250c52)))) (q (q (q (w 0x14ac50e82bd0532 0x77c0f181a30492 0x112401980ff09ee 0x136c64a8b170256) (w 0x4073807709b2 0x12d41528011000e 0x2a741e2842a800f 0xe0c08381031b82)) (q (w 0x84e003883e8023 0x20ec074854f09b1 0xa961ce84b5000e 0x168433386fd10a5) (w 0x215c074814d057a 0x10ac69f846f12b2 0x112442782a51352 0x41c10984f909b2))) (w 0xe846e08779072e 0x12d441d80e909b6 0x1c420839d1256 0x54b))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,235),(3,756671263690891305),(5,549493036716564530),(7,1076477972109123718),(8,2150183033198975158103979327676420),(12,1053962173398220933),(15,1053962173398220935),(17,1053962173398220947),(18,80274013601924),(26,7674764365755724210318),(86,52232104517700),(103,1491011),(125,14228553877),(126,1071984270166769830),(161,414377900465692699),(174,549711270910478344306795102350),(175,4990047236500344315685013342699654),(176,222108194734179),(177,71335183677961894102401192),(178,990910679572062229),(179,8449599694789079015572),(193,10773132750418941878293),(194,10773348923201055662084),(195,10773348927599370608644),(206,810742502202318980),(207,1026915284316102788),(208,1026919682631049348),(217,10846928735012546469894),(218,10847144907794660253702),(219,10847144912193109417990),(230,819750800968704134),(231,1035923583082487942),(232,1035927981531652230),(236,68727664902229),(242,549493036447842323),(243,833265998501306502),(244,423386199232012307),(246,9076870068535266394247),(255,40878466961410820634091620507504132230),(257,8560320698774741164228),(261,1806001728584532012),(265,864783495552753749),(268,262474118076930293647676858374),(270,262463237818372264576912883718),(284,76169411045734638519992468),(296,30239925592079),(298,8117540287063462060180),(305,9076653871010986516646),(308,8080390061297998364806),(311,1121523865061089449),(323,8560068465856640852101),(329,47833453879334),(338,6198650999852967321685),(347,32989308690468),(376,8781695141208258961583),(377,950360688592978068),(378,855785096552431766),(382,9076653868811761819798),(405,67103426629303006630396046),(407,1108009767241474203),(408,563017031214342189),(419,9335106449725394895010),(423,9076870068535266418886),(426,103915861745684),(432,8633945526239057166495),(438,67102467358087024028598414),(439,4990052176471925049839250591367316),(447,80273342496835),(452,887298196832829572),(453,896305396087570564),(454,950348591616016516),(455,124804368744580),(462,815243899651678293),(463,382851053470777349),(465,11953868503918762827780),(466,11953940561512800755716),(467,11953940565911115702276),(470,70125667467949770584162437),(478,954875284611965060),(479,1026932878649892996),(480,574473094970082798742581878982),(489,12027664488512367419398),(490,12027736546106405347334),(491,12027736550504854511622),(502,963883583378350214),(503,1035941177416278150),(504,1035945575462789254),(505,1035945575865442438),(515,544758000333999643855835906182),(516,62127776325680),(518,55529028624425),(520,62128782958640),(533,15053020595190753755202),(535,923326993851793540),(537,819750800968704151),(538,932334193106534532),(540,91816603738182),(541,986377388634980484),(542,91813382119446),(543,119860593524899),(568,4058707082415199346758),(570,7933005284632488460420),(571,62128246087753),(573,616564870247980526487073112232),(599,60479448473622),(608,15052948535398095282194),(615,981902380739747986),(646,999917878962077846),(649,118211393167510),(665,88255274414892394825711620),(671,959382182505193493),(673,7342691439533838475398),(713,218259904036963),(715,15436906723),(717,4501496501875354673202),(725,1049450876786745509),(745,8412688192242479177875),(747,55531042119757),(769,67627347927078),(774,62129319952422),(775,51131317674037),(776,56630687752199),(777,563017031214809165),(787,13429734148748914294828),(789,13429788191944442740780),(797,1080994217999302828),(798,1135039063399170220),(807,13503521126143398363182),(811,131957436235982),(812,131957436235950),(813,131957436039342),(828,68727060881502),(867,138555311210682),(874,68726725247036),(897,391851654649405462),(901,1751936540138848260),(902,40134926188580),(903,1769950938648330244),(904,1787965337157812228),(905,50583239548948),(906,1751958533056086060),(907,1823994134176776196),(908,3318039),(909,1842008532686258180),(910,7748447747163028619411),(911,21763099903434936109023236),(912,262473816915562198746639171604),(913,3350793),(914,3318029),(915,3186967),(916,25994340335139282386731012),(917,8449478083853298319529),(918,3350807),(920,3219749),(921,3252517),(923,3350821),(924,3186983),(926,3252519),(927,3285287),(929,3350823),(930,1769972931565568044),(931,14646976032994075500562),(932,1783483730447679532),(934,1819512527466643500),(935,1842030525603495980),(938,3350833),(939,14352044320389790793794),(940,14499618272979467206722),(941,14794766178158820032578),(945,3350847),(946,56631426015279),(948,139102651064468),(949,3252549),(950,3318085),(952,224307217989731),(954,3252551),(955,3318087),(957,14942340130748496445506),(958,14757823148216879308818),(959,14610298737421724516418),(960,216060880781411),(961,138554573168781),(962,1121518367436087446),(963,1080924390957080656),(967,3318111),(968,118210990170247),(970,80273342496875),(971,756685010740740136),(973,1026900988382969956),(974,900800198816596040),(975,954843394345042004),(976,105562915258500),(978,2990405),(981,1134987379439861884),(984,1080944183911415920),(985,963850593599782998),(986,819735405523927094),(987,65289853477490068022427795),(988,70730683699002957085638806),(992,1135039063399170237),(993,869295344739147911),(994,109960826789897),(1000,6376087637),(1004,1031445275377049801),(1011,86871217586308),(1018,9076798001593164652694),(1022,1085493418573504648),(1024,824258248953725061),(1026,8523224525002509770911),(1028,120960709157065),(1030,9224493560170953719986),(1031,1035908187637710950),(1033,810728206269186100),(1034,1031430430090764457),(1036,7969961830873688367239),(1038,8892362086054467592393),(1040,9335011878529454473350),(1042,68726255427661),(1044,307042076661112988414421516332),(1045,1130530513351917630),(1047,309519165997544756919897989124),(1048,544758000001881679439592751252),(1051,68726255394893),(1057,623997044066210344282984095880),(1064,43985364615209),(1071,486444288650321940),(1078,119989023840511190087385094),(1083,9187586561223779877033),(1084,454900949786730537),(1091,309513422898862258386341576748),(1096,549493036112338963),(1103,106114147385384),(1108,2150098844208105591415719610859524),(1110,2150098844208105591415721020260358),(1112,454893802491289620),(1114,68915560935102388437680265),(1116,1117012568181407864),(1118,47831507435527),(1119,8560329705973257527462),(1120,8560329705973257527465),(1122,32989040254996),(1124,1116972980930379896),(1126,4381532848454270822085732772905014),(1132,123616465476733269268643844),(1140,52232909922372),(1147,22541464928263),(1158,68725315878991),(1163,8892375589155761586312),(1165,1071984270166507591),(1167,8389255239),(1171,463922444504809545),(1172,8389378110),(1173,51682885672982),(1174,563009333223923780),(1175,6308913214),(1176,46733271146546),(1177,46733271162933),(1178,144296340263207871467024375518977994047492),(1179,1071984270166614182),(1180,51682885394454),(1181,34088551882774),(1182,50583374045204),(1183,7969952822025367224453),(1184,7969952822025367494789),(1185,4026966066),(1186,119859049816219),(1187,2039932),(1188,60480052568134),(1189,977386680309416008),(1190,12950091770787864870978),(1191,1049444274347474984),(1192,1049444273005068328),(1193,74357498236005668642955430),(1194,7932955736791659724950),(1195,8523368657784919367830),(1196,8389509214),(1197,9335097462319832539309),(1198,9076626847213796114495),(1199,972894631594926281),(1200,999920078052466833),(1201,8389509182),(1202,508967236401504301),(1203,8389304373),(1204,968391031363379333),(1205,1112492474403037332),(1206,8633945523490613698722),(1207,30240126828564),(1208,262470492037476332793191841836),(1209,1031442526463664276),(1210,959370087072440467),(1211,8892303531561723437192),(1212,9076653869361651695763),(1213,55529901023268),(1214,62129319952446),(1215,74357461301979076927676551),(1216,579414276103857388564816240817),(1217,8781695141206178586793),(1218,7010591510958125162646),(1219,1044936279962443912),(1220,999920078052499657),(1221,950360688727212182),(1222,6308741171),(1223,13422321705),(1224,118210386124854),(1225,46733808001044),(1226,8523301086745796616327),(1227,7932928714643804045462),(1228,15053092659383337893938),(1229,8389361724),(1230,8389492796),(1231,138555311251631),(1232,8486403092793753395252),(1233,8560320698775009566884),(1234,9076816018191838306482),(1235,2271904730338006202848682145497134),(1236,144296839291692997547935750815164783443972),(1237,283753167957860360),(1238,623994323983129723818510745796),(1239,623994324093810174514053849224),(1240,9335106447525834768546),(1241,5111761502069798697521240633606277),(1242,32989040255012),(1245,828762948898160788),(1246,9335097462319832735940),(1247,463901001477644326),(1248,34088551882790),(1249,55529833930793),(1250,59380406575172),(1251,454892702778163205),(1252,4990052174054036508104200006320276),(1253,9224412492627606724791),(1254,963870386218524806),(1255,454892702644117542),(1256,119989355976491107170304004),(1257,8389492828),(1258,54431530385428),(1259,9335160511064878760114),(1260,50583239802933),(1261,486444289657053225),(1262,1026930679088848965),(1263,68725651497020),(1264,43985364631593),(1265,454914145604223049),(1266,130300517498972),(1267,70126147164337935236415580),(1268,414377898519330836),(1269,454910296508121096),(1270,40136872591401),(1271,8412616116498780954676),(1272,563017029805252677),(1273,55531511914569),(1274,81919790981188),(1275,846777897297813668),(1276,9076816013242425368754),(1277,8634116660276118233255),(1278,12818792558),(1279,58337607600906981700640817),(1280,46732935602212),(1281,1121496924677243028),(1282,563009333223923732),(1283,8523296573793340145704),(1284,67627213692996),(1285,8633945525140149616802),(1286,68725651431484),(1287,55617265986633109827395657),(1288,454910296977907782),(1289,382843355278901268),(1290,6174711890),(1291,1121499673590669445),(1292,900812295524917382),(1293,828761849185280148),(1294,46732801359908),(1295,1121499673590669476),(1296,92368641007625),(1297,1121500773102297238),(1298,9335097462319832473764),(1299,869299194035675185),(1300,30240126844950),(1301,9187586561773334503608),(1302,47832446869511),(1303,8560320698775009263749),(1304,138004615659709),(1305,563017031214735452),(1306,454892702174330888),(1307,68725651243059),(1308,563000534983155732),(1309,454903698095939622),(1310,9224480046622218576019),(1311,47833453936695),(1312,1040437078246473768),(1313,83016819294246),(1314,999886538451083406),(1315,1108007568553975958),(1316,138551351550127),(1317,990910129481785503),(1318,1044961022799618212),(1319,990910679572709445),(1320,990910679707410631),(1321,1044961022799282285),(1322,70125667467947571225600133),(1323,972895731307806868),(1325,1080990366486618164),(1327,68725315903541),(1328,40135395975206),(1329,117658684211351),(1330,495452589698629654),(1331,8389320789),(1332,68725181661204),(1333,62871263914449716483596424),(1334,67077793439838),(1335,454917444139032612),(1336,1121523316177813670),(1337,117658348609669),(1338,9076770979996205965510),(1339,118211795779732),(1340,1108005919353659590),(1341,972895730301067411),(1342,563009333827960868),(1343,17613609726801645310645872814238875652),(1344,8389304402),(1345,869298644079460476),(1346,1062975421308764229),(1347,8412616123095850827796),(1348,508963388580765734),(1349,60480052568102),(1350,1121531562515046584),(1351,8412562077158187901096),(1352,9076694401758298259591),(1353,131957435981998),(1354,33551491928950896100589612),(1355,8389304380),(1356,8389304379),(1357,68726724984891),(1358,247610980104290664207699984388),(1359,136904701452472),(1360,495452588557656105),(1361,508963387439767593),(1362,62129320009766),(1363,9224480048822248685746),(1364,7584145475),(1365,62129655570480),(1366,563017031214735420),(1367,9076870067985174544455),(1368,1121523316177961144),(1369,71938096822548198350643345),(1370,1139532216391024832),(1371,463922444504735766),(1372,7674714824508743729288),(1373,66498779337617297264885796),(1374,846777897163235461),(1375,4706053881015717925517961905356932),(1376,1080990368634101844),(1377,9076843046387410083975),(1378,5839044627),(1379,1022420481855627428),(1380,1022418282630906004),(1381,986407080079966358),(1382,8523224525002509566087),(1383,495452589698654246),(1384,8191210148874180280465),(1385,7674750854955969683591),(1386,8449437547608159715461),(1387,9076874545743393079471),(1388,9076626847213997645974),(1389,5132071146352543551689834926194838),(1390,8523251547150365376687),(1391,8523251547150365401238),(1392,70126220906302428157116551),(1393,828762946816958503),(1394,9076816013242291151026),(1395,8191210148874717225110),(1396,8191183131675536384150),(1397,56631627399206),(1398,499951789131743254),(1399,8855301943827497287845),(1400,12684599381),(1401,71939277553794800009076881),(1402,56630687899667),(1403,153825742729892265251529057576965141217284),(1404,116558232961159),(1405,14228299911),(1406,1139529467276443796),(1407,8892375604550803497161),(1408,76169447894176891979923510),(1409,7969930299079092404295),(1410,6789217068525546537093),(1411,9298185943824139460677),(1412,125355601207437),(1413,33539064520742),(1414,495452590436966473),(1415,1121515618052923526),(1416,454896551270432809),(1417,990909025942659141),(1418,4612194980714644938793),(1419,47832446959624),(1420,846777897163571333),(1421,262468981064678267941168398340),(1422,579421832775745762476176982148),(1423,1080994217999302821),(1424,382843355748802580),(1425,91820294275113),(1426,8633945523490613641361),(1427,1787965339640979460),(1428,869298094524989503),(1429,508963389520142377),(1430,9261373529272213880982),(1431,495452590638030889),(1432,7584178224),(1433,1026940575633997924),(1434,1116998822943662200),(1435,8449599696438547783828),(1436,32040223960462316294815764),(1437,54432000286740),(1438,50583642480660),(1439,34088551628819),(1440,4161200147),(1441,968380035039142047),(1442,869298094457921700),(1443,139102651064516),(1444,131399223476272),(1445,108313439215748),(1446,463924642386993193),(1447,10846928735012546469897),(1448,1139528917520589001),(1449,8117540287063797440645),(1450,62129320009798),(1451,119860593524928),(1452,3691388975),(1453,454910296977907753),(1454,247725470047715335),(1455,121501739794452),(1456,1432212305697226798),(1457,1842039871787941934),(1458,7121289989799294664863),(1459,9076667383459068944534),(1460,7584178256),(1461,51682885648403),(1462,118210386387095),(1463,563012082607079492),(1464,138553766846531),(1465,16912310332),(1466,68727060865084),(1467,9298185950420471021628),(1468,8389484636),(1469,8389361723),(1470,68727060791341),(1471,1139529467410686085),(1472,68727060865116),(1473,9150553421901131186296),(1474,8187682863),(1475,463918595878494230),(1476,6308634671),(1477,74960485212607560323203220),(1478,33853833906678163944341542),(1479,33853834064321745236099138),(1480,247613398103503846055725809668),(1481,8523395679932775022793),(1482,869298094457921684),(1483,1139548160517701693),(1484,4899495977),(1485,7181475876),(1486,9298127387684947132540),(1487,247725470584791078),(1488,508962288800735305),(1489,7859209291242790887558),(1490,56631425687559),(1491,59380540940324),(1492,88859811120683203371794438),(1493,1139516820879220884),(1494,54429986775062),(1495,59380540940356),(1496,626468388717372965990725599380),(1497,1139516820879220900),(1498,2324537473809313357832),(1499,876638),(1500,6308741179),(1502,9076870067985376272585),(1503,990910129817288852),(1504,124801818337316),(1505,563009333827764284),(1506,108312969494662),(1507,184668476852469765),(1508,47832447107091),(1509,55528558764037),(1510,1040449725718405270),(1511,2029367050631890780169),(1512,7932969250889076744342),(1513,76170185763930494244798588),(1514,14966841469),(1515,12818792542),(1516,74356870862035935812698271),(1517,972895723387936791),(1518,9076798002144061317270),(1519,7181475908),(1520,7382483003),(1521,8892262985418564313228),(1522,1080983771162443888),(1523,563017029335531597),(1524,2271899778577775274351287710793772),(1525,15053047628335000698926),(1526,74357830281905344559374511),(1527,981902380337037398),(1528,7969961829224622252167),(1529,50583642480708),(1530,454903699236519941),(1531,463901000940683272),(1532,252563344724350999821138575364),(1533,1040453574143418569),(1534,20771479616327491572077834781940203566),(1535,999917878961037335),(1536,68916741670855888258367620),(1537,51130847756308),(1538,51682885427238),(1539,70730573144651400432124101),(1540,4746648413806832134428326526255252),(1541,1121517267924459668),(1542,1004420928095387807),(1543,103366442524835),(1544,4501446951832817950743),(1545,486444291670548557),(1546,37178380014216030353473580),(1547,170159961016954809447304334504568998232070),(1548,609136625549358428175966994566),(1549,8560262142083443769477),(1550,7969952822025031950483),(1551,9076798003793396162710),(1552,138555311235258),(1553,508966138433806377),(1554,8191327264457543311495),(1555,69823657410009289765077124),(1556,66801010733996155004666020),(1557,131957436063918),(1558,463924644064911433),(1559,14646949005897947717636),(1560,9076798002144061571143),(1561,98531217821736868141146180),(1562,12027664488512367419431),(1563,17614360195764928077450771906454241284),(1564,56631426162767),(1565,864784046986764425),(1566,109406776270916),(1567,8389361717),(1568,936845489248256133),(1569,74355948497810652570968233),(1570,55531511914501),(1571,138555311210687),(1572,981902380739747991),(1573,14315177864286972772396),(1574,7859218307238809895077),(1575,828762947890700311),(1576,8154397711225463095432),(1577,1035950524204638342),(1578,1139529467276329108),(1579,119859452272786),(1580,9297974247153862492214),(1581,131404995559591),(1582,4990042280206309504225034221305990),(1583,508963389319012425),(1584,463922444504588329),(1585,7121267464103569645718),(1586,68915560935102388437680260),(1587,9335178527112722612397),(1588,8892375604550803300525),(1589,1062977070912282788),(1590,1121526065091354820),(1591,6752265023136403062824),(1592,9076770979996407218326),(1593,66498779297098099254927508),(1594,9187519006128649724039),(1595,106114952691764),(1596,62128715882575),(1597,2150168177918503742550628840783876),(1598,563012082741321796),(1599,10810269458237556883522),(1600,8855513637750068994198),(1601,75264192600710592740270276),(1602,70126147096801536703266948),(1603,579414276066963901516975718545),(1604,6493997087608401887365),(1605,1031445275242807497),(1606,62127776063527),(1607,68726255427657),(1608,62129789599789),(1610,52232909922324),(1612,47834259308599),(1613,5839020087),(1614,5704802357),(1615,696387),(1616,70126220762173494038659208),(1617,9224480049372071608498),(1618,490936345016475718),(1619,990910679573217413),(1620,846777347407683732),(1621,7268863942938726662278),(1622,544758000333941088814342766726),(1623,4899495944),(1624,8389156914),(1625,7932955736241568268438),(1626,47834460618805),(1627,8449581680389965119635),(1628,1044962122512498852),(1629,9076748448252428738710),(1630,7248584771),(1631,1139529467276443844),(1632,74357719601440902302261449),(1633,8707908163812835532964),(1634,122060556402769),(1635,990910679237648543),(1636,8781695141208057897161),(1637,5839020054),(1638,8523224525002509721750),(1639,8523368657784919343254),(1640,120960776274015),(1641,1139548160517439581),(1642,810740302977540228),(1643,71637304411861567680061588),(1644,1777731),(1645,8449581680390569533588),(1646,9076770979996205965462),(1647,999917878961823879),(1648,9187347846801680384148),(1649,972894631594926228),(1650,549493036112338997),(1651,65289853509024612403519621),(1652,9076798002144061571207),(1653,999917878961578119),(1654,1080994217999245484),(1655,1121518367436087431),(1656,609139043437913678975786860679),(1657,9187523510829668032647),(1658,574473397570472581674774593668),(1659,594283460734966644279719870600),(1660,12080816263),(1661,9076653869361651949734),(1662,1031424932129874068),(1663,67624126308374),(1664,16106971203),(1665,68723168157716),(1666,986407079945396372),(1667,567041827846222197714249203844),(1668,65289853518029061671239812),(1669,9335007370533190148242),(1670,1040450275608092819),(1671,68727060881470),(1672,423386197419933718),(1673,981901280825409620),(1674,131957436039345),(1675,18777495625973433720823837405930176548),(1676,1040451924943102153),(1677,8523251547150365376678),(1678,51683154124870),(1679,170161456337575601869779096912309474443270),(1680,262470492037476332793527459884),(1681,55531914371117),(1682,2089330846582459044890558647549956),(1683,1040457421293019305),(1684,4612235519709502054470),(1685,1067467472507117710),(1686,959366236768223379),(1687,42041906548524034904347471845721915551),(1688,1053962173599522951),(1689,423386197889835030),(1690,51682885484599),(1691,6789194545579406041221),(1692,8449626711987856973988),(1693,1121522215793647785),(1694,391858251249369095),(1696,7382720599),(1697,60477300727830),(1698,1067469673342738564),(1699,1067469673342738569),(1700,122603734704231),(1701,103912238358629),(1702,57128534157826009028796549),(1703,74356059178275094828277929),(1704,262472003526792244406432153644),(1705,46733271195701),(1706,4612194981816908029993),(1707,1053962173599064197),(1708,7859141737249454235781),(1709,14832083004),(1710,147019596829555599771721415410340885545004),(1711,131956831281231),(1712,252559716987521837668862312452),(1713,14905212431228647825414),(1714,609138438975003848568770707606),(1715,9076870067985376010409),(1716,5132071146352543551684886922543254),(1717,1319590975911280644),(1718,2028404386586195586886435954900998),(1719,262460819745340580137078677510),(1720,60478978646078),(1721,262470492037476332790507159556),(1722,495452587550883862),(1723,56628540252207),(1724,999917878961954963),(1725,454892702778335252),(1726,8560118009301034123397),(1727,14161494171),(1728,4503229787095005882048728666259588),(1729,1135012665052798996),(1730,67077793480783),(1731,47834259382345),(1732,846777347407683748),(1733,8560329705974398263431),(1734,17614096571487847391846150224063021060),(1735,66498890031625530464845957),(1736,7859137233649826865285),(1737,9076870067985173766183),(1738,47832917008437),(1739,2150190453584401461496005454520324),(1740,4990062091780815668180820811907206),(1741,1071983720276615337),(1742,68726725271643),(1743,1319612968828518444),(1744,963883583378350217),(1745,68726725238869),(1746,1112492474403037348),(1747,463901001410486280),(1748,40135395975204),(1749,391853303446970388),(1750,1652879341253935148),(1751,2150187984958800258232302042628102),(1752,18777597050402363529304283675741339692),(1753,1328598175166021636),(1754,50583374045237),(1755,32039854998555396720361538),(1756,3468379728164451172372),(1757,563012082606710825),(1758,508963389520404553),(1759,46732801130504),(1760,1842020080779714564),(1761,12818817134),(1762,2292182188181463838263381710028846),(1763,14647012054641986838534),(1764,1035941177416278159),(1765,569519521055222926080761651350),(1766,454910297112125460),(1767,262463237744594295481530769412),(1768,810742502202318997),(1769,563017030878879803),(1770,20771378196846996932004104412875571244),(1771,990910129817387167),(1772,2150170652891555898194179481714692),(1773,68725584339012),(1774,563005484866117705),(1775,6107619398),(1776,56630956449865),(1777,1643872141999194156),(1778,46730720731144),(1780,454917444138770437),(1781,463926292795170823),(1782,123314344738327250707513410),(1783,46733808074805),(1784,508958440778506319),(1785,8389533797),(1786,14610330274165867102252),(1787,999920077985415369),(1788,2150158270771006118243477641109550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696166,get4 s2696166 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696166 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1124427854f0021 0x24a412b88868023 0x215c2a6833f12b2 0x287415e829d0dfe) (w 0x84c15280110066 0x136c224892b09f2 0x12d441d80e909b2 0x1f2008c007073a)) (q (w 0x370427e812b00a2 0x11242b6842b0e46 0xe5c1d08c9509b2 0x1f625a80e909b6) (w 0xe7441d884f1082 0x300a109c011000e 0x2104152cdc10066 0x84c59c8ded01d2))) (q (q (w 0x213c4208011192a 0x3a426c84db0892 0xe7425a80071076 0x84e25584148023) (w 0xa843a6439d8bc6 0xe641e28d728a57 0xf3c0d389708c53 0x1834571897c8deb)) (q (w 0x1c8e0028ada8dfb 0xbe23a5c1cb0ba9 0x221e34586b517ae 0xd7c1b1816b043d) (w 0x240e00282f905f6 0x78a4dbc029178d 0x1a22014c029005e 0x2ea24dcc60b0c12)))) (q (q (q (w 0x11bc3334a598e76 0x1af42154a5d88ce 0x2b8e1ac8bb895b7 0x5ec14d81731269) (w 0x2eee04f806c9773 0x2f1e35f831d0de1 0x1a225ebc77b02c1 0x9cc3a44c0382c2)) (q (w 0x11343154c9384ea 0x154c2a6877e992f 0xade19c82b69a7f 0x6da6f3c4950ccd) (w 0xf141e4842b0e86 0x202c5d888a49bdb 0x73a5d8c00510b6 0xf2c3144dfb80c6))) (q (q (w 0xfc66a46298726 0xbda66ac5b5007f 0xaf26fec16d02d6 0x3026ffc173067a) (w 0x1ba44cc4e018216 0x266616f82dd0356 0x1b9637286411805 0x2cfa601c5db0b5d)) (q (w 0x18d40ce4b3f8216 0x38160d583d49c07 0x87a601c5951805 0x141b0421f800a) (w 0x26ce00289b286c3 0x27223dcc0050f71 0x1442149c9800a 0x26b600289ac9087))))) (q (q (q (q (w 0xd1a505c0051415 0x144d84347800a 0xdbe002836e9363 0x2c9200cc0050031) (w 0x1400f4b25800a 0x8e0028022803f 0x301a604c0051811 0x1458e4c07800a)) (q (w 0x321e0028c86963b 0x34ba4c0c0051301 0x1423d4d2f800a 0x25b6002896c88f7) (w 0x355a698c0051a61 0x144fd4d57800a 0x160028d6893f7 0x1a226b4c2a10d11))) (q (q (w 0x8ac0c34e0785aa 0x35a635d8d689c13 0x204a705c27106f9 0x45c17a4e0d8032) (w 0x94c12789629c1f 0x166e365859a9c23 0x1eaa365c55716f1 0x34c400c8e138046)) (q (w 0x203a70ac4a50932 0x385e00c8023003e 0x105a003c1d3000d 0x6e45054e198116) (w 0x8c00f8e0c9c37 0x63431885b09c1b 0x5a41664e1d8bde 0x1342004e1f82da)))) (q (q (q (w 0x640118796809b 0xcae195815a9c43 0x32e2711c3030021 0x7c7094e258bc2) (w 0xf2c27e4e138032 0x38a62c885a69c4f 0x16a2713c10d1c4d 0x6447124e2b8c2e)) (q (w 0x5ac53182fa9c5b 0x38be05080ae94c7 0x38c613f8289043d 0x1c8639081091671) (w 0x1fec45287c30f55 0x349c44d4e3390ae 0x38de0c88d889c6b 0xda61b58369043d))) (q (q (w 0x21d271cc44909b5 0x216a711ce23061a 0x388e7118859060e 0x17ac1d089a91135) (w 0x254644984b512a2 0x1b24d4c1091255 0x1ef271dc1bb014e 0x1ae429d4e3d813e)) (q (w 0x390624784029c7f 0x390e25084a91c25 0x87a710c01f1c41 0xa9c666435f86be) (w 0x333434d88c09c8b 0x93c0da4e478bd6 0x392e5e48b3f1c93 0x38ca726c1c11a35)))))) (q (q (q (q (q (w 0x223415389030222 0x6240c786ff0ff6 0x38ca4b5c2d112d6 0xa9c5808111160a) (w 0x2a0c3fd888d0372 0x1c824b5c96b069a 0x25ac582c2d3019e 0x1bfc446496b800e)) (q (w 0x394614687d69c9f 0x394e37f87fb16ca 0x39560b48bb31071 0x2c0469b80c31c65) (w 0xd14541896d0372 0x393c72a86ff1ca6 0x299c071896b000e 0x38c0038b050022))) (q (q (w 0x45c08887a092d7 0x6e41b582f5160b 0x202c4008ca91362 0x1c8600387209953) (w 0x55a719c1bf1c1d 0x38cc3d080c3018a 0x362458c818906d2 0x1efa729c2a71016)) (q (w 0x30c07c8d3704fa 0x26c41b481b905ea 0x21d46548e5306a2 0x202c45287e30e42) (w 0x1344071896b111e 0x25ae53385690022 0x25ac69bcc7710b5 0x38c390496b94ce)))) (q (q (q (w 0x25ac71182d3019e 0x16ec0b047218022 0x2a6c190859b0d12 0x166e35b86ed178e) (w 0x18a434485bb1b5d 0x1d8412b835c8b77 0x1bb423783810ef6 0x16ea314c4b509f2)) (q (w 0x166c314810b05ae 0xe0402a846f0ef6 0x153426d84f90dda 0x24a449e892b0aa6) (w 0x1832085c4b50d6e 0x3fc62c8c630346 0x1bfc49187fb1256 0x42c0088e4f0e0e))) (q (q (w 0x1c844d4872101c6 0x314199821e85af 0x38cc17a87a10372 0x2c640c48369000a) (w 0x32a4153880b1b12 0x26c41b48984800b 0x24ac07f800506a2 0x38c40fc40059016)) (q (w 0x229400287e28b37 0x388c43a80e30216 0x1c8400882d71352 0x38c0858c76800b) (w 0x16390800510b6 0x20542fa896d03f5 0xd8c1af410b8322 0xd7e013871a85af))))) (q (q (q (q (w 0x1c6a2ddc3991b19 0x4aa314c0db01ce 0x1924377472187f2 0x26c412e81f092d7) (w 0x32e60c88cb898b3 0x1aa46938a931acd 0x32d665a80049acf 0x333420782ad0b35)) (q (w 0x166e2fb81c11c8e 0x363638386fb1149 0x19a2711ca5f0009 0xa9459c4e318c92) (w 0x1354002800700fa 0x15b42b584490856 0x24f203eccb50702 0x209a152c07d01c6))) (q (q (w 0x31ea49ec16d199a 0xe041cc8d870a9e 0x2fe259cc4b50892 0x22641d08af714ba) (w 0x14081889b1a4e 0x13e402a83c30702 0x1efa57bc92b096a 0x224c4a889170116)) (q (w 0xf0c1c083911142 0x248a48bc4b509f2 0x361e37f89519b1a 0x12d427c8055122e) (w 0x10ac1278b62922f 0x25f41e7860d14da 0x112426a838115ee 0xa9425a84f9196a)))) (q (q (q (w 0x1d143ae835c89ab 0x2e2411386bf15ef 0x297433586ed0de6 0x1bf46d7846708de) (w 0x153c48b84d5060e 0x3fc27c80551672 0xa9400384b51256 0x32d422483811c46)) (q (w 0x11be0c282ba854b 0x13560d9873d0efd 0x223448bc6ff10e9 0x36d41528e231257) (w 0x612008c011000a 0xd5c70542a58452 0x111622283fc94bb 0x2764008807d1351))) (q (q (w 0x2cc2002c005096a 0x2dcc48a83351c16 0x227418686ff0e0e 0x181c30586ef06ae) (w 0x21ac0038005109e 0x170c4854011800a 0x182430381a30382 0x3be077801080fb)) (q (w 0x4ac5a7802d1b65 0x3fc2e085c307a2 0xd5c68d82f51216 0x181c103860b0dde) (w 0x221403e88bb0c12 0xa7c07784db109e 0x1a2414c829b000e 0x12d400886090c16))))))) (q (q (q (q (q (q (w 0xc1c44e407d800a 0x1a2414d888500fa 0x1c4278609096a 0x16002860b0022) (w 0x17a4003c15f0ba9 0x17e429486b28023 0x3be54985d080fb 0x44417b8e1b0f41)) (q (w 0x57e153811706d2 0xa9c50d890306dd 0x22ee6a78a0a86df 0xda24d4c2c718b1) (w 0x387a59cc2ef1a9a 0x2d3e010801701f2 0x8e257cc0c315f1 0x24925b1c2cb1362))) (q (q (w 0x32d65d58c5994d2 0x13440618d0b18b1 0x12d400288a3196a 0x282c16b898498b3) (w 0x3144644d0b8696 0xbd410f81bf0666 0x240c16b868b130a 0x342c58c8d890312)) (q (w 0x20d44518cb518b2 0x20d61538005096a 0x286c0c7815f0fc5 0x1a941538a030596) (w 0x31664d88d8282bf 0x285c59c82f70372 0x30c57c812101f2 0xa9c27884d102be)))) (q (q (q (w 0x310a0afc8350d4a 0x338450d8a0b05ae 0x22ea57cc6a5054e 0x285c07c48bb854e) (w 0x57c57c80c31176 0x2d3c41a86a509a2 0x27e410f415f89a2 0x1e840c485970192)) (q (w 0x316450b8a1f1c6e 0x2b645118e4516c6 0x1a9417d81bf02d6 0x287a4fcc2a7106a) (w 0x27e445d89030312 0x1a940af82fb02d6 0x57e07182a7106a 0xa242cd8da103f1))) (q (q (w 0x9ac5498483043e 0x17a449b88c10d66 0xbec156869b05ea 0x1c14438459b8d4a) (w 0x57c41ac85b000a 0x22ee0c68a2482bf 0x57c185830310e1 0x185c0ec415f800a)) (q (w 0x194e32985d093f3 0x9a250bc5791171 0x1bfc45141318262 0x14511c92504d3) (w 0x2be631a821e944b 0x289222bc4570779 0x28245194a2594ce 0x2d3e6a285b09673))))) (q (q (q (q (w 0x18fc2e84b638b66 0x12d46e64c438dde 0x32d606a889318b3 0x251a670c70510e9) (w 0x32d41688335152e 0x1c1444c8a250e0a 0x2e147184cb5944a 0xe5c71588a09a17)) (q (w 0x28944a38a250e0a 0x224a65accb502e2 0x289465a8d4d8e0a 0x1e43248d60996b) (w 0x1c1444c4d4f8dde 0x32d65128701196a 0x21da6c1c6f71449 0x1bfc44948778d42))) (q (q (w 0x210c6a385b09b13 0x6442f985951972 0x1164380863c9973 0xb442d985b10482) (w 0x351e0c885f31592 0x16cc2d880451a89 0x12d453489129a8b 0x29a44464db581aa)) (q (w 0xf2464c80d5096a 0x1c1444984b51b6a 0x32e62688cb91a8e 0x1a343488d450599) (w 0x32d437b8cb89a8f 0x27e20afca2502be 0x1c0445088a50d6e 0x1c1444c86f70e0a)))) (q (q (q (w 0x62410f4cb5944a 0x32e616582d10552 0x36d62d883ab0f81 0x1c043468da50b66) (w 0x1f60c885f900fa 0x170a209c4131085 0x2ff2322c645035e 0x1f40af48438c3a)) (q (w 0x289437b8cb5144a 0x57e382885a80fb 0x28960de865b0b9d 0x1bba03ec07d1069) (w 0x11ac334483584a6 0x3f44884bfd8cda 0xc3418888a2996b 0x358270dc00500fa))) (q (q (w 0xef44d64e23809e 0x21c4189885a9c8f 0x1f6002807d1c36 0x1f2189ce551015) (w 0x1cc0954a5f94be 0x393e31f80fc9c37 0x394e24782710cd9 0x4272ac3cb1ae5)) (q (w 0xcc59040118382 0x396634685b29caf 0x74272dca910715 0x45c3d54e5d84b6) (w 0x15344b84e5f8222 0x17cc3594e618aa6 0x167e2cf84da9cc7 0x297c732c9471249)))))) (q (q (q (q (q (w 0x378c3134a5f800a 0x25b41bb82629bc7 0xdde1b582fe84c7 0x42733c1c11ace) (w 0x5ac0f940118d4a 0x103c0fc4e6982d2 0x35ca207c1c11182 0x1762735c3d1079e)) (q (w 0xf0c7274e6d8d36 0x39be05180b69c9f 0x399a738cd9f0309 0x9a452f4e678d52) (w 0xfb42ec4e73800a 0x39de2f58ca09ceb 0x1a6c1568653043d 0x39e6354836905fe))) (q (q (w 0x297e52f86f71ce5 0xdb25dcc1791771 0x39ee32a84870916 0x1bf627d80ff0df9) (w 0x324a007c00f1831 0x39f65d481e30e7a 0x3f22ddc3810b75 0x380c2d94e7f8ca2)) (q (w 0x66c2d94e038b5e 0x19c2ea4e818766 0x261c4b681f89d07 0xecc0c98e24930f) (w 0x3a1e07785d49d0b 0x56c0a985731289 0x6400f879c9d13 0xa944994e8b8046)))) (q (q (q (w 0xd946fe42a59402 0x39fe1ed8e7e9bfb 0x26f22aec55d1569 0x19542e849bd8756) (w 0x1b0c5ab821f13f6 0x2ad6405868b0d82 0x33026b2c6a91ac9 0x8c42d84cc18ca2)) (q (w 0x68c7274e8d82c6 0x1b0c5f6821e9c9f 0x176c6354e8f8d26 0x2c412f829498d7) (w 0xda43dc425f8172 0x3a4e2b98be49d23 0x3a74ac4471051 0x36cc0db4e978026))) (q (q (w 0xdde0e383769b67 0xdda6d8c6431b61 0x151426743778d52 0xab44e5833301a2) (w 0x1d603a81e081a3 0x2ac053826d1ce9 0x15160208b4a8157 0x36424e5c51d1a31)) (q (w 0x1a9c5de4b4b854e 0x2dfe28b8b7e977b 0x39fa68cc3031c89 0x1aa45f64d918bc6) (w 0x33062f18cc097db 0x260258dc3851635 0xe0454e437186e2 0x26061c18bf88703))))) (q (q (q (q (w 0x298a54ec2a31c01 0xc340854a6382da 0x4c600d81308217 0x27225fccc0f1971) (w 0xb4c46649c99c3e 0x32e61c18dae919b 0x98a5d5cbab1951 0x17ac207426386f6)) (q (w 0x210e3028842881f 0x39aa654c6051b89 0x181c6d84daf8706 0x2ae13280aa9b63) (w 0x221a4dfc1af137d 0xb0c4d448878d2e 0x260048e4a9353 0x37b255ac6931569))) (q (q (w 0xe0c37a4dc58796 0x37b62348df08deb 0xdc268bcb9b1a2d 0x12f454e43718602) (w 0x2eae1818baa953b 0x305a6e2c3831b89 0x53426e4c178c0a 0x1a2c34b82fe9be3)) (q (w 0x285e2b98a169c03 0x107407e847f0cb5 0xf8c0e1806d1c76 0x191c320898080db) (w 0x38ee116866888ff 0x391625284990031 0xef2725c1790575 0x331a202c40508a2)))) (q (q (q (w 0x1a6c17c4cc78932 0x9ac6b34e6b8d1a 0x380c0218c549ceb 0x177c1d789a30a46) (w 0x12842c64e7f8b2a 0x3a6e1d48b569d33 0x13ba5ddc0811775 0xeec5178e9d8086)) (q (w 0x3a8637b82689d3f 0x3a8e0b6816b05f5 0x39f673e829d0575 0x2eee0e583e31775) (w 0x2ea2752c1c7043d 0x13dc1ff4ea782f2 0x224c3718391110e 0x165473f86350b6a))) (q (q (w 0x3fc0b8817b1132 0x25744b54ea98ac6 0xae445682990d02 0x88473e8ea9066a) (w 0x1f8c37d8e911142 0x22f444a888f113a 0x3a8c0938d830b72 0x3a84356831901fe)) (q (w 0x3a42093c85b0d52 0x22524aec6a91d46 0x15a46dc4e7d9b06 0x12b444c858d02f6) (w 0x1efc2b185231cfe 0x4ac03d8e7d1126 0x21d441f885b024e 0x15e4051815a824f)))))))) (q (q (q (q (q (q (q (w 0x16542ef89a29b73 0x18cc1da85b49cfb 0x49e37f81269cff 0x16e4185893d0b35) (w 0x1a4460459b8382 0x7d2008c5e90022 0x97410f493d9a2a 0x70435481fe84bb)) (q (w 0x3a46249866683ff 0x3a8e2ca8193145d 0x23040b884831279 0xa6434d89370576) (w 0x112c6a8493d8382 0x26344b585a70b4a 0x3aa634086850566 0x2b0c0ff80890715))) (q (q (w 0x1a6c157893d1182 0x230249ec6a902da 0x2c2755c38f0716 0x54431d8d5708c2) (w 0x1b0c19986e30266 0x28464481f48267 0x4ce099821f04fa 0xba41b4818b1941)) (q (w 0x54608b81111d56 0x20aa174ce751b35 0xa74754446181de 0x118231dc2bd0576) (w 0x28c5ab44618d26 0x3142c1854902aa 0x131c1df84ed197e 0x1efc1438c3b0116)))) (q (q (q (w 0x1b8c11b863903ea 0x360c44a85630382 0x4ac08388a89943 0x7d4340806f12d6) (w 0x328419a82330572 0x18ec0b8818108c2 0x22641ab83690442 0x1aa473382ff06ee)) (q (w 0x228444e888f0382 0x13c440586fb127a 0x202c09987be8c77 0xa1c3df41338ac6) (w 0x2d2407e41338266 0x1444c083fb04e2 0x13f42b681f50786 0x1a1c14f893902e2))) (q (q (w 0x4cc19a82b9057a 0x1bc01381511d46 0x45c088812b0f42 0x228449e863b01fe) (w 0x7042dc84f10df6 0x1f8c6c188951016 0x113a099c12710b6 0x54630c83950926)) (q (w 0x15ac25d86bd0a75 0x10ac30c8e90850f 0xcf43a6453b9a82 0x5fc454463b866e) (w 0x14ec324863b057a 0x41c0818dc10e2e 0x271c1cd897a8c77 0xa7c06049398302))))) (q (q (q (q (w 0xa1c215871b097a 0x5340a5813f02a2 0x22a4324853a8297 0xaf414f817f0e36) (w 0x4ac039814b0572 0x227444784770c76 0x226449c85e51142 0x52e2f588930bc2)) (q (w 0x216a31dc451077d 0x49e09381330296 0x49a099cdfd14c5 0x49e37f88750dfe) (w 0x2c5a0a5c29d0571 0xf2c1708b3f1a9e 0x33fc16980cf147e 0x246c51f48a98212))) (q (q (w 0x10f40848d430c7e 0x12f46b0443d8212 0x12f44dc87449237 0xc740da8d610e76) (w 0x93c0158a2d0452 0x365416f8b17118a 0xb4c067829b12de 0x393c257493d8212)) (q (w 0x25bc5e7893c92f7 0x216a4c0c1090536 0x2c5c4c08a638dfe 0x29c2093c1270b72) (w 0xd6c48d40ef81de 0x33c69a8d1109f6 0x13fa48dc10905a6 0x19542ec498180ae)))) (q (q (q (w 0x1a4c35a8c429693 0x148c59b46938d16 0x7c0118388966f 0x2f3e1dd83b5087e) (w 0x123c2c58a4f0805 0x10041ca8e54949f 0x2c4c1ff4c438806 0x32bc0928cca9627)) (q (w 0xe0c1c284f89943 0x32be22386688707 0x13ea52cc70f14b1 0x3840934d4f8966) (w 0x246a093c6ff10b6 0x246e0848d111302 0x131c262843f0715 0xf6c1f183b10752))) (q (q (w 0x149c20e841f09d2 0x5ac1c649818bce 0x1a6426385d51586 0x13a4277803b0816) (w 0x1a842f385271302 0x26061e58b128817 0x2c4e020803b0161 0x12ec27d4dfd877e)) (q (w 0x2b0a72ac56b1c9f 0x18846fa4e678d32 0x324c249866d0cd6 0x12f40f446218efe) (w 0xd6c0d289c083d3 0x18041f48bce9beb 0x20ae36086931056 0x1b273ac09f0161)))))) (q (q (q (q (q (w 0x11f400f406d8bd6 0x4345ae4ea988a2 0x1b9638b86e496bb 0x1692756c2870c41) (w 0x59415e4eaf82f6 0x1d3c5f5416590f2 0xefe1df8cbe90f3 0x3a2437180ab15f1)) (q (w 0x1aa417f8e01055a 0x185454240ab8b2a 0x3ae07589c6950b 0x157c57cc4c509cd) (w 0xa6c0d582de97d7 0x3a2634184f89c03 0x2aee25986831575 0x3ac618681890591))) (q (q (w 0x13b2614cc290b69 0xe444ed4eb381ee 0x5f41cd85a693b7 0x3ade07088c49d6b) (w 0x5b41a6830d0591 0x38cc3d04eb982d2 0x329c1df4e3386d2 0xd5c69943bf8ac6)) (q (w 0x6ac1e482929a67 0x7241f485d88527 0x30c07b4ebb8caa 0x3afe05987ba9d7b) (w 0x1d32760c43f0719 0xac40934ec386b2 0x83414180349d8b 0x3b1e05180348507)))) (q (q (q (w 0x8fe05a823f0069 0x27b2764c271016d 0x8cc14a4ecb8792 0x25f45b08a6c9d9b) (w 0x29b433f86fc96c3 0x29b433f89268dfb 0x3b3e30a85ae924f 0x7a768c1cb1a35)) (q (w 0x6ac3064ed39d76 0x3b5e60788029dab 0x3b6632081ab1ae9 0x2d840d9873f0ebd) (w 0x12bc1e8824f0212 0x19045aa8a8b12fa 0x5340a482bc9db7 0x190c1e789489dbb))) (q (q (w 0xa0e05082828c87 0x18344be824f16c1 0x1bb412b864e96c3 0x3b8634c85b49dbf) (w 0xe32729ce531ce9 0x5343074ee3803e 0x3b963208d408c1f 0x1e1a71ace3510e9)) (q (w 0xe9a3c3c6050c0e 0x3b9e20083fd005a 0x1c6a774c4f30d11 0x39ba775c0e501b2) (w 0x13cc2e0449d893a 0x35043ac4e6f8d06 0x2d865b086410eba 0xe32776c5f51345))))) (q (q (q (q (w 0x6440934eef8032 0x1bfc41f4ef19cfa 0x10ac1af8e029de7 0x171c304858f035a) (w 0xe442218477161a 0xf247658af513c2 0x22643208d411732 0x226c45088931b7a)) (q (w 0x1bec2ff8ef30dfe 0x42476c435f8d5a 0x16cc16284ec9deb 0xbfc3478ecb0722) (w 0x68c377835705ea 0x3fc44c867d0b1e 0x29946de8b0d0b8e 0xf245508875054e))) (q (q (w 0x226c45088930c82 0x17fc1af86ff107e 0xd7e2b186ad0df6 0x124c0d680331721) (w 0x3b2c4f08a6103c6 0x2e461e48af500f6 0x1afc5f083211dd1 0x186c30c86f516c2)) (q (w 0x2d545958a8b1a82 0x190c2c886411846 0x223c44e88a11132 0x3ba677986fb0dfe) (w 0x3bde20f805f0829 0x13e422083cf16c1 0x331c2b48b571daa 0x1f8c3df84ad0b1a)))) (q (q (q (w 0x1bfc447889d1142 0x12cc29183af17d6 0xbfa5b0c5631916 0x2d847744ef9822e) (w 0xd7e1af86fb1de6 0xd7c5b0c6ff1135 0x350c3748e0686bf 0x323430c84d49c0f)) (q (w 0x381c2918cc50cce 0x13dc279889307a2 0x2d545458d410ad2 0x190c3208edb1b7a) (w 0x228444c85630b22 0x1bec37f888f113a 0x2fd226ac35f03a6 0x12f45b5464380f2))) (q (q (w 0xf2457a8d2496d7 0x41c1e88a6497eb 0x299416c85c687a3 0x322c34c8eec9a4b) (w 0x3ba60d18c629db7 0x365455b86eb14c9 0x228255bc3c90212 0x1e42004efb8dfe)) (q (w 0x1cec3ac870f0926 0x1824377824f0366 0x350458685c70cfa 0x3bec320847707a2) (w 0xf2457a8d01156e 0x3bea55bc6fb03a6 0x39bc7034efb8df6 0x12bc77ec5bd1c0f))))))) (q (q (q (q (q (q (w 0xb7c77d86411a4a 0x3bee084829b1b2a 0x1e841b481bf1df1 0x1a74263818d0326) (w 0x1f8c6458edb0d1e 0x1bfc405889310ea 0x2ade2b18ab71df6 0x299477dc6eb09fd)) (q (w 0x3c060848eff947e 0x3cc1a88e330fc5 0x33f45a58e370606 0x1bfc405885b10ea) (w 0x38ce55b83c91e02 0x216c44981911db5 0x2adc71986ff1db7 0xd7e1af84d50ac6))) (q (q (w 0x2d8226ac0e11279 0xa341be435f86be 0x38ce093835e956f 0x2c7e3718b1f059d) (w 0x20864108ed31361 0x25c413a8177045d 0x4f414381511952 0xd640a38149028a)) (q (w 0x10f46d5847706b6 0x227444c88931142 0x18041af86ff107e 0x13b2117c6ad0df6) (w 0x28458981591afe 0x45c08887a10f7e 0xd244d8836906ee 0x3b4e153880b06a2)))) (q (q (q (w 0x2e405a80591431 0x2c240f187bf04e2 0x1f8c7698b8b02e2 0x21d403d858b0b06) (w 0x1ab437f883f1126 0x8bc719856306be 0x34ac371405999b2 0xd5c1b484610b16)) (q (w 0xddc17f809f1362 0x4ac3f180ff0f7e 0x1ec35482a70396 0x202c44988750f42) (w 0x3cc07a86ff107e 0xd7c117805901aa 0x1bec3008e330ac6 0x2ec202cc6ad19b2))) (q (q (w 0x17540e381cb178a 0x27b430088750786 0x20fc44986fb045e 0x1a641c886ff111e) (w 0x2bf462a868f0d3a 0xac41af86ad0d92 0x118671980590ba6 0x18e40578e67077d)) (q (w 0x1a4c37182370486 0x27c4d8835706d2 0x3fc3df837705fe 0x1aa4153812b0fc6) (w 0x1e8443a807b0396 0x1bfc41f880b1126 0x1642e9856306be 0x1bec3008e3301ea))))) (q (q (q (q (w 0x166356846101aa 0x16416980cf045d 0x1a7418b883080b3 0x148c2b18afd0dfe) (w 0x90e11a8544845f 0x27c05b80b1082e 0x1f8c3df83e3095a 0x2c5c03786ff0f42)) (q (w 0x8bc06a80f301ea 0x148c1af86ad05a6 0x202c4108b1e845f 0x1a7434c84c50752) (w 0x315437f868f0d2a 0xefe291856315fa 0x1f8c08b8bbb0f7d 0x3d437f87a110ea))) (q (q (w 0x1bec11783bf01e6 0x16602c8e3306be 0x389a117c1cb1df1 0x544215871b1302) (w 0x51409e80d7050e 0x51609480df0292 0x14ec3a180090e35 0x28b403c891b0dd6)) (q (w 0x42423b88a90256 0x1f8a0a2c14502a3 0x11dc0a288751756 0x227444c88931142) (w 0xd7c2dc86ff111e 0x1640e98e330ac6 0x45c3f141458df6 0x54443a8d1908c3)))) (q (q (q (w 0x226444988a10f42 0x3d437f888f113a 0x1bec0a280d501e6 0x74c719835f0b72) (w 0x3ae4405414580b2 0x265416186e282a3 0x199c68a86c10c2a 0x18fc24784991d52)) (q (w 0x20c20d80fd083a 0x3d43d083e30386 0x1bfc1df88a101e6 0x5142f585230df6) (w 0x164719856306be 0x13b42a280b480b3 0x7d416081f8828b 0xc0c3548cfa8587))) (q (q (w 0x335c37143bf8382 0xb3a31cc6970d3a 0xffa2d6c6e30b5a 0x1a4412d8261155e) (w 0x16d416680350722 0x1dfa349c5951cfe 0x6a401a87110882 0x5c40f181df04e2)) (q (w 0x1b844d880a10d26 0x1a4e16980cf06a2 0x1a4c5c586390595 0x52409e87bf050e) (w 0x293c06b80df0fc6 0x228403d84771b56 0x1bec41f889d062e 0x38cc2b186ad0dfe)))))) (q (q (q (q (q (w 0xc5e169835f00b2 0x35437f8dab107d 0x1bfc4054317862e 0x16d218bc3170c73) (w 0xb043d086938776 0x1f8c1bb8805022e 0x1b8436d89b1147a 0xd7c35480590b2a)) (q (w 0x2c1405546db854e 0x68c27887e306d2 0x5c40cb819b03be 0x1ec15386db059e) (w 0x158c37f883f10ea 0xc5c1af80591c66 0x20ac36c85b48157 0xbfc16283571a5e))) (q (q (w 0x72c3f1811705f6 0x21d43d086a9054e 0x3cc07a86ff0df6 0x158c2ca86ad0156) (w 0xc5c1af80591c66 0x2ac18988068157 0x362471986c9062e 0xc4e0cd86928157)) (q (w 0xb0c05a806f1c81 0x15143df827d0142 0xe441a489b113f6 0x24dc13081f48587) (w 0x1e844fd821f1586 0x98634882ab0552 0x22ec2d682c30fc5 0x1bfc71685950bc2)))) (q (q (q (w 0x394c0fa42c382a2 0x1f8c58b87bf00de 0x1a7c0e186a910ea 0x3cc27187a10a8a) (w 0x2ad413082c301aa 0x3a8c37d81511142 0x158c37f8e2d1176 0x6442d886151cfe)) (q (w 0x2ac71985e10b2a 0x1bfc76d835f00b2 0x158c0558e330562 0xf8c20a40ab80b2) (w 0x2fac079838d1a62 0x158c2918c731916 0x3bc431a8e330336 0xebc2ef81690b5e))) (q (q (w 0x1642ca80ab1cfa 0x1c543a8405986be 0x54675789008157 0x2b52130c17b14dd) (w 0x145c28542c381ea 0x32ec28743178986 0x10dc242815c86bf 0x182430385c282bb)) (q (w 0x16b637f889c89c7 0xd3a349c39717bd 0x1d8c3cc46d98ca2 0x824213856f06ba) (w 0x1bbc5db8429040e 0x1452104c6070c16 0x181c2e044278966 0x39438844298c12))))) (q (q (q (q (w 0x1b860d28a7e8db7 0x1d0e2b9855b0b19 0x16c2403c5791d31 0x7742e181710b1e) (w 0x20ae22586269043 0x20c661c84691d11 0x19442818a9107d9 0x22a62e885d505f6)) (q (w 0x3943708b2705bd 0x73245dc29b01b2 0x24de2e885cf00d6 0x17424c0c21b0269) (w 0x16444b49fb85d6 0xc1c4c24a4f912a 0xdac57382fe94df 0x5b40b7869e94ff))) (q (q (w 0x26060108980955f 0x2ad64318d8310c9 0x2b9e6c180590fd5 0x2c1602c8d830f3d) (w 0x142a58fc1a303bd 0x3dc57e4bab87b2 0x2eee261851716fe 0x2fae6be808f03f1)) (q (w 0x1bba62ac397175d 0x8ec0b14c738c06 0x14745d54cbb8b62 0x15dc3fc4bab8aea) (w 0x35e460d838c99af 0x12641ec8bab184a 0x33ee2ba86ab0a3a 0x16542ec816b1d49)))) (q (q (q (w 0x28843e288449a57 0x28866dc87bc8f8b 0xe72697c5770fcd 0x2f9470b8389163a) (w 0x147400f80230032 0x2fbc6c18d129c2f 0x38ce19b89349a27 0x255c2858577023d)) (q (w 0x2cb2720c51d0d4e 0xb426e4b2d8d16 0xfc628183f09ca7 0x399e08e81150711) (w 0x35b2744c3411d6d 0x7d274cc61f0c2e 0x3a960c985b30076 0x1a842ca85dd0b9d))) (q (q (w 0x25561b289549d53 0x3abe5e7856109cd 0x28ba75bc69d19c5 0x13ea564c19b1592) (w 0x1d2429885931822 0x2b8c32382571086 0x1adc4ac892914da 0x13d416e4c118c3e)) (q (w 0x164c3a682a11ad2 0x1dfc3bd896b1a1e 0x30442b6852f1a42 0x304630f844d0d6e) (w 0x25c26b4c22912e1 0x4540694eb98ab2 0x142a769c4cb055e 0x21f276dc38b071a))))))))) (q (q (q (q (q (q (q (q (w 0x225a778c87f1b06 0x3c0e5278ef9800a 0x3c163a787a70c55 0x3592783c5dd0b65) (w 0x8340e387b904d6 0x1aec35c88429e13 0x26be01d89ae8d77 0x3c2e1868a0b17f1)) (q (w 0x98613086831b99 0x3c360b5816f0ba9 0x2ad643280591569 0x5dc5d3822703b9) (w 0x3be2ee80ee82ef 0x1a787c62d18d5 0x1e0b7816b003a 0x3b9a222c4490889))) (q (q (w 0x15ba788c6170cca 0x5a42d8494d929a 0x18cc2da4f1382de 0x3c5e23689709e2b) (w 0x171a436c0dd10d9 0x136278cc1b1079a 0x37606e8f1b8972 0x5bc0b485ed1345)) (q (w 0x3c7e1f783169e3b 0x19046878c4f14c9 0x356e19a8d5a989f 0x2932790ca0d09b1) (w 0x18f4526c16f02d2 0x5bc0b4820f0b62 0x2ae05582769e47 0x982792c35917c1)))) (q (q (q (w 0x1874496426181d2 0x1ec3cb492d8726 0x170c61a85c09e4f 0x3ca63b783a2986b) (w 0x4ce35483010265 0x1e82077c6a101dd 0x5c0108f2b8e0a 0x2bc440d4f2d803a)) (q (w 0x1f6a40dc6391072 0x1e5c428848f1bae 0x3c8c3ec85e10f3a 0x139c1c88aad1046) (w 0xcd441c899b0a96 0x8400b86390a2e 0x2abc35a865d003a 0x3c8e40d84c30d4e))) (q (q (w 0x1b1c21b85711e3d 0x2ab42a588230fb2 0x86c34586b50da6 0x1e7278fc01d1072) (w 0x11a4236839107fa 0x208c42184e70fb2 0xd6c1ac854b0aa2 0x19e43698aad0da2)) (q (w 0x1aac3da86b71a1e 0x130c28b83351022 0x206c41c8f23101e 0x7401080170c72) (w 0x3cbc78f8aae9e5f 0xcd440d84c31e46 0x69435d481b8c72 0x13ec64c82df08da))))) (q (q (q (q (w 0x1b4c36b8a0d0d02 0x36aa35dc1091022 0x16d41d7879d0292 0x2ab436888230c2a) (w 0x1e5c3da86bb0d6e 0x5bc0b4830d0602 0x20e440d881f066a 0x83c10d863906a6)) (q (w 0x1aee00e8021002e 0x4cc40783c9189d 0x20440b58c110f6a 0x1e7435d899b105a) (w 0x2ab441185b5075e 0x1b4430a816f02d2 0x20e440d881f066a 0x83c10d863906a6))) (q (q (w 0x1adc010801d002e 0x203a099c6391072 0x36ac40b8e7d1db2 0xc343da87970212) (w 0x3541588ed7168a 0x5a40b6879f059e 0x5c79688c9000a 0x1e6a107c01d0042)) (q (w 0x4cc405820f1be6 0x18e441c80050f3e 0x8400b8f2d1192 0x21443ce4133803a) (w 0x322c1c8848f041f 0x185461485b50b1a 0x3e428b84c313a6 0x5bc0b4816d059e)))) (q (q (q (w 0x743ed85771072 0x2e0441180170042 0x20e409987b31036 0x5c010801d0c72) (w 0x12b41c8820e8437 0x130c6eb84e7091e 0x152c2ab879f0a2e 0x1ecc3ed80250436)) (q (w 0x5c31c88390266 0xc343cb801d0042 0x4cc3d9881b181e 0x4ce00e8021002e) (w 0x3c82107c3df1c81 0x4cc3d0421b8aae 0x4ce00e8021002e 0x18e630b83971785))) (q (q (w 0x7401080170f41 0x35041278dc48d77 0x197c0f083ff12c6 0x1e5c428807b0cca) (w 0x20b410a865d1ace 0xebc3ce83910c3a 0x18540b781690b6a 0x20e43da80050f3e)) (q (w 0x5c79688c9160a 0x313a10ac01d0042 0x203c2ff83c9060e 0x1e7460887b5042a) (w 0x185478985b5075e 0x2ab436986d11046 0x5bc0b581690cba 0x1adc35d882d1022)))))) (q (q (q (q (q (w 0x2c14002879f1072 0x8400b8f2d1192 0x4cc4098341003a 0x3cb44648b051072) (w 0x5be00e8021002e 0x204a10ac04f0255 0x8400b81331d12 0x1bfc41c4133803a)) (q (w 0xd9417f41338266 0x1f9c36bc6ab0236 0x5bc3d981330f6a 0x8400e816d02d6) (w 0x292a099c6bb002e 0x147c285416d895a 0x343c407416f8d46 0x1b4a35dc50b0d4e))) (q (q (w 0x12b470c47db8a9a 0x205e2a9892c9023 0x9da40dcc5f12e1 0x1d14236875313c2) (w 0x19ac22682271a42 0x19041ad83590cce 0x12444a648238a5e 0x14bc411882d8926)) (q (w 0x2a8478587969047 0x35407483f71026 0x2844a68c9517e6 0x1e542498491004a) (w 0x10d45ab84f106fe 0x1f9c099842f0876 0x36c0738716925b 0x2cec62f856e941b)))) (q (q (q (w 0x1d343c78a0d192a 0x24b4333866b044e 0x1e7c0ad8f191046 0x141428e85170f3a) (w 0xd5c278837f0f2a 0x203c320835b06b2 0x1aac3da87e70d4e 0xfe42e045058ad2)) (q (w 0x38c26e8b3b0256 0xcd43958b32925b 0x266c36786171d7a 0x1e7c5a384eb0f56) (w 0x3b644118797125a 0xe341c4837f0f2a 0x10ec21a8b5709e2 0x203c3208691085e))) (q (q (w 0x1ba435587b50d4e 0xe2c282850d01fe 0x32a2395c5690266 0x1e6c3338b5508da) (w 0x106c20b85f5091e 0x4cc1c5838906fe 0x22c0124aaf8c82 0x3b643cb8aaf17e7)) (q (w 0x4cc1c5850d01fe 0x1a144cc4aaf8ad2 0x1ddc2fa8c350f2e 0x2ccc3a6874f0b5e) (w 0x1b3c51986150c3e 0x14d429786ff0f56 0x1cac7458aaf084a 0x1ba4282850d01fe))))) (q (q (q (q (w 0xe243ca838f0ad2 0x10d45ab84f10716 0xd64099842f0876 0x190435587b506b6) (w 0x1eaa212c6a7101e 0x1cae33c85058dfe 0x1094353880f16ae 0x4cc21784350876)) (q (w 0x24b4411872a884b 0xc5c28a879f01fe 0xdfc3ca86410aee 0x2d5c278838d0716) (w 0x4cc217843b086a 0x1752395c7e7084a 0x35a42d44823944a 0x37741cb88251b0a))) (q (q (w 0x17843cd86170c72 0x1bfc3d588230d6e 0xdfc3ca838f0cba 0x18e609984350716) (w 0x208e03d80e30255 0x1e7c07f86390f2e 0xe2c2bb83170a2a 0x10ec21a8b57071a)) (q (w 0xd642128133085e 0x13aa31cc7e706b6 0x38c3cf492d8a2e 0x14524ccc0d5125a) (w 0x4ac512c0ff1a5e 0x1e743cb807b1332 0xe2c1c485df0bc2 0x26662128133071a)))) (q (q (q (w 0x17542e782670cb5 0x15dc0b78600955f 0x71c0de87e71c82 0x10945578999071a) (w 0xe3c099838b086a 0x18e43ce4c0f8cba 0x1ed40e686398bd6 0xe2c21a8425155e)) (q (w 0x303c32e838f0266 0x324c0388dc69853 0x273c0ef829f053a 0x1f9a697c17b1af6) (w 0x10ec5ab88131686 0x4cc21a8c29085e 0x13bc2bf84169ad3 0x1bc3cf851917f6))) (q (q (w 0x34bc0ef80d501d2 0x1e543008d6902f6 0x26643cd838906fe 0xe2c21a8425155e) (w 0x68c32e838f0266 0x15fe61481c10f2e 0x1b1a697c51b09d5 0x282c34f8a8f0df2)) (q (w 0x204a37cc309054e 0x1e7403d86f9146a 0x7043cb857f0bce 0xe340d18c0f1852) (w 0x1e6c217843b16ae 0x10d42128aaf1332 0x19741c781330716 0x1be608d87e68aff))))))) (q (q (q (q (q (q (w 0x10ec5ab830905ea 0x10d42bf8357085e 0x25642824a358266 0x303e28e850b0ad2) (w 0x2d5c1c68a350c02 0x176431f842f0876 0x109455789990afe 0xe3c099838b086a)) (q (w 0x1be44c24a358cba 0x10ec5ab8a35060e 0x176432d8357085e 0xe3c212838b0afe) (w 0x261632e8133086a 0x10d42128639155d 0x19741c781330716 0x1e5a31cc9850f6a))) (q (q (w 0x26643cd8639081a 0xe2c21a8425155e 0x1ed432e838f0266 0xc0417b440d930a) (w 0x18e4300820f054e 0x15fc20688130e0a 0xe3c32e8aaf1332 0x10d45ab838d0716)) (q (w 0xd5c099842f0876 0x1dd461a440d884a 0x1cac37c87b48aff 0x15a460785150f3a) (w 0x2d5c1c6838b12b2 0x4cc217843b086a 0x10344078641084a 0x10d437f8b56881b)))) (q (q (q (w 0x1096099842f0876 0x36fa206c40d0f56 0x145c273463980f6 0x24a42b486ba8df3) (w 0x1034099838d0716 0x7743cb46bb8f56 0x2ccc2da819102e2 0x1b3c51986150cc2)) (q (w 0x10d41c4843b071e 0x1e7c2ab8133085e 0x1a9c2ec81a30a2e 0x1bbc687863f101e) (w 0xe3c3d586b70d76 0x109420681330716 0x1aee28b850c884b 0x203c32089630a09))) (q (q (w 0x10ec21a8b570d4e 0x14162068133085e 0x1cae14d8a2505b9 0x3a43ce8f270255) (w 0x176428e80ff0382 0x18fc407850b0a2a 0x24a44b18d0f0ad2 0x1cac3da86ff0f56)) (q (w 0x2d5c1c6838b071e 0x4cc217843b086a 0x10944098505081a 0x24a45a387aa884b) (w 0x10943cf83890ad2 0x1e7c18b8133081a 0x4cc1c58505084a 0x10962f38c18881b))))) (q (q (q (q (w 0x341a282c5f11359 0x2324002879f0a46 0xe241c7865d0a0a 0x10d42068bef071a) (w 0x1cae099843b085e 0x1e6a3cec4ad0049 0xac4364872b1b76 0x32fc29288b88e57)) (q (w 0x1cac3d58b051a26 0x10345f7838d0712 0x4cc21d842f086a 0x261630b885e8e57) (w 0x10d421d872b1d15 0x3a2a395c133085e 0x10d421d89998a46 0x3da512c133085e))) (q (q (w 0xe246844a358562 0x289409982b1071a 0x1e7c7398bee9667 0x10d4217843b081a) (w 0x1e5c74585290266 0x10bc21d8b330e56 0x2fba607c133086a 0x10d421d840d000a)) (q (w 0x2ccc3cf8133085e 0x17e45f9841a9667 0x1e5c6078b331172 0x3a2c1c583890e56) (w 0x4cc21784350876 0x1f44cc879e8e57 0x10bc21a840d17de 0x1f639581330876)))) (q (q (q (w 0xe2403e88110049 0x10d421d8e8b0716 0x105a03ec133085e 0x73a3cec06f0f3a) (w 0xd9417a858115d2 0x4ac07f8b570602 0x13ac06a87e70f3a 0x10d41c583890876)) (q (w 0x143cf838d085e 0x1cac4098e8b144a 0x2fbc002879f00fa 0x10ec2178435081a) (w 0xe3464587b50266 0x10345f780050f3e 0x1b241c489ad0bbe 0x10ec745865d071e))) (q (q (w 0x1f6099842f086a 0x13ac06a879d162d 0x3a2c1c5807d0a46 0x10345f780050f3e) (w 0xe2421a842f071a 0x1e6a03ec1330876 0x1f603e872b9702 0x1caa212c6a10849)) (q (w 0x1b2403e88b90a0a 0x10bc21a843b1d16 0x19741c781330712 0xe3e29384e680fb) (w 0x152c1c785570f3d 0x10bc21a843b1d16 0x1f40998389071a 0x1e7c29184e6871f)))))) (q (q (q (q (q (w 0x152c1c788c9000a 0x2fbc1c6838900fa 0x10d421d8e8b081a 0x32fa03ec133085e) (w 0x2c1468988b90a4e 0xe341c4807d0f56 0x10ec745840d17de 0x1f6099842f086a)) (q (w 0x37342d482b51785 0x152c61f42b5872e 0x14163208b0c871f 0xe24158838f1d65) (w 0x1eac002879f071a 0x10d42068bef160a 0x2324099843b085e 0xc0c17a472b9e56))) (q (q (w 0x3fc0d183570f6a 0x2e1c2e38d0f1e02 0xf243208a6d1cde 0x2c143d586b700fa) (w 0x10345f78f2b1192 0x4cc21d842f086a 0xd0c68589708f3b 0x2ab42ac85510676)) (q (w 0x1e6c51986171333 0x11dc3ce880f1c5a 0xe241bf87950d6e 0x10345f78b050f56) (w 0x4cc21d842f086a 0x204c03e8f2b1192 0x2a221bfc7970e56 0x2b7c17a880f0346)))) (q (q (q (w 0x3dc095830101fe 0x1ec3f3836501aa 0x10d42068bef06fe 0x1f4099843b085e) (w 0xcd45ca8b568e57 0x152c1c7899b1026 0x1cac3d0438f89da 0x1e7c1c68389071e)) (q (w 0x232458287ab000a 0x10d42068bef1e56 0xe3e099843b085e 0xe3c3da853f1b55) (w 0x1e7c1c6838906fe 0x2fbc58287ab000a 0x10ec2178435081a 0x1f479588c90266))) (q (q (w 0x173c0e0860080fb 0x367427c437f8bb2 0x15d4674438f8976 0x14fe2b88ce88877) (w 0x8a395c67f09f9 0x16541f2869f0a8e 0x16cc2ed87c08f2b 0x66c18983011716)) (q (w 0x33f41538ad50776 0x28c42da479b8b2a 0xcba3dac2c10f3b 0x7c23f3cd2d098e) (w 0x26b2512c303037e 0x28c620a82038406 0x11540ce80390831 0x10664d685af047a))))) (q (q (q (q (w 0x2c16208864712b1 0x1d3c42183430da1 0x274c6c289989667 0x39d24ccc6170d6e) (w 0x16ac2754b8b8102 0x2c422d5c2d119c6 0x154475c4a37946e 0x2fd2588c33b0686)) (q (w 0x1b625e1c07900e6 0x11c74e4bf387ca 0x303e1d78c8497eb 0x336a614c62f0b5d) (w 0x10c6974c0f981e 0x143265fc4c3008e 0x2fda683c483090e 0x36436d4bf780f6))) (q (q (w 0x34267418c188db7 0x29d635383e514e9 0x2fd42b0855b0031 0x130c2ad84e89a27) (w 0x35a62ca88be9a5f 0x7044c382ad1c99 0xd0415e4dc5860e 0x131c60e4dc781c2)) (q (w 0x32e62368cb8983b 0xe9a6f9c23b0a89 0x15c460f4e198886 0x39ce2ca8f069c83) (w 0x13a21cec3df0739 0x1522741c4c701e6 0x39042b880c50d16 0x1f02697c4c31a5e)))) (q (q (q (w 0x88c15e4e8b869a 0x15dc6c04e9d844a 0x3af469780f69d67 0x156c28b84e9194e) (w 0xf6400c4d2f8992 0x12847064b1d963a 0x5c45d34eb98952 0x15fe2bf87489daf)) (q (w 0x140c7848a931ac9 0x4640898eda9e0f 0x15dc3ef4c27984e 0x33ee67d8aae9e13) (w 0x308a78fcc1b1025 0x3bf46ba4c238c2e 0x42478084af1dfb 0x2562790c30710b2))) (q (q (w 0xebc5184f238c7e 0x170c1e189a10b1e 0x19ac5c281b30b8e 0x296c35b858d091e) (w 0x21cc43486790ad2 0x68c62741b390de 0x6cc29189a10b8e 0x152c30f8d2110b2)) (q (w 0x2ab44cd86d110ce 0x1cf4377800510c6 0x21ac33c856d0efe 0x21a4309885d1a82) (w 0x21cc35b8a5b10de 0x1ef20d9c4f1156a 0xf440d98335156e 0x74c79086ef06ae)))))))) (q (q (q (q (q (q (q (w 0x2ad443986b710d2 0x21c43838a5b09e2 0xc8437a41b38e0a 0x163c2e085c30d12) (w 0x379c30a861f0b5e 0x1bd635b83f5075e 0x9cc7888dd306b9 0x21844d08b910526)) (q (w 0x1443185990dea 0x1dfc3b58e6f12c6 0x1d643c4842b0ec6 0x21ac6a086790ada) (w 0x21cc35b88690c26 0x219c42e84f1156a 0x296c0d9883b1846 0x2ad4439870710de))) (q (q (w 0x1c14438886909e2 0x1aac08d8a468367 0x1f7c55088590deb 0xdf255ac56908da) (w 0x6ac4108271062a 0x1b4c19a86f510b2 0x367429786150fbe 0x21ac42e8ab5129a)) (q (w 0xd5c35b861310ca 0x20ec33c856912c6 0x13644db8c36862b 0x367429781010c3e) (w 0x1a14341894d05be 0xd6c1ac85c308da 0x21ac42e81ab1542 0x19e435b861312c6)))) (q (q (q (w 0x2f7436b48219076 0x171c1f781a30a3a 0x1aac1e1848500ca 0x29fc6fd4ab58236) (w 0x2ad428a869d05fe 0x2164355811b02b6 0xd5c43287df1042 0x19e42b48a5b12c6)) (q (w 0xc54431886f10d2 0x21bc52d88690366 0xc563838c770e0a 0x1c1c4378c2318ed) (w 0x21a441d831510ce 0x2aac1118ba6862b 0x11644d748218c36 0x26be0c985b10b66))) (q (q (w 0x27b253fc0790805 0xf0c1ef886113de 0xd9408d835e93df 0x2ad6089843486bf) (w 0x173c2e8806b03cd 0x1a7c2a386c69723 0x3abc7064ba7865e 0x143c2a0869e9847)) (q (w 0x2fca063c0c3018e 0x18bc60145418d4e 0x46c355851497e7 0x1e403987109ba7) (w 0x37ee0c98eec9bcf 0x39be24c89cb1c19 0x1a8c28d84c30a15 0x3bb63188c029d5f))))) (q (q (q (q (w 0x1702773c76b1dcd 0x19bc3714f119b62 0x3c9e08988129e43 0x3cae31f8bbd14b5) (w 0x8fe14080a1047d 0xbb634e82ed0a29 0x142c796c3c30b81 0x1752797c4b30d06)) (q (w 0xf7c2ca85df04ce 0x195e32b865b0d4e 0x1bc2798c6490e99 0x176c2a04a099412) (w 0x3b7e76f86f08a83 0x362e2ca85e11b15 0x3cce0738b1b09ad 0xbea667c3eb199d))) (q (q (w 0x3cd635582af022a 0x33bc3c280c30715 0x158470647859d5e 0x3abe08c8f2699df) (w 0xd5c49683bb1442 0x21bc5198d0f10ce 0x29d443486b70e0e 0x24b62618afd10e6)) (q (w 0x1f7a510c7650ddd 0x156c706885b125a 0x33141fe492d8a96 0x130c49684e8998b) (w 0xd72496c4c319c6 0x1bc44ac8257178e 0x1d863bd87610d6e 0x3dc00d8eb30fbd)))) (q (q (q (w 0xfd42168803008a 0x130c2b0892d09ce 0x3ace0d18aea81ef 0x2182793c4c312bd) (w 0x216a07bcf2701ee 0x3cde4378f278e0e 0x3ce6435885d1332 0x2eec4398f3b90ce)) (q (w 0x10c4261842d1846 0x3de49680f70186 0x150e27385430a91 0x2eee2b885751c19) (w 0x3ae40518c511bad 0x354095806f0f7a 0x1214522832a9847 0x1f7c61180ff0a1a))) (q (q (w 0x3dc5dd892d1c1a 0x30f428640f79a5e 0xabc0ae83ee8657 0x1f0c4aa81c1055a) (w 0x5761838c6306ca 0x2efa07bc51701ed 0x1e1460543ef8776 0x1e16261851b194e)) (q (w 0x196a3e1c55b19dd 0x399c5e6492d84d6 0x116c1de4bbb8762 0x27146e64c238082) (w 0x1e7a4e2c3970c2e 0x30f6061803700b6 0x972418c4671061 0x2da119c3250466)))))) (q (q (q (q (q (w 0x1654300425d964a 0x7840d180fd0bb2 0x21441ff86630786 0x198e03d81d307ea) (w 0x4aa66accd508c5 0x1e9470c47c58f8a 0xcc11585a11056 0x2f1c12b8dac8f4b)) (q (w 0x15ac6a089291dbe 0x10e45ec482b8d6e 0x143c286869d0786 0x15cc70944398236) (w 0x1644554cef998e 0xf8c3a54d2f9196 0x2d144524dad8d52 0x16540cb85b10482))) (q (q (w 0x24b42e84eb98bbe 0x1aa406882cb05ce 0xbac38e4f3d854e 0x2d8a79fc2a70596) (w 0x2d8e2ca81971d72 0xbc475cc26b05fd 0x3cf27a0c6a9038e 0xc9401183ed15fe)) (q (w 0x1aa445f82ff0906 0x1a5400d82a70b2a 0x33406484cb098e 0xb9c1654f3d899a) (w 0x8a7a1c2a7064a 0xef47a2c63d1982 0xb042d985b108b2 0x1aa40688adf0692)))) (q (q (q (w 0x1a5410880150b2a 0x133406684cb098e 0x3d0c79e85d081a3 0x165435480c901a2) (w 0x8c57f83ec81a3 0xbfc2418a93022a 0x1b1400d88bf0ba2 0xa9c068869f065a)) (q (w 0x2bfe10b86a90b2a 0x16cc2d884591e89 0x30c56f82c51a8a 0xcb457f8f3f01e6) (w 0xcbc36183290d8a 0x1aa410880d10d3e 0x2252068c2a70b2a 0x1a7c35a86cf0aae))) (q (q (w 0x2d1407980c916c6 0x16c430a8241059e 0x71c10f819712b6 0x5415385950d52) (w 0x24b2194c0d10042 0x87c16285b10c62 0x30c7a082ff05f6 0x120c0688021054e)) (q (w 0x165419485d1117e 0x904167432f8d52 0x8a120c1970b62 0x1a7c38489bd0d82) (w 0xc1408a80cd07da 0x194c56b8f410602 0x120c1978241043e 0x34419488bf0ba2))))) (q (q (q (q (w 0x1654354801b0042 0x133c57240cd854e 0x18c421b82cf043e 0x3a042d883ed1a8a) (w 0x16ba068c0130336 0x18b47478f2108ae 0xfa47a0865b1362 0x72c45f85d100d2)) (q (w 0x256c15386a91b5a 0x360c3d943298b2a 0xca606683290f3e 0xbc432a83ed117d) (w 0x351416789b1038e 0xca4009819b1d02 0x87a194c2a70b2a 0x904167863d0692))) (q (q (w 0x16cc2d88d450772 0xe2c0cd8e8101a2 0x173c178816b0396 0xa9c2ca86a90ba2) (w 0x36b41c440d1819a 0x9042d980451a8a 0x3341538595032e 0xcbe33785ae85e3)) (q (w 0x1a7c2678431077a 0x1a454982ff065a 0x1aa46d681cb117e 0x34406682a70b2a) (w 0xe241978aae88af 0x1aa422b838b086a 0x87c06880cd0b2a 0x19bc31e445785e2)))) (q (q (q (w 0x66c2d985b10772 0xca4068859508ae 0x3a041f6432985e2 0x3d0445f80690716) (w 0x165419481c70caa 0xca606880cd054e 0x4cc419866f0b61 0x1654068832902d2)) (q (w 0x20cc78e800681a3 0x30a400f40078266 0xcb434f84c5179e 0x17341f6806905fe) (w 0x2fb4634821f054e 0x1aa406880070b2a 0x28bc1c443298ca2 0x2f1419744578b66))) (q (q (w 0xca42ea81cb08ae 0x34400380cd0b2a 0x66c22b43298d52 0x17442e781cb0716) (w 0x34400380cd0b2a 0x1f43d8432f8d52 0x1e7e22b819b0c63 0x22fc0348f411525)) (q (w 0xa9c2ca879f0396 0x1aa40688007019a 0x148c20a48bf865e 0xebc1c585af0ce2) (w 0x22fc1948dad1d02 0x1aa40688007065e 0x173a003c0cd0b2a 0x2f141c585af0cde))))))) (q (q (q (w 0x33422b879f0336 0x1742068c6a90b2a 0x4cc4198f130cde 0x1aa42ca80d102d6) (w 0x1aa41f5874a81a3 0xd24328863c82d7 0xee416785b10032 0x16541c48045178a)) (q (w 0x103433787b08653 0xca42d985af0336 0x71c178821f134a 0x1aa42ea85cf1e1a) (w 0x5ac06880cd054e 0x18f2194c595000e 0x1a7c0e386530dbe 0x644d284c9043e))) (q (w 0x16c46a283b9059e 0xbc41c5819b0b66 0x34406682a70d52 0xf941ef859502d6) (w 0x66c0070652 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,8120885333),(3,8560329707623598710965),(4,10847144930335655264275),(5,549493036716564530),(7,40878608940755437874414784485063458950),(8,616563963369094323335022846103),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,80274013601924),(20,26391030702085),(26,7674764365755724210318),(31,98967322140813),(38,360328107061862407),(44,139102516093015),(54,4868350298463961358937708645384327),(58,328789163828887559),(62,80273342496881),(85,3910970979345934680104),(86,52232104517700),(99,609134811717862121814629720211),(102,8560329707621518319778),(103,1491011),(104,70126220964851970884411526),(110,50583239565331),(117,55528894382085),(119,75264487748623469882228902),(123,118211795648564),(125,14228553877),(126,1071984270166769830),(133,69218419633349396719222920),(147,139103724535895),(152,986375739636080784),(153,1335409),(161,414377900465692699),(162,4462657538736383233296299505885326),(165,32989308690452),(168,8412201745201760739369),(174,4503227306681197201802636284911766),(175,16711581748),(176,222108194734179),(177,71335183677961894102401192),(178,544758907138594382882588139556),(179,8449599694789079015572),(181,8560329705974398378119),(182,990910129011679377),(183,1121518367436062918),(187,463926289976598566),(193,10773132750418941878293),(194,10773348923201055662084),(195,10773348927599370608644),(206,810742502202318980),(207,1026915284316102788),(208,1026919682631049348),(217,8560325184230479552564),(218,10847144907794660253702),(219,10847144912193109417990),(230,819750800968704134),(231,1035923583082487942),(232,1035927981531652230),(236,68727664902229),(242,549493036447842323),(243,833265998501306502),(244,51682885427219),(246,9076870068535266394247),(255,574474002033391393988452622470),(257,76171182117838041390915780),(260,7181353014),(261,1806001728584532012),(263,69823399128562964827881606),(265,8892375597402300137668),(266,21441953300487),(268,262474118076930293647676858374),(269,68725181480980),(270,262463237818372264576912883718),(271,102266259734690),(279,74357461157846294518292615),(281,105016045478050),(284,76169411045734638519992468),(287,62871669760841434258464913),(288,70126147164347284642439316),(289,13221896333),(296,30239925592079),(298,8117540287063462060180),(302,62871263900931769836355720),(303,594274090083926928477748560008),(304,454910296507981865),(305,74356059173768196061970594),(308,16980574328),(311,1121523865061089449),(321,8892267504412428329105),(323,50583642497050),(329,463918595274367017),(338,88255274563518880117227524),(346,37782916814587380084842549),(347,68723436593188),(353,8449568153646822473861),(363,869299743725289634),(372,8855477612801408032937),(374,74357129229051205103542439),(377,950360688592978068),(378,855785096552431766),(382,9076653868811761819798),(393,8707894651364685815941),(394,8560325184230480216116),(395,1108007568553976006),(404,8560329707622524969141),(405,67103352950408150348537924),(408,563017031214342189),(419,1139516821281816738),(423,9076870068535266418886),(426,103915861745684),(431,609133602681357527047197876383),(432,869299742987010207),(436,860288145685758111),(438,67102467358087024028598414),(439,74355727132377067843403924),(440,869299743725363377),(443,8523220018653901873302),(447,41211057936378048837614619307072340151),(448,30225949719762040749342724),(449,6308945987),(452,887298196832829572),(453,896305396087570564),(454,950348591616016516),(455,563009333156831302),(462,8892371093803612315844),(463,382851053470777349),(465,11953868503918762827780),(466,11953940561512800755716),(467,11953940565911115702276),(470,70125667467949770584162437),(478,954875284611965060),(479,1040435979809628329),(480,574473094970082798742581878982),(488,60480052453383),(489,12027664488512367419398),(490,12027736546106405347334),(491,12027736550504854511622),(502,963883583378350214),(503,8449599695888791535749),(504,8486479664990051819654),(505,1035945575865442438),(514,954878033323925636),(515,544758000333999643855835906182),(516,62127776325680),(517,75264155657681749908463764),(518,968354193227153521),(519,571996610465446166234165280937),(520,62128782958640),(521,5111783783479127144862077337116841),(524,343044507402265591544174252189366915236005),(530,616563963369035775440288284806),(531,9076798001593164415059),(532,7181492294),(533,15053020595190753755202),(535,923326993851793540),(537,819750800968704151),(538,932334193106534532),(540,4990022473165680848059294754390119),(541,9076770979996205965447),(542,1044962112981942327),(543,119860593524899),(546,51132458672198),(560,105565398425735),(567,722987208043732522256977526788),(568,4058707082415199346758),(570,7933005284632488460420),(571,62128246087753),(573,75264155684704446714396840),(575,34156249905595844747378692),(590,7637857366808550580360),(599,60479448473622),(608,15052948535398095282194),(615,981902380739747986),(618,459414994439020584),(625,7181492262),(642,508963389319077961),(646,999917878962077846),(649,118211393167510),(661,14905446623357811671084),(665,88255274414892394825711620),(669,8275502925988131232969930811449410),(671,9076784491345179459719),(672,1085494519158989007),(673,340319257460493890709275695937201821098118),(674,13221855373),(686,139103053660352),(703,18279035132505850278052481566780014636),(713,218259904036963),(715,15436906723),(717,9187518997881305768086),(719,3726688205987186515988),(725,4726336292130858920871719452713108),(726,2072683),(733,262470492295739760873408970758),(745,8412688192242479177875),(747,55531042119757),(769,67627347927078),(774,62129319952422),(775,6241574965),(776,56630687752199),(777,563017031214809165),(784,8032114009534794968867087099314217),(787,13429734148748914294828),(788,1842018981268070406),(789,13429788191944442740780),(792,131951194325124),(796,382846104058011670),(797,1026935627428962436),(798,1135039063399170220),(801,55530236723205),(802,508963389318815791),(807,13503521126143398363182),(811,8855513641600037798089),(812,131957436235950),(813,131957436039342),(817,41211057936378048837096642119482245161),(828,68727060881502),(841,58830650777673),(861,999917329072046230),(867,138555311210682),(869,8389484629),(874,68726725247036),(875,7932969247040450379935),(876,74357830281905344760897734),(877,1787965339506745350),(880,2150098843603716459575852614696964),(882,18777597035544664911038528446848352260),(890,999917329071923359),(892,990910129817403588),(894,6789226039986243747927),(897,391851654649405462),(901,1751936540138848260),(902,40134926188580),(903,1769950938648330244),(904,1787965337157812228),(905,50583239548948),(906,1751958533056086060),(907,1823994134176776196),(908,3318039),(909,1842008532686258180),(910,7748447747163028619411),(911,21763099903434936109023236),(912,328801810091524116),(913,626473526762809314453939830934),(914,3318029),(915,3186967),(916,25994340335139282386731012),(917,67625804152854),(918,3350807),(920,3219749),(921,3252517),(923,3350821),(924,3186983),(926,3252519),(927,3285287),(929,986407079945830559),(930,1769972931565568044),(931,14646976032994075500562),(932,1783483730447679532),(934,1819512527466643500),(935,1842030525603495980),(938,3350833),(939,14352044320389790793794),(940,14499618272979467206722),(941,14794766178158820032578),(944,2535563672157864829811295156412470),(945,3350847),(946,56631426015279),(948,139102651064468),(949,3252549),(950,3318085),(952,224307217989731),(954,3252551),(955,3318087),(957,14942340130748496445506),(958,14757823148216879308818),(959,14610298737421724516418),(960,216060880781411),(961,138554573168781),(962,9187478468785342161058),(963,16107003984),(967,3318111),(968,118210990170247),(970,40878446674046132131719805835955888275),(971,756685010740740136),(973,41875712476804072622985496182511534213),(974,75868544807525020499157156),(975,4868352778273971378819967776604294),(976,105562915258500),(978,4132561611055247695909),(981,1134987379439861884),(984,1080944183911415920),(985,963850593599782998),(986,621515119063244967929095594165),(987,65289853477490068022427795),(988,8523251547150365327510),(992,1135039063399170237),(993,995412629463138356),(994,900812294114689044),(1000,6376087637),(1004,1031445275377049801),(1005,563017029738209340),(1011,74357276793990548076806291),(1018,9076798001593164652694),(1022,1085493418573504648),(1024,824258248953725061),(1026,8523224525002509770911),(1027,990910679170146449),(1028,120960709157065),(1030,9224493560170953719986),(1031,1035908187637710950),(1032,7969898772232433639569),(1033,810728206269186100),(1034,1031430430090764457),(1035,563012081533165641),(1036,7969961830873688367239),(1037,153825244208539188248218461430575914139692),(1038,8892362086054467592393),(1040,62129320009773),(1041,46734143463446),(1042,68726255427661),(1044,307042076661112988414421516332),(1045,2535578531065556493629093774336044),(1046,279806488918002475056046350402),(1047,309519165997544756919897989124),(1048,56630687965263),(1050,67074370428967),(1051,68726255394893),(1057,309519165997544756919495245870),(1064,43985364615209),(1071,486444288650321940),(1078,14647097636781151133702),(1083,1121523315305283753),(1084,277332120402588641210264829996),(1091,1130504673821900894),(1096,549493036112338963),(1103,106114147385384),(1108,334877896749667493296284820918947701735590),(1110,2150098844208105591415721020260358),(1112,454893802491289620),(1114,68915560935102388437680265),(1116,1117012568181407864),(1117,8052379075887457752606388582162453),(1118,47831507435527),(1120,8560329705973257527465),(1122,32989040254996),(1124,1116972980930379896),(1126,534855084039827981211637301380),(1132,123616465476733269268643844),(1140,52232909922372),(1147,22541464928263),(1153,74356059178275094828253334),(1158,68725315878991),(1163,16980033590),(1165,3763559177234168479748),(1167,8389255239),(1171,508963389050642505),(1172,8389378110),(1173,12214829110),(1174,131957436039359),(1175,6308913214),(1176,46733271146546),(1177,46733271162933),(1178,144296340263207871467024375518977994047492),(1179,609138438975003871658447847592),(1180,454903698095767557),(1181,34088551882774),(1182,3763527634444456624148),(1183,7969952822025367224453),(1184,7969952822025367494789),(1185,4026966066),(1186,119859049816219),(1187,2039932),(1188,60480052568134),(1189,977386680309416008),(1190,32040039506532928642973762),(1191,1049444274347474984),(1192,16912449648),(1193,74357498236005668642955430),(1194,64986884076261718724173974),(1195,8523368657784919367830),(1196,8389509214),(1198,8523224525002106986646),(1199,972894631594926281),(1200,999920078052466833),(1201,8389509182),(1202,508967236401504301),(1203,8389304373),(1204,968391031363379333),(1205,67077793103919),(1206,869296994543542434),(1207,30240126828564),(1208,262470492037476332793191841836),(1209,1031442526463664276),(1210,959370087072440467),(1211,8892303531561723437192),(1212,9076653869361651695763),(1213,70126220356796744439488534),(1214,62129319952446),(1215,74357461301979076927676551),(1216,10940039323),(1217,8781695141206178586793),(1218,4612194980714175078420),(1219,70124818818631641123307656),(1220,999920078052499657),(1221,950360688727212182),(1222,6308741171),(1223,13422321705),(1224,118210386124854),(1225,46733808001044),(1226,8523301086745796616327),(1227,7932928714643804045462),(1228,563012082942648386),(1229,8389361724),(1230,8389492796),(1231,138555311251631),(1232,8486403092793753395252),(1233,8560320698775009566884),(1235,2271904730338006202848682145497134),(1236,5131922579947303091869184766943368),(1237,283753167957860360),(1238,76171182117838041390874820),(1239,623994323909329235072704127109),(1240,1139514621721690274),(1241,623994323909329235074650570885),(1242,32989040255012),(1243,22542538678277),(1244,7181320242),(1245,828762948898160788),(1246,9335097462319832735945),(1247,56628540219439),(1248,34088551882790),(1249,55529833930793),(1250,4612194980716322824212),(1251,454892702778163205),(1252,74355727132377067642077332),(1253,127008291610825),(1254,963870386218524806),(1255,454892702644117542),(1256,119989355976491107170304004),(1257,8389492828),(1258,54431530385428),(1259,9335160511064878760114),(1260,50583239802933),(1261,887268506998317097),(1262,1026930679088848965),(1263,68725651497020),(1264,43985364631593),(1265,454914145604223049),(1266,130300517498972),(1267,70126147164337935236415580),(1268,414377898519330836),(1269,454910296508121096),(1270,40136872591401),(1271,571997214854559987849058746409),(1272,563017029805252677),(1273,55531511914569),(1274,81919790981188),(1275,846777897297813668),(1276,563017031214735445),(1277,609138438975003871658649247895),(1278,12818792558),(1279,58337607600906981700640817),(1280,46732935602212),(1281,1121496924677243028),(1282,563009333223923732),(1283,8523296573793340145704),(1284,486444291402006590),(1285,869298644079460514),(1286,1824004582758588422),(1287,55617265986633109827395657),(1288,454910296977907782),(1289,382843355278901268),(1290,6174711890),(1291,1117015316825890936),(1292,900812295524917382),(1293,828761849185280148),(1294,46732801359908),(1295,1121499673590669476),(1296,549499634591744047),(1297,16644014200),(1298,55315034761450421757214855),(1299,869299194035675185),(1300,30240126844950),(1301,9187586561773334503608),(1302,47832446869511),(1303,8560320698775009263749),(1304,5111761501465225093733186543337668),(1305,563017031214735452),(1306,81923415244853),(1307,4612140932571314167849),(1308,563000534983155732),(1309,454903698095939622),(1310,9224480046622218576019),(1311,47833453936695),(1312,1040437078246473768),(1313,83016819294246),(1314,999886538451083406),(1315,1108007568553975958),(1316,138551351550127),(1317,990910129481785503),(1318,127558718431395),(1319,1139528366354800724),(1320,990910679707410631),(1321,1044961022799282285),(1322,70125667467947571225600133),(1323,972895731307806868),(1324,2068969203979667413389927084244996),(1325,1080990366486618164),(1326,869298094524063793),(1327,11342110805),(1328,40135395975206),(1329,16980017204),(1330,495452589698629654),(1331,8389320789),(1332,68725181661204),(1333,62871263914449716483596424),(1334,67077793439838),(1335,7121298996998146695318),(1336,1121523316177813670),(1337,117658348609669),(1338,1040450275608510671),(1339,118211795779732),(1340,1108005919353659590),(1341,972895730301067411),(1342,563009333827960868),(1343,43985364615173),(1344,8389304402),(1345,869298644079460476),(1346,1031448570488528965),(1347,8412616123095850827796),(1348,508963388580765734),(1349,60480052568102),(1350,1121531562515046584),(1351,8412562077158187901096),(1352,9076694401758298259591),(1353,131957435981998),(1354,33551491928950896100589612),(1355,8389304380),(1356,8389304379),(1357,68726724984891),(1358,391843405895991315),(1359,136904701452472),(1360,495452588557656105),(1361,508963387439767593),(1362,62129320009766),(1363,9224480048822248685746),(1364,7584145475),(1365,62129655570480),(1366,563017031214735420),(1367,74357793388417197140459718),(1368,1121523316177961144),(1369,71938096822548198350643345),(1370,64987400486003394837790852),(1371,7121298999747529744529),(1372,7674714824508743729288),(1373,8117526740523471757348),(1374,846777897163235461),(1375,4706053881015717925517961905356932),(1376,1080990368634101844),(1377,9076843046387410083975),(1378,5839044627),(1379,1022420481855627428),(1380,70126147105802138955186309),(1381,986407080079966358),(1382,8523224525002509566087),(1383,495452589698654246),(1384,8191210148874180280465),(1385,7674750854955969683591),(1386,8449437547608159715461),(1387,9076874545743393079471),(1388,9076626847213997645974),(1389,15053097165180512075842),(1390,8523251547150365376687),(1391,8523251547150365401238),(1392,70126220906302428157116551),(1393,6308716599),(1395,139098825105495),(1396,8191183131675536384150),(1397,56631627399206),(1398,499951789131743254),(1399,8855301943827497287845),(1400,12684599381),(1401,71939277553794800009076881),(1402,56630687899667),(1403,3910993502292410744876),(1404,990912329042010308),(1405,14228299911),(1406,1139529467276443796),(1408,76169447894176891979923510),(1409,7969930299079092404295),(1410,68727060684848),(1411,9298185943824139460677),(1412,125355601207437),(1413,33539064520742),(1414,495452590436966473),(1415,1121515618052923526),(1416,37782842991578438863134766),(1417,936857034120347781),(1418,4612194980714644938793),(1419,47832446959624),(1420,846777897163571333),(1421,32039670540121858879045636),(1422,8043748802220925706402),(1423,91811972677640),(1424,382843355748802580),(1425,91820294275113),(1426,869296994543485073),(1427,1787965339640979460),(1428,869298094524989503),(1429,508963389520142377),(1430,1130522268155822230),(1431,495452590638030889),(1432,7584178224),(1433,67959316887795806112162140191086559278),(1434,1116998822943662200),(1435,1031445275242733716),(1436,4612194984565687418948),(1437,54432000286740),(1438,50583642480660),(1439,47832917008403),(1440,4161200147),(1441,968380035039142047),(1442,869298094457921700),(1443,139102651064516),(1444,74357461319989076585472166),(1445,959367338091946117),(1446,463924642386993193),(1447,574473397570472579475550011524),(1448,1139528917520589001),(1449,8117540287063797440645),(1450,62129320009798),(1451,119860593524928),(1452,3691388975),(1453,454910296977907753),(1454,391843407506776071),(1455,121501739794452),(1456,16980426854),(1458,7121289989799294664863),(1459,9076667383459068944534),(1460,7584178256),(1461,6308945939),(1462,118210386387095),(1463,563012082607079492),(1464,138553766846531),(1465,16912310332),(1466,68727060865084),(1467,9298185950420471021628),(1468,8389484636),(1469,8389361723),(1470,68727060791341),(1471,139102651064453),(1472,68727060865116),(1473,9150553421901131186296),(1474,8187682863),(1475,463918595878494230),(1476,6308634671),(1477,7674750845609181282439),(1478,33853833906678163944341542),(1479,33853834064321745236099138),(1480,609138438975003871658649239729),(1481,8523395679932775022793),(1482,869298094457921684),(1483,1139548160517701693),(1484,4899495977),(1485,7181475876),(1486,9298127387684947132540),(1487,247725470584791078),(1488,508962288800735305),(1489,7859209291242790887558),(1490,56631425687559),(1491,9298267022916855414939),(1492,88859811120683203371794438),(1493,1108003719927685321),(1494,54429986775062),(1495,59380540940356),(1496,58035007166108946035343412),(1497,1139516820879220900),(1498,2324537473809313357832),(1499,876638),(1500,2150098843603716500108249126813702),(1501,69823399142073764716929186),(1502,1071983720276877513),(1503,990910129817288852),(1504,124801818337316),(1505,255045269985431162929767841801),(1506,108312969494662),(1507,6308732987),(1508,47832447107091),(1509,55528558764037),(1510,1040449725718405270),(1511,1031444175731146949),(1512,7932969250889076744342),(1513,76170185763930494244798588),(1514,14966841469),(1515,262474119626695511910847709250),(1516,74356870862035935812698271),(1517,972895723387936791),(1518,9076798002144061317270),(1519,7181475908),(1520,7382483003),(1521,8892262985418564313228),(1522,1080983771162443888),(1523,563017029335531597),(1524,2271899778577775274351287710793772),(1525,574464631308591724591334948998),(1526,8892375605650314944687),(1527,981902380337037398),(1528,7969961829224622252167),(1529,1085494519158907076),(1530,990910679572848773),(1531,463910897484898340),(1532,6936804533563708219540),(1533,1040453574143418569),(1534,62129655373872),(1535,999917878961037335),(1536,68916741670855888258367620),(1537,1085497268072390852),(1538,51682885427238),(1539,8412697195593711812805),(1540,564566552341255224669725327508),(1541,1121517267924459668),(1542,1004420928095387807),(1543,4706086069875033720009534223843460),(1544,2535581007852477043588900915265591),(1545,486444291670548557),(1546,37178380014216030353473580),(1547,20771479616321144268780476713712910342),(1548,609136625549358428175966994566),(1549,8560262142083443769477),(1550,972894630655205523),(1551,9076798003793396162710),(1552,138555311235258),(1553,116561655931021),(1554,8191327264457543311495),(1555,609136322985817104540134269060),(1557,131957436063918),(1558,463924644064911433),(1559,14646949005897947717636),(1560,9076798002144061571143),(1561,98531217821736868141146180),(1562,98531513046213137300832328),(1563,17614360195764928077450771906454241284),(1564,56631426162767),(1565,864784046986764425),(1566,954846144130785364),(1567,8389361717),(1568,936845489248256133),(1569,144296506903556983148246651605430898327556),(1570,55531511914501),(1571,138555311210687),(1572,981902380739747991),(1573,14315177864286972772396),(1574,7859218307238809895077),(1575,455617248938149355001932865606),(1576,8154397711225463095432),(1577,1035950524204638342),(1578,486445391383535689),(1579,119859452272786),(1580,454911396825079828),(1581,131404995559591),(1582,4990042280206309504225034221305990),(1583,508963389319012425),(1584,463922444504588329),(1585,7121267464103569645718),(1586,68915560935102388437680260),(1587,9335178527112722612397),(1589,1085497268072390820),(1590,1121526065091354820),(1591,6752265023136403062824),(1592,9076770979996407218326),(1593,60480052248614),(1594,9187519006128649724039),(1595,106114952691764),(1596,62128715882575),(1597,2150168177918503742550628840783876),(1598,563012082741321796),(1599,10810269458237556883522),(1600,8855513637750068994198),(1601,75264192600710592740270276),(1602,70126147096801536703266948),(1603,58337681405932864185581713),(1604,6493997087608401887365),(1605,1031445275242807497),(1606,62127776063527),(1607,68726255427657),(1608,62129789599789),(1609,14610330271413866733609),(1610,52232909922324),(1611,13429788191944442880044),(1612,47834259308599),(1613,5839020087),(1614,5704802357),(1615,696387),(1616,47833655304213),(1617,9224480049372071608498),(1618,490936345016475718),(1619,990910679573217413),(1620,279807395833728110513388732462),(1621,7268863942938726662278),(1622,544758000333941088814342766726),(1623,508967236468842544),(1624,8389156914),(1625,7932955736241568268438),(1626,74962182511230070920511590),(1627,8449581680389965119635),(1628,262474119442187531080121769990),(1629,71335183677961894102368397),(1630,7248584771),(1631,1121514519010779269),(1632,9076883578784056991945),(1633,8707908163812835532964),(1634,8191345279397217747012),(1635,990910679170490527),(1636,8781695141208057897161),(1637,5839020054),(1638,8523224525002509721750),(1639,8523368657784918950023),(1640,120960776274015),(1641,1139548160517439581),(1642,4787215711312213236697871265726632),(1643,136354408882296),(1644,1777731),(1645,8449581680390569533588),(1646,9076770979996205965462),(1647,999917878961823879),(1648,16711598134),(1649,972894631594926228),(1650,549493036112338997),(1651,65289853509024612403519621),(1652,9076798002144061571207),(1653,999917878961578119),(1654,1080994217999245484),(1655,623989185531815456241039433852),(1656,609139043437913678975786860679),(1657,9187523510829668032647),(1658,574473397570472581674774593668),(1659,594283460734966644279719870600),(1660,12080816263),(1661,40878629223165041526089712582771794082),(1662,1031424932129874068),(1663,67624126308374),(1664,16106971203),(1665,68723168157716),(1666,986407079945396372),(1667,1076479072627450006),(1668,609136625549358428175966994583),(1669,67077793480751),(1670,1040450275608092819),(1671,68727060881470),(1672,423386197419933718),(1673,972894631326163077),(1674,131957436039345),(1675,2292162378722577750530310229311524),(1676,1040432131384615062),(1677,8523251547150365376678),(1678,51683154124870),(1679,170161456337575601869779096912309474443270),(1680,262470492037476332793527459884),(1681,55531914371117),(1682,4058747614811174461495),(1683,1040457421293019305),(1684,4612235519709502054470),(1685,609138438938101360918879723692),(1686,959366236768223379),(1687,558512880086581315),(1688,119860794826887),(1689,860239211713191958),(1690,51682885484599),(1691,12080611380),(1692,8449626711987856973988),(1693,1121522215793647785),(1694,391858251249369095),(1695,119688268305299409180672066),(1696,7382720599),(1697,60477300727830),(1698,70126147164364328548991125),(1699,611612505554079163135789801636),(1700,122603734704231),(1701,103912238358629),(1702,16711745608),(1703,116004785676310),(1704,262472003526792244406432153644),(1705,46733271195701),(1706,4612194981816908029993),(1707,119860794368133),(1708,7859141737249454235781),(1709,14832607357),(1710,147019596829555599771721415410340885545004),(1711,131956831281231),(1712,252559716987521837668862312452),(1713,14905212431228647825414),(1714,71939646596753318401589398),(1715,8855477612800871088297),(1716,8560329707622524969126),(1717,1319590975911280644),(1718,2028404386586195586886435954900998),(1719,262460819745340580137078677510),(1720,60478978646078),(1721,262470492037476332790507159556),(1722,495452587550883862),(1723,56628540252207),(1724,999917878961954963),(1725,454892702778335252),(1726,8560118009301034123397),(1727,14161494171),(1728,4503229787095005882048728666259588),(1729,16979255381),(1730,67077793480783),(1731,12953026672),(1732,16980181064),(1733,1040457422433755271),(1734,1974396),(1735,66498890031625530464845957),(1736,1085494517682479270),(1737,9076870067985173766183),(1738,47832917008437),(1739,2150190453584401461496005454520324),(1740,4990062091780815668180820811907206),(1741,1071983720276615337),(1742,68726725271643),(1743,1319612968828518444),(1744,963883583378350217),(1745,68726725238869),(1746,1112492474403037348),(1747,463901001410486280),(1748,40135395975204),(1749,391853303446970388),(1750,8560329705973458854023),(1751,262474421489161483201370275844),(1752,279808000370424893023302664236),(1753,252559717282696764445979361284),(1754,5111761501465225093724939937620132),(1755,32039854998555396720361538),(1756,932349587141869713),(1757,563012082606710825),(1758,508963389520404553),(1759,46732801130504),(1760,1842020080779714564),(1761,12818817134),(1762,70126220802709739915255944),(1763,8389042212),(1764,1035941177416278159),(1765,569519521055222926080761651350),(1766,454910297112125460),(1767,262463237744594295481530769412),(1768,810742502202318997),(1769,8191322758108935544991),(1770,20771378196846996932004104412875571244),(1771,990910129817387167),(1772,2150170652891555898194179481714692),(1773,68725584339012),(1774,563005484866117705),(1775,6107619398),(1776,56630956449865),(1777,277331515939669825596911108140),(1778,46730720731144),(1779,1787969188669833225),(1780,454917444138770437),(1781,463926292795170823),(1782,62128246104143),(1783,46733808074805),(1784,46733808082964),(1785,13221798029),(1786,30240126918697),(1787,999920077985415369),(1788,2150158270771006118243477641109550),(1789,8449626716386238996613),(1790,68916446482412814499717262),(1791,29140078370836),(1792,463901001746030614),(1793,626467786025566774630070681732),(1794,807160482324201356930176049158),(1795,272377942098628465423175442454),(1796,10773389486384832880644),(1797,869299194305118257),(1798,981897982156111924),(1799,7010591510957521100935),(1800,8388993063),(1801,1135026966690889852),(1802,1135026966892191868),(1803,539806844492207489378268610662),(1804,11953940565911451246596),(1805,40133650972679),(1806,1085493419445690537),(1807,101167217795220),(1808,981897982156013608),(1809,252559716987521837668862337028),(1810,1040457421158686884),(1811,391858252457369607),(1812,56631627382820),(1813,563012082606833700),(1814,1040457421158785193),(1815,6494042131301458346120),(1816,62129655119919),(1817,1182075619436259730287581555019915068943941636),(1818,8449500604049652498486),(1819,1031427681043259561),(1820,418881500093194260),(1821,508967235126427693),(1822,810735353698770996),(1823,4612109407376003186714),(1824,1108005919353659542),(1825,1135026966891733116),(1826,119860794826885),(1827,5111761501465225093730987721425028),(1828,10847144917140509089798),(1829,238718270792957957),(1830,8523251547150365376681),(1831,51683154124822),(1832,1135013220849098876),(1833,414377896304517125),(1834,6107619350),(1835,3136216737647807332357),(1836,1112516666678870180),(1837,609126650177158998776142250116),(1838,1035927981732978822),(1839,9297983259302731743356),(1840,2535563671855448907461402672087084),(1841,9187586560124268249257),(1842,16912449656),(1843,7932987261437885997188),(1844,1044936280432255139),(1845,1022421581367271574),(1846,9076870067983295602854),(1847,69823399124061015743299636),(1848,262473513614020486333089488900),(1849,1121523316177797284),(1850,7674561686727914750087),(1851,69822882502625414171885704),(1852,4888635188480499354405059534512278),(1853,72241841050086835198615702),(1854,1040457422299799716),(1855,9335083949870810767524),(1856,8560320698774204096645),(1857,990910679572979859),(1858,1040457421494231173),(1859,74357793388417197140197542),(1860,8389058613),(1861,8855504620655411175605),(1862,71335183677961894102442152),(1864,508967238280781897),(1865,8855441571360877568112),(1866,307042076661112990063823175724),(1867,40878608940755437874414784485063458949),(1868,20771479616315401206964439781539463174),(1869,8043739796121182576832),(1870,29140346839060),(1871,70126147164368727669645445),(1872,2072696),(1873,8560329707623531487365),(1874,70126147164344535259332741),(1875,727939572700690847966047551493),(1876,1121527164602982598),(1877,574474000446768720772995268740),(1878,539026046698370213314010316848381196312602),(1879,7932910687049342812212),(1880,7121289988699581685929),(1881,91816133959750),(1882,454917443333464069),(1883,972894631259168916),(1884,74357756274223527499186326),(1885,9076838540037728886919),(1886,98966181159044),(1887,62870636630557474967060520),(1888,65894242622850078675615876),(1889,14905446627756126617644),(1890,139103723774005),(1891,62871780490838325389942929),(1892,936828446616649777),(1893,463918595274473513),(1894,8855301950424768430248),(1895,1044961022799544429),(1896,8523251547150365376647),(1897,968374535534575763),(1898,508963389050380329),(1899,90716957892709),(1900,508963386433019926),(1901,609133602681357510002217107588),(1902,6241558564),(1903,13503566162689428013134),(1904,1062975420302393508),(1905,65894242622850079749456004),(1906,62129319927895),(1907,119989577323913041765015622),(1908,7121267464103099809831),(1909,1842008535035191302),(1910,1085494519158833325),(1911,65894242622850079749456006),(1912,1139528367697477686),(1913,16979918888),(1914,508963388580618281),(1915,8560262142083443753095),(1916,117660630065237),(1917,499947392092069910),(1918,33249260496571284593238038),(1919,463918595073040406),(1920,56630687875127),(1921,139102583783545),(1922,307042076882518952194490089516),(1923,4868352778878102256251051928117414),(1924,122609976377396),(1925,7121258459653295325332),(1927,1139543212379906212),(1928,2292167330482734883046410131292204),(1930,9335083949870273822884),(1931,2150170653798176453410861072367660),(1932,495452588758982663),(1933,50583239294995),(1934,1085493418573504675),(1935,4706053881015717925524559109341236),(1937,16040042590),(1938,7382458423),(1939,16174710836),(1940,15052921508301967499268),(1941,72543998754047942340763700),(1942,109408789782626),(1943,74357129233564145680179283),(1944,14905478179345219928108),(1945,262471096758649569837196681222),(1946,968375087236694163),(1947,12080513076),(1948,98964435935284),(1949,125356406186036),(1952,70126220964835477874401430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696166 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c0b48a4d19e9 0x34419483df019a 0x1e2ca800702d6 0x2812066c1331065) (w 0x35430a89230aae 0x2f9476985b50d82 0x23ac1f28795077a 0xe2c265869f0bbe)) (q (w 0x1c2ed80cd07d6 0x3463548595054e 0x10c419686330d8d 0xda409c871c8267) (w 0x5a62da8197058a 0x33436080230266 0xbc6265832d022a 0x151c06882c51da5))) (q (q (w 0x1a7c2e58f350862 0x3341f5838b0996 0x165415380070bb6 0xe4417886c70d52) (w 0x32cc34f832d13da 0xe2c79a81150996 0x33415385950d52 0xf941f585cb0786)) (q (w 0x176c46d85e110a6 0x274a068c0070bbe 0xca630a82f18aae 0x248c4f683910b6a) (w 0x177c46d83c30b2a 0x17842ed88530336 0x13244eb432f800e 0x641dc8f1488af)))) (q (q (q (w 0x66c19784570ca7 0x165435488eb01a2 0xf9400385db054e 0xcbe0cd865281a3) (w 0x379c37888e90efd 0xff424889ed1082 0x2ec1c8889307fe 0xd5c35a832d02d2)) (q (w 0x32cc34f84410c66 0x45426580230602 0x115c197840d1e6a 0x177c15385950d52) (w 0xf0c2ed80cd0bc2 0xf941f580070b96 0x34416984f10412 0xdc12f87c482d3))) (q (q (w 0x18dc22a82cf01aa 0xee42da87b50f06 0x141c1c5869f0336 0xbfc18080ff022a) (w 0xa9c2ca86a905ee 0x176c06685e10bbe 0x5a41f580070b96 0x11061b487e284bf)) (q (w 0x1c2ed80cd0c6e 0xee42da465384be 0x311c34f466f8336 0x194c337840d0996) (w 0xfac15385950d52 0x97c06881690862 0x18dc04d824481a3 0x3cd472d8a0b032e))))) (q (q (q (q (w 0xc041b182d706e2 0x97c068809b854e 0x172c2ed80cd0d52 0x1f042da40d1800e) (w 0x66c56a8b19008a 0x16543548f351cb6 0x172c2ed80cd054e 0xc043844245800e)) (q (w 0x91400385dd0bb6 0x215a068c16901a2 0xc0444a416983b2 0x26c122425f9e6a) (w 0x22541808bb31a36 0x34412f838b0336 0x33415386a907d6 0x26e00385cb0bb6))) (q (q (w 0x2a4417d83650241 0xa9c35483011a36 0xb5c0618a1a81a3 0xc040688d1b05f6) (w 0x33415386a9112a 0x26c00385cb0bb6 0x97e6c18896848b 0xa9c50d82d70d8e)) (q (w 0x1e72196c32d019a 0xe2c0cd8b19008a 0x1a7c19680c301a2 0xbec1f684371892) (w 0xa9c2ca8d1b1522 0x176c06685cb0bbe 0x11604d86a9000e 0x3be4196c5dd1145)))) (q (q (q (w 0x114180809b000e 0x4441c54045848a 0x65c1b482ff00d2 0x282a04dc2a70336) (w 0x3444ba8d1b06c6 0x2284068c2a70602 0x176c06685cb008a 0xcc5d44245800e)) (q (w 0x1cec3b383a70002 0x16d21b8c7590eae 0xe3c30a87e30136 0x2784249849106e2) (w 0x229403d89ed0722 0x20fc5278893112e 0x914447889d1146 0x16e42cc82d301a2))) (q (q (w 0x17842ee85df0b2a 0x176c06685cb0786 0x11426886a9000e 0x14f422e801881a3) (w 0x4e2122c3ef0626 0xed409985b50136 0x1f9c65987950a8e 0x9141c581151a5a)) (q (w 0xf942618ba30d3e 0x172c02280d107d6 0x33415385950d52 0x1b1a022c0070bb6) (w 0x130c1da84ed0ace 0x15f409c409b8a8e 0x14542a3809b0046 0x11408a8d2d0fce)))))) (q (q (q (q (q (w 0x165415384c30d3e 0x10343d8409b8d52 0x1b7422e87c081a3 0xfbc0cd8313059e) (w 0x32cc243892c8267 0x4740e585150bb2 0x3d409941398d52 0x344079809a8267)) (q (w 0x130c34f81390266 0x176c15385950d52 0xb3a04dc045000e 0x3ae2068c19706a2) (w 0x1aa410f8d2b038e 0x1c2ed80cd054e 0x3443634133808a 0x34b43f385470266))) (q (q (w 0x1aa451e80f3054e 0x2b5c69541398b2a 0x286c1a28a0b048b 0xa9c3548301172a) (w 0x11400385db019a 0x44407987e3071f 0x176c38441398272 0x196a1f7c0070bba)) (q (w 0x13b2206c6c7086e 0x19545e78bef0ace 0x34402c8d2b043e 0x3341f786c10d86) (w 0x26c02280070bb6 0x1aa42ca82a70d3e 0x34600385dd1146 0xd4c1978e7f1dc5)))) (q (q (q (w 0xb0626280cd0582 0xb3c0cd84610719 0x87c56b86550582 0x16543548d2b0266) (w 0x1c2ed80cd054e 0xb060688139008a 0x8ba196c32d000d 0x2674452422f8d52)) (q (w 0x1854262842d065e 0xc4c0cd82cf066a 0x4e4153822f071a 0x16542ed80cd01a2) (w 0x85c32d40d1800e 0x14f60cb8d3886a7 0xe3c3f1836901a1 0x14f400385db019a))) (q (q (w 0x1f8a068c595076a 0x87c08b8ad70602 0x72c2ec83530266 0x1aa406880f5085e) (w 0x1c2ed80cd054e 0x14f42168139008a 0x2d12068c595076a 0xd4e16b8a0b032e)) (q (w 0x228c78189631149 0x9ac1a983570c7e 0x72c2ec85db019a 0x26c02285950d52) (w 0x1f8a04dc0070bba 0x26c17b8301045e 0x26e35481cb054e 0xb3c31a83490581))))) (q (q (q (q (w 0x66c189879b071e 0x34404d863101ea 0x17742ed82a70b2a 0xd4a04dc139000e) (w 0xa9c1808ed115ae 0x176400385db019a 0x1142ca86a90396 0x2b7c56c835281a3)) (q (w 0x1c2ed80cd0d52 0xd2c12241398602 0x18c458c83451416 0xe3c06881390186) (w 0x33415386a90602 0x34602280070bb6 0xbfa09cc11d1599 0x208a122c5d9125a))) (q (q (w 0x178441f82c181fe 0x26c44a85df1126 0xfba04dc0d1000e 0x344196431381a2) (w 0x211c6c18848865b 0x29ec2c185148693 0xcb404d8f030996 0x1aa4189804501a2)) (q (w 0x18c40e58244871f 0x26c7818457065e 0x176c02280d1065a 0x16541538313000e) (w 0x1b8a122c38f0d52 0x18d4220432f8b0e 0x195417f89b1065e 0x1a5406682a70b92)))) (q (q (q (w 0x15d428686a90a2a 0xc4c04d8f03048a 0x1c02285db01a2 0x128405943ef865a) (w 0x11063df842f8146 0xf401b8333026e 0xb3c1738133052a 0xcbc0cd8b190c6a)) (q (w 0x71c0e589b10c62 0x143434a83ef0bb2 0x115c06685750a2a 0x344196809b1e06) (w 0x1c2ed85e1008a 0x1aa42ca82a70626 0x2192003c245071e 0xf64318871000a))) (q (q (w 0x1164768d8311f5 0x26e54982170d8d 0x34625b854d1c7d 0x4ce2ad85611c41) (w 0x1f209bc3af1dd9 0xb440cd82cb0556 0x9163438e26838f 0xa5616e8e4905bd)) (q (w 0x20ec6d1866114c1 0x17646b3894d0346 0x1a641bb8be706fe 0x46c6e9869d0966) (w 0x217443583f50fbe 0x15a431f86ab0cba 0x18a425b84da85cf 0xc4e3b987790eb2))))))) (q (q (q (q (q (q (w 0x29b2196cf3309b9 0x14c442e886b129a 0xf1c00284db0cfe 0x1c42197c3f70926) (w 0xcce69f80db01ce 0x124c1fb832d065e 0xf1c1e6885d10d6 0x189c1cd83fc865b)) (q (w 0x181c3bd847708d6 0x274c2238ca4865f 0x134388437f888a 0x12f44b8832f08d6) (w 0x256427f84f90976 0x1d3c3a48d510f4e 0x95c4ac404d8e9a 0x158445c432f9252))) (q (q (w 0x9940e6438f8ab6 0x3f424686a900c6 0x3c7406643cd8b9e 0x11162f08ea287df) (w 0x1bd21f8c06907e1 0xd8c53745318aee 0x172e1a58eb08b93 0x257a329c0f51591)) (q (w 0x46c4aa46718a46 0x1b0e2ed86d88d2b 0xe7229fc4c90a7d 0x1aac5ec439d8a3a) (w 0xd4e1b183528db3 0x309a36ec6051e09 0x129473746df8d4e 0x1c7630388788deb)))) (q (q (q (w 0x3ba1b7ce1f06dd 0x10fc70b40ef8b2a 0xe0e1c189d08e97 0x22a2036c08300d9) (w 0x1ec5e147958d52 0x1d865db87608f37 0x18c23cec0e910e5 0x39323d8c2af1d0a)) (q (w 0x16323dac2d7060e 0xeac5f947e799de 0x174412d89369067 0x127c246467b8cf6) (w 0x21e600c8630893f 0x22a64dc8bd70d11 0x16547168191169d 0x10ac2b58ede9173))) (q (q (w 0x26d245fcadb0f5e 0x23a619f899d0456 0x255621586b71665 0x1d2a4adc3431339) (w 0xe742a089cb0756 0x1b4a1cec65d0b72 0xbda4afc6b90a5e 0x2424d2c30105ae)) (q (w 0x2252048c0150036 0x7724dac8a31df2 0xd044a149b9973e 0x177c1d985b293a3) (w 0xc7c18e82dc93af 0x16542ef8952949b 0xfa436149538d4e 0x13141c6801f135a))))) (q (q (q (q (w 0x13bc2758c1d08ba 0x101433d46c38b2a 0x1a9c2e7819b0322 0x176c6018c6b0b2a) (w 0x326465c84fa8cf7 0xc4443b4a6f8212 0x1dc073812a90ef 0x360c02c88e49523)) (q (w 0x2b5e35588829593 0x196256dc6dd0ccd 0xf9c0ad848d04d6 0x15d42c643e78232) (w 0x5244cd4ae58942 0x11a44ac4aff828e 0x387410f446b88d6 0x2ada599c69b055a))) (q (q (w 0x1644234b4f861a 0x95c2e34b6390ae 0x38641ff4b95849e 0x15dc3c24b9f8802) (w 0x2f0e2bb87fa8f0b 0xf5a065c0cb02b1 0x28c58943138626 0x2f5e1f68aae87af)) (q (w 0x322a5ecc3bb14ed 0x3bfa5f7c4c50ab6 0x2fce47e81090786 0xd64613cca90ccd) (w 0x309a614c8cb0c82 0xb7417082a10b7e 0x191429688cb1852 0x1fea2dfc5911246)))) (q (q (q (w 0x12ac2df4c278ae6 0x2424084848f1c2a 0x16322dfcf01079e 0x23bc291855b184e) (w 0x16fc4a38925000a 0x35d470384ae984f 0x1fec3eb8af30c7e 0x23bc08485611c26)) (q (w 0x24242c88c27000a 0x148c2c68947124a 0x251c492800511de 0xbc58b45bf8b7e) (w 0x168c30c8daf0056 0x1f5a017c5910b4e 0x247401783911022 0x3c0400288ef0a46))) (q (q (w 0x42427d84bb03d2 0x16fc2b48c6110ae 0x25444848947124a 0x215c76c8922805f) (w 0x385420a85f50bda 0x2fcc01783af17de 0x249400288ef0a46 0xbe47e8109128e)) (q (w 0x64440a896d03e5 0x397c3fd45bf861a 0x704207879492a3 0x1e560028924881f) (w 0xba46e24bf3928e 0x10b40098e46984f 0x30a62ca8aaf1832 0x311e6ac869d1281)))))) (q (q (q (q (q (w 0x342222fc45f0169 0x1a9c2bd85151ba6 0x13146514c498992 0x87c70982ad0d8a) (w 0x20e43548bed1982 0x4de41981370b2a 0x23bc3ca839d11f9 0x344209bc6ad026e)) (q (w 0x19441e681a30ad2 0x384a362cd910936 0x4243628c6197de 0x23f45f988ef1066) (w 0x165409b888d073a 0x23bc4198c60826f 0xf7c1ed88fd17e6 0x101c6e84137826e))) (q (q (w 0x10c59b416782ce 0x11740b384c70f56 0xebc2d789ad047a 0x23f45f988ef1cfa) (w 0x165441c83df07c6 0xebc20c4043826e 0x25ba0b3c5951cfa 0x2f140b5888d0f3a)) (q (w 0x165443981710832 0x23bc3ca88fd0996 0x1ab409b804302ce 0x384c03385128833) (w 0x16cc4eb83ab0f56 0x23f426584c90832 0x17540b388ef0f2a 0x4dc2ca86ad0d1e)))) (q (q (q (w 0x121c55744198086 0x1fea362c6a70a2a 0x1b145de48338236 0x1654356879511fa) (w 0x1a9c4198d088d8b 0x23bc3ca86c511fa 0x1654356841902ce 0x1fea20cc043026e)) (q (w 0x1a9c60c86c58f22 0x1654356879511fa 0x106620c80070086 0x23bc1d785231461) (w 0x165409b80430832 0x4de5418b448087 0x136425b84b90b75 0xa9c4cb441989ba))) (q (q (w 0x2a0c1b98ad08f2b 0x1eac02d8a249067 0x113458d45c98b92 0x265e1cb84dd1b9a) (w 0x23f4512c6ff112d 0x2b4638288969463 0x2672630c30f112d 0x2882634c6251a46)) (q (w 0x1002510c591152a 0x21ac4cc4ca3971e 0x179c6414ca590ba 0x32966528d369907) (w 0x4aa65cc467171d 0x20dc2014cef95fe 0xedc2774395872a 0x33d6506874c906f))))) (q (q (q (q (w 0x34ae1d98089083d 0x268a1d6c0890759 0x268e34c8c850072 0x1e9c21586271b45) (w 0x309c56181fe9a5b 0x7fe35485950bc2 0x7fc613c99910cd 0x1974278885d10d6)) (q (w 0x49c43983f510b6 0x2fc3a341ff9e6e 0x1dfc454812b0642 0x1bbc30984f309ee) (w 0x176431f89591a82 0x16e442e886b0786 0x165409388730d6e 0x377c1b840bf90ce))) (q (q (w 0xdc603d89ed06fe 0x198c0198d6b0a65 0x21745b589590c7e 0x1ec0ef8ca50cba) (w 0x1d1e0af812710e6 0x68c3a384f719dd 0x32941b883cb017e 0x11dc0ff883b00f6)) (q (w 0x16e4169885d10d6 0x1409388730d52 0x2fe79b815f10e2 0x10b43388d131909) (w 0x39f41d785df135a 0x197465288670b2a 0x28f440941ff8a46 0x349c5f78dad0136)))) (q (q (q (w 0x1aa42ca8d9b088a 0x21840ff8c270bd6 0x218c79b865d017e 0x21ac0938873000a) (w 0x2fe0af887110ba 0x30ba0ffc94d12b1 0x39c6c28d3f0452 0x185c5c08aad1c56)) (q (w 0x217443586b7138a 0x318c42d4371872e 0x2fc43287df0236 0x3bb473c44458382) (w 0xffc1c887df0236 0x35a443083c300f6 0x176c41d880312a6 0x664635474790ce))) (q (q (w 0x132c317881302c6 0x15046248dd31c1a 0x1f7c2ca85db02d6 0x1bec43989590ad2) (w 0x18fc43387470b9a 0x1f7c08d8c808333 0x258c4ac83570ad2 0x66442d86ff10e6)) (q (w 0x111405f88650c7e 0x253429689448333 0x1b5c1e189e10922 0x1aa442e886b0bb2) (w 0x218441d885b0b2a 0x17363ef8865177a 0x199436bcda31299 0x18542da47478922)))))))) (q (q (q (q (q (q (q (w 0x21445428666928b 0x29840ef81710e8e 0x46c0ab85cd0346 0x25641ab85690fbe) (w 0x165442e886b12c6 0x218440b883b00f6 0x3dc4318867177a 0x197c4f045cd90ca)) (q (w 0x25341738da30786 0x1adc41d885d10d6 0x219c5de8861102e 0x57c43280f710c6) (w 0x11140cc85cd0c8e 0x1d8454b42e7817e 0x15dc0ab812d01a2 0x24a41ab87df0236))) (q (q (w 0x191c40b885d05ce 0x2184169886f0b9a 0x218c4338199177a 0x111405f886501ee) (w 0x34b2096c85b18ee 0x61c439873708d6 0x88c1c983991e1e 0x7844f083ff02e2)) (q (w 0x173c0d183c303be 0x4b432e85db0ba2 0x6645de886100f6 0x217443588670b2a) (w 0x219407b88630d52 0x4b6222883b017e 0x2d6c6ee8cb913d9 0x20940ccc397030f)))) (q (q (q (w 0x29ec6128f1e85cf 0x3c7a2e6c51d0dea 0x72c28e86f514f6 0x15a44ac863f01fa) (w 0xb9c43085e30b9a 0x3294437885d10d6 0x219407b886313de 0x20ec0968d370b32)) (q (w 0x17fa05fc0bf088a 0x1f7c2e380ff1dd2 0x21944d08a650366 0x21a479380f714b6) (w 0x4b60af885b017e 0x2df45bd84b71e21 0x38c2ab8a691676 0x296a0d9c81710ba))) (q (q (w 0x21ca173c0bf1e4e 0x21bc42d86ff0366 0x218409688631e4e 0x25320d9c0bf10d2) (w 0xcd44cd86790a9a 0x1442e886b06fa 0x19ac13883c7102e 0x1bfc43981b3065a)) (q (w 0x2184096886310b6 0x3c9c43782e710d2 0x370c0af8871017e 0xb9c42d86ff10e6) (w 0xc1c2ff8314825b 0x2fc793885b025a 0x1f0c4c4412d82be 0x19aa0d9c5231c1a))))) (q (q (q (q (w 0x1b3c4218b85092a 0x6cc663854b16f6 0x15b43ef87590f12 0x2fbc07b88651a82) (w 0xfd442e886b0a46 0x184c6528867025a 0x19e42b48a5b0d6e 0x2fc4348f2710de)) (q (w 0xb9e42d86ff10e6 0x14741ab84390fbd 0x15a4173803d0d56 0x21a452d86791a1e) (w 0x21bc42d86ff10e6 0x4b40af80bf1e4e 0xb401981e2817f 0x59e2ef8166825b))) (q (q (w 0x34844d381ab02ed 0x2e04795886682ef 0xb9e53188730cba 0x109a18ac1a312a5) (w 0xcb65088dcd0786 0x386a0e8c05d03a1 0x38c20c8427820a 0x111611380aa8873)) (q (w 0x219a2e6c6670cd6 0x21bc0e985e106e2 0x19846d147479e4e 0x20ec3318a610b76) (w 0x173c2ec81a30e8e 0x41408085150d32 0x191c31f886b01fe 0x21bc05f88590d4e)))) (q (q (q (w 0x218c0af8d371e4e 0x208c431466381ee 0xd3c433498981ee 0x262441d83710e8e) (w 0x34dc793886f0cc6 0x3dc43186a70c7e 0x21842ab82e6869f 0x34dc793886f069e)) (q (w 0xb9e78480f710c6 0x20ec1a7caff1b55 0x3f42ef85e110c2 0xb9c4328d370c7e) (w 0x30121b8c0bf10b2 0xdc40d1866395da 0x216417388650212 0x42433142e7817e))) (q (q (w 0x21ac1738c2686e3 0x3c9c4378d3710ba 0x2e042ef886685cf 0x292c36f854b1836) (w 0x21bc401851d0dea 0x21ba331cd371e4e 0x1b5a37acf27194a 0x16c4557861508ca)) (q (w 0x33ba36bc5e10326 0x1a6436b883b00f6 0x143436f850b01fe 0x184c42e886b1006) (w 0x219c35380050d6e 0x15a433188610dea 0xf4793886f12b2 0x21c417387df09a2)))))) (q (q (q (q (q (w 0x366236bcd3702be 0x1ef405180a10cb6 0x3c9c05f850102b6 0x14060e985950d4e) (w 0x4c28082c10a29 0x1bd443386a706ae 0xf433188610dae 0x1f7c4ac856909a2)) (q (w 0x57c69b82e712c6 0x56c71e85008583 0xd5c1608eaf0a2a 0x15a437a88670d4e) (w 0x1f7c268803d12b2 0x34dc0af82e712c6 0x1f444a642c18dae 0x20ec2f08aaf08ca))) (q (q (w 0x1bd443385950582 0x1344002803d0d4e 0x1adc309885d10d6 0x34dc793886f12b2) (w 0xb060af887105ce 0x21946a8861f12b5 0xb04280c86301ee 0x184c1ac835b12b2)) (q (w 0x217443582e712c6 0x3c9c43780bf10b2 0x1402160cd370d6e 0x184c173c85d10d6) (w 0x258c1ad83590d6e 0x3c9c52d886f12b2 0x2aa280c0bf10b2 0x36142088aa10c3e)))) (q (q (q (w 0x143e8894d123e 0xd641ad89590a02 0x21a452d89630c26 0x216442e886b0582) (w 0x21c4793886f017e 0xb0669b86b702be 0xf6c0d98bef184d 0x3c9c437885d10d6)) (q (w 0x3ce445441b38582 0x1c0c4aa84f50542 0x15ac0d9886106fe 0x21744358865007a) (w 0x1adc2dc82c10786 0x2fc42c86470c92 0x24a42b48f2710de 0x29343a441b382be))) (q (q (w 0x10045a08de7024a 0x32544af861f0cbe 0x2174435894d1b46 0x2fc42c86470c92) (w 0x13c44948f2710de 0xf0c07b886306fe 0x6cc1ef88610582 0x50c4cd41b38582)) (q (w 0x210c73084b701a2 0x192442e886b0c3e 0xbc4793886f0c8e 0x3dc68e886481a3) (w 0xdfc068886312aa 0xb041e1885d10d6 0x3c9c43786470c92 0x12cc6458f3a81a3))))) (q (q (q (q (w 0x219401e87c309f2 0x34443083df07b6 0xd640af82c10786 0x2fc42c81b30dd6) (w 0x21bc173895881a3 0x1f444ac41439e4e 0x258c1ac835b0286 0x2fc42c86b70c26)) (q (w 0x6ce0688f2710de 0x1d143a9807b04ed 0x361420884010c3e 0x21840d9894d08d6) (w 0x1344002803d07be 0xd641ad89590286 0x1adc06889630c26 0x2fc42c885d10d6))) (q (q (w 0x3c9c437815f10e2 0x216c63b82c10786 0x199c6468444807b 0x2a842e38f250cd6) (w 0x21bc05f885910d6 0xf452d88690786 0x346160848f1e4e 0x135c26c80ed0701)) (q (w 0x204c2a586130176 0x34ac3c88a4b10e6 0x2184531851d0bea 0x219c550883b01a2) (w 0x1a0c2e381b116aa 0x219407b88630fbe 0x170433e86ef1a4a 0x21a452d82c10786)))) (q (q (q (w 0x2164793886f007a 0x8b467a40ed817e 0x21ac4cd89d31676 0x6bc0d88f2510ba) (w 0x219407b88630b8e 0x170433e86ef1a4a 0x21a452d82c10786 0x2fc42c8f27007a)) (q (w 0xfc42328dca8287 0x152c2a6858d129a 0x2174435837f0286 0x29b42b4835701a2) (w 0x219407b88630fbe 0x170433e86ef1a4a 0x21a452d82c10786 0x2164793886f007a))) (q (q (w 0xf607683f5017e 0x31da05fc0e316bd 0x372201ec85b007a 0x10fc58e40d1890a) (w 0x3de5358a0a81db 0xf20a1c1a51371 0xd3401e415f9416 0xb0622489f08367)) (q (w 0x2d2c09b80f30b91 0x20e440a896d19fa 0xd361e48f0085cf 0x17d42f088df1226) (w 0x1eaa1f8c8390b7e 0x356454180f30376 0xb7c14c82c9059a 0x16408483f10346))))))) (q (q (q (q (q (q (w 0x2f4a1f8c191061a 0x20e45058f0b12ea 0x22c3eb4445861a 0x51226bc5eb130e) (w 0x1fec050858b0b0e 0x8341f885d30fae 0x16441c8f0b04f6 0xbc4894145898e)) (q (w 0xc34278814509ae 0x16441c8f0b042e 0x164278802e89eb 0xb5c4a882f489f3) (w 0x14061538b4b0b96 0xc3441c84f9111a 0x223227cc0591226 0x1640c883f105ce))) (q (q (w 0xc3441c850085cf 0x3c0444643f180b2 0x13e446f83c907e2 0xdf21f8c0591226) (w 0x162c68244f9861a 0x48c02d8c5701ee 0x1fec050883302b2 0xb4c41c80d5028a)) (q (w 0x13e43eb8a830ad2 0x16472884f107ea 0x35fc273414586ae 0x5642c585890a8a) (w 0x1bc05080f7015e 0x1f5c0a28b170ff6 0xd141a585691072 0x39441ab84f91506)))) (q (q (q (w 0xe6c2d140af80b2 0xa844b58ca91ac2 0xb7467f83cb0d0a 0x36f459f8a3f05c2) (w 0x4241738909015e 0x15ac0e980591196 0xb1c27a40af8ada 0x26541be81f30c62)) (q (w 0xc3413d8367037a 0x33dc07e41458bd6 0x20c036806700d2 0x311c2f58145088a) (w 0x237c01785231226 0x1fec3838923015e 0x19e186805909e2 0x1b60e181bd0889))) (q (q (w 0x2be15385cb0f69 0x1f5c5a780671a65 0x2bc44681091416 0x2c5a0a2c0591072) (w 0x135c06f88df00f2 0x30140f480571ac2 0xc340e988cb09fe 0x91c03381090b72)) (q (w 0x2bc4468145042e 0x19e02c883900da 0x244c036c3711ae9 0xfc402c81090346) (w 0x6fc22240af80ce 0xfc4057888d0372 0x105a033c05900ce 0x31342918bef1c2a))))) (q (q (q (q (w 0x215c0cb870d11be 0x1ac0d1813702e2 0xa9c58c87ab00ba 0xc0441c8a0b12ea) (w 0x8c45b287fa815f 0x2c6409b80af033e 0xc0441c8a0b054e 0x1fec72f8b00815f)) (q (w 0x2c640578137911a 0xa9c18088391416 0x161c27640af911a 0x3d4166804709d6) (w 0x22341538301026e 0xa9c41c89a50d1e 0x148c3db4137911a 0x215c03d88df028b))) (q (q (w 0x1f5a0dec3010f56 0x2c7c03781bd1912 0x9940e2885702e2 0x3cc5e941bd84b6) (w 0xb1c0de82cc858f 0x4dc18082a7038a 0x2be44680af041a 0x23f42918dab11bd)) (q (w 0xd8209bc0d50a2e 0x1fec04f84ad1572 0x36ac03788df0fae 0x237a0dec839162e) (w 0xb9e095807b0d8a 0x5c43c88bf711bd 0x20e41b38a0b0592 0x244c0de87fb11fa)))) (q (q (q (w 0x6f447e84c3199e 0x4de06a82c7026e 0x20e450d83610ff5 0x3fc17388fc86cf) (w 0x3541638137037a 0x4de42b80af06ce 0x1fec47e8577148d 0xd5c16e80ff0212)) (q (w 0x2bc09b86910532 0xffc2ba8c30826f 0x13ac2ad83910032 0x1ec28b8eb709d2) (w 0x1a74348896911be 0x2a0c1e18b48837b 0xe4465588df13da 0x161c16384eb1282))) (q (q (w 0x1fea1b3c55b0032 0x214424787d7047e 0x148c1c88a8311be 0xd9c65384ed195a) (w 0xedc2764367858e 0x244c16383670ac2 0x42416f81a30356 0x1eac14c81bd11fa)) (q (w 0x1a4434d869d0556 0x55c3fd41bd858e 0x48c08484fb0ad2 0x12cc2618d7f11fa) (w 0x161c275436785a6 0xd1400a804706ce 0xb1c0de82cd0596 0x10e2ef804286cf)))))) (q (q (q (q (q (w 0x1f5c3fd858901ed 0x1eac0a280911072 0x4dc0de82cb06ce 0xd9e1638857015e) (w 0x1f5c3fd8b251c5d 0x2446f9839b9072 0x1eac263814509da 0x2a0c16683450586)) (q (w 0x215c05781bd0596 0xe6a048c367058e 0xb3404888b51612 0x6f41658a83068a) (w 0x2461638857015e 0x51629f843b003d 0x1fec053857702b5 0x2a0c06a82e701fe))) (q (q (w 0x2fdc0b882c9059a 0x1a9c48986c511be 0x4dc05788570d22 0x2f0c67440a78122) (w 0x130c0488517014e 0x2e2c12180b6814f 0x12b420b87fb013e 0x97209bc06f0fae)) (q (w 0x27c25680810552 0x3543fd87d718ca 0x10c1f18137162e 0x20e4291802f1226) (w 0x24400980a711fa 0xd64191402f815e 0x1884021c6bf0542 0x1c4423b8137850e)))) (q (q (q (w 0x4f40a481471246 0x36ac38380d701be 0xbc46f88cb123a 0x23f4048804b10ae) (w 0x1882017c0af014e 0x6a406f87110976 0x36ac0f484fb15c6 0x24744918477180a)) (q (w 0x2d72048c1091196 0x188438880a7848a 0x37c09e81470086 0x15b42b58dab01ae) (w 0x247438380911246 0x23f442b80af1196 0x56402d89cc8123 0x384c0518db9016e))) (q (q (w 0x19c20acc5610b02 0x16343f385691a9e 0x1d0c1bd837502b2 0x24446f8523095a) (w 0x1fec01782d30fae 0x24605788fd0212 0x19406882c712e5 0x5641ba815a82b3)) (q (w 0x145c523850d0d4e 0xb1c5ec41598aee 0x56408981190f56 0x1f5c138842e82b3) (w 0x1ec53a89131b4e 0x156c01d8041180e 0x329c52b8ce311be 0x4643d582c712d2))))) (q (q (q (q (w 0x6f628b84c30226 0xf0c48981ab15d5 0x6f4523850d0d4e 0x145c2bb81591212) (w 0x2bc42b87fb0122 0x238a048ce65005e 0x2fa2057c059000a 0x1bbc239897112d6)) (q (w 0x31e469041599252 0x21c76d41bd925e 0x147453d8417184a 0x90e35383df095a) (w 0x3aac157811505fd 0x9162f086a91b16 0x9760e082e91a35 0x20da143cbbb0835))) (q (q (w 0x329c3d042e78ac2 0x131474d43239d06 0x23ba1b3c4e909de 0x1fda1cdc8fd17e6) (w 0x4940ef43b786ca 0x4040828bb912de 0x6ac4e08e0106b2 0xa6c4e8892287e3)) (q (w 0x6bc4df8258885f 0x10ee1ad82510c9a 0x23aa12ccb5904b1 0x10ba222c0591b06) (w 0x247c27f442f8dfe 0x13b600288ea89af 0x13d628e852311f2 0x152c36689db09dd)))) (q (q (q (w 0x9562b0825489f3 0xb3c64c80391605 0x126435b86d3066a 0x13142778be50a96) (w 0xec4173869d0966 0x111449180f51282 0x29ba280c00511d6 0x20ac34286831a7a)) (q (w 0x5c43118e290b4e 0xcd41a182cf13a6 0x2f9423286b70da6 0x156c2b08391120a) (w 0x3a0c60e8cb70a96 0x140431880f30556 0x1114002892311d6 0x236c217803d122a))) (q (q (w 0x1fda280c7051242 0x156c5f285130226 0x14fe2658e830ce2 0x1d3c62287a70c4d) (w 0xb04343843b186e 0x8b419d84dd09b2 0x155c35b8a05152e 0x1fdc686890f01c6)) (q (w 0x245405d853f11d6 0x2ee37f89231186 0x83c487843b186d 0x136434384b30972) (w 0x281454b822d0676 0x9c16988c3122a 0x248c2ab80e30c62 0x18c44b486ff11d6))))))))) (q (q (q (q (q (q (q (q (w 0xf428088f90176 0x1fda05dc8db085e 0xebc20b420f8f22 0x56c311805b120a) (w 0x1bbc6a083571a42 0x1b4c4e9863f0686 0x15e4054854b091a 0x34c423283dd198e)) (q (w 0x23ac461891517ca 0x248c3fb86b7000a 0x12b43e94501888a 0x23ac33885010e86) (w 0x163229fc7f7000a 0x34c428085690ac2 0x14fc25984c509f6 0x23e4084800511d6))) (q (q (w 0x248446d80bb041e 0xf7420a40bb8e0a 0x248427a80ba841f 0x18c205dc8db0e0a) (w 0x111449143dd855e 0xa9c6ac84ec89eb 0x55c244815289db 0x1c2c2268c4a8913)) (q (w 0x266c6ff899d02f6 0x3841a08dc7117a 0xb5c56e4501807a 0x2c6450d85fd1416) (w 0xc0415380f50586 0x107c1e18ac50a02 0x334256808719ce 0x74c37f89231186)))) (q (q (q (w 0x23ac29183b1004e 0xf229fc921000a 0x14fc3e945458602 0xa7c0bc85008a7f) (w 0x248c46189d11b8e 0xa7c0f24501807a 0x140637f850083cb 0x282c2b98a8f0275)) (q (w 0x18c0e2815b02a6 0x1fdc1b2811705ea 0xc040e980cd0b32 0x17420b413b8c62) (w 0x1a420b415380d6 0x7160a982f500b6 0xd4c5f783af1a62 0x1edc318813b120a))) (q (q (w 0x148c0e980cd0602 0x14fc280800511d6 0x241209dc9211112 0xd5c3ec8cb31d66) (w 0x2c7448789290ac2 0x255c72085690786 0xabc08a8d7914f6 0x1aac28e8923019a)) (q (w 0x5ec6e345018986 0xf449189050a7f 0x19c45f2457392d2 0x1404318857317de) (w 0x1bfc2618bab17e2 0x1fda280c6ab0a3a 0x1a1c4e845739686 0x15cc4b3803c8b0f))))) (q (q (q (q (w 0x140447586ff1246 0x47408a86308a03 0x162e73084d88ae7 0x222409d850111f1) (w 0x35e45ea82f88277 0x23341f08631055e 0x248c28e86ab0ae6 0xdf2280c3070dfe)) (q (w 0x3144b684e91ab6 0x4be26380cd025e 0x4bc2448e9302ad 0x1fdc26386710a46) (w 0x248c17a81bf0c62 0xedc00288eb060e 0x4be37f850111f2 0x1fdc08b81110c61))) (q (q (w 0x1f4a097c853025e 0x331c73b83f31022 0x1adc369854b17ea 0xf429183b10682) (w 0x23e400284ed11d6 0xc1c37f89230236 0x25c21dbc0890026 0x1a1c14e8a21121a)) (q (w 0xae463485510ab2 0x241435b85911336 0xf46fd80e10682 0x245400284ed11d6) (w 0x39ac37f89231186 0x7044878365060e 0x1a52244c3b718c6 0x1474355857717ba)))) (q (q (q (w 0xc1c1db848911f2 0x4ec429812f0fee 0x236c05d88891242 0xd044ce40bb8e0a) (w 0x4ee07489e8825f 0xbd21dbc7070175 0x2afa244c05d00b6 0x1052276c1cb18b6)) (q (w 0x47408a8e670716 0x29ec7208b1c8a03 0x16fe355851d022a 0x57212ac52304a9) (w 0x8ac15e415d8236 0xba2e4c33f133a 0xbe47e839b00ce 0x23ca033c0370869))) (q (q (w 0x43c09545cb9592 0x2be05788f08c43 0x39cc2d883b50c79 0x31b2331c5dd0b2a) (w 0xebc74082c50d86 0x17742ca86a11cfa 0x196c49b46c39562 0x58a362c63d041a)) (q (w 0x18f41de85b10336 0x7241f6842d135a 0x24dc2e885cf041a 0x104c45c41c98b2a) (w 0x104e2ee85951c5a 0x19d47348b33081d 0x16542ee8bed0616 0xeec22e8c6c881f)))))) (q (q (q (q (q (w 0x17742ca8e9f1366 0xae406c8d6c88bb 0x28f422e86308ceb 0x166a36bc5950d42) (w 0x18f40b140118022 0x349c78380108b37 0x165418581c11a76 0x132c40646f58bba)) (q (w 0x16540b58bc5055e 0x103c69d470d8bba 0x10b40098bd6881f 0x39cc4d6823d033a) (w 0x17742ca86a118da 0x1ed64b388948e8f 0x67465f8947007a 0x1c6368e73047a))) (q (q (w 0x8342cd47b78e0a 0xf9400c84571526 0x2ac417282eb14e2 0x1c2ee85950d42) (w 0x147c55889fb0ae6 0x165435085730772 0x62172c7b70bba 0x1bdc36343b98772)) (q (w 0x116434f81630422 0xee431883bd0996 0x2ac41718e41179e 0xb943db800702d6) (w 0x173c1f285d11992 0x147c2ca85dd0d42 0x8345498b2c8f7b 0x16542d881630e1a)))) (q (q (q (w 0x2a4a386c0070bba 0x1bdc2cd8aaf041a 0x147c683870d08b2 0x1a843db82e50f7a) (w 0x338400385dd0b2a 0x391c05a84ec85cb 0x1a7c267801509db 0xb8c21b848b0dae)) (q (w 0x196c615840d18ea 0x84411b8a9301de 0x1bdc3c1859b041a 0x177455885950d42) (w 0x13b2386c459000e 0x31d4216848b0dae 0x3bc32d8c2b081a 0x11c10682111526))) (q (q (w 0x3a342d881631976 0x17742ca86f70e1a 0x107c3a3440d800e 0x17742ca89ad08aa) (w 0x31b411e819d0072 0x34a22ace73000e 0x1334406854701f6 0xecc1ed838b0046)) (q (w 0x34e06683af0756 0x1b5c26780151c8d 0x166c10886c70d3e 0x34c1f6842d086e) (w 0x173c0e582eb05c6 0x1bdc22a840d0ba2 0x17742ca86a11562 0x259c3e340d3800e))))) (q (q (q (q (w 0xec2d882370166 0x308c2cd80fb808e 0x10b423c8485077a 0x14942948b0f0e8e) (w 0x72c2e78007007a 0x165435085dd0ba2 0x120c58742e381a6 0x166c07d8e46881b)) (q (w 0x2abc216847d0916 0xf42ee85950d42 0x149400387471846 0x11642cd40fb8a52) (w 0x3ec549820d02c6 0x17742ca85290e8e 0x251c06982e3000e 0x225a069cce105ca))) (q (q (w 0x1c17280d3024e 0x34e3808ce10e0a 0x1bd412e8dad0f61 0x34c1858d9b081e) (w 0x34e2ca85dd19c2 0x4207dc30b153d 0xbd434d88c10a06 0x70418586a105ee)) (q (w 0x5ba008c5e904de 0x230434c892d090e 0x3ec008826b1526 0x297c44b41638bd2) (w 0x98c292889502df 0x9bc0e080cd0d42 0x58e0b1825d8bd2 0x2fe211dc23b0169)))) (q (q (q (w 0x8ec10f81a1064a 0x16c0478eab0186 0x58c6be81f303f2 0x122c61581c1019a) (w 0x230434d8ccd125a 0x3ec008826b1526 0x4618585e901a6 0x17a4137850304b9)) (q (w 0x2fac11d8034811f 0x704185808f03e6 0xfb42428479085a 0x3ec2f4826f0a06) (w 0x444c18d6500d2 0x33842f4830b0382 0x217c06a84f88023 0x342201ac17b14fa))) (q (q (w 0x15d453a850d0d32 0x464667408f87ca 0x224c647889481f7 0x2a7c06987051132) (w 0x11020b1cce1060a 0x32fc689812115de 0xdbc5848a490026 0x280c1658c65116a)) (q (w 0xc142e982a70d92 0x2b32090c5250e0a 0x48407a807d08c2 0x58c29285d30e0a) (w 0xa9c00880d30d42 0x4866708305153e 0x22620b1c705107d 0x58c3828341162a))))))) (q (q (q (q (q (q (w 0x48401e801101a6 0x34e4b388e28023 0x251a090c967108d 0x1c1445040118022) (w 0x5960bd81648477 0x5960b2854b146d 0x2b72008c0110475 0x984484425d86c6)) (q (w 0x98e1b28e0e84c3 0x42135c69912ad 0x49c46840118e02 0x14044ab412791be) (w 0xb2e07f829484df 0x17420e86731855 0xb4c538842504ce 0xb3a133c5950022))) (q (q (w 0xb7a171c2ab01e6 0x29d460441d583aa 0x185c59c42e58ab6 0x130c28d84e6864b) (w 0x16544d7841286df 0xf2c27f440f8bd2 0xcc46ea410d821a 0x271426982b48827)) (q (w 0x357215ac617064a 0x149c361442d9a46 0x11065618ae0886f 0xb4c290826b08f5) (w 0x17407e426b8022 0x179c1338ea888ab 0x179c63086b284cf 0x391460d44618d42)))) (q (q (q (w 0x441e18c98890f 0x12645ab44cd896a 0x27e444c44ed894a 0x225445084cd04ce) (w 0xe6c35b846110ee 0x1a842f386b3061e 0xf02230c03d0dee 0x1182133c5e704ce)) (q (w 0x9b405a43c18e02 0x2d2230cd150cb6 0x3f421981e704ca 0x116c02d808d08c2) (w 0x121c641841d04ce 0x1c044e5808f0b0a 0xf7c13586990a16 0x4416983c108f6))) (q (q (w 0x1a842f386b310ee 0x2dbc44c408d807a 0x2be42c783911142 0xf8c00f8aaf0ab6) (w 0x251c33880cd086e 0xc3c04687010dee 0xf42f386a10d66 0x3a0c2ad8022816b)) (q (w 0x19c438080b50c62 0x2d601e808d1282 0x3f424680a50399 0x22845c0889883cf) (w 0xc3c3188e830a96 0x10dc4a386a10d66 0x179c38080cd0dee 0x9ae73d87e284cf))))) (q (q (q (q (w 0x17407e83c185a6 0xf6c20e826700b6 0xc3c4a080b50932 0x442f386a10d66) (w 0xe3205ac03d011a 0x1a84220840b01ea 0x3f626386990bce 0x129424c8d311ddd)) (q (w 0x15841ed801884cf 0x110407e838d084a 0x1a6426284c704ce 0x1a8438080cd016a) (w 0xf443b801105a6 0x3b02046c08d0bce 0x1a7463240b58032 0xb1473940fd9802))) (q (q (w 0xb14331440b89de 0x3bc262820d09d2 0x1e7c1f4806b179e 0x1c040668e830b2a) (w 0x177437b8ab10816 0x33c423e858c80d7 0x1e7c0358aaf1d52 0x3a0c35085950bba)) (q (w 0x1152035c701019a 0x15e473a84611b42 0x3343f187bf0f0a 0xc3c38086af0b1a) (w 0x139a077c03d011a 0x15e400f869908b6 0x16343a186af19e2 0x1ec1ff83c30fc6)))) (q (q (q (w 0xc3c380883f1126 0x23407786a110ee 0x36ac44b40ef807a 0x102e41f82c59126) (w 0x10961b784ef01aa 0xc3c00880ef0722 0x3be01e808d10ee 0x4c077863b0849)) (q (w 0x21dc187806b0022 0x732077c03d011a 0x11f4212c5d91492 0x21dc16986a108f2) (w 0x10ce008803d061e 0x10cc3f183d70f7d 0x13bc17382cf016a 0x2fd434e8699098a))) (q (q (w 0x3bc3188b5301ea 0xc3c37b87011d06 0x2fd417940ef807a 0x102a173cb5301ea) (w 0x3ec3f142f38986 0x3f406a82f3058a 0x20fc00888770e0a 0x3bc38282e70c62)) (q (w 0x21dc741870100d6 0x1efa035c08d007a 0x2cc3df40ef9bfa 0x1abc5848a191722) (w 0x1a7434c8b19059e 0x1a8424280ef09d6 0x18c400c887705a6 0x2ce00887010ba6)))))) (q (q (q (q (q (w 0x1a6458c86af0799 0x130c17240ef8d3a 0x24dc68483c081f7 0x13846328ebb0d5e) (w 0xb4c350869d0d32 0x7c1f480130022 0x1efa07ec55b0ac2 0x122c1e0805b18a2)) (q (w 0x156c2b0801f0b12 0x123405487e2858b 0xfa407e8c01058a 0x15842ad8013003e) (w 0x4443b85810b12 0x1abc76685aa8153 0xb4c24281e7014a 0x2e458988770022))) (q (q (w 0x13ac01d80410f7e 0x1062e9863101ea 0xb4c350842501dd 0x1f8a052c6990022) (w 0x12140598a4906da 0x48c1e08041014a 0x18c407a801901f6 0x4416985d30152)) (q (w 0x15842ad870110ee 0x1062b185810b12 0x24dc40682171841 0x1a84318800f0556) (w 0x17742ca801105a6 0xfa4684826a814b 0x2f3c53a80a503da 0x177422e89ad09be)))) (q (q (q (w 0xb4c35080410b2a 0x156c38088770022 0x272020c5630ac2 0x27605b80b1046a) (w 0x102052c01f10f1 0xf4046806b0e0a 0x227469f89e28083 0xffc1e283cb0e22)) (q (w 0x36ac1cb80e701b6 0x12d403d82d3019e 0x8c052406b9132 0x38c4e28946814b) (w 0x224c2ee88991142 0x2a6020808d112a 0x16540e48e971c8d 0x2de02088948167))) (q (q (w 0x133c73982bf1019 0xffc00d809b0722 0x2cc1e1800f0862 0x1ac2ca8c290392) (w 0x1a84359801105a6 0x20fc03d86f70736 0x21dc04680410152 0x224c44b80b7007a)) (q (w 0xee4739400f811a 0x26c49b406b8336 0xaac265880d133e 0x390403586311b02) (w 0x44169808f019a 0x165467986a110ee 0x1b1c10b89368167 0xaac218880d0136))))) (q (q (q (q (w 0x30a42ca86311c8e 0x26e350801105a6 0x1ac2d884310d89 0x2cc283809b0336) (w 0x1654614808f19e6 0x21dc00882d30d42 0x2254647889880d7 0x2340358893128e)) (q (w 0x3c01e80a90082 0x1af44a6400f8dee 0x1c04382800e8083 0x1ae12f8894801f) (w 0x1f8a046c6b1001d 0x120c032892d02b6 0x30a40e4840d00d2 0x23437b8583081e))) (q (q (w 0x4416986a10e02 0x14a42ee800f007a 0x196007851f001e 0x278a046c51f001d) (w 0xf1425a8c590666 0x20fc03d83ff0796 0x227444989dd02de 0x14a400882d3019e)) (q (w 0x22644a38897001e 0x19644a808d00ca 0x192046c51f112d 0x3e382800f0a4a) (w 0x210a032c01f0169 0x159c052408f8c8e 0x3141c4409b8abe 0x2a62738ca70a92)))) (q (q (q (w 0x251c0078e890021 0x4625280a4801f 0x1d22059c3410da1 0x1c0411d40b79176) (w 0x3ee188803c81df 0x3f63f7857711e1 0x48e26581130a1d 0x228405986171131)) (q (w 0x5be26382668167 0xebc5f78c8b083e 0x44c08c87a08393 0x157c2a184e883cf) (w 0x12fc38842178d82 0x2f3c27342358d12 0xb22135c13304bf 0xf215fc1970696))) (q (q (w 0x6c467a42c59632 0x1442441af835e 0x8bc0e58e6c85cb 0x212a0e5c6a907c6) (w 0x371c4cc81711cfa 0x21046378b67007a 0x1aa43838853109e 0xf6c689422f86ca)) (q (w 0x212c0038e7d02ce 0x214c42788411332 0x8bc29186c90e0e 0x322c0b7858c82cf) (w 0xa5a0b7cbef0a46 0x19641e1823115e6 0x91c5ca8b65168a 0xc741a0835d007a)))))))) (q (q (q (q (q (w 0x152c09986d3066a 0x1d744cc884b02de 0x15b42b586130eb2 0x29b468786410ad2) (w 0x21043ee8167109a 0x1c1c42987ff109e 0x212a0b3c2d30d6e 0x4cc3ec822f9332)) (q (w 0x212426186ab1756 0x214c427884102ce 0x210411741678e0e 0x144a117c853109e) (w 0x25cc1358c1d1d7a 0x1e5c1178bef075e 0x8be26185230e0e 0x8bc4b48e890079))) (q (q (w 0x2132117c167107a 0x1f7214bc8531a1e 0x185c09742e78f22 0x8be173822e85e7) (w 0x19045368efd1e01 0xd6c4aa42e78212 0x258c79286130ada 0xc3e35b8d4112b2)) (q (w 0x1ddc1ea8efb147d 0x191c1b881b50e82 0x1adc173830f0c92 0x1bac51f43118212) (w 0xdc400080571236 0x2124173830f0622 0x1adc0b3883d045e 0x214c1fa884f1082)))) (q (q (q (w 0x33ea0b3c89f0e0e 0xf7c35587070ffe 0xc464e58486845f 0x1442199c3df0a3a) (w 0x1c1c19985730a3a 0xf7c11786990d56 0x1a0c2cf8a1c845f 0x19aa199c0e90d0a)) (q (w 0x211a1dcc6491712 0x145b143c185ca 0xaae155803c879b 0x2ab429d83391e61) (w 0x10aa1eac6b70662 0xcbc324856b0c26 0xf540c282b70e9a 0x40c6e087170e6a))) (q (q (w 0xf5635b8331020e 0x13dc1ff80331b8d 0x35421ebc079065e 0xd7449484f706fe) (w 0x3a62105c20b0ebe 0x82c19c8a9b053a 0x11dc19883d507ae 0x41c08181090d6e)) (q (w 0x68c544884c820f 0x82e18082f515be 0xd9410581070079 0x3fc084883d0fba) (w 0x3762083c84f1082 0xc061bf84ff158a 0xf563248b850cd5 0xce414e8b750ce9))))) (q (q (q (q (w 0x27421ebc6b70662 0xf5c3a48711053e 0xcc418083fb07aa 0x11dc66580730d6e) (w 0x247402c88e687d3 0x1b60d5806c8817 0x5f623f817d1a2d 0x2aaa206c6ff1e05)) (q (w 0x19244aa422b8456 0x12ec42189d30ab2 0x192423b88e71156 0x124c201440f978e) (w 0x65401e44258582 0x6260c4803c832b 0xf2164c2c90079 0xc1401e42cd859a))) (q (q (w 0xd161a2803c860b 0xf21a5c34b0079 0xb4401e42cf859e 0x3ce079803c85a3) (w 0xf207ac0f50079 0x63c01e430d861a 0xc0e181803c831f 0xf2153c2a70079)) (q (w 0x64401e42a98552 0x65e0cb803c8323 0xc620cdc19b0079 0xac40ce43198562) (w 0x68615881a0833b 0xf21a8c3510079 0x287c01e443393ee 0x11564e4803c886f)))) (q (w 0xf222dcabd0079 0x26c401e42398472 0x118656c803c88bb 0xf223ccad50079) (w 0x200401e447b958e 0x8ff 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,8120885333),(3,127008962437301),(4,10847144930335655264275),(5,549493036716564530),(7,2040039),(8,1080983771363786953),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,80274013601924),(20,26391030702085),(23,76170222711481080994562169),(26,534854476883351220476549963817),(30,1474612),(31,98967322140813),(32,37178380090782722382463042),(33,32989308706842),(34,1139547059529613432),(38,170159296342062643736652451794299115651116),(44,139102516093015),(50,981900731069595794),(51,7637681711578803675270),(53,139102583947456),(54,463918594066292758),(58,328789163828887559),(62,80273342496881),(70,136903761854550),(71,309519166071417308204323258414),(72,9298118385985264091260),(77,1139542661952872654),(78,7674764348711280640132),(82,131956026753228),(83,391853303446970375),(84,41542878107970445643222130849226072198),(85,3910970979345934680104),(86,52232104517700),(87,1139536064412590180),(89,8855464081657131122741),(90,8043730788922128744582),(91,2150098843603716500110998375833621),(93,131954348261448),(95,14831755346),(99,609134811717862121814629720211),(101,8191210140077550362766),(102,1966243),(103,1491011),(104,126457260597391),(105,1026937271662444597),(110,50583239565331),(117,55528894382085),(118,8043748803320638677191),(119,2039920),(121,117107988783156),(122,117107988668468),(123,515041393987199100681593168008),(125,136901614182452),(126,125359291662422),(131,477895634660775573555335462935),(133,69218419633349396719222920),(134,423386198628032519),(144,954855488368320552),(145,9076798002144061153427),(147,8523359642337313521736),(150,37936372719621),(151,8389492789),(152,986375739636080784),(153,995412629463040040),(155,4415701374553048787468372515621939860644110362),(156,8523364137141049639047),(157,50583239565348),(161,247725470450524196),(162,9076770979996205940871),(165,32989308690452),(168,8412201745201760739369),(169,7969930299079092658311),(172,170161456398450072011575910210939197538348),(174,549710364585107080298173374623),(175,869298643609600052),(176,222108194734179),(177,16711483432),(178,65289853135170858488602665),(179,959377234501894184),(180,9297915684964470005800),(181,8560329705974398378119),(182,990910129011679377),(183,8449608705836825780386),(187,1248992834102947482976666025335576338830311465),(190,84566779023346740543614063084606581298786372075798534),(193,10773132750418941878293),(194,10773348923201055662084),(195,20771459326488736342944161313342373929),(196,95119098552372),(199,92919806599220),(200,125905424130100),(202,95118829854772),(203,125905692565556),(204,2535578531065519573113300941553705),(205,125905155432500),(206,774711505958502453),(207,1026915284316102788),(208,1026915284114505781),(215,2150190459327278751542655389589525),(217,139101174472756),(218,10847144907794660253702),(219,10847144912193109417990),(222,2292174756914044807241926277783596),(226,534852968530378167097664921735),(227,69217939977471082215030897),(228,574473397349129672136638873736),(229,71939609568160480696197255),(230,819750800968704134),(231,1035923583082487942),(232,1035927981531652233),(234,2029367055030205849622),(236,68727664902229),(242,549493036447866899),(243,968379483672469636),(244,51682885427219),(246,9076870068535266394247),(255,309518259192499585904208871490),(257,76171182117838041390915780),(260,7181353014),(261,32071479509276553721753248729003532328),(263,70125667467950870096281735),(265,8892375597402300137668),(266,21441953300487),(267,5131999341297973902823682334802054),(268,262474118076930293647676858374),(269,68725181480980),(270,262463237818372264576912883718),(271,102266259734690),(277,508963385963290661),(279,574474001627504473723395964968),(281,105016045478050),(282,982961267046061886760135213060),(284,76169411045734638318420020),(285,16712073328),(287,62871669760841434258464913),(288,70126147164347284642439316),(289,571995401465839581907222020241),(290,4685803659968301963383698298781828),(296,30239925592079),(298,117111747322004),(300,4058562949632722518030),(302,8523265057949247488175),(303,69219120722233432773116110),(304,76170738909512337499529257),(305,7121271975399778410631),(307,8043730790571194990738),(308,16980574328),(309,567042432419825985219523313704),(311,38552297649236088332736271831444766852),(321,8892267504412428329105),(323,38552297649236088443385209427043041416),(329,463918595274367017),(330,88859811125191751070040070),(331,8855473075662245838888),(338,88255274563518880117227524),(339,12282388532),(340,12550823988),(341,12013690932),(346,37783101282028116576337973),(347,68723436593188),(351,8449478081654275063981),(352,68727664648261),(353,8449568153646822473861),(354,846777896961876020),(355,9298118379386046562428),(356,846777896962129972),(357,88861619117782906542817286),(358,828760198978109492),(359,846774597487591476),(360,846777896022474804),(363,869299743725289634),(369,959370086870974611),(370,963862687354888232),(371,549501283859095607),(372,8855477612801408032937),(374,74357129229051205103542439),(376,8389492821),(377,68727060865077),(378,855785096552431766),(382,9076653868811761819798),(384,20771337584982441173865499847741718532),(385,101717107875892),(386,136901614297140),(390,106115288604724),(391,37783101322572059034271799),(392,70126220906306276448321669),(393,17614339962881087095145292428554551302),(394,1040457422434017319),(395,1108007568553976006),(396,1116998273120665653),(401,66498890031626629372354694),(402,563012082607030340),(404,15905824853),(405,67103352950408150348537924),(406,4990022472861050915551807011364884),(407,8389378095),(408,563017031214342189),(409,55531981676597),(418,106115557187636),(419,1139516821281816738),(420,1139528367697362984),(421,106115557072948),(422,56630687899703),(423,562997787076517929),(424,139100905906228),(425,8449478085502700003490),(426,103915861745684),(431,609133602681357527047197876383),(432,869299742987010207),(435,66498890031624430953169044),(436,860288145685758111),(438,67102467358087024028598414),(439,1121517267924459716),(440,61028734263334),(443,8523220018653901873302),(447,68724644716614),(448,30225949719762040749342724),(449,14647138180724011745284),(452,887298196832829572),(453,896305396087570564),(454,950348591616016516),(455,1117014217918627960),(458,563005483926495240),(461,138552828133500),(462,1085494519158989001),(463,382851053470777349),(465,11953868503918762827780),(466,11953940561512800755716),(467,11953940565911115702276),(470,70125667467949770584432773),(475,12952928328),(476,62128715857967),(478,954875284611965060),(479,1040435979809628329),(480,963886879765110824),(486,756672915240050728),(488,60480052453383),(489,12027664488512367419398),(490,67077793251375),(491,37783101124387834624802822),(494,1080964527896445060),(499,4868347824397788202099940827185287),(500,20771479608894108311420475352994095108),(502,963883583378350214),(503,125908377215139),(504,3911173650675619242025),(505,1035945575865442438),(514,954878033323925636),(515,544758000333999643855835906182),(516,62127776325680),(517,558512881428783188),(518,16980295801),(519,35227077469308727129123873800675991613),(520,62128782958640),(521,170161456479584663999728471862468642512942),(524,32039928803546089866297350),(530,4612235519709502054408),(531,40135865565191),(532,7181492294),(533,15053020595190753755202),(534,147019596829555599771721415410341086969902),(535,1080970020957642805),(537,846777897297674292),(538,932334193106534532),(539,1121499673590530100),(540,3911124121526622298167),(541,56628540227631),(542,1044962112981942327),(543,119860593524899),(544,609136625549358438073316745351),(546,1139542655241158743),(554,74355727132364972410175540),(555,9335160511064878801074),(557,846777894210412596),(558,1139514621251829812),(559,8154397742013869072526),(560,9076626847213594787892),(565,8389271631),(567,722987208043732522256977526788),(568,4058707082415199346758),(570,7933005284632488460420),(571,62128246087753),(572,8449437545956878884916),(573,1022420481855488052),(575,824251650474549300),(579,8560271153680745021573),(580,855785096552194183),(590,7637857366808550580360),(591,8892402622299001897102),(599,60479448473622),(608,15052948535398095282194),(618,459414994439020584),(619,563001636306935830),(625,7181492262),(630,119860794826944),(634,1080932088410931287),(642,508963389319077961),(646,999917878962077846),(649,118211393167510),(661,14905446623357811671084),(664,118211795673247),(665,88255274414892394825711620),(670,8449626711987857039533),(671,68726255165481),(672,1085494519158989007),(673,340319257460493890709275695937201821098118),(674,106115288719412),(686,139103053660352),(697,1080982120351064196),(703,18279035132505850278052481566780014636),(707,8389287989),(709,20771337580031890126993015319470374932),(713,218259904036963),(715,15436906723),(726,2072683),(733,262470492295739760873408970758),(735,7933018796532291616915),(740,68723033874452),(741,1139537163924217958),(742,34156213165235035145879592),(745,8412688192242479177875),(747,55531042119757),(769,67627347927078),(774,62129319952422),(775,6241574965),(776,56630687752199),(777,563017031214809165),(784,84023517546402781887266822),(787,13429734148748914294828),(788,1842018981268070406),(789,13429788191944442740780),(792,131951194325124),(796,382846104058011670),(797,1026935627428962436),(798,1135039063399170220),(801,55530236723205),(802,508963389318815791),(807,13503521126143398363182),(809,8560320691626237665413),(811,8855513641600037798089),(813,131957436039342),(823,8707894651364148945029),(824,117112082899145),(828,68727060881502),(829,4888650045273899197649841059971253),(841,58830650777673),(842,7932969247590541836447),(861,999917329072046230),(869,8389484629),(874,68726725247036),(876,7932955736241568268447),(877,1787965339506745350),(878,37480722248663321169739820),(879,69823657410009289765150852),(880,2150098843603716459575852614696964),(882,18777597035544664911038528446848352260),(892,990910129817403588),(894,6789226039986243747927),(897,391851654649405462),(901,1751936540138848260),(903,1769950938648330244),(904,1787965337157812228),(905,50583239548948),(906,1751958533056086060),(907,1823994134176776196),(908,3318039),(909,1842008532686258180),(910,33854018585804027250196524),(911,21763099903434936109023236),(912,328801810091524116),(913,626473526762809314453939830934),(914,3318029),(915,3186967),(916,25994340335139282386731012),(917,67625804152854),(918,3350807),(920,3219749),(921,3252517),(923,3350821),(924,3186983),(926,3252519),(927,3285287),(929,986407079945830559),(930,1769972931565568044),(932,1783483730447679532),(933,65894390196802672042836070),(934,1819512527466643500),(935,1842030525603495980),(938,3350833),(939,14352044320389790793794),(940,14499618272979467206722),(941,14794766178158820032578),(944,309513422898871268334912380982),(945,3350847),(946,56631426015279),(948,139102651064468),(949,3252549),(950,3318085),(952,224307217989731),(954,3252551),(955,3318087),(957,14942340130748496445506),(958,14757823148216879308818),(959,14610298737421724516418),(960,216060880781411),(961,138554573168781),(963,16107003984),(967,3318111),(968,118210990170247),(970,7932928714644005372054),(971,756685010740740136),(973,31133455808768452506075145),(974,1135006070466060309),(975,4868352778273971378819967776604294),(976,105562915258500),(978,4132561611055247695909),(981,1134987379439861884),(985,963850593599782998),(986,116561118470197),(988,8523251547150365327510),(992,1135039063399170237),(994,900812294114689044),(1000,6376087637),(1004,1031445275377049801),(1005,563017029738209340),(1018,9076798001593164652694),(1022,1085493418573504648),(1026,8523224525002509770911),(1027,990910679170146449),(1028,120960709157065),(1031,1035908187637710950),(1035,563012081533165641),(1036,7969961830873688367239),(1037,153825244208539188248218461430575914139692),(1038,8892362086054467592393),(1040,62129320009773),(1041,46734143463446),(1042,68726255427661),(1044,307042076661112988414421516332),(1046,279806488918002475056046350402),(1047,309519165997544756919897989124),(1048,56630687965263),(1050,67074370428967),(1057,309519165997544756919495245870),(1064,43985364615209),(1078,14647097636781151133702),(1091,1130504673821900894),(1096,549493036112338963),(1103,106114147385384),(1108,2474706541639984282934696663859250),(1110,2150098844208105591415721020260358),(1112,454893802491289620),(1118,47831507435527),(1119,1010192925890988672556984795202),(1122,32989040254996),(1124,1116972980930379896),(1132,123616465476733269268643844),(1140,68723168157741),(1147,22541464928263),(1153,74356059178275094828253334),(1158,68725315878991),(1163,16980033590),(1165,3763559177234168479748),(1167,8389255239),(1171,508963389050642505),(1172,8389378110),(1173,12214829110),(1176,46733271146546),(1177,46733271162933),(1178,144296340263207871467024375518977994047492),(1180,454903698095767557),(1181,34088551882774),(1182,3763527634444456624148),(1183,7969952822025367224453),(1184,7969952822025367494789),(1185,4026966066),(1186,1031448572636463213),(1187,2039932),(1188,60480052568134),(1189,977386680309416008),(1190,32040039506532928642973762),(1191,1049444274347474984),(1193,1040457422434017446),(1194,2535581006945192283979031268245550),(1196,8389509214),(1197,8389492781),(1198,8523224525002106986646),(1199,68725852823612),(1200,999920078052466833),(1201,8389509182),(1202,508967236401504301),(1203,8389304373),(1204,968391031363379333),(1205,67077793103919),(1207,30240126828564),(1208,262470492037476332793191841836),(1209,1031442526463664276),(1210,959370087072440467),(1211,8892303531561723437192),(1212,9076653869361651695763),(1213,70126220356796744439488534),(1214,62129319952446),(1215,74357461301979076927676551),(1216,10940039323),(1218,4612194980714175078420),(1221,950360688727212182),(1222,6308741171),(1223,13422321705),(1224,118210386124854),(1225,46733808001044),(1227,2211045120614873819911350741155844),(1228,563012082942648386),(1229,8389361724),(1230,8389492796),(1233,4706086068968265568331064403099785),(1234,609124836751527081486377599138),(1235,2271904730338006202848682145497134),(1236,5131922579947303091869184766943368),(1237,283753167957860360),(1242,136353804878016),(1243,22542538678277),(1245,828762948898160788),(1246,9335097462319832735945),(1248,34088551882790),(1249,55529833930793),(1251,454892702778163205),(1253,127008291610825),(1255,454892702644117542),(1256,8389042226),(1257,8389492828),(1258,54431530385428),(1259,8523427210626784854149),(1260,50583239802933),(1262,1026930679088848965),(1263,68725651497020),(1264,43985364631593),(1266,130300517498972),(1267,70126147164337935236415580),(1269,454910296508121096),(1270,40136872591401),(1273,55531511914569),(1274,81919790981188),(1276,563017031214735445),(1278,12818792558),(1279,58337607600906981700640817),(1280,46732935602212),(1282,563009333223923732),(1283,8523296573793340145704),(1284,486444291402006590),(1286,1824004582758588422),(1287,55617265986633109827395657),(1289,382843355278901268),(1290,6174711890),(1291,1117015316825890936),(1294,46732801359908),(1297,16644014200),(1298,16980295766),(1299,869299194035675185),(1300,30240126844950),(1301,9187586561773334503608),(1302,47832446869511),(1303,8560320698775009263749),(1304,14362312790),(1305,563017031214735452),(1306,81923415244853),(1308,563000534983155732),(1309,454903698095939622),(1311,47833453936695),(1312,1040437078246473768),(1313,83016819294246),(1314,999886538451083406),(1315,1108007568553975958),(1316,138551351550127),(1317,990910129481785503),(1318,33539064520726),(1319,1139528366354800724),(1320,990910679707410631),(1321,1044961022799282285),(1322,70125667467947571225600133),(1323,972895731307806868),(1324,2068969203979667413389927084244996),(1326,869298094524063793),(1328,40135395975206),(1331,8389320789),(1332,68725181661204),(1334,67077793439838),(1337,117658348609669),(1338,1040450275608510671),(1339,118211795779732),(1340,1108005919353659590),(1341,972895730301067411),(1343,43985364615173),(1344,8389304402),(1346,1031448570488528965),(1347,8412616123095850827796),(1349,60480052568102),(1350,1121531562515046584),(1351,8412562077158187901096),(1352,46731995824133),(1354,33551491928950896100589612),(1355,8389304380),(1356,8389304379),(1357,68726724984891),(1358,391843405895991315),(1360,495452588557656105),(1361,508963387439767593),(1362,62129320009766),(1363,9224480048822248685746),(1364,7584145475),(1365,62129655570480),(1366,563017031214735420),(1367,74357793388417197140459718),(1369,71938096822548198350643345),(1370,64987400486003394837790852),(1371,7121298999747529744529),(1373,8117526740523471757348),(1376,1080990368634101844),(1377,9076843046387410083975),(1378,5839044627),(1381,986407080079966358),(1383,495452589698654246),(1384,16711860310),(1385,7674750854955969683591),(1387,1112515566226948150),(1389,2515298598550835377058386100469804),(1390,8523251547150365376687),(1391,8523251547150365401238),(1393,6308716599),(1394,990910679707410577),(1395,139098825105495),(1396,8191183131675536384150),(1400,12684599381),(1401,71939277553794800009076881),(1402,56630687899667),(1403,3910993502292410744876),(1405,14228299911),(1406,1139529467276443796),(1407,1024021),(1410,68727060684848),(1411,9298185943824139460677),(1413,33539064520742),(1414,495452590436966473),(1416,37782842991578438863134766),(1419,47832446959624),(1421,32039670540121858879045636),(1422,8043748802220925706402),(1424,382843355748802580),(1425,91820294275113),(1426,869296994543485073),(1427,1787965339640979460),(1428,869298094524989503),(1429,508963389520142377),(1431,495452590638030889),(1432,7584178224),(1434,1116998822943662200),(1435,1031445275242733716),(1437,54432000286740),(1438,50583642480660),(1439,47832917008403),(1440,4161200147),(1441,968380035039142047),(1442,869298094457921700),(1443,139102651064516),(1446,463924642386993193),(1448,1139528917520589001),(1450,62129320009798),(1451,119860593524928),(1452,3691388975),(1453,454910296977907753),(1456,16980426854),(1457,6198664521646495924264),(1458,7121289989799294664863),(1459,9076667383459068944534),(1460,7584178256),(1461,6308945939),(1462,118210386387095),(1464,138553766846531),(1465,16912310332),(1466,68727060865084),(1467,9298185950420471021628),(1468,8389484636),(1469,8389361723),(1470,68727060791341),(1471,139102651064453),(1472,68727060865116),(1473,9150553421901131186296),(1474,8187682863),(1475,463918595878494230),(1478,33853833906678163944341542),(1479,33853834064321745236099138),(1481,8523395679932775022793),(1482,56629546967087),(1483,1139548160517701693),(1484,4899495977),(1485,7181475876),(1486,9298127387684947132540),(1487,97926681115942210632744964),(1488,508962288800735305),(1489,7859209291242790887558),(1490,56631425687559),(1491,9298267022916855414939),(1492,88859811120683203371794438),(1493,1108003719927685321),(1494,54429986775062),(1495,59380540940356),(1496,58035007166108946035343412),(1497,1139516820879220900),(1498,2324537473809313357832),(1499,876638),(1502,1071983720276877513),(1503,990910129817288852),(1504,124801818337316),(1505,138553432137852),(1506,108312969494662),(1507,6308732987),(1508,47832447107091),(1509,55528558764037),(1510,1040449725718405270),(1511,1031444175731146949),(1512,7932969250889076744342),(1517,972895723387936791),(1519,7181475908),(1520,7382483003),(1521,8892262985418564313228),(1523,563017029335531597),(1524,2271899778577775274351287710793772),(1527,125908779966665),(1528,7969961829224622252167),(1529,138546787311701),(1531,463910897484898340),(1533,1040453574143418569),(1534,62129655373872),(1535,999917878961037335),(1536,68916741670855888258367620),(1537,1085497268072390852),(1540,564566552341255224669725327508),(1541,1121517267924459668),(1542,1004420928095387807),(1543,4706086069875033720009534223843460),(1544,2535581007852477043588900915265591),(1545,486444291670548557),(1546,37178380014216030353473580),(1547,20771479616321144268780476713712910342),(1548,609136625549358428175966994566),(1549,8560262142083443769477),(1550,972894630655205523),(1551,9076798003793396162710),(1553,116561655931021),(1556,343045504485529136212718360956898748317864),(1558,463924644064911433),(1561,98531217821736868141146180),(1562,98531513046213137300832328),(1563,17614360195764928077450771906454241284),(1564,56631426162767),(1565,864784046986764425),(1566,954846144130785364),(1567,8389361717),(1568,936845489248256133),(1569,144296506903556983148246651605430898327556),(1575,455617248938149355001932865606),(1576,8154397711225463095432),(1577,1035950524204638342),(1578,486445391383535689),(1582,4990042280206309504225034221305990),(1583,508963389319012425),(1585,7121267464103569645718),(1587,9335178527112722612397),(1588,68726255534125),(1591,6752265023136403062824),(1592,9076770979996407218326),(1593,60480052248614),(1596,62128715882575),(1597,2150168177918503742550628840783876),(1598,563012082741321796),(1599,10810269458237556883522),(1603,58337681405932864185581713),(1605,1031445275242807497),(1606,62127776063527),(1607,68726255427657),(1608,62129789599789),(1609,14610330271413866733609),(1610,52232909922324),(1611,13429788191944442880044),(1612,47834259308599),(1613,5839020087),(1614,5704802357),(1615,696387),(1616,47833655304213),(1617,2271892346101024563818734432043016),(1619,990910679573217413),(1620,279807395833728110513388732462),(1623,508967236468842544),(1624,8389156914),(1625,7932955736241568268438),(1626,74962182511230070920511590),(1627,8449581680389965119635),(1630,7248584771),(1632,9076883578784056991945),(1633,8707908163812835532964),(1634,8191345279397217747012),(1637,5839020054),(1640,120960776274015),(1641,1139548160517439581),(1642,4787215711312213236697871265726632),(1643,136354408882296),(1644,1777731),(1645,8449581680390569533588),(1646,9076770979996205965462),(1647,999917878961823879),(1648,16711598134),(1650,549493036112338997),(1651,65289853509024612403519621),(1652,9076798002144061571207),(1653,999917878961578119),(1654,1080994217999245484),(1660,12080816263),(1664,16106971203),(1665,68723168157716),(1668,609136625549358428175966994583),(1669,67077793480751),(1670,1040450275608092819),(1671,68727060881470),(1672,423386197419933718),(1674,131957436039345),(1676,1040432131384615062),(1677,8523251547150365376678),(1679,170161456337575601869779096912309474443270),(1680,262470492037476332793527459884),(1682,4058747614811174461495),(1683,1040457421293019305),(1684,4612235519709502054470),(1687,558512880086581315),(1690,51682885484599),(1695,119688268305299409180672066),(1696,7382720599),(1697,60477300727830),(1698,70126147164364328548991125),(1699,611612505554079163135789801636),(1700,122603734704231),(1701,103912238358629),(1702,16711745608),(1704,262472003526792244406432153644),(1705,46733271195701),(1706,4612194981816908029993),(1707,119860794368133),(1711,131956831281231),(1712,252559716987521837668862312452),(1713,14905212431228647825414),(1716,8560329707622524969126),(1719,262460819745340580137078677510),(1720,60478978646078),(1721,262470492037476332790507159556),(1722,495452587550883862),(1723,56628540252207),(1724,999917878961954963),(1725,454892702778335252),(1728,4503229787095005882048728666259588),(1729,16979255381),(1730,67077793480783),(1731,12953026672),(1732,16980181064),(1734,1974396),(1735,66498890031625530464845957),(1736,1085494517682479270),(1737,9076870067985173766183),(1738,47832917008437),(1739,2150190453584401461496005454520324),(1741,1071983720276615337),(1742,68726725271643),(1743,1319612968828518444),(1745,68726725238869),(1746,1112492474403037348),(1747,463901001410486280),(1748,40135395975204),(1749,391853303446970388),(1750,8560329705973458854023),(1752,279808000370424893023302664236),(1753,252559717282696764445979361284),(1754,5111761501465225093724939937620132),(1755,32039854998555396720361538),(1756,932349587141869713),(1757,563012082606710825),(1758,508963389520404553),(1759,46732801130504),(1760,1842020080779714564),(1763,8389042212),(1766,454910297112125460),(1767,262463237744594295481530769412),(1769,8191322758108935544991),(1771,990910129817387167),(1773,68725584339012),(1774,563005484866117705),(1776,56630956449865),(1777,277331515939669825596911108140),(1778,46730720731144),(1779,1787969188669833225),(1780,454917444138770437),(1781,463926292795170823),(1782,62128246104143),(1783,46733808074805),(1784,46733808082964),(1786,30240126918697),(1787,999920077985415369),(1788,2150158270771006118243477641109550),(1791,29140078370836),(1793,626467786025566774630070681732),(1794,807160482324201356930176049158),(1796,10773389486384832880644),(1797,869299194305118257),(1799,7010591510957521100935),(1800,8388993063),(1809,252559716987521837668862337028),(1810,1040457421158686884),(1812,56631627382820),(1815,6494042131301458346120),(1816,62129655119919),(1817,1182075619436259730287581555019915068943941636),(1818,8449500604049652498486),(1819,1031427681043259561),(1820,418881500093194260),(1821,508967235126427693),(1824,1108005919353659542),(1825,1135026966891733116),(1828,10847144917140509089798),(1829,238718270792957957),(1830,8523251547150365376681),(1831,51683154124822),(1833,414377896304517125),(1834,6107619350),(1835,3136216737647807332357),(1836,1112516666678870180),(1838,1035927981732978822),(1839,9297983259302731743356),(1840,2535563671855448907461402672087084),(1841,9187586560124268249257),(1842,16912449656),(1843,7932987261437885997188),(1848,262473513614020486333089488900),(1854,1040457422299799716),(1856,8560320698774204096645),(1857,990910679572979859),(1859,74357793388417197140197542),(1860,8389058613),(1861,8855504620655411175605),(1864,508967238280781897),(1866,307042076661112990063823175724),(1870,29140346839060),(1871,70126147164368727669645445),(1872,2072696),(1874,70126147164344535259332741),(1875,727939572700690847966047551493),(1878,539026046698370213314010316848381196312602),(1882,454917443333464069),(1886,98966181159044),(1887,62870636630557474967060520),(1889,14905446627756126617644),(1890,139103723774005),(1891,62871780490838325389942929),(1892,936828446616649777),(1893,463918595274473513),(1895,1044961022799544429),(1896,8523251547150365376647),(1898,508963389050380329),(1899,90716957892709),(1900,508963386433019926),(1902,6241558564),(1903,13503566162689428013134),(1904,1062975420302393508),(1906,62129319927895),(1907,119989577323913041765015622),(1909,1842008535035191302),(1912,1139528367697477686),(1913,16979918888),(1914,508963388580618281),(1915,8560262142083443753095),(1931,2150170653798176453410861072367660),(1932,495452588758982663),(1933,50583239294995),(1937,16040042590),(1938,7382458423),(1940,15052921508301967499268),(1942,109408789782626),(1943,74357129233564145680179283),(1946,968375087236694163),(1952,70126220964835477874401430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696166 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf2241ca8f0079 0x2f4401e448b96ce 0x12965d9803c891b 0xf225fcb450079) (w 0x2d0c01e44cd8ba6 0x137e4a0803c899f 0xf2270cb650079 0x26ec01e44f992d2)) (q (w 0x101e203803c8a03 0xf2281ca0f0079 0x369401e45079746 0xbf617e803c8a43) (w 0xf229dc7230079 0x42c01e454795be 0x157e68c803c8217 0xf22b3c9a90079))) (q (q (w 0x351c01e45799c6e 0x160e1588e028b03 0xf22c2ce810079 0x194c01e43bf877e) (w 0x166e1588ebc8b13 0xf22cfce830079 0x307401e45ab9d16 0x17664ba803c8ba7)) (q (w 0xf201fc2b1007d 0xac43ce435386a6 0x179e337803c8bbb 0xf22f4c79f0079) (w 0x90401e453d8a7a 0x194e1588cd48483 0xf232cc2b119f1 0xb0c01e41c7838e)))) (q (q (q (w 0x1e003803c8587 0xf2331c9a50079 0x1e5401e466f8cf6 0x19d615889a28ce7) (w 0xf2191c3230079 0x3dc01e402f805e 0xb8e171803c81ef 0x303a163c2c70079)) (q (w 0xac4093467b8562 0x246048803c824f 0xf2158c2bf0079 0x264c4e3403d8416) (w 0x3c472420b8742 0x41447b42bf91da 0x160c2ca89d68d43 0x160e71285950bbe))) (q (q (w 0x238437f89670735 0x1ac63438a808d5f 0xe440c8847b0b69 0x137419a88f10c2a) (w 0x155c54b899913a6 0x25322dac8af11ea 0x1bbc49486c188e6 0x16d447c46c38d6e)) (q (w 0x1abc186870701c6 0x16d647086ff0736 0x238437f85570735 0x1b1e25b8a808d8b) (w 0x2ed236bc70711f1 0x1bd654880770066 0x137435084b90e2e 0x212445780e31502))))) (q (q (q (q (w 0x23d41ac874d0b6a 0x1b1436989d3045a 0x238437f839b0d6e 0x1002386c87f06b6) (w 0x562391c46b123e 0x1adc45788f50d8e 0x2c6c37246c7845a 0xa63238029017a)) (q (w 0x325460b812d105d 0x2c2c0d4802909ba 0x191c3638a4d063e 0x1c3437789290cc2) (w 0x274c36b8b810c3a 0x23d435b86c50da6 0x21fc37f839b115e 0xa62da884911c2))) (q (q (w 0x2f60788e570579 0x100218fcc951299 0x104a2dac1e11b26 0x104e35b8da31b0a) (w 0x1eca362c1730579 0x2c8a363c1170222 0xbd4164884904e2 0x207c1a9857906fa)) (q (w 0x2ba40af8545054e 0x19e4545856911e2 0x151c0d188f30c82 0x207c3f6836505ea) (w 0x1abc2a286ff0736 0x155c36a45478052 0x25343b046e5866a 0x138413886690c8e)))) (q (q (q (w 0xb4c45788f514e6 0x368c41285470052 0xe6c35786170dca 0x1b1c4ce88e10dfe) (w 0x1bfc1cd86170fda 0x86a372c0290a8e 0xb1423c833501aa 0x86c36387ec8437)) (q (w 0x15142a386e511e2 0xe6c47086af054e 0xa636b80290dfe 0xa6c16f8df51b9d) (w 0x151e34185c28437 0x86a357c0e51c95 0x5e40b989c106b2 0xc745c28df88437))) (q (q (w 0x26746c286691b3a 0x1adc309895912c6 0x17ac0e08e868dcb 0xafc6c188f28e1b) (w 0x4624c8010857f 0x97e28b84c304bd 0x177c20a83e30bd1 0x336a1f1c5d30b2a)) (q (w 0x17c28385e90d32 0x17e2e98415083e 0x13ac39ac7831dc1 0x23240cd80f50092) (w 0x8fc0af40498ba6 0x1b8403a8716847f 0x187c6cf8e0880eb 0xdc1c547478c2e)))))) (q (q (q (q (q (w 0x131c13384150cb2 0x322c1d781c9166e 0x12ac6fb41c997de 0x1e1629887e284cf) (w 0x1b923cac4c30ce1 0x29e4008479d8c2e 0x244a3cfc51d1b1e 0x1e7c1e183df16aa)) (q (w 0x1eac48483b70e0e 0x2fc435587d907ea 0x1e7e37f851d0986 0x13e409786170fdd) (w 0x1f641fa83b700fa 0x14742618bf10a62 0x1e542df407d8f3e 0x1f63c2807d0042))) (q (q (w 0x1d2e3a5865d0149 0x99a3cfc4ab0b19 0xbcc48747ab8ae2 0x101c10b89130f56) (w 0x130c28e814514f2 0x15c441387d911fe 0x1e443f844079396 0x1a2c27480a90f57)) (q (w 0x272c2b88827080e 0x203a203c4c30a3a 0x13a406187ab8f56 0x126453a83d91b1e) (w 0x1266261851d0a26 0x19c424c84070e95 0x150c01144078986 0x28d4289850d0042)))) (q (q (q (w 0x14743458ca70b36 0x166a24cc7950986 0x12645238543994e 0x1e442b484c30a3a) (w 0x13e42cf80248ce3 0x14743c8816d0ce2 0x14742b4879e8ce3 0x1fbc63e87fa8e97)) (q (w 0x1f8c1fa86ff0176 0x147427383910e96 0x19c420387d90986 0x390407685108ce3) (w 0x14745d58145023e 0x10fc2b8854881db 0x47c1c485131302 0x7a0a2c0ed0d16))) (q (q (w 0xf8428e85131596 0x2ec33c87fa8713 0x33b4371870907ea 0x4d609a8211064e) (w 0x4d42a488090149 0x5141c4850904ce 0x1a2c3518ca709ce 0x1f64261851d01da)) (q (w 0x19c43ca840700fa 0x15c424c8c1e80fb 0x167c06185130046 0x6e3ca851d0036) (w 0x5b43c884f90049 0x3b46538a3481db 0x130c28e801b00fa 0x6e261851d09d2))))) (q (q (q (q (w 0x44c03ec7070fc5 0x15842ad80230a26 0x5c471440ed8036 0x243a09ac39105c6) (w 0x51648988ff1702 0x4d4192842f0165 0x1adc36983350722 0x2232059c7fb0fde)) (q (w 0x2cc440888918fa 0x13ac07681450722 0x29d4061811312e6 0x842df80230a26) (w 0x158c2a584c30a3a 0x2ce00d85610ab6 0x19e20b8ceb00cd 0x3b626183af19b6))) (q (q (w 0x2282033c4e500cd 0x2ebc30b80bb8176 0x3b41fa87ef0ff6 0x130c2758391019a) (w 0xec43188791028a 0x29d4076806709d6 0x2940088b1d0aea 0x152c261851d019a)) (q (w 0x6c2b0855b0ac6 0xec43d540ed8166 0x6c413806709d6 0x29d407684ab0166) (w 0x130c28e83d90aea 0x1fbc59787dc826b 0x47c02d89770fc2 0x144c076881d0166)))) (q (q (q (w 0x2eac355851d07b2 0x202a02dc1350986 0x24fc21a41358e0e 0x19e1ec84c300ce) (w 0x15d402d8791026a 0x147400d80b30956 0x5c012405b81da 0x18408f806715e6)) (q (w 0x6c02d863f093e 0x15d428984ab0166 0x1aac07683d90a3a 0x2d5a012c4c31756) (w 0x158407680250e0e 0x285200dc01b0ab6 0x9632085c10d06 0x13fa02dc7071129))) (q (q (w 0x1bac030cd1112f6 0x10b2033c109087a 0x29342b586eb175a 0x2cc20784fa8167) (w 0x233c4718b770c2e 0x191c03385eb0bc2 0x1b2445588e70c92 0x266447140b38212)) (q (w 0x19c1a788cf0bbe 0x22ac18780b3108e 0x1adc17388e511ce 0x16c47540b391c2) (w 0x1a145a640b38166 0x1bfc52740ed85b6 0x223209ac4f1023f 0x23bc3fd88fd0a62))))))) (q (q (q (q (q (q (w 0x1f8c2988a4e828b 0x51448b86ff112a 0xc965308b6285cf 0xcd472682991285) (w 0x1f5c6de8ab71226 0x19a433584471052 0x13c4183802f1a82 0x2294697832508ee)) (q (w 0xc961738135111a 0x19a43358ded1d29 0x2d8c04889cf1a82 0x4d445288ef1a5e) (w 0x1a6c386409185ce 0x2a2c48986a91c9a 0x19ac6f684471052 0x2441838d410cd2))) (q (q (w 0x34bc32e832511be 0xb9c09a888d114a 0xb9c09a88a51b0e 0x4d66c18bf28123) (w 0xbb4287851d02b9 0xc1c63186950d3a 0x5762bb811b0d56 0x14740f0807b11bd)) (q (w 0xb9e1cd85770a1e 0x1f5c26d83910485 0x7840e7807b11be 0x12cc65985dd00c6) (w 0x57442b82e70d3a 0x46c246857702b6 0x20e43fd888d0d56 0x576268839b114a)))) (q (q (q (w 0xae2121c0910dfe 0xb9e14c8697172e 0x290444d831f0c19 0x157407482e71966) (w 0x124422387bf1b72 0x2284334866b0c2a 0x224c44781351b1a 0x46c35582fd03a6)) (q (w 0x21d4268815d00d6 0x298441f42ed8fc6 0xeb2176c89305da 0x32cc17c81cf03d6) (w 0x13b405a83df0d3a 0x307c286850f071a 0x14743c885131af2 0x15dc355811b05da))) (q (q (w 0x202c3f1887500d6 0x244268815d0486 0xd6c125824f04ae 0xd5c12381fd040e) (w 0x33747208bce80d7 0x2462618517168e 0x145c40586df0fc5 0x2dfc74488a4816b)) (q (w 0x291c5b68875016a 0x15dc3f140b58d4e 0x15842ad8b5682bb 0x7ac05a832283d7) (w 0x145c53a815d19d2 0x2ef205ac6a70986 0x199453042438cae 0x163c18985a300ae))))) (q (q (q (q (w 0x27ac55785d70922 0x22644ee860116b6 0xfd42dc889d111e 0x20fc03d88a1001e) (w 0x194c31987088497 0x1e845ab83911aae 0x132409c80bf09b6 0x145434e84b30996)) (q (w 0xc6431c87bf01fe 0x92c2ca800701d2 0x22540ae86a709e2 0x92e41f800f016a) (w 0x152c2b28c3f1149 0x26604c863708c6 0x157431a82e70d3d 0x2d5c2648967114a))) (q (q (w 0x221c3f1895d0132 0xc6431c80ff063e 0x165400387bf01d2 0xe441c9848f0922) (w 0x27ac1ff89e11132 0x20fc03d824b0786 0x1a9c278889d111e 0x3c45080b5112a)) (q (w 0x345475282448133 0x16542f08d9b05d2 0x197c4fe42458382 0xb9c4c8832d05fe) (w 0x229433f854b0c2a 0xad454384dd0b46 0xb4c35380e90666 0x92e1fa89dd1132)))) (q (q (q (w 0x63c0f882330589 0xc0c08a85731876 0x92c15383bf0abe 0x2640e082450f7e) (w 0x2d444a815d1016 0x159c16240999142 0xefc1818c3b08fe 0x916153880b0382)) (q (w 0x227444789991149 0xddc5d842b59142 0x1f8c4c880d502e2 0x15402b812b03be) (w 0x2d6c4f685d70626 0x54122883f00f6 0x16e4278889d111e 0x277444c82a705a6))) (q (q (w 0x2d444a83f5000e 0x5ac1c640158d92 0x145430086990996 0xad400a85730abe) (w 0x202c00388990f7e 0x3c1fa815d0d4e 0x5604c83e508ca 0x1bc432482751829)) (q (w 0x68c1ab86f314c2 0xc644c582f9063e 0x136c6938449107e 0x1a742598a8709b2) (w 0x13c444e888f0a2a 0x3a400783f50d4e 0x290471a824a848b 0x91407f8639107e)))))) (q (q (q (q (q (w 0x26423283e5002a 0x57405a88950b72 0x143200ac8a105a6 0x224c1ef851d16da) (w 0xb3200ac15d002a 0x6ac07640998d22 0x91614c82cc81db 0x2702125c4c71801)) (q (w 0x84a15ac25304ae 0x1f8a173c5ed075e 0x1214383815582aa 0x166c06280230902) (w 0x396466d8039146a 0x2fbc2f683af0d1e 0xe2a174c7fd0ac2 0x39f466080390046))) (q (q (w 0x552176c3ef0b2a 0xe2c65b80c50186 0x12143838c5307de 0x158417482ed07e6) (w 0x30e17387fd17de 0x22401b867519b5 0x17b43fe80c3075e 0x20c3fe40c38036)) (q (w 0x30c00986590cf6 0x3a7c51a40c38bda 0x139c2778699098e 0x30e2f683af0186) (w 0x31600f849b041d 0x17b41f7838b0425 0x5561d780c30ba6 0x31606284a71ded)))) (q (q (q (w 0x83e2c2869909bd 0x83c1d780c502a9 0x30e5f785ed0186 0x19626384c500c9) (w 0x1b2061c5230185 0x20c085406d8212 0x68c0d58cb4818b 0x222c1e18aa28217)) (q (w 0x244442a8663082e 0x31429e81530102 0xfbc51a88c907c6 0x2fbc0088921075e) (w 0xfca062c0c30a46 0x4c74f8d8f0bbe 0x1a642638a17018a 0x1634403868f0d3a))) (q (q (w 0x148c1d784e709de 0x30c5f780110036 0x3163ea87f91146 0xa3466d803f0e69) (w 0x31040248c510162 0x9a41d78013010e 0x2fbc00885231146 0x3141c780a30186)) (q (w 0x32da009c7f90faa 0x2740408631148a 0xe3c50b80a30026 0x1fe43ea80c50ac2) (w 0x30c2918bef0022 0xa04050845e8027 0xbd201fc15f047e 0x1232024c3530a8a))))) (q (q (q (q (w 0x3cc318409d8ae6 0x2c6061897309f2 0x214a062c3411471 0x1f743838c6f007a) (w 0xa9c2a283530586 0xf60b388450ffe 0x10f42b6895f1a41 0x213442985db00c2)) (q (w 0x20f4084834d1822 0x1adc369844d007a 0x213c0b38845133a 0x212c2688b631082) (w 0x83e383883e82ab 0x84e27383911989 0x2a41c881190655 0x2a6261868b09ce))) (q (q (w 0x85c14d89d110ad 0x2a418b8ce90a0e 0x375c24784a9014a 0x145c26187ff0f8a) (w 0x354099801b108a 0x2a6298883d0aee 0x3fc28683c30425 0x145c26185770152)) (q (w 0x1f74099801b108a 0x130c09984e9041e 0xf9c55a40a98a2e 0xd5c3ee8db90146) (w 0x12842ba87ff052e 0x29dc1dd87bb0427 0x13a42a58b811096 0x83c4298afd10ae)))) (q (q (q (w 0x130c28b80a914ea 0x28c01b8c50842f 0x1eec57284a10426 0x145c53a820f0fba) (w 0x84e10b80a90986 0x215c2b18ae50f75 0x2a628b80a90426 0xdc402680570431)) (q (w 0x20f41a6830f0c92 0xd0430e884b007a 0x266c4298a33045a 0x1c1c42286b713a6) (w 0x152c5bd883f02ce 0x210442787dd100e 0x1eec0548849079a 0x59e0b3883e8427))) (q (q (w 0xdc43758b3f1ac1 0xf441e830f1236 0x3d427383c90c76 0x1e403983e90602) (w 0x210442781070256 0x211423b82130266 0x83c42983d502ce 0x21241e6883f0d6e)) (q (w 0x19406a848f0152 0x41c3e242178426 0x214c06a82170952 0x59c42283cd041e) (w 0x85e41f80a91092 0x13bc228806509d1 0x1961098133042e 0x214c420884f1331)))))))) (q (q (q (q (q (q (q (w 0x2a442483cd041e 0x41c66884fa842f 0x85c425826b0966 0x214c10981330862) (w 0x59c42283cd041e 0x4ce03280a91092 0x29403287430fb9 0x20fc10782130266)) (q (w 0xdc41a1821880cb 0x29341a6830f0c92 0x1c1c42941338212 0x2104427813302cf) (w 0x2a4424883d079a 0x19441f8523108a 0x3484116895a8267 0xdfc51f856b0ada))) (q (q (w 0x20f409983cb021a 0x148c4228841109e 0x2a442483cd00ca 0xf42418c868267) (w 0xd943dd83410a8a 0x21241e687ff0266 0x1f7419a883f0152 0x13ec084835c807b)) (q (w 0x269c45f84bb0ec6 0x41c72789548267 0x21041e689590266 0x4ce1e483c5109e) (w 0x4cc4af895502cd 0x267435b86d3089a 0x213c42083cd007a 0x148c42283c5107e)))) (q (q (q (w 0x4ce054884900ca 0x59c1eb8b7502a9 0x21041e6803d0402 0x2a442483cb107e) (w 0x8060328523108a 0x5541fd80e10255 0x13dc0fe8b7507aa 0x1adc2918845065e)) (q (w 0xf34032883f007a 0x4cc0b380a91092 0x552099c83f0402 0x2dd430f84fd0b0e) (w 0x148c422899d020e 0xf34032883f007a 0x214a083c0a91092 0x4cc0838201841e))) (q (q (w 0x1d341e583d68267 0x187c324810702aa 0x1c1c3bd885316ea 0x24a4377895f0ada) (w 0x2674369844d0266 0x211441f86b7007a 0x21241e680650a46 0xf6420884f0152)) (q (w 0xf4032c16310a9 0x2a602b8d6e807b 0x19e4083cef310ad 0x277a099c83f02ce) (w 0x354c0aac9711cc2 0x1b3459e808e82cf 0x191c2098167178e 0x256440b85c90c92))))) (q (q (q (q (w 0x213c003810701d2 0x213401e88471082 0xbc4366843882cf 0x1bfc42b89590c8e) (w 0xf4423884f107e 0x85e494889e8427 0x55211fc6b7113d 0x205c0aac99d0c3e)) (q (w 0x1bb432386ff10ae 0x84c10b835b047e 0x59c41e8ae3107e 0x21144298841109e) (w 0x1c1c099803d108e 0x34241c44167907e 0x1a9c1ef822f1832 0x177c2ca8349137a))) (q (q (w 0x3c8c5de4213807a 0x21541e0821310ae 0x59c41f803d001e 0x16fa099c133109a) (w 0x10543cb8c190756 0xe7400884870882 0x16543ff89cb0a3a 0x59e1ef86a70bbe)) (q (w 0xdfc3728da30d81 0x21044278ef310ae 0x214c30a84f10266 0xf44238167108a) (w 0x1a9c2ca85cf0786 0x18b417888568427 0xf442386150426 0xffc0378ebe8427)))) (q (q (q (w 0x21140e6825b04ca 0x173c1e185d103da 0x1c0748a12839b 0x5c40238405039a) (w 0x16bc2d883911846 0xf442381670426 0x11e35385950b9e 0x15ba0e6c96710ad)) (q (w 0xf409041ed88da 0xe440b88a128243 0x84e07485af0b62 0x84c30a882d0ccd) (w 0x210442780e9192a 0x214c01e8847108a 0x4cc09088570df6 0x18fc0b3859509e2))) (q (q (w 0xf946144121808e 0x2f12109c6a70a82 0x56c2d785b10226 0x1b941f5826d0c2a) (w 0x213c4298c290cb6 0xd5c35385951082 0x215c31f89630fba 0x20fc383803d0426)) (q (w 0x11c0b381330ad2 0x11e7798121000e 0x211c00386ff0399 0x1372090c83f007a) (w 0x38c0b48557150a 0x215c01e88470336 0xd64213821882d3 0x28a407488e906b6)))))) (q (q (q (q (q (w 0x215c35b81691276 0x44c08c87970dfe 0x16542dc884f0fba 0xf44238167108a) (w 0x20fc07f8121107a 0xf43588846839b 0x1e0400587588427 0xb7402981b50e76)) (q (w 0x25ac239821305b6 0x213c40b86b712c6 0x16e409985991082 0x211402385db10a6) (w 0x20f401e884702ce 0x2b2005c1070242 0x25bc60b89350732 0x23a414d886d118a))) (q (q (w 0x84c07484268427 0x1d242c98ce50972 0x1bfc42b86e511d2 0xf44238841109e) (w 0x9dc5824213907a 0x85e30f84b71086 0x2e9c26581690719 0x12c10b86890532)) (q (w 0xf442385950ffe 0x84c0e6856902ae 0x20fc1ab86e90fba 0x1d4c3538167108a) (w 0x187c3a485930e8a 0x4cc37588410dca 0x11c2ed885310ae 0x2c1ac835b109e)))) (q (q (q (w 0x16e42cc8121107a 0x2b46ed8d2082d3 0x84e25c8890839b 0x5a40e683990e22) (w 0x1b9430f87490b26 0x21044278857102e 0x176c42985b90b32 0x211c0b38845008e)) (q (w 0x4cc37486eb007a 0x20f4005835906b6 0x2e41f86ff0242 0x19ac33382270e89) (w 0x25342b784930f26 0x19042788841109e 0x211c3e88132808f 0x4cc0238121807a))) (q (q (w 0x199a023c00b109a 0x12441c8858f1d9e 0x17fc02380ad185a 0x190432e83f50266) (w 0x11e0b1800b109a 0x58e426864117c1 0x20fc3ee8931099d 0xd6418e8321107a)) (q (w 0x58e01e884702c6 0x19041ea8c8d0c05 0x124c090894c82d3 0x2104427816908d2) (w 0x58c023884d09e2 0x11e10081330016 0x48601e8557108d 0x20f434189d9099d))))) (q (q (q (q (w 0xd6c3b2883f0fba 0x13620b1c03d108e 0x171c2e08683035e 0x44296856f08da) (w 0x13c4420835d1496 0x1d7432e803d108e 0x1f7442787450f26 0x1904687831d02c6)) (q (w 0x274c35b86d3045a 0x211409981210402 0x2e005884d008e 0x1d1433e87731869) (w 0x180a023cbe10dde 0x41a090cb850492 0x2594208400b8016 0x2c172413388d2))) (q (q (w 0x2e032803d108e 0x300c6f187651099 0x18542cc884f0cba 0x7363b2881a835f) (w 0x11ac3a48de70801 0x20f4690835b123e 0x214c0e6884d000e 0xe441c98159035e)) (q (w 0x137434184b9096e 0x1b4c1a1833b14d2 0x21044278a050d6e 0x259c005854b0b32) (w 0x38c01e8847108a 0x6be083803d108e 0x61425b839318fd 0x4ec26c84dd0066)))) (q (q (q (w 0x14c49d41cd81d2 0x27d416742019382 0x19fc6a48f2e842f 0x1403242278c82) (w 0x7b2032c03d108e 0x1e3c0718025192a 0x256418e81630e9a 0x274c4cd89630c3e)) (q (w 0x211c005854b109e 0x21344298641007a 0x6bc032884902ce 0x82a005c107041e) (w 0x119c4f5402581e2 0x11ac1fe403d8806 0x266444f4065923e 0x213c420800b1096))) (q (q (w 0x2e1078853107e 0x2802078cbff0b8d 0x14dc2b741078436 0x235c349890082c7) (w 0x33c03a874c82cf 0x360c08f407585a6 0x186438d8f28823f 0xb62d385a5005a)) (q (w 0x6be1ad88351381 0x2c042807f1191 0x1dfc5c78ee683db 0x192c2b684708417) (w 0x1a94546420f88d6 0x15e4005422f8612 0x96e35c87da847f 0x9a608081050e15))))))) (q (q (q (q (q (q (w 0x28a46df804f0529 0xa94397873904d2 0xd6c4748ec2809f 0x21f4002887e84d7) (w 0x13e14d804e84db 0x2720fdc1fb0015 0x644005409d86a6 0xa0615582cc8323)) (q (w 0x2a14ace630015 0xc745f041f783ee 0xb96239871c852f 0x1f1a173c06b12d5) (w 0xba63e487d5000a 0xbb61ed865115e5 0xbc65e58b6b0e21 0xbf643f80591de1))) (q (q (w 0x4aa17fc07907d1 0x1dfc20c8de7174a 0x325462f84b90726 0xc0659d84d909ba) (w 0xc2631887070f41 0x3152189c3f5076d 0x17dc0054319932e 0xc8609a8d2e863b)) (q (w 0x42192c1350815 0x46c36340118956 0xcae5338134864f 0x198a15fc5cb057d) (w 0xfbc0b74333854e 0xd263028de282df 0x17a2063c0c9018d 0x181c4d340c9819a)))) (q (q (q (w 0xdde3028be8819b 0x23a090c24d0241 0x18143a3408f8c92 0x83e1e7820e849b) (w 0x5920e4c5230391 0xe140de4035806a 0x6f6142800a82cb 0x2a142c2890015)) (q (w 0x624005418b8316 0x9ee13d800a8313 0x2a144c28d0015 0x17cc005428d851e) (w 0xe162fc800a851f 0x2a1c4c5ef0015 0x17d4005438b8bc2 0xe3e2f2800a871b))) (q (q (w 0x2a1d5c5eb0015 0xc1c005430b8616 0xc36186800a860f 0x2a148c2910015) (w 0x9f4005427f84fe 0x22e045800a84fb 0x2a042c0850015 0x20c005407f80fe)) (q (w 0x63e0c7800a8107 0x2a181c3030015 0x6ec00541b98372 0x70e0e1800a8377) (w 0x2a0e0c1c10015 0x64c005418d831a 0x226044800a8327 0x2a0f7c1ef0015))))) (q (q (q (q (w 0x3ec00541bf837e 0x7ce0f9800a81f7 0x2a0f8c1f10015 0x7d400541f983f2) (w 0x73e0e981ce8017 0x6720cfc1d3033d 0x74c300419d83a6 0xeb60e985fe83eb)) (q (w 0x5620e9c1d30bf9 0xd4c24541598c0a 0xefe0c885b28763 0x16bc2d9823d0339) (w 0xf0614681f8833b 0x1e821e5c1c10ba9 0xf2a1e6c875037e 0xc1c17a43cb8d52))) (q (q (w 0xf661b283cf8382 0x2e3a1f1c5c915ed 0x3ad46b943e79bc2 0x15644e943e99bc2) (w 0x23ba1f7c62307d7 0x1c4409b40b38166 0x37c0a3813d01ae 0x3b7a06bc2d3019e)) (q (w 0x39240ba8da904ea 0xe0c33f83c91a42 0x43468884ff1a6a 0x1ea43bf873d09f6) (w 0x395416980cf0eb2 0xc3401740df8212 0x4ac01582ba821b 0xe3c005413781ca)))) (q (q (q (w 0x3cd4184413d8382 0xf020a3c03903de 0x62c16b4175860e 0x62e18381f71a36) (w 0x3c6a0f7c3c70631 0xc66213870b029a 0x1c5a1c1c2731c61 0x87a1e0ca0d1e36)) (q (w 0x107213fc28504fe 0x15dc3f54285863a 0xed42db43c791c2 0x130c37c43f38c5e) (w 0x101618382f68807 0xc1c1f680690f71 0x73a034c3cb05ae 0x2c9459443ed813e))) (q (q (w 0x101e14c82a905ba 0x22a463d84f3173d 0x1dfc3b5807b0d5e 0x35e0a480d68817) (w 0x42464c85bd1451 0x1405941498d06 0x1a1419c8d1e881f 0x1b941e88613009a)) (q (w 0x19e41e485050662 0x2bd435b820f0c82 0x1fec3f987f70fd2 0x26643f7404d9a02) (w 0xe2c65887f30fee 0xa6434d8e870ff6 0x2e52209c6a91a36 0x1344b187e90792)))))) (q (q (q (q (q (w 0x1fb420bc6ff0e0e 0x1fc437f87fb0c82 0x1343268416885b 0x1fec21688f9121e) (w 0xf5a20bc6ff0e0e 0xce400080e5115a 0x2bdc14e89d0885b 0x1adc198832f1252)) (q (w 0x13dc03d82fe885f 0xbfe35b837f084a 0xadc216840b0309 0xcc40268d51053a) (w 0x1cdc00289990d6e 0x2b9c3fd82ff0856 0x1fcc3f484770cba 0x104a026c56b0fca))) (q (q (w 0x298418384170382 0x25ac3f08357049e 0x13412381af170a 0x1adc32e84f10fc6) (w 0x1363f48ae70ff6 0xcc463d842d12e1 0x1874097424f8d6e 0x93e1978477049e)) (q (w 0x93c21180df085d 0x1f943f48477009a 0x13657387fb0fe6 0x13c47628059057d) (w 0x93e0c981f281bf 0xbd215fc6170069 0x226a17fc1bf023a 0x306c184440b816a)))) (q (q (q (w 0x165432b847d0882 0xf7c3538bbd0bbe 0x365c0298a588827 0x35ec49c812b053e) (w 0x14e51d807b02f6 0x36606c829f0575 0x14602880550255 0x28ba02acc5d18e1)) (q (w 0x105e1c585950326 0xa1e1d583df050d 0x10b6082846d07a5 0x56a1ddc3bb14ad) (w 0x62a217c50d01a2 0x9ec0d0821f055a 0x7040fc81f7037a 0xe14359418b8756))) (q (q (w 0x130c02a41a18616 0x7ec72e81f680ab 0x10d60c885008863 0xc6019803112dd) (w 0x13ea0a5c3390295 0x35a221cc4fd08da 0x28aa21fc1c10716 0x8cc0f94385870a)) (q (w 0x149c0d0444185ee 0x1d9478b41a18d4a 0x2a54377894912b2 0xcca224c6b70b22) (w 0xd2e1a5815f0372 0x17410f818903f5 0x1bfc44a41bb8376 0x98613088ee88a3))))) (q (q (q (q (w 0xc220ddc1bb03e5 0x66011801f0032 0x16c200fc0a107d9 0x7ea011c635031a) (w 0x10ca050c237047a 0x474339418d8312 0x63211ec303037e 0x1cba0c6c30306a2)) (q (w 0x302152c2a50632 0x2b3a060cb270546 0x33c15242a38346 0x1372152c93305a6) (w 0x4452543198c1e 0xe4434d821686a3 0x294a10bc5b70b62 0x8cc0f843ed8b1e))) (q (q (w 0x1401442ef85de 0xa2404581fa8867 0x117e11486d48117 0x25bc0a5833f1ce1) (w 0xb2c1964463918a 0x2c6c38784910e76 0x136c4e384b91742 0x247414d8b071212)) (q (w 0xcc18c42cb91be 0x109c1658599054a 0x17744b7892311be 0x11642d582d0854b) (w 0x6442d885b31a8a 0xb2e18685950716 0x2639e80090e21 0x2b6a18cc4590f81)))) (q (q (q (w 0x9940e7432d9b62 0x11c60eb896e84cb 0x27844f684910b75 0x11fe5fe849488fb) (w 0x12066ed8a851b45 0x36a403a824d08bd 0x93600a887480eb 0x9a4092872f0a65)) (q (w 0x18c1324125936e 0x996225834880c7 0x8b6369822d0d9d 0x1fe03f80850c61) (w 0xc22042c1130611 0x5e0108017003a 0x2241c6819303f5 0x866f383fe803b))) (q (q (w 0x64e138806f03e1 0xc22134cb271451 0x13a21a4c57312f2 0x105404484530b36) (w 0x130c1ef8bcd0836 0xbfa20ac3a90a32 0x382c33542ff86ca 0xd6c15a86f28897)) (q (w 0xd5c375844a88a7 0x117e5e38d528897 0x31a241c6970dc5 0x1f64063c0190b2e) (w 0x28d402a8cdd16a2 0x1216261859b0cb2 0xbe2245c38b0b61 0x5c1b4821f055a))))))))) (q (q (q (q (q (q (q (q (w 0x1f641d480c6891b 0x166c51a805519ba 0x146c6058ca70cb2 0x1a8c00784c306de) (w 0x31e2a184e880ab 0x38ba1b7cf411d0d 0xcfc362427d84fa 0xbfe18382fe8753)) (q (w 0x319a1d3c033074d 0xab40dc821f068e 0x46c34a82f50d2e 0x126600b830706ca) (w 0x28401b803b177d 0x17ec1a3848d0906 0xbd41a481c10372 0xd9408d869505fe))) (q (q (w 0xc22050c0170d56 0x130c353897f082e 0xd1e353897e85ff 0x19642868a511b01) (w 0x152c65384e9018e 0x23b428b801b0986 0x228c37f89250aae 0x14c43fc40c7802e)) (q (w 0x15d412f43499116 0x335c063425f8ae2 0xc2468a824e818f 0x5ac79a85d107ca) (w 0x1aac2ca81c10796 0xf961cc8a7e849f 0x23b2127c38b049d 0x155c3f544838aae)))) (q (q (q (w 0x126e38280c6891b 0x15444a8557128d 0x156063849b0a96 0xe42db86150cd1) (w 0x19aa01cc3b3083e 0x147c2f88039091e 0x94464682588073 0x126405040c786b6)) (q (w 0x19142bf40a1860e 0x9663898d7a84a3 0x1b3c25b839306ed 0xd2220fc4d909ba) (w 0x24941a080e1118a 0x259c49243498dfe 0x228c1a488ed0dfe 0x1a740318cb28693))) (q (q (w 0xd7a031c0d11ba6 0x62068c6ab0aee 0xd7e28e85131c82 0xd8210fc017043d) (w 0x5c0af4361802e 0x117600b845c82bf 0x141a24cc017190d 0x5c29d449b802e)) (q (w 0xb5e00b82d6893f 0x399a1b4c01706d1 0x5c36f44a1802e 0xd4e00b8352894f) (w 0xcca119c0170465 0x5c07b4333802e 0x9be00b826e81ef 0x17a0e4c0170391))))) (q (q (q (q (w 0x5c01f405f802e 0x12600b8048807f 0xec223ac01708e9 0x5c03443b1802e) (w 0x27600b809c80d3 0x101a177c01705dd 0x5c1434407802e 0x62e00b818a850f)) (q (w 0x6ea13fc01704fd 0x5c1a541bb802e 0x5e00b84408697 0xc42220c7071145) (w 0x18c0ad431187be 0x64e0d1819280c7 0x782031c11b00c5 0x41a254c1a70242))) (q (q (w 0x158400c41078356 0x131e2ba825f098b 0xd2402a8c3f128d 0xd26382889a80ab) (w 0xd22264c10507a5 0x7440fd44df801e 0x14c43f841d183e6 0x3a2449244e59106)) (q (w 0x313a273c8a30dfe 0xa8e1e486410546 0x371c14f83a70041 0x15643bf876b13a2) (w 0x83432a80688043 0x1aa40e08e870ba2 0x2442034c5950716 0x237447d80690546)))) (q (q (q (w 0x248437f892500aa 0xa644e844e9860e 0x1bfc492836505ee 0x70435487f9060e) (w 0x13a44838dbd1222 0x23ec49084e71116 0x139e02a88dd1146 0x7e175801f02b5)) (q (w 0x3840adc07b0255 0x37040bc8dc685d7 0x15442ac842b05d6 0x15447d847702f3) (w 0x249449088c71232 0x237427388a30dfe 0x4e009848285d7 0x288c00982f3120d))) (q (q (w 0xf72009c92105d6 0xd8c13d8add003a 0xeac2ca8dad1d0e 0xd7200ec6a90382) (w 0x31ec07288c50296 0x1d6c3af832f1252 0xbae27b812a81cb 0x288c35b80130da5)) (q (w 0x9cc0d28a608027 0x4c1a08a2285e7 0x24a41978af68027 0x165424543638ad6) (w 0x1742241c61507bb 0x122e2ca81c10716 0x4a273c1e5186d 0x2562009c8a30e0e)))))) (q (q (q (q (q (w 0x192405540cd819a 0x5fc2d086670cda 0x13ae0de821e89d3 0x18f2251c4a31d8d) (w 0x7ec2d884ed837a 0xe0e414838289df 0x2b42279c7050025 0x4a27cc01300aa)) (q (w 0x3a2467044fd928e 0x141e00984fd0a03 0x14943598dbd129d 0x3c44d830b0d4a) (w 0xcac44a430b8026 0x13cc449830b0a13 0x123c4f0430b89f2 0x28e42b4854b0b1a))) (q (q (w 0xd0407083c9124e 0x226c19588950a4a 0x3c18587051126 0x8ec00984f9128e) (w 0x4a185c0130a0e 0x142444b44f38a02 0x4c02a81a10e0a 0x7242a580c48343)) (q (w 0x2262062c0e10be2 0x3c44d80c51aaa 0x3160d080130e0a 0x225c117853f11e1) (w 0x1560d0801300aa 0x3554069822f0a11 0x684062805509be 0xc2c1fa80bb09e6)))) (q (q (q (w 0xc2202ac4fd0026 0xc22062c0890106 0x4a069c111022e 0xc22009c0550e02) (w 0x86413440558496 0x68616980cf0e92 0x104471886191299 0xb9c2298b590a6e)) (q (w 0xb4c06783370342 0x682117c2290026 0x8bc35b8339035e 0x109c15d89c70452) (w 0x31a0d0c29b127a 0x8d2063c29b056a 0x25c44e385910d7a 0x124424986690dba))) (q (q (w 0xb4c06785cd04ee 0x1c543a887491e32 0x1904792829b0876 0x33c3a486db1d12) (w 0x3c6414d843b05a6 0x38ea0d7c6411e4a 0x1aa42454225844a 0x21fc03488f0846b)) (q (w 0x1002125c89711e6 0xf62039c07300a2 0xc1c12742698236 0x1abc719406980d2) (w 0x23144b78101020a 0x3846ff829b1162 0x1ca40a680dc849f 0x1cc1dc83e5115a))))) (q (q (q (q (w 0x384095824f1bfe 0x1ce1fa898f00f6 0xad60708df11bdd 0x56457b82731355) (w 0x30fc097814b0aa2 0x263c0708dbb1d12 0x1adc212833107ea 0x26ac4b5430b80f6)) (q (w 0x172c489433984e6 0xf1424889e08773 0x5e60bc8c3e878b 0x12ec1988d291a41) (w 0x52464c872b18be 0xf661e481091b2a 0x1312229c6a715ad 0x122e3fd8dd70e86))) (q (q (w 0x145c37f891314ea 0x15dc25344bb8986 0x4a4274896e898b 0xff416e840106b2) (w 0xc5c48480ff0786 0x34342bb82ff148e 0x1bfc48986a70ff6 0x4a620585170536)) (q (w 0xbfe26886ff0289 0xbfc094848f0975 0x68449941298816 0x13e22880e9009e) (w 0xad20d0c24d1135 0x13e228804f0062 0x23bc3538bc30549 0x13e1fa804f1226)))) (q (q (q (w 0x244c44682690ff5 0x4a402781a10dfe 0xb4c37f824c809f 0x13c06788b71196) (w 0x16b448e404f9462 0x93637f840a8253 0x18e41fa898f049d 0x1bfc0d0424f88a2)) (q (w 0x13c512824d049e 0xf0c53c424d8252 0x93e2478e4313c2 0x1a9c3eb85170976) (w 0xc7a134c91311fa 0x263c4f0807308da 0x3a415a839307ea 0xa961c1897080e7))) (q (q (w 0x117c152854f1679 0xe4c0398491063e 0x263c0748dff056a 0x23bc2cc807387ea) (w 0x13c452826904c2 0x2532027c24d0252 0x2bdc4ac8b850822 0x18742a886c3011e)) (q (w 0x3840978c3f0296 0x1adc198808f8d6e 0x15cc1b7424d9d12 0x105c2ca838b0532) (w 0x2dc435581c11962 0x1b2412680cf116e 0xfd44cc824a849b 0x92e12688af1d12))))))) (q (q (q (q (q (q (w 0x23a126cc9d1155 0xcc412682619d12 0x92e027824b0d6e 0x92a014c029112d) (w 0x4ba125c04f0616 0x13c12582698c0a 0x124c020897c809f 0x5a403582e70922)) (q (w 0x3a7411582bc8083 0x92e11280e10457 0x2dfc43a86ab0909 0x51457e86ff0ac6) (w 0xa9626885170986 0xaf217fc45111dd 0x173218bcd531ce2 0x53414b81cd0922))) (q (q (w 0xad41cc8397062e 0x16e40d782a505fe 0x73600980410c82 0x2a62e080a90b85) (w 0x190412580e10399 0x7360278d011462 0x23a112c2250455 0x340435b8331035e)) (q (w 0xbfa047c04f039a 0x37fc152805300e6 0x14e51883f5131e 0x14a039c6410449) (w 0xfd44c783f10b72 0x28c43b482fe80a7 0x3540748145035f 0xfd44c783f100a6)))) (q (q (q (w 0x23c185808f009e 0x18140978128809f 0x12643eb404f809e 0xa6415682b9066a) (w 0x70418383651a36 0xee449e888d114a 0x13c06f804d09e2 0xb9a029c3f50026)) (q (w 0x4c15c821d0d02 0x1cf47538710811f 0x4fc19b8eac825f 0xc84192808f029a) (w 0x4ac081812f0026 0x14c03d8dab117a 0x4c027832108ee 0x23e14b8af680a7))) (q (q (w 0x19f415c82e70dde 0x190428280730d0a 0x13c1928053069a 0x379c17540538026) (w 0xa7c3bf80e50042 0x26745ba82b90c3a 0x4c23b80051336 0x862e483630682)) (q (w 0x39649e814b116e 0xdf4156827b09d5 0x736183836505ee 0x223a010c14b0041) (w 0x840678b7100d2 0x24f436483f501ca 0x39602680128043 0x1aa40e083350399))))) (q (q (q (q (w 0x242c442889d16e6 0x1b241fa80e50042 0x263c0bc4021927a 0x8413483c507ea) (w 0x42466583d88043 0x2bda072c3c90852 0x52c68785c9172a 0x3941e4842902f3)) (q (w 0x38402780530042 0x220c1ee88808043 0x226c1ee8898809f 0x5c455686d10c2a) (w 0xd0415c82bd0d02 0x19a42478ec880a7 0x14c43fb40e58cce 0x259c74488eb1112))) (q (q (w 0x24a41728962843b 0x874491422595ee 0x8410ec8a10dfe 0x7341aa8d1a8457) (w 0xc1c0e087f706ca 0x243c49e88890d52 0x8ac47c88a101c2 0xdfc3bf424b8042)) (q (w 0xd8c197856d09ee 0x4ac081812f0e92 0x1ec45e814b0752 0x4c22289231d12) (w 0x92c07088c3122a 0x40e010822b11f2 0x876010821d11f1 0x2a544b88b9512c5)))) (q (q (q (w 0x83c6f0837f0b92 0x8ae070814b0792 0x230c10e84451246 0x4c0818021122a) (w 0x2dfc25080908043 0x2a2048c6ab168e 0x1904340868505ce 0x40e5b089128153)) (q (w 0x4e210ecd8d0041 0x7cc0a3816b0d36 0xe3c146830702ea 0x1c1c45241398382) (w 0x18143048150828f 0x5d6744821c82a3 0x92e19f86251339 0x1adc5c28e1103c1))) (q (q (w 0xab636b8896854b 0xc2e01082e58cba 0x8418bc70710e9 0x102c3da417582ea) (w 0x874010830b0e0e 0x17240a582248617 0x310a1aac0e1067f 0xddc5c7806f1272)) (q (w 0x5c42ac8291027a 0x266c4ce87bf053e 0x19741a089d11b8e 0x22740a58363111e) (w 0xcbc2b685c905a6 0x226c44e82d3067e 0x5d4070865d0e0e 0x4f6010830b043a)))))) (q (q (q (q (q (w 0x3a2403d82a506a9 0x197410e813d04d2 0x1c1c010413d8042 0x1f8c29887b482eb) (w 0x5d47448875112e 0x1640a34175843a 0x14115801305fe 0x87600983c90852)) (q (w 0x35ba115c2fd1119 0x17140a582530b92 0x326c1908ca1161a 0x10a410e800d070e) (w 0x4f401081750792 0x138c1f8400d8026 0x15dc031421d8356 0x110c32e83e680c7))) (q (q (w 0x20c41fa898f1d96 0x5d41e4842913c2 0x36010813d001a 0x86462822912dd) (w 0x240a09ec16b0611 0x5ae3558115055e 0x1adc5c28e11139d 0x21fc5de888082eb)) (q (w 0x19b2114c87b1106 0x1732129c6dd08fe 0x130434486e7195e 0x8644e082530846) (w 0x4018827709ba 0x25bc0c2860f0006 0x1dc43c6829b01c2 0x1ccc3a287530e9e)))) (q (q (q (w 0xac31042538e92 0xae40c2829f0002 0x2422134c0e1057a 0x9dc334429f8dfe) (w 0xa963a287530dba 0xbf61ae856f0de5 0x8d4185c6ff1225 0xbf2114c229053e)) (q (w 0x18fc15284210846 0x1e643ae82530452 0x1df211ac74f0e8a 0x1e3c344856f096e) (w 0x1cec3a0873f0f02 0x2d044e08201036a 0x2b8c1ac8f2508e6 0x250a0dac6bf053a))) (q (q (w 0x6d4114863f052e 0x25320dac235053a 0x31c3348411088e 0x4da063c64916b2) (w 0xc000810f821e 0x1e64398872d030a 0x38415d856f0f26 0x31c114865b08ca)) (q (w 0x1ac34086bd0de6 0x6d4123864905ce 0x1a220dac0130cba 0xcdc15c42018b3a) (w 0x8545144229853a 0x25bc462822f020a 0x3ae14d80e101d6 0x94342802d0c41))))) (q (q (q (q (w 0xc00089c70302 0x110c13b866c804b 0x25c4654856f1412 0x1d143a9874f0f32) (w 0xaea016c0e10452 0xacc2d341818402 0x19b40a781810d0a 0xe8c24a8277012a)) (q (w 0x325429a852f0a72 0xb421186bd0de2 0x1d3c3c6876f004a 0x1d4c3a687190e4a) (w 0x2bdc07082290e8a 0x191c012c0e10452 0xb600681b501d6 0x2bdc37982770821))) (q (q (w 0x9411487450ea6 0x3ac01680e1004b 0x21ea016c00d036a 0x2fec04d87e90142) (w 0x136c17f814509ca 0x119423486670b42 0x28c432e80130d5a 0x304c33340958ad2)) (q (w 0x2544a6409b8c32 0x26c07081b50576 0x19fc35e86f3018e 0xb9c03586810cfa) (w 0x340da802d0c92 0x132c062402d8026 0x440ae850b083a 0xeac353851d1396)))) (q (q (q (w 0x225c449809587be 0xb6006802d1136 0x21ea001c003021d 0x225a04dc8930272) (w 0x1c1c44d40a1876e 0x346c680ba818f 0x4dc711402d805a 0x3fc1098a291b7e)) (q (w 0x15a45fd851511ce 0x1a9c34484b30dda 0x235c47a829b07be 0x181c304890b0412) (w 0x34016860b040e 0x31414388aa805b 0x22bc1ef8a7b193a 0x33c45b8cd9114e))) (q (q (w 0x43e21f887c81d7 0x6209cc3b71129 0x2fec2be857b082a 0x43e08788e2828b) (w 0xb600680eb0059 0xd940448e5f079d 0x197400e87fb0316 0x135411583b7060e)) (q (w 0x4c27883b9114a 0x37c1dc81270113 0x4c006802d09e2 0x37e0708020805b) (w 0xb20a7c00d1b11 0xa7c44c40df81be 0x2c841c885830303 0xaf40b8817f021e)))))))) (q (q (q (q (q (q (w 0xb5c20241b5867a 0x40c1ef81b48403 0x5fc5e083ca836b 0x4e4087887d0c36) (w 0xf7c1d581b501d2 0xb40a7801b0206 0x1fea087c0df001a 0x8407488ef028a)) (q (w 0x51600688df0756 0xf2c34d82011149 0xf7c0a2888d0382 0x1a9c08788df0756) (w 0xb4110800d0206 0xabc062818a821f 0xc1c100865d003a 0x1aa40e088970142))) (q (q (w 0x3b14110800d10fe 0x34093802d01be 0x76009810f0772 0x49c00e808911f9) (w 0x4c006810f0772 0x68c094821a803b 0xb616980cf12a6 0x22c401686ff1131)) (q (w 0x6c17f80e91402 0xb60a7801d16c2 0x245c37f86fb0029 0x36ca00ac02d16c2) (w 0x77406c807700e2 0x5cc0fe827503c6 0x86c18a8908805b 0x23bc0748a011162)))) (q (q (q (w 0x22648e88cb0036 0x2863eb816d0ff5 0x104c48482590a96 0x14741db8a7b0cba) (w 0x3a4044888d07be 0x237c489801b11de 0x54452801d001a 0xee47628a30802b)) (q (w 0x2c5a044c013002a 0x3660848a2908e2 0x72206fc8fd01c2 0xb9c57b410f8bbe) (w 0x24246bd8681131a 0x4c2c68569021e 0x43e1148523123a 0xf6c6dc8ce71cbd))) (q (q (w 0x1d0c08785610032 0x1fec1b287d7095a 0xedc016839b0a46 0x37c46588a50456) (w 0x4c1dc81270112 0x38400e8015001a 0x223c55483b6802b 0xb61928208803b)) (q (w 0x30da044c01b1b11 0xad40a6803101ba 0x3a411489330536 0x3a414d80210876) (w 0xc604482ff0043 0x2f4019814d0275 0xa9422185cc8067 0x2f6074864100e6))))) (q (q (q (q (w 0x20a206ec6fb0175 0x19f435e8c390886 0x48417381691c62 0x4c0748073017a) (w 0x16841248e30817b 0x287405e8a8b004a 0x37432080730152 0x8a401884f1056a)) (q (w 0x4c04482ff01d2 0x16417f40258252 0xbfa018ca31000a 0xc40448025193a) (w 0x10841d240258026 0x1d3457b876d008e 0x69c30182e6808f 0x3740198641008e))) (q (q (w 0x87401684f1056a 0xbfc07482291bfe 0x4c01280310112 0x5ec76e8258805b) (w 0x22417f80e9005a 0x9600980250062 0x19340d3806b18e5 0x5400e8024805b)) (q (w 0x6c455401d801a 0x2a7438f4025915e 0x2c5c308813f0056 0xce070896f118a) (w 0xcd41be82890fad 0xd9403980a90572 0xcc4468307076e 0x384114891d1196)))) (q (q (q (w 0x6c47e80130ff6 0xbaa019c8a511be 0x180c15d85c103ae 0x1bbc37986810cfa) (w 0x3846ff822915ee 0x247445283b70c82 0xcc465821d005a 0x4c46f801b11fa)) (q (w 0x74006801511de 0xc1c06887fa805b 0x24744658021111a 0x237c268839b0a3a) (w 0x2841cd4021914a 0x89c26c854b09a2 0x147407488a5076e 0x41c44686ab11be))) (q (q (w 0x13441cd88cb123a 0x3400a802d0042 0x52c1f14015803a 0x861c68cc2803b) (w 0x3ac016c5c904c1 0x129a019c015001a 0x1cdc1344047890e 0x189c3d187a70e4e)) (q (w 0x234404d88d480e7 0x95c4ac856904ce 0x11342a585510d86 0x3a244ce899b067e) (w 0xab405d80eb0682 0x38400680150066 0x171c48f83d28067 0x409b877705b2)))))) (q (q (q (q (q (w 0xa6c21d846304d6 0x1cb400181848003 0x1dcc3bc82bb0e62 0x1443b283d30d0a) (w 0x40bc801d123e 0x1b9430b8d0f0b92 0x1f92000caa90c82 0xe067824d0a62)) (q (w 0x15442ac844900e5 0xd04681899b133a 0xab4001814b0b92 0x1c1c44940018002) (w 0xcc07080008007 0x234a000c015001a 0x1aa403481cd1a96 0x224c0268a0710f6))) (q (q (w 0xce32e801311aa 0x13c01083cf11fd 0x23941e7826c8043 0xac09580ff0042) (w 0x1dfc1ab8733030a 0x18540b886b702b2 0x22dc1ee8b708043 0xac01080528057)) (q (w 0x5c42ac8615121a 0x266c4ce8b750d0e 0x1b241a089d11b8e 0x52c49e836309e2) (w 0xcc00980050b92 0xedc4494021927a 0x148c0f5858c8057 0x226c52089b51b22)))) (q (q (q (w 0x15a401584ab0e0e 0x13c4356833f065e 0x8405d8013127a 0x400a800d01c2) (w 0xd6409b84e68043 0x4240a48d7711d2 0x1adc14d8c9b1b2a 0x1a1409b846e8067)) (q (w 0x1d3c0bc876509ee 0x10ac1eb87331dd6 0x184c1e886170efe 0x19e41988d010dca) (w 0x19746878ee50c82 0x136019820f0d6e 0x1c1c44784491131 0x13e01580bb0186))) (q (q (w 0x1461608623175d 0x30c383804f1132 0xd8c002802b0272 0x1adc00985c90296) (w 0x38402680bb0066 0x5400680010042 0x8624787868003 0x3a4502854b1496)) (q (w 0x23d400d870711ce 0xce44e88d70c0a 0x152c2b480210b19 0x148c3838b79176e) (w 0x1fcc019800511ce 0x4c00088d7113a 0x225a000c015001a 0x21f2010c89b012a))))) (q (q (q (w 0x229a019c87f0036 0xb405d4025804a 0x94070802d8e0e 0x225c47a800d09a2) (w 0x21ea026c01b002a 0xd043f48531118a 0x5402688d101c2 0x239c016404d801a)) (q (w 0x259c0708895004a 0x960268015001a 0x8941b186230891 0x5d41258035056e) (w 0xedc44c402d82f6 0x148c01680bb0186 0x1c5c03b812e805b 0x1d24687877103ca))) (q (w 0x52c00e874d0e9e 0x7635b8331117a 0xf542b686131b6d 0xd8c00e832f0c92) (w 0x7635b83310296 0x148c01682bf01c2 0x5b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,434216),(1,16174874696),(2,8120885333),(3,127008962437172),(4,982955222011022847953982242820),(5,8560081975006121230376),(6,598069),(7,2040039),(8,14631444681),(9,983093),(10,1015861),(11,4990047223805073543605530114949160),(12,14631420108),(13,14430150857),(14,170159960956092725960119416016063529558036),(15,4665503911648129457602633040797737),(16,905329085063544872),(17,9335097462319832473640),(18,704565),(20,14363033686),(21,13422690376),(22,35394772461620768667441697061524119593),(23,76170222711481077169332276),(24,139102583226489),(25,905323586431647798),(28,616563358500297562765331906608),(30,3726625152293264719880),(31,66800826248541567678816308),(32,2515318406498379772370930876563503),(33,32989308706842),(34,1139547059529613432),(35,4706091023448764125966552756961439),(36,8449478081103512387636),(39,35393230966304450709446470573813612588),(40,563017030543646797),(42,68916741670850387210453124),(44,139102516093015),(45,16174973012),(47,4868352778273602443953339610202164),(48,8560329633398039961622),(49,69521167628617264013762601),(50,68724778934340),(51,1044962114592759863),(53,68177841610799),(54,56630687752233),(58,11419241678046407205862738300465335398678227206148),(62,1974430),(63,1080944184649654312),(65,110510113611816),(66,968361341193601156),(68,139102651064392),(69,70125113998062017532010536),(70,136903761854550),(71,33249371032906243982606380),(72,1139536614236266679),(76,1112490274037334068),(78,72543998754043544495751220),(82,131956026753228),(83,391853303446970375),(85,3910970979345934680104),(86,52232104517700),(87,1139536064412590180),(88,8449577176790337634356),(89,1135024768069304375),(90,127008023158976),(91,2150098843603716500110998375833621),(93,16107044936),(95,14831755346),(96,982949176607111968172145795076),(97,132506520821961),(98,110510717607976),(99,16175120486),(100,594281345004146896826260308020),(101,8191210140077550362766),(102,2535578529856335521600737682931758),(103,1491011),(105,100615985488004),(107,2292174754797981856011013369012230),(108,391843407708102676),(114,5350195367297231470700),(118,463909248687333417),(119,2039920),(120,67103352950386161659199511),(121,117107988783156),(122,117107988668468),(123,62871263914440919450976308),(125,136901613223976),(126,125359291662422),(129,15436054630),(133,614090199131996715687700930599),(134,76170222711448091618607144),(143,139102583201879),(145,9076798002144061153427),(146,247607957162475754192420134933),(148,1015915),(150,37936372719621),(152,986375739636080784),(153,508967237408383021),(154,8322211925),(156,116555749425224),(158,70126220951342271513641092),(161,247725470450524196),(163,16913408124),(168,125351506649129),(169,7969930299079092658311),(170,20771479608893504033081705863133478958),(173,40134926057492),(174,14967038144),(175,106115557081140),(176,222108194734179),(177,1576327495920828494),(178,279806488881108985259024113708),(179,125357748215893),(181,7932969247590541787283),(182,990910129011679377),(183,1031446375224221897),(187,1248992834102947482976666025335576338830311465),(190,84566779023346740543614063084606581298786372075798534),(192,15301836900),(193,10773132750418941878293),(195,20771459326488736342944161313342373929),(196,95118829191208),(198,1139511322648936488),(199,90718635196456),(200,125905154768936),(201,6789140436404723310601),(202,95118829854772),(203,125905692565556),(204,2535578531065519573113300941553705),(205,125905155432500),(206,70126147164355527891656745),(207,1026915284114505769),(208,1080982120954642486),(215,1139492077907394644),(217,139101174472756),(219,10847144912193109417990),(220,100617059360808),(221,574460400068223070638363279400),(222,106114751766568),(223,100616522227752),(224,127005875298344),(225,127004801294376),(226,534852968530378167097664921735),(227,69217939977452939333476404),(229,71939609568160480696197255),(231,1035923583015108649),(232,574473698252265859756737200168),(233,9150666052579048063017),(234,2029367055030205849622),(236,68727664902229),(243,968379483672469636),(244,51682885427219),(245,121510330745024),(246,9150242665829321605160),(247,2150190464163683073838761944072196),(248,6789194543930004275240),(249,8560118009300832780328),(250,9150666052578913615913),(251,8560118003803140194344),(252,8560118009300832550952),(253,8560118009300698333224),(255,309518259192499585904208871490),(257,76171182117838041390915780),(260,7181353014),(261,18611342124022021085139948329297821762),(263,68726389661775),(267,584377824689692690899568074804),(268,262474118076930293647676858374),(271,12483674284),(275,9076770979989695553619),(277,963870384137904182),(278,68727664771117),(281,12819341489),(284,76169411045734638318420020),(285,16712073328),(286,968374534258720808),(287,1031427681042202664),(288,70126147164345635039248436),(289,8855477612803018834121),(290,828752501322186803),(294,14227628085),(295,5111776351909476654403673270067241),(296,153825908883396691335723375040726011666476),(298,117111747322004),(301,68725584339004),(302,8523265057949247488175),(303,1031446924980052181),(305,7121271975399778410631),(306,33853944789815585354924076),(310,963886880704634934),(311,4706091021635264689054720682549380),(317,106114751782952),(318,6457076577863084343336),(319,132503634845736),(320,828752501322965044),(321,8892267504412428329105),(322,72845750562080487002669096),(324,106114751537192),(326,132504104607784),(327,136904835899432),(328,132503030603816),(329,463918595274367017),(330,9187586560124268249128),(337,55617339773616002473582665),(339,12282388532),(340,12550823988),(341,12013690932),(342,14362214486),(344,8449478081654073696308),(352,68727664648261),(353,8449568153646620778548),(354,846777896961876020),(355,9298118361792853803060),(356,846777896962129972),(357,594281042772628935630511308840),(358,828760198978109492),(359,846774597487591476),(360,846777896022474804),(369,959370085729984564),(370,16174989398),(372,136353804877968),(374,72846304027456391808802961),(375,472950223541218124266982146088),(376,982954920037916942968648179718),(377,508946893758652457),(378,855785096552431766),(383,14228095060),(384,2292174759634312409352923934900244),(385,101717106917416),(386,136901614297140),(388,9798992004),(389,126456790220902),(390,106115287646248),(391,37783101322572059034271799),(392,8560329700476840386693),(393,13490462832),(395,16174727222),(396,1135039063399112893),(398,132506789158952),(399,262472003489939295253937274900),(400,68177841807427),(401,66498890031626629371969588),(402,68177841971287),(403,824246153117728854),(404,15905824853),(405,712789),(406,168798831427561744202300463973239615766572),(407,8389378095),(409,9076667379610039926836),(412,549501280100622344),(418,106115557187636),(419,8523395679382683246727),(420,16711991398),(421,9076667382909312073768),(422,56630687899703),(423,562997787076517929),(424,990911779218989215),(425,1031430430359216180),(431,1108003719524982934),(432,106115691282591),(433,37782842982576186873790508),(435,66498890031624430953169044),(436,105015642783903),(438,67102467358087024028598414),(440,61028734263334),(447,68724644716614),(448,30225949719762040749342724),(450,9187586551327168593960),(452,132506789388328),(453,128108608659496),(454,128108474212392),(458,563005483926495240),(461,138552828133500),(462,1085494519158989001),(463,382851053470777349),(467,11953940565911115702309),(469,128108608430120),(470,9150666052579047833641),(472,9076829514694921470004),(475,12952928328),(476,1035945570361876582),(477,8449581681490282053765),(478,954875284611965060),(479,8560320698773867495464),(480,14942277077604128309252),(482,508954591950872617),(483,122609774280788),(486,7084301905715446333480),(488,60480052453383),(490,67077793251375),(494,1062976521021718568),(498,46734613487621),(500,1182079708640785791499204431273287379625066502),(501,8389492813),(502,1044961018638082147),(503,8389435469),(505,8892375604549931081892),(513,120960709206212),(515,477901681466886716858971881494),(516,62127776325680),(517,118211795746918),(518,16980295801),(519,9298122900026224730167),(521,72544072604082880648913042),(523,1040457422299242536),(524,32039928803546089866297350),(527,170161456459282443124023399260534530736148),(530,4612235519709502054408),(531,40135865565191),(533,15053020595190753755202),(534,98530959567315437691002903),(535,569519521424225362099119054998),(536,574473698252265853157117050920),(537,963886881442832469),(538,8449437548705657290792),(539,1121499673590530100),(540,47834259382294),(542,1044962112981942327),(544,16644972664),(548,2535563674878353806357027938058284),(549,58337607600902032690118719),(553,135804115271734),(554,74355727132364972410175540),(555,9335160511064878801074),(557,846777894210412596),(558,139100905914420),(560,9076626847213594787892),(565,8389271631),(570,968384434159108228),(571,62128246087753),(572,8449437545956878884916),(573,1022420481855488052),(574,2292174755704934475147263520948230),(576,8449626689443103203413),(577,1040457419010711592),(580,855785096552194183),(581,76170296597552512366133372),(582,116558836768861),(589,959376132037197876),(590,7637857366808550580360),(591,76473819184913245789143092),(593,72845418502659016081268881),(594,1139516820879081524),(595,8523395679932774604932),(596,56628003282952),(599,60479448473622),(607,869298094457782324),(610,1040450275608092804),(611,1031446924845834453),(612,98530627489893313900109847),(614,8412688192242478899252),(615,968380035038961716),(619,563001636306935830),(623,2039910),(624,7121289989798958981172),(625,7181492262),(630,76171182140342293417566248),(631,343044507402265591544284910129212891922472),(634,1080932088410931287),(641,55615199843205515028537396),(642,508963389319077961),(644,14228652119),(646,999917878962077846),(656,1112492474402897972),(661,14905446623357811671084),(674,106115288719412),(675,60480052420646),(697,1080982120351064196),(704,611612505554079163135789662260),(706,8560320698774203703348),(708,8560320691626237272116),(709,20771337580031890126993015319470374932),(715,15436906723),(719,990910679572701236),(725,8855504620655411175476),(730,4990062091780815136696132941717512),(733,262470492295739760873408970758),(742,34156213165235035145879592),(745,972894630654926900),(748,959370087072161844),(755,8707894651364148551732),(769,67627347927078),(774,62129319952422),(777,563017031214809165),(788,1842018981268070406),(789,13429788191944442740780),(798,1135039063399170220),(801,55530236723205),(802,508963389318815791),(807,13503521126143398363182),(823,4888650045273899197649841059971124),(825,7932928714642998607924),(828,68727060881502),(848,30239321391111),(861,999917329072046230),(865,37782842978072038698663998),(869,8389484629),(875,117660697100374),(876,7932955736241568268447),(880,2150098843603716459575852614696964),(882,4612194985665668923458),(890,3136257275543219937285),(894,6789226039986243747927),(897,391851654649405462),(901,1751936540138848260),(903,1769950938648330244),(904,1787965337157812228),(906,1751958533056086060),(907,1823994134176776196),(909,1842008532686258180),(912,328801810091524116),(913,68724778934280),(929,986407079945830559),(930,1769972931565568044),(934,1819512527466643500),(935,1842030525603495980),(938,3350833),(939,14352044320389790793794),(940,14499618272979467206722),(944,309513422898871268334912380982),(950,3318085),(954,3252551),(955,3318087),(957,14942340130748496445506),(959,14610298737421724516418),(961,138554573168781),(962,118211795746999),(967,3318111),(968,118210990170247),(973,31133455808768452506075145),(974,4612194985665534664770),(978,4132561611055247695909),(992,1135039063399170237),(1018,9076798001593164652694),(1026,8523224525002509770911),(1035,563012081533165641),(1036,7969961830873688367239),(1040,62129320009773),(1041,46734143463446),(1042,68726255427661),(1057,309519165997544756919495245870),(1064,43985364615209),(1118,47831507435527),(1132,123616465476733269268643844),(1140,68723168157741),(1158,68725315878991),(1163,16980033590),(1167,8389255239),(1172,8389378110),(1173,12214829110),(1186,1031448572636463213),(1189,977386680309416008),(1190,32040039506532928642973762),(1194,2535581006945192283979031268245550),(1196,8389509214),(1199,68725852823612),(1200,999920078052466833),(1201,8389509182),(1205,67077793103919),(1214,62129319952446),(1215,74357461301979076927676551),(1218,4612194980714175078420),(1223,13422321705),(1224,118210386124854),(1228,563012082942648386),(1229,8389361724),(1230,8389492796),(1242,136353804878016),(1249,55529833930793),(1253,127008291610825),(1257,8389492828),(1258,54431530385428),(1262,1026930679088848965),(1264,43985364631593),(1266,130300517498972),(1267,70126147164337935236415580),(1273,55531511914569),(1276,563017031214735445),(1279,58337607600906981700640817),(1282,563009333223923732),(1286,1824004582758588422),(1291,1117015316825890936),(1297,16644014200),(1299,869299194035675185),(1302,47832446869511),(1304,14362312790),(1311,47833453936695),(1312,1040437078246473768),(1313,83016819294246),(1315,1108007568553975958),(1316,138551351550127),(1317,990910129481785503),(1322,70125667467947571225600133),(1326,869298094524063793),(1328,40135395975206),(1332,68725181661204),(1334,67077793439838),(1338,1040450275608510671),(1341,972895730301067411),(1344,8389304402),(1349,60480052568102),(1350,1121531562515046584),(1354,33551491928950896100589612),(1355,8389304380),(1356,8389304379),(1357,68726724984891),(1360,495452588557656105),(1362,62129320009766),(1363,9224480048822248685746),(1364,7584145475),(1365,62129655570480),(1369,71938096822548198350643345),(1373,8117526740523471757348),(1376,1080990368634101844),(1377,9076843046387410083975),(1378,5839044627),(1383,495452589698654246),(1384,16711860310),(1385,7674750854955969683591),(1393,6308716599),(1396,8191183131675536384150),(1400,12684599381),(1402,56630687899667),(1403,3910993502292410744876),(1405,14228299911),(1407,1024021),(1410,68727060684848),(1411,9298185943824139460677),(1416,37782842991578438863134766),(1419,47832446959624),(1421,32039670540121858879045636),(1429,508963389520142377),(1432,7584178224),(1434,1116998822943662200),(1437,54432000286740),(1440,4161200147),(1443,139102651064516),(1450,62129320009798),(1452,3691388975),(1460,7584178256),(1464,138553766846531),(1465,16912310332),(1466,68727060865084),(1468,8389484636),(1469,8389361723),(1470,68727060791341),(1472,68727060865116),(1473,9150553421901131186296),(1475,463918595878494230),(1478,33853833906678163944341542),(1481,8523395679932775022793),(1482,56629546967087),(1484,4899495977),(1485,7181475876),(1486,9298127387684947132540),(1491,9298267022916855414939),(1492,88859811120683203371794438),(1493,1108003719927685321),(1496,58035007166108946035343412),(1499,876638),(1508,47832447107091),(1509,55528558764037),(1511,1031444175731146949),(1517,972895723387936791),(1519,7181475908),(1521,8892262985418564313228),(1523,563017029335531597),(1527,125908779966665),(1531,463910897484898340),(1534,62129655373872),(1535,999917878961037335),(1540,564566552341255224669725327508),(1542,1004420928095387807),(1547,20771479616321144268780476713712910342),(1553,116561655931021),(1561,98531217821736868141146180),(1563,17614360195764928077450771906454241284),(1566,954846144130785364),(1588,68726255534125),(1596,62128715882575),(1607,68726255427657),(1608,62129789599789),(1609,14610330271413866733609),(1610,52232909922324),(1611,13429788191944442880044),(1612,47834259308599),(1615,696387),(1617,2271892346101024563818734432043016),(1619,990910679573217413),(1620,279807395833728110513388732462),(1630,7248584771),(1641,1139548160517439581),(1647,999917878961823879),(1648,16711598134),(1652,9076798002144061571207),(1653,999917878961578119),(1669,67077793480751),(1671,68727060881470),(1677,8523251547150365376678),(1680,262470492037476332793527459884),(1682,4058747614811174461495),(1695,119688268305299409180672066),(1697,60477300727830),(1698,70126147164364328548991125),(1702,16711745608),(1711,131956831281231),(1713,14905212431228647825414),(1720,60478978646078),(1722,495452587550883862),(1724,999917878961954963),(1730,67077793480783),(1732,16980181064),(1734,1974396),(1738,47832917008437),(1742,68726725271643),(1747,463901001410486280),(1749,391853303446970388),(1754,5111761501465225093724939937620132),(1756,932349587141869713),(1758,508963389520404553),(1766,454910297112125460),(1769,8191322758108935544991),(1771,990910129817387167),(1774,563005484866117705),(1776,56630956449865),(1778,46730720731144),(1780,454917444138770437),(1781,463926292795170823),(1786,30240126918697),(1794,807160482324201356930176049158),(1799,7010591510957521100935),(1812,56631627382820),(1820,418881500093194260),(1824,1108005919353659542),(1833,414377896304517125),(1834,6107619350),(1836,1112516666678870180),(1842,16912449656),(1854,1040457422299799716),(1859,74357793388417197140197542),(1864,508967238280781897),(1872,2072696),(1893,463918595274473513),(1895,1044961022799544429),(1896,8523251547150365376647),(1898,508963389050380329),(1899,90716957892709),(1900,508963386433019926),(1903,13503566162689428013134),(1906,62129319927895),(1914,508963388580618281),(1932,495452588758982663),(1933,50583239294995),(1938,7382458423),(1942,109408789782626),(1946,968375087236694163)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2696166 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16542ef8a550339 0x4455488b71cfa 0x30c1d78bef1186 0xd629189c31166) (w 0x37d44748359016d 0xd40168d9501b2 0x15a40b78150805b 0xb45bc8bb70a96)) (q (w 0x4c0028138805b 0x764c2801c806b 0x1362b68c791219 0x239c12680e10039) (w 0x13c400286c90166 0x4e009802d006a 0x5400080250056 0x36400e402d801a))) (q (q (w 0x38400988a711ae 0x540008025005a 0x1aac1af4001801a 0xf7c023400d8236) (w 0x15dc28e83ab1396 0x104c2658baa8027 0x5628e86a70486 0x148c2ef820300bd)) (q (w 0x760008595075e 0x17416382810611 0xa342c481f303f6 0x418681910712) (w 0xfc16381c6804b 0x10bc6eb87d70232 0x8846488361091e 0xb600085770a2e)))) (q (q (q (w 0x173455584930c55 0x1c543a987a304ee 0x1fec020802d0e8a 0x16642dc86411e4a) (w 0x6c46f891d1196 0x9449188fd061a 0xc22016c001114a 0x1f0427785d91586)) (q (w 0xf7420b83bf08b2 0x64435385950716 0x8fa01ac001061a 0xb444686ab0696) (w 0x229401280351226 0x1aea012c00111fa 0x2a8407f85690786 0x248c3208ed91daa))) (q (q (w 0x29d4127848a805b 0x6c46f87d70a2e 0x363401689130d4e 0x9601288fd0986) (w 0xec42a282c31739 0x9444686ab054e 0x9600088a511fa 0x2234036801d0771)) (q (w 0x4346c6802f0a8a 0x401288a509e2 0x29c48e80d6805b 0x22340868dab078a) (w 0x4278802f0a8a 0x3634491802d11be 0x106a012c8a5004a 0x14641c683e10106))))) (q (q (q (q (w 0xb600083af0162 0xb60168d890049 0x1f8c2e6848f1bad 0x22843208f250082) (w 0x4a42b186ff0816 0x1bec16980cf00b2 0xc22016c02d004a 0x8f421a82c301e6)) (q (w 0xfe00082a70606 0xb6012802d122e 0xb601680310049 0xebc1c68e59002d) (w 0x8fc18182a70322 0x22401240418002 0x14e37d8024808f 0x27c428866501c9))) (q (q (w 0xe443208da70fc6 0x1efc12f832319d6 0x158c28b8b470816 0x403d84c31142) (w 0xb402380250dfe 0x24443a402d80a6 0x28c4012802d0dfe 0xa52012c02500b2)) (q (w 0x3992016c00101f6 0x3d41dd4047804a 0x1bfc01288a280a7 0x11c37b8025124a) (w 0x148c008805e804b 0x41d7838d17de 0x33c320830e808f 0xc642d9406985a6)))) (q (q (q (w 0x94364838b07ba 0x57a036c0010322 0x337c29081f104f6 0x1ce0008ce919d6) (w 0xb8416e81a50a55 0xaac07982cc8107 0xb7c06a82448113 0x7cc03781a3162e)) (q (w 0x6441c4828d03f6 0x246000830d0212 0xdb204ac37f0415 0x28c251809703ce) (w 0xa0c3a1801917c6 0x303428b82910962 0xfcc3f187bf0033 0xb4c15688a10712))) (q (q (w 0x26204bc0010322 0x145c523850d0936 0x402940998002 0x264089830900a7) (w 0x145c3fb857700e6 0xc3436b84c30e0e 0x25e0008191012e 0x26e06180911125)) (q (w 0x26e04d804711b5 0x18544e9814d1339 0x941a6889b07ba 0x26c04880010322) (w 0x420382c88123 0x2674241890e813f 0x40c88025069a 0xc343e9809f066a)))))) (q (q (q (q (q (w 0x42404d80911142 0x2460008191012e 0x145c02981e7085d 0x87a04bc8970fc6) (w 0xb2413d81bd0552 0x34844af833506fa 0x1d143a98277160a 0xb4c06786e50c3e)) (q (w 0x184c1ad835906ae 0x26e000830d0d6e 0x170c19a82d9013d 0x26c3048b730f9e) (w 0xd5c2b48097061a 0x16e468786410cf2 0x11c01281910d92 0x225a04bc0010cba))) (q (q (w 0x21404c40a18816 0x14c3f8857700e6 0x64447984c30a2e 0x2c42042c001061a) (w 0x274c4ce8d0b1b0a 0xd41ee88f50c2a 0x1adc04b80a1010a 0x9416980cf0d92)) (q (w 0x21600081910cba 0x11641ab84ed06f9 0xf7421e806d077e 0x1a446a85950716) (w 0x1b2446b8893061a 0x9432e80470322 0x19a04bc001010a 0x1fc418780998716)))) (q (q (q (w 0x29e16980cf0fe6 0x27c1b98ab302bd 0x226c3e6830d0512 0xdc40d180990002) (w 0x408481910c7e 0xc3419a809e8133 0xc3c44e8b730f9e 0x25c1a680a70132)) (q (w 0x64416980cf0d92 0x401280850212 0x1fc18687be810b 0x8dc0e1800b0376) (w 0xb8c31e80c90422 0xf7403683bf08b2 0x9436485950716 0x2e000865d0322))) (q (q (w 0x222036c0850121 0x10e470240858002 0x1c4425e8bc9158a 0x42416980cf0eea) (w 0x24606180028113 0x88c5c640978176 0x2fdc6d384a909c6 0x31c04cc07b0356)) (q (w 0x1c1c05a409f812e 0x243a04fc09f05ca 0x13143fb40a78132 0x23e4053851700a6) (w 0x290a04fc097013e 0xd5c2e1842f0d0a 0xb7c3b984c8814f 0x187c48f86850e8a))))) (q (q (q (q (w 0xd6c37285c70b86 0x6ac687864106b2 0xb4c06788f511e6 0x19042bb80a68153) (w 0x23543f481ab1a1e 0x27c054801b0a2e 0x7446840a7804a 0x9404f865d0d92)) (q (w 0x1312054c06d014e 0x6c28b87e900a6 0x29e03680a70152 0x15a407f842f0fc5) (w 0x19e476c851706ae 0x170a054c89b1a1e 0x138c0b886e507da 0x33c0d58bf70c82))) (q (q (w 0xdd415840b185a6 0x291c217869106c2 0x1fc4095857701fe 0xfd4054851715fe) (w 0x9404f80b100f6 0xeb405888f30002 0x29c01283f50cba 0x131a054c06d013e)) (q (w 0x2ce28b8a471c82 0x2d657f812b01fe 0x2de012807b0d4e 0x198403a812d10a1) (w 0x3674297833b0cbe 0x258c49486c312be 0x109419c82d3019e 0x1d6000807b0d6e)))) (q (q (q (w 0x5c45e7894513a5 0x25540ef852d0aa2 0xd5c1ac82d91b72 0x4ac07f810100ea) (w 0x23d43e487ed15fe 0x10940548595016e 0x33c35b87230672 0x29c012807b05a6)) (q (w 0x2c5a04fc06d013e 0xd3c04b40a795fe 0x18741f54097804a 0x1dfc24a8b688153) (w 0x1dc044878b0152 0xb4c06780a700e2 0x25c02681091caa 0x27c036834f004a))) (q (q (w 0x3484041406d804a 0x20e16980cf0ef6 0x222204bc66510a1 0x15a4039409f862e) (w 0x214441830914da 0x197443a830d006a 0x1adc0c886c9013e 0x21fc28b80530986)) (q (w 0xd6000806d004a 0xc22023c0c3008d 0x7ec0f9858900ba 0x21d4186828d010a) (w 0x17600081910712 0x2e541e88d63159d 0xf2468786410ef6 0x2a400588831bc2))))))) (q (q (q (q (q (q (w 0x33c02e888908ee 0x11c43d8025110a 0x2bda005c06d006a 0x253430f855116f6) (w 0x343c3208a6d0dca 0x2d201ac0a90d6e 0x222419c803508a6 0x21ec03d8723062e)) (q (w 0x134443f80330d6e 0x1b444280cf004a 0x12541ea40338016 0x5bc2a58b7b12aa) (w 0x3b942b487590f12 0x1adc054804d14da 0x220c4448885019e 0x1b2443d80c3003a))) (q (q (w 0x378404a401d804a 0x11e03d87230792 0xe44372858f1d9d 0x3b2c3208505075a) (w 0x25a02ec3f50b72 0x6dc5d48a61074e 0xcec54d8aff117a 0x1d5c4aa87410ece)) (q (w 0xce405483c50ef6 0x2bda039c07b0d6e 0x24a404acb7b045a 0x174039856b0aa2) (w 0x13442cc86b70672 0x7403d8885019e 0xcc03683171112 0x224a005c0250016)))) (q (q (q (w 0x122200ec7e904c6 0xc0c0f981f70466 0x383a019c001037e 0x23e468787ed06ae) (w 0xcc1c4800711e6 0x21418481bf047e 0xfc15382c30322 0xfe00080250606)) (q (w 0x25e3fb82631141 0xa8c3f882631135 0x10400e803f012e 0xe240128007037e) (w 0xb0c04283090066 0x64411f82a70606 0x274449401d8002 0xce000801b00a6))) (q (q (w 0xc9c18481530091 0x1fb416185d30022 0x23442a283af17de 0x41538033112e) (w 0xca01fc5230067 0x24401f88d10a2e 0x45408e83088067 0x1aac28b80b300a6)) (q (w 0xd2020c2e5007f 0x23cc47c87230952 0x1ec4c78041007e 0x94104803307ea) (w 0x1b4005801d000e 0x71418440338002 0xa9c1a985450586 0xd600083af0ba6))))) (q (q (q (q (w 0x4401a86c90e11 0x2c048852317de 0x34c5744035804a 0x1e2424a844b02be) (w 0x1d642b487e90586 0x3b9468786790a8a 0x229c46a88d71126 0x1c02680a9006a)) (q (w 0x9404880bb054e 0xd6000800b0066 0x2e6444e80471135 0x166426880070e0e) (w 0x11a01fc001004a 0x166401f890f122a 0x2e64012800709a2 0x17444d403f8002))) (q (q (w 0x10632e8b99113a 0x15445bd8b7d06c5 0x1514151890b00e6 0x1c01f8b990082) (w 0xcc01a859909a2 0x94005806d003a 0x19dc0e8400b8002 0x16c41da8a490f82)) (q (w 0xb4290868d1cb2 0x1b240c880fb051e 0x4005800f004a 0xde41a281ba803b) (w 0x407d86b30a42 0x2cc0f387e28067 0x146c02986a30e0a 0x1c1400540358016)))) (q (q (q (w 0x4201ac035112e 0xebc2f8805f17de 0x7201fc0010016 0x64404283090066) (w 0x2c14780fb0b12 0x7600585250002 0xfa019c7010015 0x1ab426888931296)) (q (w 0xa4c382803f8016 0x7401a80330016 0x3384005800f0692 0xa8c01f401d8016) (w 0x8ec01a84df004a 0x2c00e83050066 0x2e00587050002 0x760008cd3042d))) (q (q (w 0x1a0430186e705b5 0x44f28216804b 0x423d89e68067 0xfe3148418806b) (w 0x106201ac3350069 0x4d451840418d42 0x2040438308808f 0x17e000819480a7)) (q (w 0xb32036c0010591 0x42a240738002 0x21600082ce8103 0x3ca043c00105a1) (w 0x407a40918002 0x2ce00082aa812f 0xaa205ac001054d 0x40cb40b78002)))))) (q (q (q (q (q (w 0x30e000819a817b 0x10da064c0010365 0x422a40d18002 0x35e000815e81a7) (w 0x8e206cc00108b5 0x422e40dd8002 0x386000846081bf 0x11ea072c00108f1)) (q (w 0x425240e98002 0x3ce00084be81d7 0x138207ac0010999 0x416241078002) (w 0x4860008502821f 0x127a093c0010a41 0x45d8412d8002 0x4de0008580825f))) (q (q (w 0x167a09cc0010b09 0x42d5413b8002 0x51600085d8827f 0x9020a4c0010bcd) (w 0x4003414b8002 0x53e0008332800f 0x19ca0a8c0010cdd 0x401741538002)) (q (w 0x3de00080f6805f 0x133a0acc0010561 0x4182415f8002 0x126000804882d3) (w 0x3ea0b7c001077d 0x40c840fb8002 0x5d6000830c82e7 0x63a0bcc0010761)))) (q (q (q (w 0x4181417b8002 0x616000818882ff 0x8fa086c0010219 0x421a41898002) (w 0x276000809c8317 0x60a0c6c0010319 0x411e41838002 0x646000834a831f)) (q (w 0x4920cac0010595 0x36d472c40018002 0x38e426c4125824e 0xd601a86d2832f) (w 0x42c5419b8aae 0xb6c17086870542 0x6ce5f3831e833b 0xca0dac00b00b5))) (q (q (w 0xce35b899b066a 0x6de4b186070d85 0x5cc019c5570065 0x1bec0a381b50712) (w 0xb845ed80ec828f 0x960d580250de2 0x3b63fd86ff0fc5 0x281426e822d04c9)) (q (w 0x16c0ddc0e30aae 0x1664012835906b6 0x31c35b851d0016 0x960a38d8d073a) (w 0x31e0058099119d 0x192c00086870365 0x258c49482e105b6 0x6ce0d584e30d6e))))) (q (q (q (q (w 0x6ee1ac835b0375 0x33c2cc80c70366 0x1adc0a3802509e2 0xca40a840c79b1a) (w 0x154c18f41518016 0x193c3d7803f0c52 0x67201fc1a9034a 0x7840ef8b590446)) (q (w 0x1c8c4b18929007e 0x155c020403f80f6 0x242c03d872301c6 0x18fc0a8404191aa) (w 0x10435b81bb12c6 0x946c680c7036a 0xfa012c599028e 0xa201fc9630c0e))) (q (q (w 0x106005840d081e 0x1c1c00587011369 0x3c4da4025804a 0x351404240c79136) (w 0x51e005868d0d22 0x2cec48f8d5f0b81 0x38c2ab84270832 0xfd448a8195121e)) (q (w 0x2c47586ff1246 0x15344a680cc82a3 0x38c20f40cd8aa6 0xfc1ad80cd045a) (w 0x54403d80990e46 0x2ec37f89230d6e 0x245406785991142 0x13c4005802511d6)))) (q (q (q (w 0x54611d8920807f 0x23e400588eb000a 0x9604f8025007e 0x2c1c6813901f1) (w 0x1a0c0cb894c807f 0x2a842e18c9508da 0x3b6400086411daa 0x324464b40018356)) (q (w 0x324c248864717fa 0x1c4402185bb0f46 0x5340a0854f0e16 0x10e26d84d90732) (w 0x155c50286a1182d 0xd6404fc15501c6 0x4e62a38a8081f3 0x1a1c25c8399186d))) (q (q (w 0x155c54084dd16fa 0x4ce099832c829b 0x5b62a5816d0f7d 0x13641c88e59044d) (w 0x1474071816d09ba 0x65e012800b05fe 0x1bfc0ba808b0fad 0xe340b980ed032e)) (q (w 0xcc44a41978206 0x44c09840338016 0x1e442188351018a 0x22c01a854b091a) (w 0x1adc005803302ea 0xce0b9838d032e 0x1e643878629073d 0x11b44a6856f0f26)))))))) (q (q (q (q (q (q (q (w 0x19f433f86bd0b82 0x1bbc5a0897d020a 0x136a01ac6411a86 0x170416c80e30e42) (w 0x190433e867f0c06 0xc7c24881328227 0x325418085550263 0x237c0898a6d01c6)) (q (w 0xd41ad86411e4a 0x124c2e641338252 0x38c64a8130832f 0x36240898a6d032e) (w 0xbfc01a835b0266 0x3c9406785990252 0xcc012800b0c82 0x26c44a403589e2))) (q (q (w 0x19044ac817311ce 0x44e012800b1a1e 0x1d3478c8a0d0299 0x4ce4ff8b048263) (w 0x38c54b831f066a 0x187c098889302ea 0x184c4ac8f250dca 0x343c1ad86410d6e)) (q (w 0x33c01a81130d96 0xd6019802509e2 0x96c240833501d1 0x53648586c28227) (w 0x191c690834302a9 0x17320aac35b06b2 0x5544ac894d08d6 0x44c0a6835906b6)))) (q (q (q (w 0x1bfc0ba8913102e 0x239448588d51136 0x94067800b006a 0xce019817309e2) (w 0xd61be82890fa9 0x9f410f80b7025d 0x3b445287bf0046 0xec61181951a8a)) (q (w 0x5cc2d88459077a 0x9432e80150016 0xcc2ca838b02de 0x361469082da8047) (w 0x227444a85530a9a 0x1adc067800b13a6 0x3a1c14c81a3004a 0x18f410682210296))) (q (q (w 0x185422c80230d92 0x35140ca85b102de 0x165435380150716 0x197400581730066) (w 0x40814023804a 0x2c2cc82ff0252 0x8c2788025019e 0xee7508e648067)) (q (w 0x1022081cd8911bd 0x9cc3a6412f8922 0x4046f2414b84ea 0x14541e1847c829b) (w 0x10c07f84b3096e 0x53407186a10256 0x4a403d80ed0aee 0x1a9c01180cf0b32))))) (q (q (q (q (w 0x54081800b05fe 0xce012865d0066 0x10e007801511b9 0x2a8428e8bff1ae9) (w 0x2b0446783c70356 0x35d20aac4f111ca 0x138c00040f181e2 0x191c18f416f8356)) (q (w 0xe020cbc9631252 0x67678d84dd0dea 0x155c05486a1032e 0x5540b7890b01c6) (w 0x1974067800b0b32 0x94011803309e2 0x2c05888e482ab 0x197435683f5075a))) (q (q (w 0x1ec0a680748163 0xce439180f900eb 0x205c0b7807b1216 0x33c2cc81550162) (w 0xcc01286b709e2 0x2a40cb40b18046 0x233c46b84f101c6 0x5406780330016)) (q (w 0x3e6012865d0162 0x155c05486a10339 0x166446780f901c6 0x5401180330016) (w 0x3e6012865d0162 0x367432f86610b69 0x258c49481b70c7e 0x30ca0a6c6b7084a)))) (q (q (q (w 0x1db43bb8665074e 0xb643a68a6103be 0x154409586cf16fa 0x5341ac895515fe) (w 0x1ec19c84250e46 0x33c005859911ce 0x8c01986b709e2 0x2c435385950b72)) (q (w 0x27a0aac0f9004a 0x1c8c35b8339102e 0xd64365809f80f6 0x3e40aa807b029a) (w 0x33c05885950d4e 0x94019802309e2 0x225438288ec8163 0x226c382891081f3))) (q (q (w 0x35d421685c6829b 0x1de40aac6410c1a 0xd642788b7d0e9e 0x1adc0d586ef06b6) (w 0x8c32085571232 0x2c407c8033004a 0x14c05c416f8016 0x9c43df8783095a)) (q (w 0x30c1d980390b6e 0x15dc3c881230612 0x1c1444987e30be2 0x19040b786a30a3e) (w 0x9401986c90cba 0xe4021814c8073 0xe605880250cba 0x1fd2021c17117ed)))))) (q (q (q (q (q (w 0x116409f8085028e 0x10c2d985b11a8a 0x171c07f858f0786 0x19740058d750b86) (w 0x15dc0d5802507ea 0x197445187f9075a 0x2c40a6864107ea 0x10e01280230072)) (q (w 0x1c143f1857701e1 0x6ac32080430a3e 0x8c01280b1029a 0x21642181d88087) (w 0x2df432f83e50dc1 0x9406785570d9e 0x258c54c800f1232 0x2c07c86b71682))) (q (q (w 0x2c402180390066 0x134c36740c38046 0x1b840b0861f0d12 0x56c07380db141a) (w 0xd6416c82d50352 0x1adc06785990186 0x24642dc80250066 0x10c007800b01f2)) (q (w 0x30e01c80230162 0x1b3a06dc39909b5 0x1c443a68d3f0c3e 0x39c06d41238e2e) (w 0x1a1c150812301b7 0xb8416d8647020a 0x33c5a0896312d6 0x246401980250d6e)))) (q (q (q (w 0x3e401c8043001e 0x30e061800b0162 0x25fc5d380b30611 0x36c5c184b302ae) (w 0x1a9c0078027804e 0x404082812281b7 0x246401280cf1046 0x1b2432380db01cf)) (q (w 0x165401280330d6e 0xe4011800b01f2 0x10c00787f90aee 0xd6c1ac83570162) (w 0x1b2401340db8186 0x2c07c86a70b2a 0x3c3fc85770072 0x30c1ab80b10086))) (q (q (w 0x11b420040278066 0x3e401380e70922 0xe4011807b0016 0xd640588043001e) (w 0x36c37680c306b6 0x8e01280330d6e 0x1bdc6da40278082 0xb43468e59024e)) (q (w 0x23b41c6852901f6 0xce0b9800b119e 0x3ec016868d0249 0xba201cc38d02e6) (w 0x5cc00581750116 0x8c46e88a3071a 0x14a401c4041804e 0x11c36480411a9a))))) (q (q (q (q (w 0x9432e80270066 0x2c07c40338046 0x10677a88fa8073 0x258c1e1863f0215) (w 0x424021c70305c2 0xcc01c804711f6 0x212045c023004e 0x1adc06784391caa)) (q (w 0x11c47d8109096a 0x9c01180250072 0x177c045835b06b2 0xcc01380411222) (w 0x31a01cc0250046 0xe438288971dea 0x9400580230066 0xcc6a688dc8067))) (q (q (w 0x8c0144033804e 0x2e1c48840398016 0x42425a89b5032a 0x2c01388fb11da) (w 0xfd401180250cba 0x142404640278066 0x3ec09b802d0e0a 0x2c0b98027051e)) (q (w 0x112013c03307ea 0xcac476402d823e 0xe4016840f0083 0x2392016c0230016) (w 0x3c56882930656 0x8c0058027005a 0x1adc0cd40238066 0x3a4059803e804f)))) (q (q (q (w 0x2234064808700da 0x8c43e8175004e 0x21d41c681730016 0x64c2e340278046) (w 0x253448f8723025e 0x19e440b81130c82 0x1bfc0ca888d1106 0x9c43d887502ea)) (q (w 0x9432e80cf02e6 0x8c442800b10fa 0x8c495402789e2 0x2a5c0d3808e805b) (w 0x343c372861f0272 0x544418641005a 0x21f4012865d019e 0x8c01388850016))) (q (q (w 0xb6670888a802b 0x1d82019c023122d 0x2a5c540831f096e 0x2234391881701c6) (w 0x5443d807b0066 0x9406784f1004e 0x8c442800b10fa 0x54136802c802b)) (q (w 0x5a00ac00b0046 0x5e1c480df0372 0xa3406b81b903e5 0x2c47588950712) (w 0x540c4817f02e6 0x228400b88a48047 0x5fc0b980b50322 0x225a00bc0150312))))))) (q (q (q (q (q (q (w 0x5c355839b01d6 0x5cc00a800b026a 0x2bc40c440178046 0x5e00b8023002a) (w 0xbdc2b9803705dd 0x5fc05a81b901c2 0x2a5c45240238d56 0x64444a802301be)) (q (w 0x62c0b9800b0d56 0x540c4833502fe 0x12200bc0170cba 0x9ec0dc81f1187a) (w 0x5cc005889501ae 0x540bf818b0312 0x10cc19588fa8047 0x8c00b800b136a))) (q (q (w 0x6441958896804b 0x5c01180250d4a 0x11d200bc0150312 0x35e431986990292) (w 0x1474006850f0a1a 0x15dc00a811b0d56 0x54003801e801b 0x2bec0e7401f802e)) (q (w 0x46c069815301c2 0x1aac00b80070016 0x1faa011c01502d2 0x35407240258016) (w 0x3fc08e812b0612 0x5ac1db817900f6 0x5405a808102b2 0x5435587e3002e)))) (q (q (q (w 0x274578810e804f 0x197407687e30102 0x2d40058029004e 0x92013c025002a) (w 0x9601387f9000a 0x2c44a815f11c1 0x36344504027802a 0x374c54a8f2c8067)) (q (w 0x12cc34184b70582 0x29a419d834309ba 0x1adc0718a970aae 0x226c44780270066) (w 0x225c2bb8015000e 0x1ad400e4033804a 0x1bbc06f80bd0c6a 0x18c1ab836b06d2))) (q (q (w 0x5c012800d075a 0x1c44d86410cba 0x7c3df400d802a 0x343c1ab86d905f2) (w 0x15dc019800d114a 0x226c44b89910d56 0x5400380b505a6 0xa2006c025004e)) (q (w 0x54005800d02be 0x2c4da400d804a 0x23aa00ec00d09e2 0x7e005801d0e0e) (w 0x35c029811115d1 0x1254256844b01ee 0x233c3ac87890f8e 0x1adc687805d0c26))))) (q (q (q (q (w 0x3b942b4856d05fe 0x7c32e86410dfa 0x1c47388ab11ca 0x5400e8081004a) (w 0x14006800b002e 0x340058041001a 0x3401187e2801b 0x1c040064017912e)) (q (w 0x2a341518892803b 0x5a4352801d1142 0x2c44a8135001a 0x54003889b002e) (w 0x1c382800c800f 0x2e06281f8800f 0x360a2810f0611 0x5604880970611))) (q (q (w 0x5e04b817b00e5 0x766ee88250d85 0x5d40de818503e1 0x25c0bd8086803f) (w 0x262011c1450612 0x50c3a640259332 0x9e34387170b42 0x2f2c38d8b1b0181)) (q (w 0x1dec571814b0282 0x1a8418f842b0efe 0x37a2014c5550a9e 0x1d3a019c3a113aa) (w 0x67a01bc3430676 0xdac17a40398462 0x383a01fc17f0372 0x2292020c17f037e)))) (q (q (q (w 0x2482022c8a300b2 0xbc492404789ea 0xb4c0678176805f 0x2bc484404984ae) (w 0x266202cc007120e 0x1dc044405d913a 0x164457a83e880c7 0x35c00640739bd6)) (q (w 0x602006c8051da2 0x12cc5404085800e 0x241438388988117 0x704553408d800e) (w 0x132c08a8f35025a 0x63c0c6810f0612 0x1c05a86ab02fe 0x29ec34c813c811f))) (q (q (w 0x178c18883df04de 0x16a048c4ab0a3a 0x227422440978036 0x155c5408b7b096e) (w 0x1c1c010859118d2 0x8b40134099904a 0xcc5028f1b09ba 0x155c5408b7b0d42)) (q (w 0x25c04c86b701c6 0x2272013c2d3019e 0x363401380338e0e 0xd642244027811a) (w 0x14416980cf036e 0x25e2c88c690d6e 0x6425885611bad 0x1c1c44a87070f7e)))))) (q (q (q (q (q (w 0x225200cc2d300fa 0x94383809d8142 0xc00c82d3019e 0xcc6c6808d004e) (w 0x23464780028033 0xe0138d8d0032 0x1c1c44a878510e9 0x264407040198006)) (q (w 0x1aac0bf808f01be 0x262013c8a510ea 0x323c015408f911e 0x2346c6808f0143) (w 0x12dc224408f8032 0x31a42ab8a8116f6 0x824048889b0b22 0x24643a888f104a))) (q (q (w 0x24401589dd030d 0xc104888f011e 0x640468d8d104a 0x264046408f800e) (w 0x28400c8c9f1b1a 0x24600c808d1b1a 0x24418981990055 0x3634412808f193e)) (q (w 0xc104808d0032 0x2ea001c707112e 0x302200cc00307ea 0x29d400a8ca70ab6) (w 0x130c2bb8347094e 0x7e2047c0070a2e 0x8c144807f19be 0x154436983350fa6)))) (q (q (q (w 0x23c48785fb012e 0x2454356851701ea 0x1fdc2bb86b7011a 0x23e400c86ff1246) (w 0x1c00188a102ea 0x25c03280cc80ff 0x37741cb812106b6 0x5d403f88eb003a)) (q (w 0x23446d89151186 0x6445086ff1246 0x9448740658006 0x2454461808d011e) (w 0x228437f892311b6 0x209402481fe804b 0x94475801d1bba 0x1fdc032807b0e46))) (q (q (w 0x236c48a88c311f2 0x1bfc491808d0032 0x1fda00cc0031142 0x228400c888902be) (w 0x1b200cc00311f2 0x54200ec10f033e 0x862001c0030032 0x1bac16f8c691a4a)) (q (w 0xd6c1ac86870d06 0x23451f8c9909fe 0xa1200cc0030212 0x113a012c4ab0a46) (w 0x1dfc04986230ab2 0x2425882910172 0x1e41fc83fb0f7e 0x247c0128893069a))))) (q (q (q (q (w 0x1bc51680190786 0x960848e55014e 0x26d443a889d008a 0x33c046800309e2) (w 0x112024c17f02ea 0x13c417f8031005e 0x94001402f800a 0x9644e888f011a)) (q (w 0x152c09d83cd0015 0x5c18d8b7b04fe 0x2e18e8875016a 0x148c0058363009d) (w 0x2e44e80030056 0x1e6c1e48de11945 0x1441078c690016 0x1adc04680030b22))) (q (q (w 0x1c1c012889d111e 0x37408b80148017 0x29043548d1b05f6 0x21d405a800b1136) (w 0x1f438386c9004a 0x14024802f00b6 0x112005c4410006 0xc00282ff0e0e)) (q (w 0x16446348448804b 0x1dfc2b684d6808b 0x1c403b80890066 0x395405383ef00f6) (w 0x33c001808d0212 0xc039808c8093 0x4ac27b89e0809f 0x1e2476f8aff092e)))) (q (q (q (w 0x1adc3bd87590f5a 0x1ec1ca8723009e 0x252027c003011a 0x15ac2a88929065e) (w 0xc5a02dc04f00a3 0x15a417840498092 0x1d542a5858d04f2 0x10ac3bf820516f6)) (q (w 0x83c6f583ef008a 0x234001859118d2 0x15445bd836280cb 0x2342c88c6900ca) (w 0xbb40f540658006 0x3b7c2b487bf0b1a 0x12ac447877b0f5a 0x72a037c89b0a46))) (q (q (w 0x256400a83570c7e 0x15b40f583671252 0x1ba038c52308ca 0x19444d807100a2) (w 0x223c255852307de 0x2341db802b0066 0x12416980030d6e 0x227402d402b80fa)) (q (w 0xb4c0158b990e0e 0xae00186b70092 0x9401587071369 0x1104005800309e2) (w 0x5455d400b8e02 0x1c6c3d2854b0096 0xcec54d8b7b11b2 0xffc20080450856))))))))) (q (q (q (q (q (q (q (w 0x83c6f08af50c86 0x13442c883c90f36 0x96046800307de 0x64004891f0efd) (w 0xfbc0538a2d00f2 0xd3402389151186 0x2ec04681091caa 0x395402780030016)) (q (w 0x11c48a88c30212 0x6600580030176 0xd94012800d121d 0x6444480b50102) (w 0x23ac45080bb0fee 0xc4908047000a 0x3bc00589151186 0x1bbc23681628007))) (q (q (w 0x2e001864112fa 0xfec71481830255 0x19ac233825107ee 0x1cbc5aa86410156) (w 0x20842c886450e2a 0x2c16c80850006 0x1914792874d0f1e 0x2d5409488210b22)) (q (w 0xc32080851516 0x2b418f400b9256 0x1a0c2d1861b02ca 0x38c2a785551b9a) (w 0x40c4ee800d93e6 0x2140018021013a 0x660038129019e 0x23c17f8b070019)))) (q (q (q (w 0x244c07680130206 0x33c51880190dfe 0x21400181290016 0x7a005c92b000e) (w 0x9c0c8814f01b2 0xc32e81530ae6 0x360bf86ab05a6 0x68200ccaa50005)) (q (w 0x68c0e080190616 0x197400582d3001a 0x2e51880850006 0xc0058b2b1255) (w 0x5b426c400d810a 0x14745c984b301c6 0xa44f9402182ba 0x214005812901c6))) (q (q (w 0x9603d803d0006 0x3b4010810313ba 0x34067889b013a 0x1c518800b010a) (w 0x6c04780ec8043 0x2fa013ca3105fe 0x445c98a4b0966 0xa62bb851d1396)) (q (w 0xa40818b070049 0x1bfc489802701da 0x2c0678a310042 0x24ac003800d010a) (w 0x145c40c8014801b 0x8651882ff035e 0x107453d80530f7d 0x7ba008c51d0022))))) (q (q (q (q (w 0x37a4008810301c6 0x2d445284570042 0x28c416982090d56 0x16e40e985970b22) (w 0xf0c001865d0d5a 0x1c0428019035a 0x1bfc0af87fa8023 0x16442e080110033)) (q (w 0x2c518800d0c82 0x682005c0850006 0xc32e800b0032 0xec518800d05a6) (w 0x226444e879c8017 0x3600380030c82 0x26c00a817b00a9 0x6c28b842f0232))) (q (q (w 0x15a468783570b72 0x19043f7890112b2 0x4aa008c0070006 0x6c416c83c11ca6) (w 0x4c40aa855701c6 0x1d343bb801111c6 0x1b94792835b0c3e 0x190468789011102)) (q (w 0x2c067800d0006 0x289c5554011800e 0x5d4008861716ea 0xc6878357001a) (w 0x2262006c00b019e 0x2c067800300ba 0x23c3f74011800e 0x1c47f801b0033)))) (q (q (q (w 0x1c00987ee8043 0xcd40998c168027 0x38c54b89d3084e 0x238c0ba80030aae) (w 0x1c00586b70042 0x220447f801311a6 0x1c008800d019e 0x344cc8002801b)) (q (w 0x100a008c00b019e 0x445ef88e70722 0x3430b89d30a96 0x274c2ab80030016) (w 0x2c00680030c2e 0x238c28b80f0801b 0x3b5400081ab0ad2 0x1c48080030c82))) (q (q (w 0x3f40458b928003 0x2c28e801b11c6 0x46003800111fe 0x4e003801911c5) (w 0x4c04f835900e9 0x447f801111a6 0x33c00189011102 0x6003800d0016)) (q (w 0xc00580cf1331 0x59c473400d8002 0x123c3f98dd71496 0x2e042a5800d16d2) (w 0x1c001800b0002 0x3659580028003 0x444c815f0fdd 0x32f44cc4011800e)))))) (q (q (q (q (q (w 0xc00580110c2e 0x600082d30412 0x23c447a88af1331 0x1c00580030002) (w 0x229477a810c8003 0x427880030062 0xc404088a48017 0x2c1158011805e)) (q (w 0x2e356800109e2 0x400186471ae1 0xa841fa817c8027 0x7d402b86490d0a) (w 0x350c17082dd0026 0x19745a0843d147e 0x43400583b90642 0x1640018e55114a))) (q (q (w 0x13c401881090d5a 0x5f2009c0070002 0x7a427d84ff0d06 0x191c1b886eb0352) (w 0x40848e550006 0x1a140ea401986b2 0x20c22185a30b52 0x12bc33382750ada)) (q (w 0x472a80030cd2 0x1841fa81f48037 0xc8432e86eb0032 0x2294086800b0772) (w 0x16400180310212 0x1ac356800109e2 0x32a2005c0070026 0x2c257801b0ada)))) (q (q (q (w 0x3954009806b06b2 0xc4452810d0212 0x13c402c83250642 0x2e00186ad0002) (w 0x2c11586ad0021 0x22005c00109e2 0x29c3bf8a2d00f2 0x19c1d588d30152)) (q (w 0x240403488ff061e 0xc02681091caa 0x2204003800b0002 0x2a004c007019e) (w 0x2972008c0031332 0x227459886ef02ea 0x2c35b80030c0e 0x4e4ce83351332))) (q (q (w 0x2c00180090c2e 0x18c3bf4009819e 0x7d41fa80a9014e 0x23fc1b880670352) (w 0x1a4026830f1caa 0x197448088810212 0xc00480cf0d5a 0x66003800b0002)) (q (w 0x2e6c59881db014d 0xc00c80cf0022 0x2600080090016 0x6400488851331) (w 0x260058003019e 0xc2406b8111007d 0x1fbc1b280410046 0x1444c88e3002e))))) (q (q (q (q (w 0x240bf80b50002 0x32f40094011800e 0x2c00180110c2e 0x1b401c81068023) (w 0x1c04080b5021e 0x148c4b087ca8027 0x29b4151856911a6 0x266c12e854b11fe)) (q (w 0x1fbc009833501ae 0x1444c88e30102 0x400480b50d6e 0x1c00180110016) (w 0x1b245b88998800b 0x1c001800b000a 0x2e6c0b880f28023 0x2dd419a8011113a))) (q (q (w 0x2c0018009000a 0xa004c03b000b 0xd5c687400b9556 0xcd4005827106fa) (w 0x241c30b88a302ea 0x1c00280090006 0x14483800316ea 0x1f52005c0070012)) (q (w 0x70c002801f03da 0x441b080348023 0x5143fc800502ea 0x2c48883350046) (w 0x2dd400288a302ea 0x1448380090006 0x764476400b800e 0x241c30b800b0023)))) (q (q (q (w 0xc00486b7000a 0x36f4000400b800e 0x5e00388990006 0x226430b8ed7024d) (w 0x3ec1c280090006 0xa00cc0070016 0x64449401b96ea 0x226400d8335002e)) (q (w 0x2c38280070012 0x5e005800f0692 0x1adc44c89f91129 0x2438280070006) (w 0x2b4a00bc00b002e 0x32c0294019895a 0x29424e8db90146 0x6400a8255142e))) (q (q (w 0xc32e84ad0e86 0x1f5400dc523000a 0x143fc837506f6 0x10ac01b8b74803f) (w 0x18472a86eb1d22 0x7d417984770086 0x185c084865d11ba 0x246400689110006)) (q (w 0x33c48380170002 0x600380050012 0x21c0a2805f0611 0x6c00a837306c2) (w 0x143ea40158032 0xde405b801c8033 0x6400a828b166a 0x228c3fc8001003e))))))) (q (q (q (w 0x60038005002e 0x241c30b86b70021 0x1400080030012 0x3444d4001800e) (w 0x400780171132 0xb40008705000e 0x145114001800a 0xcd400988a2801b)) (q (w 0x340008b750ff2 0xc0058005120e 0x2e3828005800e 0x2dd419a8ed701a1) (w 0x226430b8001000a 0x1c00480030016 0x14007800b1136 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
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
  intro h12 h14 h16 h28 h44 h52 h58 h59 h63 h64 h112 h122 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u80 := (R u16 Z777 16)
  have u15 := (R u16 (R u14 (R u12 Z778 12) 14) 16)
  have u8 := (R u16 (R u14 (R u12 Z788 12) 14) 16)
  have u32 := (R u16 (R u14 (R u12 Z789 12) 14) 16)
  have u48 := (R u16 (R u14 (R u12 Z790 12) 14) 16)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2696166 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3983,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1046 21),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2699⟩,⟨⟨Z174,Z4057,Z174,Z174⟩,Z1216,(R u101 Z1995 101),(R u57 Z2925 57)⟩,⟨⟨(R u12 Z515 12),Z4142,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1421,Z2200,(R u128 (R u112 Z3307 112) 128)⟩,⟨Z903,(R u37 (R u1 Z1666 1) 37),(R u128 (R u112 Z2464 112) 128),Z3666⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4001,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1076,(R u37 Z1873 37),Z2769⟩,⟨⟨Z334,(R Z4075 u32 32),Z334,Z334⟩,(R u57 Z1248 57),(R u112 Z2046 112),(R u121 Z3027 121)⟩,⟨⟨(R Z560 u76 76),Z4162,(R Z560 u76 76),(R Z560 u76 76)⟩,(R u21 Z1458 21),Z2257,Z3353⟩,⟨Z934,Z1732,Z2560,Z3774⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4020,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1111 85),Z1905,(R u63 Z2811 63)⟩,⟨⟨(R Z429 u137 137),Z4094,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1325,Z2086,(R u121 Z3137 121)⟩,⟨(R u16 (R u14 Z675 14) 16),(R u14 Z1519 14),(R u101 Z2316 101),Z3505⟩,⟨Z971,Z1763,(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3904 u8 8)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4038,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1159 85),(R u101 Z1941 101),Z2863⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4114,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2150,(R u128 Z3199 128)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1582,(R u112 Z2366 112),Z3611⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1800,Z2677,(R Z3965 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3987 u32 32),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1057 21),Z1847,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z183,Z4061,Z183,Z183⟩,Z1221,(R u101 Z1999 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u12 Z522 12),Z4146,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1427,Z2215,(R u128 (R Z3312 u127 127) 128)⟩,⟨Z920,(R u101 (R u65 Z1692 65) 101),(R u128 (R u112 Z2475 112) 128),Z3690⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4005,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1081 21),(R u37 Z1885 37),Z2777⟩,⟨⟨Z344,Z4080,Z344,Z344⟩,(R u121 Z1268 121),(R u112 Z2052 112),(R u121 Z3040 121)⟩,⟨(R u16 (R u12 Z576 12) 16),(R u85 Z1482 85),(R u112 Z2266 112),Z3427⟩,⟨Z944,Z1749,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3820⟩⟩,⟨⟨⟨Z87,Z4024,Z87,Z87⟩,(R u21 Z1130 21),(R u37 Z1910 37),(R u63 Z2815 63)⟩,⟨⟨(R u65 Z441 65),Z4098,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1336 u122 122),(R u121 Z2102 121),Z3158⟩,⟨(R u16 (R u14 Z684 14) 16),Z1533,Z2325,Z3521⟩,⟨Z981,Z1773,Z2627,(R Z3908 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4043,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1169 85),(R u37 Z1960 37),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u12 Z475 12),Z4119,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1373,(R Z2166 u122 122),(R u63 Z3227 63)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1591,Z2382,Z3633⟩,⟨Z1022,Z1810,Z2682,(R Z3969 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3991,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1062 85),Z1858,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z191 u76 76),(R Z4066 u32 32),(R Z191 u76 76),(R Z191 u76 76)⟩,Z1227,Z2017,(R u121 Z2938 121)⟩,⟨⟨Z550,Z4151,Z550,Z550⟩,Z1435,Z2220,Z3321⟩,⟨Z924,Z1712,(R u57 Z2490 57),Z3706⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4009,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1103 85),(R u101 Z1891 101),Z2792⟩,⟨⟨(R Z401 u80 80),Z4084,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1288,(R u112 Z2057 112),(R u128 Z3097 128)⟩,⟨Z657,(R u85 Z1493 85),(R u37 Z2281 37),Z3489⟩,⟨Z956,Z1753,(R Z2589 u122 122),Z3854⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4029,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1141 21),(R u101 Z1932 101),Z2838⟩,⟨⟨(R u65 Z450 65),Z4104,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1340 u122 122),Z2117,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z761,Z1544,(R u14 Z2339 14),Z3545⟩,⟨Z988,Z1785,Z2642,(R Z3913 u8 8)⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4047,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1182,(R u37 Z1971 37),Z2888⟩,⟨⟨Z479,Z4125,Z479,Z479⟩,Z1386,Z2170,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨Z883,Z1634,(R u112 Z2409 112),Z3642⟩,⟨Z1036,Z1815,Z2687,(R Z3974 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3995,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1068 85),Z1867,Z2765⟩,⟨⟨Z289,(R Z4071 u32 32),Z289,Z289⟩,Z1235,(R u112 Z2042 112),(R u121 Z2942 121)⟩,⟨⟨Z556,Z4156,Z556,Z556⟩,(R Z1446 u76 76),Z2251,Z3326⟩,⟨Z928,Z1727,Z2541,Z3757⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4014,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1107 85),(R u101 Z1896 101),Z2799⟩,⟨⟨(R Z405 u80 80),Z4090,(R Z405 u80 80),(R Z405 u80 80)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u57 Z2074 57),(R u57 Z3111 57)⟩,⟨(R (R Z668 u69 69) u78 78),Z1507,(R u37 Z2291 37),Z3498⟩,⟨Z967,Z1757,Z2594,(R Z3899 u8 8)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4034,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1154 u151 151),(R u101 Z1937 101),(R Z2854 u127 127)⟩,⟨⟨(R u12 Z462 12),Z4109,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1358,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u128 Z3186 128)⟩,⟨(R Z774 u80 80),(R u63 Z1566 63),(R u14 Z2349 14),Z3559⟩,⟨Z995,Z1796,Z2646,(R Z3961 u15 15)⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4052,(R u12 Z156 12),(R u12 Z156 12)⟩,(R (R Z1206 u8 8) u32 32),(R u101 Z1985 101),(R u128 Z2903 128)⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4129,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,Z1390,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u128 Z3303 128)⟩,⟨Z897,(R u128 Z1647 128),(R u112 Z2417 112),Z3651⟩,⟨Z1040,Z1822,Z2693,(R Z3978 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3984,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1049 21),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2700⟩,⟨⟨Z177,Z4058,Z177,Z177⟩,Z1218,(R u101 Z1996 101),(R u57 Z2926 57)⟩,⟨⟨(R u12 Z516 12),Z4143,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1422,Z2205,(R u128 Z3308 128)⟩,⟨Z904,(R u37 (R u1 Z1672 1) 37),(R u128 (R u112 Z2467 112) 128),Z3668⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4002,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1077 21),(R u37 Z1875 37),Z2770⟩,⟨⟨Z335,(R Z4076 u32 32),Z335,Z335⟩,(R u57 Z1251 57),Z2047,(R u121 Z3028 121)⟩,⟨⟨(R Z562 u76 76),Z4163,(R Z562 u76 76),(R Z562 u76 76)⟩,(R Z1470 u157 157),(R u112 Z2260 112),Z3359⟩,⟨Z936,Z1734,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3810⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4021,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1112 85),(R u37 Z1906 37),Z2812⟩,⟨⟨(R u65 Z434 65),Z4095,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1326,(R u121 Z2093 121),(R u121 Z3138 121)⟩,⟨(R u14 Z677 14),(R u14 Z1520 14),(R u101 Z2317 101),Z3506⟩,⟨Z972,Z1765,(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3905 u8 8)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4039,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1166 85),Z1957,Z2869⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4116,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,Z1369,Z2152,(R Z3209 u122 122)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1584,(R u112 Z2367 112),Z3612⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1801,Z2679,(R (R Z3966 u15 15) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3988 u32 32),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 (R Z1059 u5 5) 21),Z1848,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z186,Z4062,Z186,Z186⟩,Z1222,(R u101 Z2000 101),(R u121 Z2935 121)⟩,⟨⟨Z528,Z4148,Z528,Z528⟩,Z1429,Z2217,Z3317⟩,⟨Z921,(R u101 (R u65 Z1698 65) 101),(R u128 (R u112 Z2478 112) 128),Z3691⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4006,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1083 21),(R u37 (R Z1888 u5 5) 37),Z2778⟩,⟨⟨Z346,Z4081,Z346,Z346⟩,(R u121 Z1271 121),(R u112 Z2054 112),(R u121 Z3041 121)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u85 Z1487 85),(R Z2273 u76 76),Z3428⟩,⟨Z945,Z1750,Z2583,Z3823⟩⟩,⟨⟨⟨Z88,Z4026,Z88,Z88⟩,(R u21 Z1131 21),(R u37 Z1911 37),(R u63 Z2823 63)⟩,⟨⟨(R u65 Z443 65),Z4099,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1337 u122 122),(R u121 Z2106 121),Z3166⟩,⟨(R u16 (R u14 Z685 14) 16),Z1537,Z2329,Z3522⟩,⟨Z982,Z1774,Z2630,(R Z3910 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4044,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1170 85),(R u37 Z1961 37),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u14 Z476 14),Z4120,(R u14 Z476 14),(R u14 Z476 14)⟩,Z1375,(R Z2167 u122 122),(R u63 Z3231 63)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1596,(R u63 Z2394 63),Z3635⟩,⟨Z1024,Z1811,Z2683,(R Z3970 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3992,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1064 85),Z1859,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z247,(R Z4067 u32 32),Z247,Z247⟩,Z1228,Z2023,(R u121 Z2939 121)⟩,⟨⟨Z551,Z4152,Z551,Z551⟩,Z1438,Z2221,Z3322⟩,⟨Z925,Z1723,Z2511,Z3752⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4010,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1104 85),(R u101 Z1892 101),Z2796⟩,⟨⟨Z402,Z4087,Z402,Z402⟩,Z1293,Z2064,(R Z3102 u122 122)⟩,⟨Z660,Z1496,(R u37 Z2284 37),Z3491⟩,⟨Z957,Z1754,(R Z2591 u122 122),Z3866⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4030,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1142 21),(R u101 Z1933 101),Z2839⟩,⟨⟨Z455,Z4106,Z455,Z455⟩,Z1341,Z2124,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z771 u80 80),(R Z1550 u78 78),Z2346,Z3546⟩,⟨Z989,Z1787,Z2643,(R Z3914 u8 8)⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4048,(R u12 Z150 12),(R u12 Z150 12)⟩,Z1189,(R u37 Z1972 37),(R u128 Z2893 128)⟩,⟨⟨Z495,Z4126,Z495,Z495⟩,Z1387,Z2181,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z894,(R u128 Z1636 128),(R u112 Z2412 112),Z3644⟩,⟨Z1037,Z1817,Z2688,(R Z3975 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3996,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1069 85),Z1868,Z2766⟩,⟨⟨Z292,(R Z4072 u32 32),Z292,Z292⟩,(R u57 Z1239 57),Z2043,(R u121 Z2943 121)⟩,⟨⟨Z557,Z4157,Z557,Z557⟩,Z1447,Z2252,Z3327⟩,⟨Z929,Z1728,Z2547,Z3767⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4017,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1108 85),(R u101 Z1898 101),Z2802⟩,⟨⟨Z406,Z4091,Z406,Z406⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u57 Z2076 57),(R u57 Z3112 57)⟩,⟨(R (R Z669 u69 69) u78 78),(R u14 Z1510 14),(R Z2299 u173 173),Z3500⟩,⟨Z968,Z1758,Z2606,(R Z3900 u8 8)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4035 u32 32),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1156 85),(R u101 Z1938 101),(R Z2856 u127 127)⟩,⟨⟨(R u12 Z463 12),Z4110,(R u12 Z463 12),(R u12 Z463 12)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u128 Z3188 128)⟩,⟨(R Z775 u80 80),(R u63 Z1571 63),(R u112 Z2356 112),Z3560⟩,⟨Z1001,Z1797,Z2674,(R Z3962 u15 15)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4053,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1213,(R u101 Z1986 101),Z2908⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4130,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,Z1391,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u128 (R u112 Z3304 112) 128)⟩,⟨Z898,(R u128 Z1650 128),Z2421,Z3661⟩,⟨Z1041,Z1825,Z2694,(R Z3979 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3985,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1050 21),Z1845,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z179,Z4059,Z179,Z179⟩,Z1219,(R u101 Z1997 101),(R u57 Z2927 57)⟩,⟨⟨(R u12 Z520 12),Z4144,(R u12 Z520 12),(R u12 Z520 12)⟩,Z1424,Z2206,(R u128 (R u112 Z3309 112) 128)⟩,⟨Z906,(R u37 (R u1 Z1677 1) 37),(R u128 (R u112 Z2469 112) 128),Z3670⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4003,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1078 21),(R u37 Z1879 37),Z2771⟩,⟨⟨Z336,(R Z4077 u32 32),Z336,Z336⟩,Z1256,(R u112 Z2048 112),(R u121 Z3029 121)⟩,⟨⟨(R u12 Z567 12),Z4165,(R u12 Z567 12),(R u12 Z567 12)⟩,(R u85 Z1475 85),(R u112 Z2261 112),Z3378⟩,⟨Z941,Z1735,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3816⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4022,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1128,(R u37 Z1907 37),Z2813⟩,⟨⟨(R u65 Z437 65),Z4096,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1328,(R u121 Z2096 121),(R u121 Z3150 121)⟩,⟨(R u16 (R u14 Z682 14) 16),Z1527,(R u101 Z2320 101),Z3517⟩,⟨Z979,Z1770,(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3906 u8 8)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4040,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1167 85),Z1958,Z2875⟩,⟨⟨(R u12 Z473 12),Z4117,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1370,Z2161,(R u63 Z3225 63)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1585,(R u112 Z2369 112),Z3613⟩,⟨Z1016,Z1808,Z2680,(R Z3967 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3989,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1060 85),Z1852,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z188 u76 76),Z4063,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1225,Z2009,(R u121 Z2936 121)⟩,⟨⟨Z532,Z4149,Z532,Z532⟩,Z1431,Z2218,Z3318⟩,⟨Z922,(R u101 (R u65 Z1703 65) 101),(R u112 (R Z2483 u80 80) 112),Z3696⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4007,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1085 21),(R u101 Z1889 101),Z2790⟩,⟨⟨(R Z349 u69 69),Z4082,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1274 121),(R u112 Z2055 112),Z3052⟩,⟨Z618,(R u85 Z1488 85),Z2276,Z3430⟩,⟨Z946,Z1751,Z2586,Z3824⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4027,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1133 21),(R u37 Z1913 37),(R u63 Z2824 63)⟩,⟨⟨(R u65 Z447 65),Z4100,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1338 u122 122),(R u121 Z2109 121),Z3178⟩,⟨(R u16 (R u14 Z687 14) 16),Z1539,Z2335,Z3524⟩,⟨Z983,Z1775,Z2639,(R Z3911 u8 8)⟩⟩,⟨⟨⟨Z139,Z4045,Z139,Z139⟩,(R u85 Z1171 85),(R u37 Z1969 37),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u14 Z477 14),Z4121,(R u14 Z477 14),(R u14 Z477 14)⟩,Z1381,(R Z2168 u122 122),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1601 u127 127),(R u63 Z2399 63),Z3639⟩,⟨Z1028,Z1813,Z2685,(R Z3971 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3993,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1065 85),Z1865,Z2753⟩,⟨⟨(R (R Z270 u5 5) u8 8),(R Z4068 u32 32),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,Z1230,(R (R Z2033 u8 8) u48 48),(R u121 Z2940 121)⟩,⟨⟨Z554,Z4154,Z554,Z554⟩,(R Z1444 u76 76),Z2222,Z3323⟩,⟨Z926,Z1724,(R u121 Z2516 121),Z3755⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4012,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1105 85),(R u101 Z1894 101),Z2797⟩,⟨⟨(R Z403 u80 80),Z4088,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1305,(R u57 Z2067 57),Z3105⟩,⟨(R (R Z665 u69 69) u78 78),Z1500,(R u37 Z2287 37),Z3495⟩,⟨Z959,Z1755,(R Z2592 u122 122),Z3868⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4031,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1143 21),(R u101 Z1934 101),Z2851⟩,⟨⟨Z459,Z4107,Z459,Z459⟩,Z1352,Z2135,(R (R Z3182 u64 64) u190 190)⟩,⟨(R Z772 u80 80),(R Z1551 u78 78),(R u14 Z2347 14),Z3551⟩,⟨Z990,Z1788,Z2644,(R Z3915 u8 8)⟩⟩,⟨⟨⟨Z151,(R Z4050 u32 32),Z151,Z151⟩,Z1195,(R u37 Z1974 37),(R u128 Z2894 128)⟩,⟨⟨Z505,Z4127,Z505,Z505⟩,Z1388,Z2183,(R (R u63 (R Z3237 u59 59) 63) u191 191)⟩,⟨Z895,(R u128 Z1639 128),(R u112 Z2413 112),Z3645⟩,⟨Z1038,Z1818,Z2689,(R Z3976 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3997,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1073 85),Z1869,Z2767⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z4073 u32 32),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u57 Z1242 57),Z2044,(R u121 Z2944 121)⟩,⟨⟨Z558,Z4158,Z558,Z558⟩,(R u21 Z1449 21),(R u112 Z2254 112),Z3328⟩,⟨Z930,Z1729,Z2548,Z3769⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4018,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1109 85),(R u101 Z1901 101),Z2803⟩,⟨⟨(R u1 Z408 1),Z4092,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u57 Z2080 57),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u16 (R u14 Z672 14) 16),(R u14 Z1517 14),(R u101 Z2310 101),Z3501⟩,⟨Z969,Z1760,Z2610,(R Z3901 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4036,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1157 85),(R u101 Z1939 101),Z2859⟩,⟨⟨Z469,Z4111,Z469,Z469⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3192⟩,⟨Z776,(R (R Z1574 u15 15) u32 32),(R u112 Z2358 112),Z3608⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1798,Z2675,(R Z3963 u15 15)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4054,(R Z164 u8 8),(R Z164 u8 8)⟩,Z1214,(R u101 Z1987 101),(R u57 Z2923 57)⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4131,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,Z1392,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u128 Z3305 128)⟩,⟨Z899,(R Z1653 u80 80),Z2426,Z3663⟩,⟨(R u21 Z1044 21),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2695,Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3986,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1052 21),Z1846,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z180,Z4060,Z180,Z180⟩,Z1220,(R u101 Z1998 101),(R u57 Z2928 57)⟩,⟨⟨(R u12 Z521 12),Z4145,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1425,Z2211,(R u128 (R u112 Z3310 112) 128)⟩,⟨Z908,(R u37 (R u1 Z1678 1) 37),(R u128 (R u112 Z2473 112) 128),Z3689⟩⟩,⟨⟨⟨Z35,Z4004,Z35,Z35⟩,(R u21 Z1080 21),(R u37 Z1880 37),Z2776⟩,⟨⟨Z343,Z4079,Z343,Z343⟩,(R u121 Z1265 121),Z2049,(R u121 Z3039 121)⟩,⟨(R u16 (R u12 Z570 12) 16),(R u85 Z1481 85),Z2263,Z3422⟩,⟨Z943,Z1737,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3817⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4023,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1129,(R u37 Z1908 37),(R u63 Z2814 63)⟩,⟨⟨(R u65 Z440 65),Z4097,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1331,(R u121 Z2100 121),(R Z3155 u127 127)⟩,⟨(R u16 (R u14 Z683 14) 16),Z1530,(R u101 Z2322 101),Z3519⟩,⟨Z980,Z1771,(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3907 u8 8)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4042,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1168 85),(R u37 Z1959 37),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u12 Z474 12),Z4118,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1372,(R Z2164 u122 122),(R u63 Z3226 63)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1587,Z2372,Z3632⟩,⟨Z1020,Z1809,Z2681,(R Z3968 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3990,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1061 85),Z1853,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z189 u76 76),(R Z4065 u32 32),(R Z189 u76 76),(R Z189 u76 76)⟩,Z1226,Z2011,(R u121 Z2937 121)⟩,⟨⟨(R Z538 u15 15),Z4150,(R Z538 u15 15),(R Z538 u15 15)⟩,Z1433,Z2219,Z3319⟩,⟨Z923,(R u101 (R u65 Z1704 65) 101),Z2488,Z3703⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4008,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1102 u150 150),(R u101 Z1890 101),Z2791⟩,⟨⟨(R Z400 u80 80),Z4083,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u121 Z1277 121),Z2056,(R u128 Z3096 128)⟩,⟨Z656,(R u85 Z1490 85),(R u37 Z2278 37),Z3488⟩,⟨Z954,Z1752,(R Z2588 u122 122),Z3825⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4028,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1140 21),(R Z1931 u166 166),Z2829⟩,⟨⟨(R u65 Z449 65),Z4103,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1339 u122 122),Z2112,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R u14 Z696 14) u142 142),Z1541,(R u14 Z2336 14),Z3525⟩,⟨Z985,Z1782,Z2641,(R Z3912 u8 8)⟩⟩,⟨⟨⟨Z141,Z4046,Z141,Z141⟩,Z1180,(R u37 Z1970 37),(R u128 Z2887 128)⟩,⟨⟨(R u14 Z478 14),Z4122,(R u14 Z478 14),(R u14 Z478 14)⟩,Z1384,(R Z2169 u122 122),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1603 u127 127),(R (R Z2404 u15 15) u48 48),Z3641⟩,⟨Z1029,Z1814,Z2686,(R Z3973 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3994,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1066 85),Z1866,Z2764⟩,⟨⟨Z285,(R Z4069 u32 32),Z285,Z285⟩,Z1231,(R (R Z2035 u8 8) u48 48),(R u121 Z2941 121)⟩,⟨⟨Z555,Z4155,Z555,Z555⟩,(R Z1445 u76 76),(R u112 Z2250 112),Z3325⟩,⟨Z927,Z1726,Z2537,Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4013,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1106 85),(R u101 Z1895 101),Z2798⟩,⟨⟨(R Z404 u80 80),Z4089,(R Z404 u80 80),(R Z404 u80 80)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u57 Z2070 57),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R (R Z666 u69 69) u78 78),(R u14 Z1506 14),(R u37 Z2290 37),Z3496⟩,⟨Z962,Z1756,(R Z2593 u122 122),(R Z3898 u8 8)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4032,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1144 21),(R u101 Z1936 101),(R Z2853 u127 127)⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4108,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,Z1353,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z773 u80 80),Z1553,(R u14 Z2348 14),Z3557⟩,⟨Z992,Z1791,Z2645,(R Z3916 u8 8)⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4051,(R u12 Z155 12),(R u12 Z155 12)⟩,(R (R Z1203 u8 8) u32 32),(R Z1983 u167 167),(R u128 Z2900 128)⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4128,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,Z1389,Z2188,(R u128 (R u112 Z3302 112) 128)⟩,⟨Z896,(R u128 Z1641 128),(R u112 Z2415 112),Z3649⟩,⟨Z1039,Z1819,Z2692,(R Z3977 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3998,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 (R Z1075 u69 69) 85),Z1870,Z2768⟩,⟨⟨Z331,(R Z4074 u32 32),Z331,Z331⟩,(R u57 Z1245 57),(R u112 Z2045 112),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z559 u76 76),Z4159,(R Z559 u76 76),(R Z559 u76 76)⟩,(R u21 Z1452 21),(R u112 Z2255 112),Z3351⟩,⟨Z932,Z1730,Z2551,Z3773⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4019 u32 32),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1110 85),(R u101 (R Z1904 u69 69) 101),Z2806⟩,⟨⟨(R u1 Z414 1),Z4093,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1316,(R u57 Z2083 57),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u16 (R u14 Z674 14) 16),Z1518,(R u101 Z2311 101),Z3503⟩,⟨Z970,Z1761,Z2613,(R (R Z3903 u8 8) u32 32)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4037,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1158 85),(R u101 Z1940 101),Z2862⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4112,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2148,Z3193⟩,⟨Z830,Z1580,Z2361,Z3610⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1799,Z2676,(R Z3964 u15 15)⟩⟩,⟨⟨⟨Z173,Z4055,Z173,Z173⟩,Z1215,(R u101 Z1988 101),(R u57 Z2924 57)⟩,⟨⟨Z512,Z4141,Z512,Z512⟩,Z1393,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u128 (R u112 Z3306 112) 128)⟩,⟨Z901,Z1659,(R u112 Z2463 112),Z3665⟩,⟨(R u21 Z1045 21),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2698,Z3982⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
