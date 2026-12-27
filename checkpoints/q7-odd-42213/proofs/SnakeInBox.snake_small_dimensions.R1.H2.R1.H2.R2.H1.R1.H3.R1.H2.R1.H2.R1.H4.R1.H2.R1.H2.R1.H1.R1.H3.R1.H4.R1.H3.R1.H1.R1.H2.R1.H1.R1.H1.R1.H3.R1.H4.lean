import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2749243 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3416479) (lf 286727) (lf 286727)) (lf 1417379) (lf 123709085556881) (lf 62129722695729)) (node (node (lf 927837191354318991) (lf 12215148598) (lf 927837191354318991) (lf 927837191354318991)) (lf 4094074917) (lf 6376104027) (lf 17181909208)) (node (node (lf 14563942551) (lf 14227767363) (lf 14563942551) (lf 14563942551)) (lf 8523341879) (lf 123710025097375) (lf 1157564759124345056)) (node (lf 6509830161) (lf 12101460473105837752328) (lf 7047258153) (lf 3342667))) (node (node (node (lf 2483101701) (lf 98965710602256) (lf 2483101701) (lf 2483101701)) (lf 15906250925) (lf 1744981) (lf 9445818464107210014896)) (node (node (lf 14161207443) (lf 1925283) (lf 14161207443) (lf 14161207443)) (lf 450613) (lf 53332555767885) (lf 2072701)) (node (node (lf 120407194837147) (lf 16912449603) (lf 120407194837147) (lf 120407194837147)) (lf 860289795624386718) (lf 106389051217826615441096736) (lf 3211543)) (node (lf 1368227) (lf 6241755205) (lf 893035) (lf 3178845))) (node (node (node (lf 10134560903) (lf 10469531676) (lf 10134560903) (lf 10134560903)) (lf 11745419407) (lf 103367511432038389123694614) (lf 811091)) (node (node (lf 14295474309) (lf 125355600674856) (lf 14295474309) (lf 14295474309)) (lf 12819325107) (lf 139103322218701) (lf 1153060608667254972)) (node (node (lf 14832345229) (lf 15772336214) (lf 14832345229) (lf 14832345229)) (lf 1630403) (lf 9445746397716005126304) (lf 3211569)) (node (lf 125906229502117) (lf 7449747535) (lf 110016382146554406048989228) (lf 3457381))) (node (node (node (lf 9731907717) (lf 10603749406) (lf 9731907717) (lf 9731907717)) (lf 132503030849681) (lf 8120901719) (lf 8389566549)) (node (node (lf 12282224791) (lf 131953475846196) (lf 12282224791) (lf 12282224791)) (lf 8389107757) (lf 69825498701855) (lf 1153061709118554302)) (node (node (lf 7010483411371519295630) (lf 138553766936676) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1026932878448541828) (lf 16040927431) (lf 3522881)) (node (lf 3288670245) (lf 14966972559) (lf 13503521126143666798638) (lf 3359091)))) (node (node (node (node (lf 9518817198302440767492) (lf 3539325) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1532079) (lf 1728595) (lf 13577312605488510795824)) (node (node (lf 7674566190327676371080) (lf 1597603) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1499191) (lf 14967087323) (lf 8523849851)) (node (node (lf 1777801) (lf 15033172035) (lf 1777801) (lf 1777801)) (lf 69823216705591) (lf 140202699612319) (lf 3227907)) (node (lf 10805829777) (lf 12175328519692063703106) (lf 8121032745) (lf 3424597))) (node (node (node (lf 1122437) (lf 117657408552976) (lf 1122437) (lf 1122437)) (lf 15906349229) (lf 12544308436063486623812) (lf 9445818463007429755056)) (node (node (lf 1482899) (lf 16644333688) (lf 1482899) (lf 1482899)) (lf 991287) (lf 53332555702301) (lf 14020088513050138345532)) (node (node (lf 837756402579759250) (lf 117661971955796) (lf 837756402579759250) (lf 837756402579759250)) (lf 516129) (lf 12986944727638820388896) (lf 3391773)) (node (lf 55528357437477) (lf 14027432133) (lf 1941739) (lf 3375457))) (node (node (node (lf 13355835527) (lf 123155772080156) (lf 13355835527) (lf 13355835527)) (lf 16040452239) (lf 122609976533143) (lf 2056419)) (node (node (lf 1237015) (lf 136350717116456) (lf 1237015) (lf 1237015)) (lf 16845856923) (lf 139103053717661) (lf 14093884496544902529086)) (node (node (lf 34636696870935) (lf 139652339056726) (lf 34636696870935) (lf 34636696870935)) (lf 5704884293) (lf 13060772240729089523746) (lf 3506485)) (node (lf 1368103) (lf 5302181903) (lf 132507057823917) (lf 3309933))) (node (node (node (lf 1155085) (lf 123155906297886) (lf 1155085) (lf 1155085)) (lf 132503030800529) (lf 8120967257) (lf 7852433461)) (node (node (lf 14429905047) (lf 12214362166) (lf 14429905047) (lf 14429905047)) (lf 139100906021045) (lf 69825364418639) (lf 141304359002361)) (node (node (lf 8191210140627843072142) (lf 16643981419) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 5839052807) (lf 16040648871) (lf 3227975)) (node (lf 128104447402149) (lf 7583965263) (lf 140203907735759) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (lf 3288703013) (lf 6107619411) (lf 141303419363565)) (node (node (lf 1204243) (lf 14362632278) (lf 1204243) (lf 1204243)) (lf 105015642841255) (lf 16846119067) (lf 8523833403)) (node (node (lf 32437673631771) (lf 876611) (lf 32437673631771) (lf 32437673631771)) (lf 69823216607263) (lf 9371954918371161194702) (lf 3350935)) (node (lf 15100813457) (lf 1695939) (lf 16712081641) (lf 3359063))) (node (node (node (lf 11074117765) (lf 138548129792016) (lf 11074117765) (lf 11074117765)) (lf 7449485359) (lf 990910679573217476) (lf 958547)) (node (node (lf 14295670931) (lf 17046986878) (lf 14295670931) (lf 14295670931)) (lf 991273) (lf 68725718556701) (lf 139105067180221)) (node (node (lf 1286173) (lf 15772319828) (lf 1286173) (lf 1286173)) (lf 401441) (lf 141302345490649) (lf 3326245)) (node (lf 55528894275589) (lf 14832738501) (lf 1941613) (lf 3490145))) (node (node (node (lf 7305658333200028598407) (lf 136349911810076) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288703017) (lf 999917878962077846) (lf 1859763)) (node (node (lf 47832447049751) (lf 12080144436) (lf 47832447049751) (lf 47832447049751)) (lf 4094124061) (lf 53332690034775) (lf 141304358985967)) (node (node (lf 86441664369572614550765582) (lf 131956428636256) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 6778560517) (lf 107598678076773038304280612) (lf 3359035)) (node (lf 11745435815) (lf 14027448519) (lf 139104127590605) (lf 3342703))) (node (node (node (lf 95118293082253) (lf 136350046027806) (lf 95118293082253) (lf 95118293082253)) (lf 3959857203) (lf 136904298930391) (lf 8523800663)) (node (node (lf 100615985488007) (lf 123157516910646) (lf 100615985488007) (lf 100615985488007)) (lf 139100905971869) (lf 105785658228184424664121374) (lf 141304358969569)) (node (node (lf 2214846493) (lf 17047576702) (lf 2214846493) (lf 2214846493)) (lf 13893165191) (lf 130857454583974) (lf 3457353)) (node (lf 1044931881915957412) (lf 62128917192781) (lf 17114718383) (lf 3449251)))) (node (node (node (node (lf 1597587) (lf 85771570872336) (lf 1597587) (lf 1597587)) (lf 7315234829) (lf 14698602707) (lf 141303419347121)) (node (node (lf 1269907) (lf 15302156388) (lf 1269907) (lf 1269907)) (lf 104465887019158) (lf 68725987057755) (lf 17114816731)) (node (node (lf 10404369013426366930962) (lf 16107044931) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 105015642808479) (lf 9371950412022486253726) (lf 3514795)) (node (lf 319523) (lf 1053962173398220994) (lf 132506789388457) (lf 3490135))) (node (node (node (lf 1105927) (lf 10940022812) (lf 1105927) (lf 1105927)) (lf 12819243183) (lf 103366625961301253300994070) (lf 974899)) (node (node (lf 1482885) (lf 13087604776) (lf 1482885) (lf 1482885)) (lf 12819341499) (lf 139103053766869) (lf 1153060609606910172)) (node (node (lf 10805813403) (lf 139652204838996) (lf 10805813403) (lf 10805813403)) (lf 581699) (lf 141302345474265) (lf 3244331)) (node (lf 125905692598437) (lf 14832738445) (lf 68727060930637) (lf 3342691))) (node (node (node (lf 2751602697) (lf 10940039198) (lf 2751602697) (lf 2751602697)) (lf 7583703057) (lf 5973401685) (lf 8121131109)) (node (node (lf 10671546515) (lf 123157382692916) (lf 10671546515) (lf 10671546515)) (lf 4094074925) (lf 69825498701911) (lf 141304358887615)) (node (node (lf 122608365609119) (lf 15301697636) (lf 122608365609119) (lf 122608365609119)) (lf 125908377247941) (lf 1062977070778040484) (lf 3408193)) (node (lf 12282355879) (lf 14966972615) (lf 9298240007368015970476) (lf 3457393))) (node (node (node (lf 113810124972175) (lf 11275624488) (lf 113810124972175) (lf 113810124972175)) (lf 12550856883) (lf 15101272277) (lf 13872496543863466164312)) (node (node (lf 1319063) (lf 131953610063926) (lf 1319063) (lf 1319063)) (lf 1564735) (lf 123710025162959) (lf 141304224686305)) (node (node (lf 6509830175) (lf 138555109113976) (lf 6509830175) (lf 6509830175)) (lf 7047012421) (lf 7584161893) (lf 3195211)) (node (lf 385069) (lf 62128917192721) (lf 62129856946281) (lf 3187075))))) (node (node (node (node (node (lf 548871) (lf 3441021) (lf 548871) (lf 548871)) (lf 1532077) (lf 132506252353681) (lf 62129722499121)) (node (node (lf 927837191354310790) (lf 548899) (lf 927837191354310790) (lf 927837191354310790)) (lf 11363716799950764785700) (lf 8255152219) (lf 16712007896)) (node (node (lf 14563860617) (lf 14228676692) (lf 14563860617) (lf 14563860617)) (lf 4228243487) (lf 140202833862815) (lf 1157564758855909600)) (node (lf 10805829789) (lf 12101532535097922191368) (lf 8121098345) (lf 3359055))) (node (node (node (lf 4630585349) (lf 100065222246416) (lf 4630585349) (lf 4630585349)) (lf 12684992677) (lf 102762974726248130400632900) (lf 8892402629997261095088)) (node (node (lf 12013756563) (lf 16107044899) (lf 12013756563) (lf 12013756563)) (lf 3691421737) (lf 68725987057749) (lf 14020088513050675347548)) (node (node (lf 120407060603027) (lf 16913031292) (lf 120407060603027) (lf 120407060603027)) (lf 1144019321196298414) (lf 12986944728738600517664) (lf 3227927)) (node (lf 1466531) (lf 7315497029) (lf 909419) (lf 3277149))) (node (node (node (lf 11208302727) (lf 13087506460) (lf 11208302727) (lf 11208302727)) (lf 16040452263) (lf 119311441748119) (lf 811059)) (node (node (lf 14295670941) (lf 11275165736) (lf 14295670941) (lf 14295670941)) (lf 12819325083) (lf 123709890863261) (lf 2089087)) (node (node (lf 8117414157133615939724) (lf 131955757547606) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1728707) (lf 9445746397715736690848) (lf 3375413)) (node (lf 125906229436549) (lf 5436465167) (lf 110016824881924623630434348) (lf 3506533))) (node (node (node (lf 11342520453) (lf 13087522846) (lf 11342520453) (lf 11342520453)) (lf 97318390276241) (lf 6510288981) (lf 8389566517)) (node (node (lf 14429708439) (lf 136351522422836) (lf 14429708439) (lf 14429708439)) (lf 8389107741) (lf 69825364451415) (lf 1153061709118423230)) (node (node (lf 8191075032088930599054) (lf 139653278580836) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1026937276495052932) (lf 16040927399) (lf 3547567)) (node (lf 2751766537) (lf 16040714383) (lf 17114734831) (lf 3391859)))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (lf 1532067) (lf 5839167571) (lf 13577312605488242360368)) (node (node (lf 7674638247921714299016) (lf 14227767331) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4228309015) (lf 14832853147) (lf 8389615707)) (node (node (lf 118757994446984) (lf 15033983072) (lf 118757994446984) (lf 118757994446984)) (lf 69823216705567) (lf 140202699579599) (lf 3252619)) (node (lf 15100813471) (lf 1695949) (lf 16175145189) (lf 3473749))) (node (node (node (lf 11074084997) (lf 125353990062096) (lf 11074084997) (lf 11074084997)) (lf 8707709976289488437388) (lf 12544308438262509879364) (lf 974965)) (node (node (lf 1745043) (lf 16912449571) (lf 1745043) (lf 1745043)) (lf 434217) (lf 68725987057693) (lf 114852565098911132447113276)) (node (node (lf 981871590655615122) (lf 123159530176596) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228259873) (lf 141302345490653) (lf 3440925)) (node (lf 55528894308389) (lf 14832771277) (lf 1958123) (lf 3408225))) (node (node (node (lf 11208417415) (lf 125354795368476) (lf 11208417415) (lf 11208417415)) (lf 1450033) (lf 999917878962176198) (lf 2056403)) (node (node (lf 47830836371475) (lf 138549740404776) (lf 47830836371475) (lf 47830836371475)) (lf 9224227824150620029082) (lf 139103053652125) (lf 14093884496544902398014)) (node (node (lf 52228882915351) (lf 125359358771296) (lf 52228882915351) (lf 52228882915351)) (lf 6778626117) (lf 1876195) (lf 3522869)) (node (lf 10846892702916925472774) (lf 7449862223) (lf 139104396091597) (lf 3342701))) (node (node (node (lf 24740957921293) (lf 125354929586206) (lf 24740957921293) (lf 24740957921293)) (lf 1080961229026328720) (lf 123709622509781) (lf 8523817079)) (node (node (lf 100615985488019) (lf 13087719478) (lf 100615985488019) (lf 100615985488019)) (lf 139100906021021) (lf 52232641437727) (lf 141304359002353)) (node (node (lf 8191210140077751713934) (lf 16644923512) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 12027664488512300269574) (lf 130857454813382) (lf 3375433)) (node (lf 128104984289447) (lf 62128917192783) (lf 140203907735727) (lf 3375481)))) (node (node (node (node (lf 1335431) (lf 3473791) (lf 1335431) (lf 1335431)) (lf 7315267629) (lf 5839151123) (lf 132507192107185)) (node (node (lf 1812127763) (lf 15033172003) (lf 1812127763) (lf 1812127763)) (lf 105015642841239) (lf 9224371956933029675162) (lf 17114833147)) (node (node (lf 50029859676187) (lf 1925187) (lf 50029859676187) (lf 50029859676187)) (lf 105015911309471) (lf 8265145767599913156766) (lf 3416479)) (node (lf 1008894837821505680) (lf 1794255) (lf 16175145129) (lf 3408215))) (node (node (node (lf 1351813) (lf 139647641436176) (lf 1351813) (lf 1351813)) (lf 7449600047) (lf 1761367) (lf 1007735)) (node (node (lf 1286277) (lf 98967321215016) (lf 1286277) (lf 1286277)) (lf 4228358203) (lf 105180088500219139439820828) (lf 141304224653501)) (node (node (lf 51131384569869) (lf 131955623329876) (lf 51131384569869) (lf 51131384569869)) (lf 1441185969645944864) (lf 123710025113761) (lf 3227943)) (node (lf 88253503491431971867082756) (lf 15906480325) (lf 68727060930661) (lf 3514795))) (node (node (node (lf 1122313) (lf 138548935098396) (lf 1122313) (lf 1122313)) (lf 7583703085) (lf 999917328870719638) (lf 1728691)) (node (node (lf 47832446984199) (lf 13087703092) (lf 47832446984199) (lf 47832446984199)) (lf 8389107771) (lf 69825498701915) (lf 141304358985951)) (node (node (lf 88521357615255) (lf 136354475212896) (lf 88521357615255) (lf 88521357615255)) (lf 55531042086981) (lf 107598678058756990325784612) (lf 3391803)) (node (lf 100616656707719) (lf 14966989007) (lf 139104127590573) (lf 3375473))) (node (node (node (lf 918828892453707908) (lf 138549069316126) (lf 918828892453707908) (lf 918828892453707908)) (lf 3959873587) (lf 15101272279) (lf 8523800631)) (node (node (lf 118208171532423) (lf 125356540198966) (lf 118208171532423) (lf 118208171532423)) (lf 139100905906333) (lf 123710025195735) (lf 141304358904033)) (node (node (lf 53328528793629) (lf 136355548954736) (lf 53328528793629) (lf 53328528793629)) (lf 14430036103) (lf 130857051930790) (lf 3490121)) (node (lf 1044928033423917192) (lf 7584096337) (lf 16040714415) (lf 3473785)))) (node (node (node (node (lf 873787397950718084) (lf 86871082516496) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879686309) (lf 14430134419) (lf 132507057660081)) (node (node (lf 1466515) (lf 876579) (lf 1466515) (lf 1466515)) (lf 100617260679318) (lf 53332555816989) (lf 17114816699)) (node (node (lf 10404369013426501148690) (lf 16107724912) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 140200551833775) (lf 1843297) (lf 3547567)) (node (lf 417827) (lf 1679437) (lf 136904835899561) (lf 3539287))) (node (node (node (lf 1543577607) (lf 92369446043676) (lf 1543577607) (lf 1543577607)) (lf 11879702671) (lf 103367511432038939215151126) (lf 1007715)) (node (node (lf 1745029) (lf 116559507521576) (lf 1745029) (lf 1745029)) (lf 12685107379) (lf 139103053766813) (lf 1153060609606910140)) (node (node (lf 103914654638235) (lf 123159664394326) (lf 103914654638235) (lf 103914654638235)) (lf 680003) (lf 141302345441441) (lf 3260715)) (node (lf 99517145063557) (lf 1695823) (lf 68727060930605) (lf 3375461))) (node (node (node (lf 9731907719) (lf 92369580261406) (lf 9731907719) (lf 9731907719)) (lf 91882494582086001678942224) (lf 66526426882133) (lf 8121131093)) (node (node (lf 12282159251) (lf 125356405981236) (lf 12282159251) (lf 12282159251)) (lf 4094074909) (lf 53332690001951) (lf 141304358756543)) (node (node (lf 122606218076311) (lf 15772450916) (lf 122606218076311) (lf 122606218076311)) (lf 125907840311429) (lf 1044961022799544484) (lf 3440961)) (node (lf 12282290311) (lf 16040714439) (lf 1957999) (lf 3482023))) (node (node (node (lf 96217938911367) (lf 12080021539) (lf 96217938911367) (lf 96217938911367)) (lf 12282388627) (lf 16711885013) (lf 141303956185305)) (node (node (lf 1237129) (lf 136351656640566) (lf 1237129) (lf 1237129)) (lf 8523341883) (lf 140202833862871) (lf 141303956250849)) (node (node (lf 2214830097) (lf 139654620758136) (lf 2214830097) (lf 2214830097)) (lf 4765294601) (lf 62129454227497) (lf 3244363)) (node (lf 483373) (lf 132506252353743) (lf 62129856946257) (lf 3219847))))) (node (node (node (node (node (lf 286739) (lf 3473789) (lf 286739) (lf 286739)) (lf 1925293) (lf 1080987069898670284) (lf 13577312605488510992464)) (node (node (lf 82209907429036952849072140) (lf 1597475) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12685058213) (lf 8255135771) (lf 140754200363224)) (node (node (lf 1319049) (lf 14362001475) (lf 1319049) (lf 1319049)) (lf 8523341871) (lf 140202699612375) (lf 1157563659344281824)) (node (lf 88521357631633) (lf 12101532535098593296392) (lf 66528037642281) (lf 3375445))) (node (node (node (lf 4630618117) (lf 9664225296) (lf 4630618117) (lf 4630618117)) (lf 11611185293) (lf 12544200349672429731908) (lf 9445818464107209818288)) (node (node (lf 14161240211) (lf 16107462768) (lf 14161240211) (lf 14161240211)) (lf 8120623157) (lf 53332555767837) (lf 14020088513050675347516)) (node (node (lf 120409073885339) (lf 17046683715) (lf 120409073885339) (lf 120409073885339)) (lf 1144019321196232862) (lf 12986944728738600452128) (lf 3326231)) (node (lf 1859747) (lf 7315628109) (lf 876643) (lf 3211615))) (node (node (node (lf 13355786375) (lf 116558702215196) (lf 13355786375) (lf 13355786375)) (lf 12819226767) (lf 122610110881991) (lf 679987)) (node (node (lf 14295670917) (lf 15771959336) (lf 14295670917) (lf 14295670917)) (lf 16845889723) (lf 139103322218653) (lf 69827243663455)) (node (node (lf 1302559) (lf 136353804124246) (lf 1302559) (lf 1302559)) (lf 1859779) (lf 9445746396616225063072) (lf 3391797)) (node (lf 8412490009117514285188) (lf 6375989319) (lf 110016824868412175078228012) (lf 3178861))) (node (node (node (lf 11342585993) (lf 116558836432926) (lf 11342585993) (lf 11342585993)) (lf 132503030833321) (lf 66526963769429) (lf 7852564565)) (node (node (lf 12282159239) (lf 138550545711156) (lf 12282159239) (lf 12282159239)) (lf 68723570810909) (lf 52232909938719) (lf 1153061708313116862)) (node (node (lf 8191210140627843104918) (lf 16107044971) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1630279) (lf 15637995687) (lf 3227973)) (node (lf 3288670217) (lf 1712209) (lf 16175194319) (lf 3424627)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (lf 1053944579064430754) (lf 6107603027) (lf 13577312604388730732592)) (node (node (lf 7674638256168252850312) (lf 14228414548) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 34638307680279) (lf 14967070875) (lf 8389615675)) (node (node (lf 1269787) (lf 15301640259) (lf 1269787) (lf 1269787)) (lf 69823216672815) (lf 122609976598687) (lf 3293443)) (node (lf 10805813393) (lf 1679555) (lf 16712016101) (lf 3490133))) (node (node (node (lf 13221568645) (lf 131951059927056) (lf 13221568645) (lf 13221568645)) (lf 1433647) (lf 12544308438262711230532) (lf 1007733)) (node (node (lf 12147990675) (lf 16912769148) (lf 12147990675) (lf 12147990675)) (lf 991285) (lf 68725718556749) (lf 14020088509751603462204)) (node (node (lf 981886983818403986) (lf 125358553464916) (lf 981886983818403986) (lf 981886983818403986)) (lf 499761) (lf 123710025212065) (lf 3522845)) (node (lf 55528894341157) (lf 15906513101) (lf 1925347) (lf 3440993))) (node (node (node (lf 13355901063) (lf 10469859356) (lf 13355901063) (lf 13355901063)) (lf 3288719401) (lf 999917878962176150) (lf 2056371)) (node (node (lf 47832446984211) (lf 139649252048936) (lf 47832446984211) (lf 47832446984211)) (lf 1548349) (lf 8265136760400524181660) (lf 14093884496544365527102)) (node (node (lf 86441664369572614550798358) (lf 15033262176) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 6778691653) (lf 1876069) (lf 3506487)) (node (lf 100617059377319) (lf 7449731087) (lf 139104396091565) (lf 3211631))) (node (node (node (lf 42333143965709) (lf 15771877406) (lf 42333143965709) (lf 42333143965709)) (lf 1466419) (lf 136903762043093) (lf 8121147479)) (node (node (lf 118208171532435) (lf 116560447045686) (lf 118208171532435) (lf 118208171532435)) (lf 103915996946589) (lf 69825364418591) (lf 141304359002337)) (node (node (lf 1318945) (lf 16912449643) (lf 1318945) (lf 1318945)) (lf 14430101703) (lf 130857454813350) (lf 3408201)) (node (lf 128104984289417) (lf 53331750412305) (lf 132507191861423) (lf 3408249)))) (node (node (node (node (lf 1597575) (lf 3506559) (lf 1597575) (lf 1597575)) (lf 7315234853) (lf 14430150867) (lf 141303419363505)) (node (node (lf 3422740499) (lf 15033720928) (lf 3422740499) (lf 3422740499)) (lf 105015642742935) (lf 1810525) (lf 16980599003)) (node (node (lf 32437539397651) (lf 1597547) (lf 32437539397651) (lf 32437539397651)) (lf 140200551866551) (lf 9371954918371161129118) (lf 3449251)) (node (lf 1335331) (lf 1925327) (lf 16712016041) (lf 3424599))) (node (node (node (lf 1613957) (lf 86871887822876) (lf 1613957) (lf 1613957)) (lf 7449468943) (lf 52232641372183) (lf 974947)) (node (node (lf 1482909) (lf 100066832859176) (lf 1482909) (lf 1482909)) (lf 8254873627) (lf 105181121531399715726917660) (lf 141304224522429)) (node (node (lf 10478164998020239958042) (lf 136353669906516) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 1597507) (lf 141302345490593) (lf 3326247)) (node (lf 99517413531813) (lf 13758931085) (lf 62129722662989) (lf 3539297))) (node (node (node (lf 2751537159) (lf 139648446742556) (lf 2751537159) (lf 2751537159)) (lf 3288670225) (lf 1777753) (lf 137454121795762)) (node (node (lf 10256632915856606773254) (lf 116560312827956) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 68723570860085) (lf 53332690034719) (lf 141304358985919)) (node (node (lf 105014166282395) (lf 138553498501216) (lf 105014166282395) (lf 105014166282395)) (lf 55531042021381) (lf 107598678076773038304034852) (lf 3350935)) (node (lf 12282306727) (lf 16040730831) (lf 139104127393965) (lf 3408241))) (node (node (node (lf 87420906365063) (lf 139648580960286) (lf 87420906365063) (lf 87420906365063)) (lf 12282405043) (lf 16711885015) (lf 7986667575)) (node (node (lf 118209782210711) (lf 12214689846) (lf 118209782210711) (lf 118209782210711)) (lf 851282596235411612) (lf 140202833862875) (lf 141304224751857)) (node (node (lf 2214846481) (lf 138554572243056) (lf 2214846481) (lf 2214846481)) (lf 963883583311200390) (lf 1908841) (lf 3539273)) (node (lf 1044931881915957384) (lf 6510223377) (lf 9372026984762365821102) (lf 3506553)))) (node (node (node (node (lf 1089541) (lf 9663963152) (lf 1089541) (lf 1089541)) (lf 12685025453) (lf 14698569875) (lf 141303419314385)) (node (node (lf 1728659) (lf 1925155) (lf 1728659) (lf 1728659)) (lf 104465886920854) (lf 68725718605909) (lf 16846119099)) (node (node (lf 87421711769747) (lf 16643981379) (lf 87421711769747) (lf 87421711769747)) (lf 140200551833759) (lf 53332690051105) (lf 3383707)) (node (lf 811043) (lf 6241787981) (lf 136905372803241) (lf 3359067))) (node (node (node (lf 4764803079) (lf 98966515908636) (lf 4764803079) (lf 4764803079)) (lf 16040468655) (lf 103367511405016791359471638) (lf 1007699)) (node (node (lf 1745077) (lf 117659019165736) (lf 1745077) (lf 1745077)) (lf 12685107355) (lf 123709890928845) (lf 1153060609606779068)) (node (node (lf 10537361549) (lf 125358687682646) (lf 10537361549) (lf 10537361549)) (lf 811075) (lf 9445746397716005191888) (lf 3309867)) (node (lf 125906229469349) (lf 5436465223) (lf 68726792429645) (lf 3391845))) (node (node (node (lf 92918464454791) (lf 98966650126366) (lf 92918464454791) (lf 92918464454791)) (lf 97318524493969) (lf 6510288983) (lf 8121131061)) (node (node (lf 14429642899) (lf 12080472116) (lf 14429642899) (lf 14429642899)) (lf 8389107765) (lf 69825498701903) (lf 140203773386943)) (node (node (lf 105014032031887) (lf 131956697071716) (lf 105014032031887) (lf 105014032031887)) (lf 125908377182341) (lf 1062975421309026468) (lf 3473729)) (node (lf 6715398561535624495238) (lf 13893165199) (lf 69826572574799) (lf 3506545))) (node (node (node (lf 113810124955783) (lf 12080930868) (lf 113810124955783) (lf 113810124955783)) (lf 6863008549520194945170) (lf 16711950553) (lf 140754200363224)) (node (node (lf 1777815) (lf 138550679928886) (lf 1777815) (lf 1777815)) (lf 4228309039) (lf 123710025162911) (lf 1157564759124410608)) (node (node (lf 53328528777233) (lf 139654889193596) (lf 53328528777233) (lf 53328528777233)) (lf 7047094343) (lf 8121032805) (lf 3260747)) (node (lf 10994736881380318609442) (lf 123709085573265) (lf 62129856716849) (lf 3375485))))) (node (node (node (node (node (lf 548883) (lf 3506557) (lf 548883) (lf 548883)) (lf 1433763) (lf 1080978823360118928) (lf 13577312605488510992432)) (node (node (lf 6493974569610265067656) (lf 1335363) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 103366241173668) (lf 104576584825608357357961242) (lf 2056315)) (node (node (lf 1777825) (lf 14362894422) (lf 1777825) (lf 1777825)) (lf 8523341855) (lf 122610245099679) (lf 3195139)) (node (lf 123705863954589) (lf 12101532535098593280008) (lf 7584161833) (lf 3391829))) (node (node (node (lf 9463472261) (lf 116557896908816) (lf 9463472261) (lf 9463472261)) (lf 15906218149) (lf 12544308438262711230546) (lf 9445818464106941382832)) (node (node (lf 1286291) (lf 16643981347) (lf 1286291) (lf 1286291)) (lf 450601) (lf 68725987057741) (lf 14020088513050675216444)) (node (node (lf 120407194820755) (lf 17047249022) (lf 120407194820755) (lf 120407194820755)) (lf 4228358177) (lf 12986944728738332016672) (lf 3277083)) (node (lf 1351717) (lf 7315496973) (lf 1007723) (lf 3318163))) (node (node (node (lf 11208351879) (lf 117658213859356) (lf 11208351879) (lf 11208351879)) (lf 16040583343) (lf 119311441649815) (lf 111830139851395718072385586)) (node (node (lf 954862087519223940) (lf 131952670539816) (lf 954862087519223940) (lf 954862087519223940)) (lf 12550824091) (lf 139103053717709) (lf 14093884496544902529118)) (node (node (lf 52229017165847) (lf 138552827412566) (lf 52229017165847) (lf 52229017165847)) (lf 1613893) (lf 1859683) (lf 3424565)) (node (lf 8412526040113556504708) (lf 7449731143) (lf 139104396091621) (lf 3195245))) (node (node (node (lf 756683911430455428) (lf 117658348077086) (lf 756683911430455428) (lf 756683911430455428)) (lf 132503030833297) (lf 8120901717) (lf 7852564533)) (node (node (lf 14429642887) (lf 139650057355316) (lf 14429642887) (lf 14429642887)) (lf 103916399665309) (lf 69825364451359) (lf 1148555359906676926)) (node (node (lf 8191210140627843104910) (lf 16108052592) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 5839118407) (lf 15235342503) (lf 3211591)) (node (lf 97318121824421) (lf 6510223439) (lf 16175194287) (lf 3506547)))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (lf 1417261) (lf 5704933395) (lf 132507192107241)) (node (node (lf 7674638256168252833928) (lf 14362001443) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 93696104730988573316399126) (lf 14698569883) (lf 8523833435)) (node (node (lf 17044376608787) (lf 15302418532) (lf 17044376608787) (lf 17044376608787)) (lf 69823216672799) (lf 140202699579551) (lf 3326211)) (node (lf 15100813469) (lf 1794253) (lf 15638241449) (lf 3539285))) (node (node (node (lf 1155205) (lf 136349106503696) (lf 1155205) (lf 1155205)) (lf 4228259887) (lf 14564368581) (lf 958563)) (node (node (lf 14295474323) (lf 17046683683) (lf 14295474323) (lf 14295474323)) (lf 8120606761) (lf 51132995575837) (lf 141304224768189)) (node (node (lf 981886983952621714) (lf 14227955796) (lf 981886983952621714) (lf 981886983952621714)) (lf 499745) (lf 123710025179345) (lf 3522847)) (node (lf 55528357404677) (lf 14027432077) (lf 2056427) (lf 3473761))) (node (node (node (lf 13356032135) (lf 131951865233436) (lf 13356032135) (lf 13356032135)) (lf 7583703087) (lf 972895731106496662) (lf 1859795)) (node (node (lf 47830836371463) (lf 100067638165556) (lf 47830836371463) (lf 47830836371463)) (lf 4094124085) (lf 1826911) (lf 14093884494345342271550)) (node (node (lf 86441664369572614550798350) (lf 15772418144) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 5704818693) (lf 107598678076773038304280644) (lf 3522871)) (node (lf 96218610196615) (lf 100949364644900102929432590) (lf 132507057627309) (lf 3285391))) (node (node (node (lf 86321394720901) (lf 131951999451166) (lf 86321394720901) (lf 86321394720901)) (lf 3691421747) (lf 14564384981) (lf 8121147447)) (node (node (lf 118209782145171) (lf 117659958689846) (lf 118209782145171) (lf 118209782145171)) (lf 139100905971885) (lf 69825364353055) (lf 141304358969585)) (node (node (lf 18144022470673) (lf 17046683755) (lf 18144022470673) (lf 18144022470673)) (lf 118211393151111) (lf 127558517047462) (lf 3424585)) (node (lf 792726454291169416) (lf 6510223437) (lf 17114718415) (lf 3424633)))) (node (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (lf 7315365933) (lf 14698586323) (lf 132507057856721)) (node (node (lf 1237139) (lf 15301640227) (lf 1237139) (lf 1237139)) (lf 104465887019174) (lf 53332555817045) (lf 16980598971)) (node (node (lf 50029725442067) (lf 1925315) (lf 50029725442067) (lf 50029725442067)) (lf 140200551866527) (lf 9371954918370892693662) (lf 3482023)) (node (lf 303139) (lf 1794243) (lf 136905372803301) (lf 3473751))) (node (node (node (lf 13221798021) (lf 10469269532) (lf 13221798021) (lf 13221798021)) (lf 11879702695) (lf 103367511432038939215151174) (lf 974931)) (node (node (lf 1745053) (lf 11274838056) (lf 1745053) (lf 1745053)) (lf 94905178124558541550665754) (lf 139103322218715) (lf 139104127525053)) (node (node (lf 10478164998020239958028) (lf 138552693194836) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 565315) (lf 123709890961617) (lf 3195179)) (node (lf 95119098552453) (lf 15906611405) (lf 62129722662957) (lf 3309923))) (node (node (node (lf 2751537157) (lf 10603487262) (lf 2751537157) (lf 2751537157)) (lf 7583703081) (lf 53332287348821) (lf 8389599349)) (node (node (lf 10256777031044682629126) (lf 117659824472116) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 68723570860061) (lf 53332690001999) (lf 141304358887647)) (node (node (lf 105014166282383) (lf 139653010145376) (lf 105014166282383) (lf 105014166282383)) (lf 97926681115943859833552900) (lf 1062977070778040516) (lf 3375425)) (node (lf 11342766215) (lf 14027448463) (lf 8855504637150434525356) (lf 3441009))) (node (node (node (lf 96217938927759) (lf 11274616867) (lf 96217938927759) (lf 96217938927759)) (lf 12550840499) (lf 136904298930389) (lf 2039929)) (node (node (lf 118209782145159) (lf 15772074038) (lf 118209782145159) (lf 118209782145159)) (lf 1135011022429847708) (lf 123710025195679) (lf 141304224751841)) (node (node (lf 53328528793617) (lf 139654083887216) (lf 53328528793617) (lf 53328528793617)) (lf 5436399685) (lf 66528037642341) (lf 3162443)) (node (lf 1044931881915941000) (lf 7583965201) (lf 1974385) (lf 3539321)))) (node (node (node (node (lf 872488965) (lf 92368640737296) (lf 872488965) (lf 872488965)) (lf 11879686285) (lf 8043744303020015894674) (lf 9445818464107210014928)) (node (node (lf 10403111059) (lf 1335403) (lf 10403111059) (lf 10403111059)) (lf 855784546461073558) (lf 51133398294557) (lf 9372081034554964132026)) (node (node (lf 102815008792731) (lf 16644595832) (lf 102815008792731) (lf 102815008792731)) (lf 140200551768223) (lf 12986944728738600517712) (lf 3522833)) (node (lf 1351843) (lf 7315529805) (lf 1117024664621449384) (lf 3391835))) (node (node (node (lf 4764917767) (lf 100066027552796) (lf 4764917767) (lf 4764917767)) (lf 12819226791) (lf 103367511432038939215052822) (lf 1007667)) (node (node (lf 12147990661) (lf 123156577386536) (lf 12147990661) (lf 12147990661)) (lf 16845873339) (lf 139103322218709) (lf 1139548160517701820)) (node (node (lf 14832345243) (lf 14362173526) (lf 14832345243) (lf 14832345243)) (lf 1614019) (lf 9445746397716005191840) (lf 3326251)) (node (lf 125905424130181) (lf 6376005711) (lf 68726792429613) (lf 3424613))) (node (node (node (lf 11342520455) (lf 100066161770526) (lf 11342520455) (lf 11342520455)) (lf 132503030849705) (lf 66526963769431) (lf 8389566565)) (node (node (lf 10671546503) (lf 15772057652) (lf 10671546503) (lf 10671546503)) (lf 4094009373) (lf 53332689936415) (lf 1153061709118554334)) (node (node (lf 122608365592719) (lf 136354743648356) (lf 122608365592719) (lf 122608365592719)) (lf 954875284410613892) (lf 1062977070777794724) (lf 3506497)) (node (lf 1384489) (lf 16040845519) (lf 69826572574767) (lf 3539313))) (node (node (node (lf 927837190414786694) (lf 12214255651) (lf 927837190414786694) (lf 927837190414786694)) (lf 1482805) (lf 1117015867454570708) (lf 17181909224)) (node (node (lf 10805764233) (lf 139650191573046) (lf 10805764233) (lf 10805764233)) (lf 4228309023) (lf 140202833862863) (lf 1157564759124410592)) (node (lf 6509830173) (lf 12101532535098593296452) (lf 66527500738601) (lf 3293515)) (node (lf 1433773) (lf 132506252353741) (lf 62129722695761) (lf 3391869))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25fe15882a91169 0x2606494845f1255 0x2604232845b1275 0x16c030801a9303) (w 0x261613a82989307 0xc3c4c3c6890d95 0x102c21d49898ce6 0x1a8c31e84229317)) (q (w 0x1c5438b88030f16 0x15e42aa87bf0f82 0x1b2a38bc5b3069a 0x1ef24c6c6370c7a) (w 0x26463ea898f9002 0x10e621f86370871 0x1e4221fc50b0895 0x26563b58993901a))) (q (q (w 0x1ffa4cbc4e11311 0x266e3d589999002 0x267e291899d8d46 0x15b24d0c24900fd) (w 0xd41b049a38ca2 0x1a5435c84310b8e 0x26409449a5882e 0x1a4c35c41398272)) (q (w 0x102c22c8426934f 0x26ae071844c9353 0x26b605480b90035 0x1ff44d7c80d1015) (w 0x13b435386cb1363 0x6a4d9c6890ce2 0x1bc4dac0d901be 0x26e64cc87d4936f)))) (q (q (q (w 0x4b24ddc6050d46 0x269a4dec27b04f2 0x239447389bf8dd2 0x62c08549c191c6) (w 0x27160de81f29387 0x1faa394c8010e51 0x1e124e3c80b101a 0x1de24e4c791101a)) (q (w 0x1a4c35e49cb8ff6 0x273e40687a8939b 0x274e29389d19016 0x10dc4eac9c90851) (w 0x275e205865b08b6 0x1f8638e87e10c8d 0x21c24ecc45f0a4d 0xbbc35e49db8316))) (q (q (w 0x8324eec6ed0d26 0xc7414e49df863e 0x154a4f1c1d513c3 0xc7414c49e58c82) (w 0x27a6400878693cf 0x148421289eb8f56 0x155a290c40b08ae 0x273c3c849ed8b8e)) (q (w 0x15ba4f7c437139f 0x1ecc3d849f183aa 0x149c4fac75f13e7 0xad408d49f78666) (w 0x1fc43c4411b890a 0x10ac242c72b056b 0x18f436349f9826e 0x1aea4fec43713f7))))) (q (q (q (q (w 0xc0436549ff8d26 0x275e33689d69403 0x352501c6ed1399 0x2f442247218e42) (w 0x60c0b14a05907a 0x12542d886be940f 0x22ec05e88b29413 0x283640687d29417)) (q (w 0x283e46780bd11d9 0x284647180bd1269 0x24e2509c5c70d81 0x7da50ac8e7017a) (w 0x2f44994a17837a 0x1ea42934a1991c2 0x1cf43d3877e9437 0xa6a50ec1fd0712))) (q (q (w 0xf344fe4a1f83a6 0x18c421643c98792 0x1c4439f4425884a 0x74c14e473f83fa) (w 0x28863d5852893fb 0x25ea511c2f10d79 0x1a5c1064a258ce2 0x26ae28789aa944f)) (q (w 0x2352391c7e90e45 0x281405a8a29816e 0x1c963888724940b 0x1d12515c21b0419) (w 0x247c00d47459002 0x172c3604a2d9152 0x1e343d98748945f 0x1f043ed878a9463)))) (q (q (q (w 0x28d62a984291467 0x15c251bc9eb0a51 0x73414e4a3983aa 0x28f618a820c9477) (w 0x1e32216ca370859 0x1ba433f4a3f8f66 0x290e29a86bc9483 0x29160cf81a103e5)) (q (w 0x1fb2523c7f10fdd 0x1a3c3654a4993d2 0x2936329829a9497 0x14f2527c6950925) (w 0x1cf40fe4a518982 0x295625f8a0294a7 0x1b24405ca0d1015 0x295e0eb81f4941b))) (q (q (w 0x48e20e81230925 0x18a220eca490cf1 0x6a314c5cd04ca 0x37452cc85910c6) (w 0x219a52dc0e301ce 0x296c4488907136a 0x68c14d888094b7 0x36c00d4a5d8342)) (q (w 0x117c21c4a5f81ca 0x249c52f88fe94c3 0x29963f8880294c7 0x299e4a186ef1291) (w 0x299a534c5650d05 0x1a9c35686890b66 0x29ae3ea860c94cf 0x2352536c463126d)))))) (q (q (q (q (q (w 0x18cc3534a6f88c6 0x29ce23188ec94e3 0x29d605980a70035 0x23b253bc4631175) (w 0xaac45d4a798542 0x176253ec1d514f7 0x11543414a7f8766 0x1442541c5651503)) (q (w 0x5a40b083d9091a 0x2a1634e86548a23 0x2a1e353871b1011 0x17841c489cb0f99) (w 0x2a263f887949397 0x1fc43b74a8b9022 0x1b7a547c7ad151b 0x1fa43844a918d26))) (q (q (w 0x156c11385d89527 0x89c0fb4a958aae 0x195254bc5d90442 0xbbc1064a998d3e) (w 0x2a4c3bd4a9b85d2 0x149a549c3890012 0xb1434f4a9d93e6 0x2a7e13d86550532)) (q (w 0x1b9a4cec99d0a3d 0x266c3534aa18c9a 0x2a9626c84369547 0x20043b64aa78ce2) (w 0x12ec2494aa98f0e 0x17442ac4aab8242 0x1c4c3c38428955b 0x832558c76d155f)))) (q (q (q (w 0x1b2a175c2eb05e6 0x13842938ab393a2 0xb0c1914ab5860e 0x1c3a191c16902c6) (w 0x186453f470f8e22 0x15640fb855b0442 0x1e1c2124619837a 0x19042a747118e26)) (q (w 0x1c4c3c387bd0846 0x2ade13c865494ff 0x155a34ec4190d3a 0x1ff255cc423068e) (w 0x1ecc3cc4abb9326 0x2afe13c820c957b 0x148c3538327130d 0x1c543d487fd1022))) (q (q (w 0x10dc3c887950e3a 0x1984344840b0ce2 0x1a2435143278946 0x19a425284269583) (w 0x2b162b2867e9587 0x154a4cdc99b0a51 0x148a563c1ab0b02 0x27ac2914ac993de)) (q (w 0x2b3633a84369597 0x2b3e47985b311f1 0x14a2566c40b1599 0x173c1cc4ad187e6) (w 0xd04313862107a2 0x155c16e88da8b9f 0x1a8c35385b10b66 0x2b56205842695a7))))) (q (q (q (q (w 0x187a551caa30a45 0x148a56bc6270442 0x1a6c1064ad9939e 0x2b762dd86a495b7) (w 0x1ecc3b94adf85ba 0x2b861fc85268ee7 0x200a571c34d0845 0x18f42134ae5856a)) (q (w 0x200c3c68ae78d4e 0x1d1c3a487150e32 0x1c2c38480088e33 0x1c6633087188e17) (w 0x19c421389c91549 0x47c0b247478816 0xc9e26c8326823f 0x236a542c4191509))) (q (q (w 0x1cfc3e84aa5869a 0x2bae1a688f295d3 0x6840ec8abf0531 0x2bbe01b836295db) (w 0x2082578c275050d 0xb1432a4af387ea 0x834576827915eb 0x1d3a57bc1d90342)) (q (w 0x744106474f8e36 0x1c6e38d874a95f3 0xdfa3a5c3470ab5 0x1ce40fe4afb87e6) (w 0x2bf657284268e73 0x18ec2a74aff8d46 0x2c0e2c0895c9603 0x832582c77b0711)))) (q (q (q (w 0x1a9a173c2ed05ce 0x1e1c3ff84230c7a 0x1f6c3ec42ed8e26 0x1834583c7af0fb3) (w 0x2a3c1bf4b098a52 0xfcc1a685790a52 0xd342bc837e9617 0x25843748962961b)) (q (w 0x1ba43778974961f 0x25f437a89769623 0x12942164b139622 0x2c5e4c7876c962b) (w 0x19fa58cc6650859 0x1f6c3b84b1b8dea 0x28e051827c8ee3 0x2c765868a8f0a4d))) (q (q (w 0x156258fc3470e21 0x18fc3654b218ba6 0x2c9625285229647 0x2612593c0c90871) (w 0x16bc56d4b2985f2 0x2b4e1a38ad295b7 0x1ffc21b84230c66 0x1c7438987910f0e)) (q (w 0x198429187a90f56 0x108a389c40b0946 0x19843c387ff15a6 0x16c431e8ab88e3b) (w 0x299c35686a7127a 0x299e3ff87870cc2 0x2b4e26c8ad9154d 0x2a9a56cc6930dc1))))))) (q (q (q (q (q (q (w 0x129441f4b2b8816 0x178417d8ae8965b 0x2ba636386cb0466 0x1e5438a88111401) (w 0x1a0a38ac4d90872 0xafc17b4b2f88da 0x2a1c3b042bf8452 0x198c16e86a4950f)) (q (w 0x2cce267844c9663 0x10e459ac9cf0a4d 0x80c36a869e966f 0x192c2d78af70532) (w 0x136446645af8c9a 0xc5c373469f917a 0x2ce656d820d0dab 0xc8a4fac9f50a51))) (q (q (w 0xa3c45980c903a2 0x7260e488cf054e 0x2bdc0b180a5083d 0x7f410781c901c2) (w 0x18fc34887a70e7a 0x1b3c365877f0bbe 0x5e4194838910ba 0x149c24b84a102da)) (q (w 0x1ea4408874d0a3e 0x1e6440687f10f66 0x19c459587910f2a 0x238447383f309b2) (w 0x237446b86f50dd2 0x2354472887b11a2 0x19fc541856706ca 0xeec1c9839508f6)))) (q (q (q (w 0x11d41ba83dd07b2 0x13c2b286830682 0x217c153885a8393 0x1e661f98b348e9b) (w 0x136447688f91656 0x2cee15388cc966b 0xd040d089ad0391 0x12943a341c9809e)) (q (w 0x2cfe15588ca967b 0x22f25a0c2ab1199 0x19a459e4b438556 0x2d16155883a967b) (w 0x2d045a18a7b167a 0x19fc53a8b3f0dd2 0x13c1a083650342 0x2d262528852968f))) (q (q (w 0x2d1c5a5c4750d05 0x1ecc3e18554968f 0x1860308088969b 0x2d1a5a7c41f0ca9) (w 0x159454181c903aa 0x2d4623d8682968f 0x10125a3c565168e 0xebe0468087075e)) (q (w 0x22d25a9c5651695 0x26dc0444b558542 0x26de411832300ca 0x20fa5abc0650119) (w 0x5fc0c0885f136e 0x23bc59a816d02f2 0xf641b281a10542 0xd041ba83dd07a2))))) (q (q (q (q (w 0x1bd45a886c3009e 0x2a0c2b281d10cfe 0x26de5a98b470392 0x7244db82ab16a9) (w 0xa8447f49b7968e 0x2d1c0e486e9166b 0x26de2b289b70cfe 0x2b0a5acc2a111f9)) (q (w 0x28de20584a5146e 0x26dc47e82a10391 0x5e455141c9968e 0xa0a4dbc66305ba) (w 0xd345634b478e32 0x7f42e0819d1116 0x1f343fd87370f8e 0xc441e085fb0bc2))) (q (q (w 0x16841cf821705aa 0x1a9c28f86cb0d8e 0x1ea43dd88110d46 0x1e5440687f10ffa) (w 0x198c33884390f22 0x1b2a16ac4e10d12 0x5cc55145c1860e 0x1a8a2fdc66305ca)) (q (w 0xa445a747c78b66 0x60c5038511023a 0x11d45a14b4f8682 0x2d0e2b281d50d06) (w 0x1a0c23a82a111dd 0xf641ba4b439686 0x128c331874696b7 0x15941b28b430e8f)))) (q (q (q (w 0x2a8a5a1c1c91506 0x211425582e502fe 0xf641ee85af169e 0x219423a83750726) (w 0x13c1a08b510d06 0x2a0c28d85670aca 0x16be0e486630d42 0x15942d78b5114f1)) (q (w 0x16be5a181c90d12 0x2d4253cc4150899 0x2d2c4944b4f8aca 0x16bc26c8b4f16bb) (w 0x2a622d7c5651686 0x19cc38a427d84fa 0x38407188ed1252 0x324344836510ca))) (q (q (w 0xb2416386548e2b 0x59c1608af49687 0x36420f827d1686 0xf743a3886701c2) (w 0x11d408083750726 0x6845a787150d06 0x1594027834106ca 0x7243508a830ace)) (q (w 0x2d6a13ec5af04fe 0x13c160c3410892 0x21b407183748893 0x16bc224827d072a) (w 0xdd213ec04f0682 0x23b2224c341072a 0x2d4415088ef0e8e 0x724541856506ca)))))) (q (q (q (q (q (w 0x7f456f85e08b5f 0xc4418587cd0e7a 0x1b1c4c387fb0f4e 0x1ff440887790efe) (w 0x126440687f10712 0xb543c88795094e 0x19c434486630872 0x1d1c4458901125e)) (q (w 0xfbc28f42d589c2 0x1fa43bd8389094e 0x6c00e80090e12 0x2a9c2048411153e) (w 0x1b2c40887f10f2a 0x138434486a1060e 0x222c480892f0ce2 0x7606780cb0192))) (q (q (w 0x1ecc40a8307130d 0x22ec16a801d0f62 0xd940d086710e8e 0x9f427081c90ace) (w 0x2d440ea8a830892 0x16bc1ba83bb0726 0x7602783410aca 0x7449484a3136d)) (q (w 0x1a24541856516a2 0x2d2c13e84e10392 0x7545a0401d8aca 0xb56544843684fb) (w 0x26dc291863313dd 0x2cd2188c4db02f2 0xc4200ec01d04fa 0x128c54183650816)))) (q (q (q (w 0x1eac568427d8392 0x5e453388010623 0x159413e894305ba 0x743778a830ace) (w 0x2b4213ec1c90946 0x1bc03044498946 0x24f454a835f00df 0x2c341c583d107ba)) (q (w 0x211c41483f306ea 0x11240b6817f0302 0x299c400876d0f56 0xd944a0894305ba) (w 0x1084350804f0682 0x68453a438b8946 0x16be0328b448893 0x22411b821f1671))) (q (q (w 0x16be41a85af011a 0x5fc0b681a10892 0x1a6e34d86d48e13 0xc7436ac2a11045) (w 0x5a407086d48e2b 0xf74384881b0e2a 0xdd41ca83d907a2 0x6040b6804f0682)) (q (w 0x1fe120807e8dab 0x6c4da811d02c5 0xf641e883dd00de 0x9f42b486d480df) (w 0xd0403746d5803a 0xfcc51b406f86ea 0x6240c6886f106a 0xfcc03288c68e13))))) (q (q (q (q (w 0x4dc15580690112 0x28dc3c487f10e56 0xb7420584a31586 0x13c1a0844880d3) (w 0xf7438480690b5e 0xdd41ca83d907a2 0x15a402783410342 0x74377827d0716)) (q (w 0x7242b285671506 0x96419940698daa 0x155c17c882b04fb 0x16c434383470dce) (w 0x1e1c35686a70846 0x1ecc400875f100e 0x2c2c29487b10f56 0x15941b284a307e6))) (q (q (w 0x198c54185690ace 0x25721cac1c905ba 0x16c41a3834d0aae 0x201c3c386ad0846) (w 0x1ec43d587b31002 0xe5441683f50a52 0x13c1a0837507b2 0x198c54185670aca)) (q (w 0xe560e482dd0946 0xe52224c2a111f1 0xe2c20586d500d2 0x2a0c0e4801d0dde) (w 0xdd200ec5650ace 0x1a6027834107ba 0x38418e8aa113cd 0x2d4453e88ec8717)))) (q (q (q (w 0x2d2c00e82a10aca 0x1a1c38e401d8aca 0x1eac26788010dce 0xfe40c085290e26) (w 0x233a1cac40b0946 0x76445985af854e 0x208236ac01d03a2 0x60442e883d00de)) (q (w 0x6840b6817902fe 0x1ba384c04f0682 0x1be02783410342 0x5a40b380d90259) (w 0xe4c1ec83dd0d36 0x13c1a0806f06ea 0x59e40387c680df 0x2082037c18900dd))) (q (q (w 0xc9c473806f072a 0x1c2438984db10ba 0x235c1b28b5111aa 0xb8c53a883c80df) (w 0x1ec43d9875f0666 0xe5612c83f90a52 0x1940fb8225010d 0xe54410818904c6)) (q (w 0xc7410681dd00d2 0x2174037869b05f2 0x1c2438984cf09b6 0x239c37788e10daa) (w 0xd041b281a1064e 0x2a0c2b48567009e 0x23540e484a311be 0x2d4c46b856516a2)))))))) (q (q (q (q (q (q (q (w 0x9a45ab401d803a 0x6844d6801c80d3 0x76562804f0682 0x19c426c86891401) (w 0x156c1d9855880df 0xe5623e86828393 0x1b5600e856512ae 0x1ab4384cae50845)) (q (w 0x26b446c4713869a 0x75447882a10e2b 0x7402783410342 0x1c7656286d50de2) (w 0x1c7445f82ab0e29 0x7402783410342 0x1b5656286d50de2 0x170238ac6350a9d))) (q (q (w 0x38414c45c189da 0x26a457286a68e3b 0x1cae33182e50962 0x181a041c2410105) (w 0x11c4340473d941a 0x1dee25884268e8f 0x1e1e08881131439 0x1a023c4c80b0c15)) (q (w 0x1bec33f447788ee 0x80c19247918b22 0x152c2b7479583fe 0x8323d9c58d0f63) (w 0x2aa41c3480b8be2 0x21b653287be9057 0x113a4dbc03315e1 0x10a24f7c0ef0836)))) (q (q (q (w 0x2836332834d13ca 0x27264c589c9084d 0x1a9a533c6650851 0x29f62588a7595fa) (w 0xa1a541c6610d12 0x2a7e1018277038a 0x2a86026804f0535 0x15b2554c3db0be9)) (q (w 0x1fc43eb4ac58a96 0x2ce63e9860a95bf 0x10ac5a0cae50d55 0x1efe3f887be8857) (w 0x10da519ca330a9d 0xa142ae4b438f2e 0x2a9422c8428968b 0x3a452e4b4f8816))) (q (q (w 0xfec27c854296a7 0x2d5e2d986a48a87 0x2d6e2ed83650ae5 0x1e362d98b4d0f19) (w 0x1aae2aa886d0d55 0x2d3622785650535 0xa40334b5f81d2 0x19e085829b0086)) (q (w 0x42a3e0c7db0f81 0x163434147db8052 0x1bec2c8868496c3 0x42c054898296c7) (w 0x2b7c3b74b658322 0x15540f1838696cf 0x20043f887bd0ede 0x1dbe30687d50fae))))) (q (q (q (q (w 0x1fba3dec1d9052d 0x299633c86a714ca 0x1faa5b4c6570d12 0x271c33c4b6b9326) (w 0x19e45b5843a938f 0x262a5b6c45b0816 0x271c4c34b6f9516 0x25c4c249c78cd6)) (q (w 0x19e4524842696e3 0xd141cb8a989493 0x196c49b4a998686 0x171c35d4b738cae) (w 0x28ae11c8a2a96eb 0x297e074890714bd 0x18325b6c66d16d9 0xa1a4dcc6a31372))) (q (q (w 0xfdc1c34b778ca2 0x1c3e387800896f3 0x4d409b806b0f0d 0x8842ae406b82de) (w 0x2dee02c838682df 0x26b25bec1db0535 0x1d40464b7f81ca 0x2e0e33885c09703)) (q (w 0x26b25c2c2b90649 0x247c07c829b03b6 0x2e1e15388fb04ea 0x28f24d9c3071365) (w 0x178c3104a3d8636 0x2dfe48f8b7e9713 0x77c5bf8b6500cd 0x23ec5c38275123e)))) (q (q (q (w 0x275421d4067854e 0x11645c3c34d13ab 0xa5a5c5c6650816 0xc6c3708b8d8486) (w 0x8fc14d4b8f8d26 0x2df25c8c275130a 0x2e564d68b9384ea 0x2e164c28b911709)) (q (w 0x102c22d841d0ef5 0x2b7c3f7441d8cb6 0x2b7e27d844c8fdf 0x19a5cbc7ed0cf1) (w 0x2d9c30540678562 0x19e340806696cf 0x2e5220ec66d0839 0x2dfe158891f16fe))) (q (q (w 0x95612b82551059 0xb8c25886611365 0x240c43189231733 0x2d405e89ad1086) (w 0x218e07280e10dee 0x39443189271359 0x218e5bf80670de2 0x2e6e17184591505)) (q (w 0xd0c1a28af51531 0x2a664c28b95122e 0x1bdc378827510c6 0x297a431cb7f00ce) (w 0x1bdc54c88630172 0x19c13a8b7f0de2 0xac415388fa90c7 0x12c417189b29533)))))) (q (q (q (q (q (w 0xb8c4d9874c95eb 0x20fc4da86610962 0x77c05a80b9141e 0x1bc447f88eb04fe) (w 0x2a6437b82a711fa 0xcca4dac06710c6 0x20fc17184b1150e 0x2a1e330816d031e)) (q (w 0x26d447780e71359 0x26d643182a711d6 0xccc3b0c7630ec1 0x2e6a5cec81716ff) (w 0x2d4507883f0816 0x2a1c4764b9b84fe 0x1d342268307082a 0x2a1e344818b0a6a))) (q (q (w 0x1d645cfc3070665 0x1ffc27e88010e9a 0xb8c0bd86a708a2 0x20fc33084b1008a) (w 0x42c05a8a0f135a 0x208c5cd88ef150e 0x1a2412b89b516ca 0x23ac47f88fd11f2)) (q (w 0x1bc437b86fb054e 0x77c03388631532 0x9040b4406784fe 0x1832120c319053a) (w 0x28f44c2474d87ee 0x26b65c88a9a90c7 0x11f448f80fd1729 0x26d6545843a923f)))) (q (q (q (w 0x19c434484ed0b82 0x11f448f8a98950f 0x1a9a033c2b100ce 0x2e3c54d491f8d12) (w 0x12c14b4b6584ea 0x1ef618c87bc971f 0x262a3c6c78d0851 0x5c41994b9588b2)) (q (w 0x2e862b284509737 0xbda5d1c28916a5 0xa1c34080b50dee 0x82c15888a908fa) (w 0x19c10081a3033e 0x2db632d8b6c80cf 0x6a5d2c0430035 0x194c13d844f008a))) (q (q (w 0x271e32b89c6974f 0x2e9608587db1749 0x27225d4c6690ef5 0x9ec5d249c98816) (w 0x15ca5d5c299053a 0x13b416a4bad8bb6 0xaac47142d59022 0x1a025d7c2b100ce)) (q (w 0x17025d8cbaf08fa 0x19c41838689173a 0x239c12a82e3173b 0xaac42e883d11ca) (w 0x2ec437886f70df6 0x5b40c5818f0322 0x1cba12acbaf00ce 0xb8c541472f8ec6))))) (q (q (q (q (w 0x21725dac40b1767 0x2ede06480e1150e 0x236c55285b30edd 0xfdc5b085870cc2) (w 0x42c05389831042 0x11645da883d176e 0x239447388e104ae 0x95423e806711a6)) (q (w 0x2ec437d86f70de2 0x956155840b175e 0x3844e180ab1305 0x2e0c1fb885d1042) (w 0x234c3ea880f0c1a 0x260e1718a048edf 0x1dbc40087ff0d4a 0x1a2446a865f0b66))) (q (q (w 0x1dbc5b088da8edf 0x23845a882570aea 0x19c47288d511ce 0x1bec37b86f108fa) (w 0xaac12a8baf1762 0x11345348a4c84ab 0x1dbe074847d08a2 0x2744f7856715ed)) (q (w 0x2e9c3ca829b174a 0x14d408587db1756 0x1d1c378876f09fa 0x234c46f88d701d2) (w 0x9545d7847d00ce 0xaac03385af0556 0x954155887c84ab 0x19b4512406780ce)))) (q (q (q (w 0x14d634485c084ab 0x159e47e82e3107d 0x1b9437185eb15b5 0x9d407089e68b83) (w 0x1a6c4ef85c08edf 0xc5c37147ff8bc6 0x25824efcadb041a 0xf8c4d04a25869a)) (q (w 0x20e02380829343 0xdd203fc04700fd 0xd0c20f43758682 0xd7e19f835e883f) (w 0xd8a1b0c33f06c1 0x6840ee4363867e 0x17d62d585f483bb 0x17622ebc5a90bad))) (q (q (w 0x67c0e245d98b52 0x71e0cf81c6838b 0x28a577c33f15dd 0x1ac415f40a3858e) (w 0x1ac60cf8a2a857f 0x1712515c5ab1551 0x16842e145c58b42 0x6660cc81ca8b87)) (q (w 0xdaa0e5c33706ad 0x65c0d943578672 0xdae2d185e08367 0x298a2a4c5a50a91) (w 0x115c59545e19162 0x2aa633586ca94c7 0x2b1a500c6731401 0x19843bd4ac78cce))))))) (q (q (q (q (q (q (w 0x14d633885348ef7 0x173a57bc66b16d1 0x16a454b4205840a 0x173e1058a9e8b53) (w 0x269251bc457146d 0x197c38b49a5872e 0xf2627483c88e2f 0xc9a54bc4631615)) (q (w 0x12ac2fd432788ae 0x2a7e3308afe8bf7 0x22355c65f0d55 0x1c1c004470d8e1a) (w 0x1c1e39b81fc8013 0xada0fec73b03f9 0x1d4c15b47378ea2 0x1cee3bb8388856f))) (q (q (w 0xe223a8c7790711 0x1dfc1c447538efa 0xe263c083888eef 0x121a1e7c783079d) (w 0x1e7c24347798f3a 0x1df63dc8548890f 0x191a2a4c7b70a91 0x1f94323477f8fc6)) (q (w 0x191e3f386468f03 0xf3a39bc80d0e6d 0x20343bc43cf901a 0xade40082b68ef3) (w 0x1dfa243c801090d 0x1fc43c0477f9002 0x1cb63b1872c8f03 0x1cea38fc7630e3d)))) (q (q (q (w 0x1fec004473b8ff2 0x1c1e3fd87068013 0x1cca3a8c7fb0ea1 0x1fa43b247338fd2) (w 0x1d963f487688ec7 0x1d4a0fec7cf03f9 0x1e9c38647538f9e 0x1da63d387768e1b)) (q (w 0x1cd2398c7550e61 0x245c00d47358eaa 0xe461c8801a8eab 0x6a1a1c3430035) (w 0x221400d433f867e 0x1e0e48a801a8eef 0x6a19ac3350035 0xd1400d43418682))) (q (q (w 0xe361c6801a868b 0x6a1cbc3970035 0x243c00d479d9172 0x1e9e481801a8f3f) (w 0x6a3dbc9230035 0x246c00d47b9924e 0x1f8e483801a8f9f 0x6a3f2c8eb0035)) (q (w 0x234c00d47e79216 0x6e421801a8fd3 0xe6200cc0190731 0x3c1cc47f19112) (w 0x5600a8398801f 0x1d521ccc8a10fe1 0x68c05147559142 0x1dde0ca87768147))))) (q (q (q (q (w 0xcd23c1c89f0f05 0x6941a24335910e 0x1df60ce877c868b 0x1e722a4c19d0a91) (w 0x22643cf479d90f2 0x1e9e44687a68f3f 0x1ee23dbc8ad0f6d 0x22943e747b99162)) (q (w 0x1f8e44887e28f9f 0x1f9a3f2c8810fc9 0x21f43f447e7912a 0x6e41c801a8fd3) (w 0x2cf23f8caed0539 0xe3c4d247f988ae 0xf2633883c88ff7 0x1862400c1791569))) (q (q (w 0x6451646198b36 0x20364b5800f002a 0x210e07280db067d 0x221607280db1459) (w 0x52444c65f16ad 0x1af2450c4f509fe 0x234e2eb88b98452 0xa62475c23904d5)) (q (w 0x2ec3ce4903947a 0x16cc3a649078156 0x1964496474d84b2 0xab4467490b8cb6) (w 0x164c5c4490f8552 0x1b8c1238320922b 0x245e3498a910643 0x10e420983690e15)))) (q (q (q (w 0xd344b1491b8876 0x23cc2bb88f89247 0x26962be886a924f 0x24b255ac57d11e5) (w 0x15dc4994aed8afa 0xb8c41e4aff925a 0x74c1a14b0b85ba 0x234c35c4b2b949a)) (q (w 0x195c32c896091a7 0x2d5e1fd853c967b 0x197446d4b6989fe 0xecc4694b898cb2) (w 0x12fc4d386930862 0x2e9e2be88da974b 0x7cc14b83150d61 0x178c2c989a303ea))) (q (q (w 0x164c4d14bab83aa 0x36c3ce4baf8bc6 0x36c3f44bb181ca 0x1fbc3064bb581ca) (w 0x1fbe2c183f70cf2 0x2ede2f181d50ad9 0x1b225dcc5990a96 0x192434385730bb6)) (q (w 0x2ef63488a009777 0x9dc5dfc033050d 0x10345494bc18b9e 0xfcc1c3440f881e) (w 0x1af41108a269527 0x11b43404a278d82 0x2f1634986e29787 0xe22525c4d31495)))))) (q (q (q (q (q (w 0x1afa5e3c3eb07e2 0x28243064bc98c9a 0x13542914a098a52 0x2f2e1db84cc89ab) (w 0x1a5428384191555 0x1da43e485c49557 0x292c4e885228b8b 0x108a3e4c49709a6)) (q (w 0x125c26a4bcd892e 0x2f3e1db85d689ab 0x27a44d7898d084d 0x2f4629187ab0f52) (w 0x1af25e9c5051019 0xed40394bd58d2e 0xc3c27086ce876b 0xede1db86bc861f))) (q (q (w 0x141e28685071019 0x2872286c30112f5 0x147c2ee86910942 0x2f5e52586cf0d96) (w 0x25c400780150f71 0x2f6e2d8860497b3 0x1b2a1f8c3f10a51 0x154444b430b8616)) (q (w 0x5325eec197033a 0x16cc2a74bdf8e5e 0xcdc19e890d1242 0x2f8e344888897c3) (w 0x1a9a5f2c5a70d45 0x8c43644be78d1a 0xcdc211422f845e 0x1f142e14be98676)))) (q (q (q (w 0x2a423e2c5a10e76 0xc745e24beb8dd6 0x1c96392838897db 0x6844b881d91535) (w 0x16ac1218a9a97df 0x16845f24bf18342 0xb4e1698be697cb 0x189a5f3c7c10fe5)) (q (w 0x168c3634bf38bc6 0xe942a74bf58b4e 0x1a4c2d886b897ef 0x2fee58086a497f3) (w 0x1e7a5fec037067d 0x2ffe0078019002a 0x2ff2600c2f90d95 0x133c2284bfd833e))) (q (q (w 0x30160d385549807 0x153a601c3651805 0x1b22603c5a10b4a 0x17a45484c098d22) (w 0xbbc2e689fe9817 0x303e37589cc981b 0x294a608c7d106d5 0x15b2126c24d04a2)) (q (w 0x3032128c5e703b2 0x543f145e78dd6 0x25064a08019001e 0x2a3e2938a8f070d) (w 0xbec348836b0d99 0x304e3a88a1d0f9a 0x1b3636786330d99 0x2032367c6970d7d))))) (q (q (q (q (w 0x21b42a74c158d2a 0x30662ed86c6982f 0x277a309c6130d75 0x30345e28a91048e) (w 0x2bc44db81c4981b 0x2a6c2e686ba9837 0x16fc3554c1d841a 0x306a0d4c1a905c2)) (q (w 0x1aae4c28b850f2a 0x178c36f86490ad9 0x15aa5c2c5910dde 0x7460fc6df0c92) (w 0x1bbc2c88b850bc6 0x13742698b04970b 0x30862528bd089a7 0x2f625e6c40d1799))) (q (q (w 0x1b224b8c9710032 0x143c4304bd98ce6 0x1ba44ff4c23924a 0x2c0e2c38b02984b) (w 0x29fa613c22715e1 0x309435e85b1092a 0xf442024c298d26 0x30b625585229857)) (q (w 0x30be0d1819f050d 0x113a618c4a311f9 0x16cc53f4c3386e6 0x30a261ac6650946) (w 0x543e74c298cca 0x149261bc9670032 0x1a8a61cc60d160e 0x90c0ee4c3b8d16)))) (q (q (q (w 0x19520eec56f0ad6 0x27bc22583450da6 0x30f64f584268da7 0xedc6124c3f8a46) (w 0x1294511883e9883 0x106c1a14c43892a 0x148c4e886c6988b 0x311e34486c693a3)) (q (w 0x2b6c10683170dc1 0x269a130c26704c2 0x1b82133c5cb098e 0x306a624c5eb063e) (w 0x1c043404c4b96ca 0x312c61386ba989b 0x309e374869316ca 0x19f2130c2610c4d))) (q (q (w 0xf542fa4c4b8dde 0x31462518716989f 0xf9c1bf83c50a4d 0xd2c2de854e98a7) (w 0x2fa44804c558cbe 0x99412f820c98af 0x66262cc6230d36 0xd8262dc7390e66)) (q (w 0xd5c1bf4c5d8766 0x164c2f18c5898bf 0xce419b837e98b3 0x318e26f852698c3) (w 0x29925dbc593176d 0x19e2532c6370c7a 0x2a8c3d68633148e 0x1b542b64c658a46))))))))) (q (q (q (q (q (q (q (q (w 0x31a6361856b18cf 0x4ba160c04d0581 0x28420f4c6b813e 0x31b623a86808143) (w 0x149a637c9f30fe9 0x11945924c7187ea 0x2d52639c17f164b 0x1bdc3404c758632)) (q (w 0x31e65aa88b298ef 0x1bc44658af51199 0x1bc43404c7b8dee 0xee40a0807298fb) (w 0x224046821f005e 0x16cc344873c8283 0x116c2058a48843f 0x14b62968a428773))) (q (q (w 0x171c39ec6f90d71 0x292611389fe9487 0x2a463fc0430f39 0x11cc14d80b90216) (w 0x9d414d4c8184ea 0x2e45c9879c9907 0x2e45d84c858152 0x11f463b4c87990a)) (q (w 0x322e2e386b89913 0x42c2278045120d 0x2322646c0e9082a 0x22cc6448c8f855a) (w 0x1f643024c91990e 0x25fc64488c89927 0x2bd445e4c919922 0x198463e8747119a)))) (q (q (q (w 0x216c64888cb08fa 0x2bd60c7883b0316 0x28fc33c880714e1 0x29c638884230fda) (w 0x3e405c8b7d0f39 0x25fc45982750152 0x2bd464ac8c9055a 0x325e1568a0a95eb)) (q (w 0x11dc4644c9995ea 0x2bd657a88bb1932 0x222464ccb611181 0x96419987591332) (w 0x23344638689060e 0x14ec64a86f10df6 0x20ec40f82e315ea 0x62c0c7819110b6))) (q (q (w 0x14ee64888cb02da 0xb8c57ac0b51075 0x19e455787ec992b 0x3276336840b1937) (w 0x22ca64fc0b51165 0x321e156897f190e 0x22d422884cf1401 0x39c0858c81008a)) (q (w 0x26bc15a89a9117a 0x12c448f87fd1006 0x198441d879d05c6 0x282c05a80a90172) (w 0x31f446686891166 0x1cac45e4c8188fa 0x22ec05389ef1076 0x10c483879d0aca))))) (q (q (q (q (w 0x87a650cbb10536 0x2d842b988c10bb6 0xbe412c88bd0ce2 0x11414e881f089e) (w 0x9ec3ce804300b6 0x231c65086510ca6 0x233437d85750d12 0x11f463e86810d06)) (q (w 0x11f45d8810b1762 0x16cc5fd421f9902 0x22ec63d86809943 0x216c05980bb1076) (w 0x1f6c07480e1117a 0xa8433188b5043e 0x321c464847d1902 0x87e29d8c911196))) (q (q (w 0x10ae31d86410855 0x19e229dc4670cf1 0x1c5652387bf0e2a 0x31f263dc27b18fd) (w 0xfd440f4c8188fa 0x321e029805b070a 0x324608580430535 0x328e48380bb1762)) (q (w 0x26bc5d6cbad0d99 0x136422e85270f52 0x27dc12c88c6994b 0x136c46486810dde) (w 0x278442d82ad05b6 0x5f41fa8ca5119a 0xa7440f845d05f2 0x1944021805b008a)))) (q (q (q (w 0x2ec465188bd0216 0x22fc15088b5191a 0x20ec48380bb043e 0x3a45aa417d816e) (w 0x32362678415089a 0x328633382dd1941 0x10ea651c63d0875 0x30aa653c523139e)) (q (w 0x1cc11c808b0c3a 0x1e540c98325071e 0xa7436d81590a2a 0xdbc027804904f2) (w 0x13e227844d1542 0x52450e8367166d 0x27dc1d382190606 0x5261f9845d1872))) (q (q (w 0x7e012801f151d 0x9e446586e90649 0xa6c6508157048a 0x76c4608051053a) (w 0x961bf836516c2 0x1c34127825314a5 0x444089810f0292 0x7e22e83f3003e)) (q (w 0x27dc17c81db0539 0x216c0c4881f04b2 0x22dc43b83f3003e 0x5b422e80391186) (w 0x232c333891e803f 0x1bbc37a88c1119a 0x4d400f88c70b2e 0x1eac3968999026e)))))) (q (q (q (q (q (w 0x5b422e85230f6a 0x22f400fc57505b6 0xa8445a8b51009e 0x3e4082821f117e) (w 0x20ec48380bb02fa 0x7c45a410f816e 0x10541508b51117a 0x87c45f8681021e)) (q (w 0x20ec483817d01f2 0x76c4f0401f816e 0x136c42d82a1116a 0x22fc64688bd0d3e) (w 0x241c0be80f9043e 0x13e20a804e821f 0x263c4cc8a8d0049 0x149c1a387ab0f5a))) (q (q (w 0x293422e83f30862 0x231c02788bd03b6 0x2d4434085750dea 0x232c5aa816d117e) (w 0x22fc00f84950956 0x5f407c8105043e 0x2dc41d89070176 0x3a4226401f821e)) (q (w 0x9626784db117a 0x197425582e518c9 0x19e46378526821f 0x7e00f8c8e826f) (w 0x4da0a4c5830cf1 0x31ea09bc58307e6 0x279c4f0810b0fb6 0x1a7c26d885b01c2)))) (q (q (q (w 0x2cc41d4157917a 0x2ec4070885b02e6 0x866610883a82fb 0x916214834d1931) (w 0x231c181c6f50d01 0x149c25183f31196 0x2b9a1d3c4630a46 0x187633484a305ba)) (q (w 0x2334183898d0489 0x187446586810dd2 0x26644f484630cd2 0xe9c3d489af0f56) (w 0x232400f88bb02f2 0x91610f88bf055a 0x18760748a4d089d 0x3a422886d51499))) (q (q (w 0x136c01284e1117a 0x87c45f8245099e 0x42a012c2ad1192 0x1c740ac87db18fe) (w 0x11444f7844f0ca6 0x1e72122c0e1003a 0x5643ed810b008a 0xa6c14e844d04f6)) (q (w 0x384122861d149a 0x42c643879c848b 0x1e5c0c187710fb6 0x3843fc84371076) (w 0x1b5633884570816 0x19a40b681830431 0xfd40c08ca48433 0x42c3ce805b103e))))) (q (q (q (q (w 0x1b541b282190fb6 0x9ec17c86830aea 0xa74466869f0ca2 0x115c07089e10536) (w 0x233210cc245117a 0x12940bf82f917a2 0x26c41d871d13ce 0x42c021879d014e)) (q (w 0x115c07081570fb6 0xfd451b4157917a 0x60c0c4883b103e 0x22f410c815702da) (w 0x2324012885b048a 0x19a410f88bf055a 0x1b2a00fc01f1176 0x264c4d7843b0516))) (q (q (w 0x7c5aa40258cea 0x55e26d8ca6803f 0x22f442d840b0cda 0x32407480e102fa) (w 0xfe4584417d88ca 0x1c44510421984b2 0x916251834d07ea 0x42a145c01f193d)) (q (w 0x1b5602d818901be 0xfcc46686ef118d 0xe9e1d3852909c2 0xd341d387110f55) (w 0x129463688bb14ee 0x20ec5b088c102fe 0x22ec10f88bf0516 0x1eac4f48ae2874f)))) (q (q (q (w 0x102c22b84db0a46 0x5fc25283a7117a 0x20ec5b088c10cca 0x22ec10f88bf0516) (w 0x1fe6054879c874f 0xe9c42d86d50172 0xe9e00f88b3103e 0x241e3058b070a51)) (q (w 0x288645d86651931 0x29dc46082451195 0x91645d85970606 0x230453b834d0859) (w 0x231c1fc88bb16c2 0x22ec2528683048a 0x20ec10f88bf02fe 0x91651083a70516))) (q (q (w 0x1fe4252817d1725 0x25fc45f883b0172 0x7c45982451192 0x5f6145821f1176) (w 0x7e00f88b3017a 0x216a122c99b0d59 0x22f434f84db0ede 0xe9e2e986be8517)) (q (w 0xf1c2ef86911439 0x26bc21b86cd0d96 0x264c5ca499b9326 0x19941a684289443) (w 0x27a42c688c114ef 0x233433886cb101e 0x102c34386930cfe 0x19941a68a7e95cf))))))) (q (q (q (q (q (q (w 0x19fc2ba858d1182 0x31d464f4b558f56 0x20ec42d85cd041a 0xfcc0bf8179118e) (w 0x21e4462851f0a46 0x7c22a821f117e 0x1af42d8849516aa 0x22f445d8ae70d76)) (q (w 0x7c22a847508f6 0x29241064b9385f2 0x5fc5e88b91119a 0x282c41d865b094a) (w 0x2efc5788bb1016a 0xab44bf88b304ea 0x21e44628b931192 0x7c22a821f117e))) (q (q (w 0x196c5e84a4985f2 0x1af45058179092a 0xc4c18a885b119a 0x87c45f82ad12fe) (w 0xb1417c801f08aa 0xc4c5e08c789417 0x5e4463885b0b8e 0x22fc28f852307e6)) (q (w 0x2d5400f8455043e 0x1aec35e85b1092a 0x282c464847b1176 0x7c22a8a49058a) (w 0x29262c8867e9417 0x2d5428f83f3118e 0x1aec35e85b1092a 0x216c38e88b496ab)))) (q (q (q (w 0x2b9c46683070602 0x22ec5aa864d0d26 0x22fc23a847b117a 0x282c00f8455043e) (w 0x2efc5d8829895cf 0xab44bf88b304ea 0x282e5058ae71192 0x19941a68a7f0fa9)) (q (w 0x174c1f988c10c0a 0x176c307820d118e 0xc5c18f84950aea 0x1af433f86df0b62) (w 0x1a4c61286e310b6 0x22f434f88bb09b6 0x21e4462847508f6 0x1af2307c4cf08aa))) (q (q (w 0x192c20c86bb1796 0xa2c3ce8aa108a6 0x2a405e80b904ea 0x25fc45980fd016a) (w 0x133c30788c9055a 0x7c10f88bf1416 0x22cc07e8c848517 0x7c46482ad12fe)) (q (w 0x1fe64db87f88c1f 0x1e72505c17f146d 0x20ec0538ae78166 0x76c3fc88b31416) (w 0x11ec45d87f98536 0xfcc00f8475117a 0x2d5610f88bf118e 0x216c4c981791435))))) (q (q (q (q (w 0x286e06480e10876 0xf8c42d818302d1 0x90c36685f5060e 0x15ac2b785db0522) (w 0x264c4d78a6306ca 0x282c41d8651119a 0x231c1f982751166 0x15ac00e856c9727)) (q (w 0x16c430485db003b 0x147c19884950d7e 0x2e4c3d487d30a4e 0x286c5aa864d0ca2) (w 0x102c34f867b08aa 0x2334338847b1176 0x7c23a88bd0dd2 0x183c37a88c707e6))) (q (q (w 0xcc610f88bf0516 0x925aac17f15e9 0x149c5e887a90c5a 0x2d441d8b55094a) (w 0x7c22a821f117e 0xa8445983010816 0x2e4e2ed856c804b 0x87c45f83f30049)) (q (w 0x7fc18c87f0804b 0x741ef85f50a2e 0x2ec63328aae8a2f 0xcc428b86510ff1) (w 0xfcc01288b51436 0x1a7c463840b0ce2 0x1bd445e88bb119a 0x11d423d86e90cf6)))) (q (q (q (w 0x22fc462828b0c1e 0x9600f8455043e 0xa2e0bc84db0a4d 0x2304198c34d1761) (w 0xa2c3d5854b0a2f 0x20ec17587bd10b6 0x23141508a0b116a 0x7c012845510f2)) (q (w 0x194410f88bf07e6 0x2b8e3328ae28ff3 0x27a4571854b1181 0x12940bf85290f56) (w 0x1fe445982f11076 0xfcc012801f08aa 0x1b8a3fcc21f117e 0x1ba442d8bb1863e))) (q (q (w 0x133c34f84db0d26 0xd945314bcb8866 0x17c4121856f119a 0x1ea44c9858d003a) (w 0x5fc45985291536 0x21e446284a51586 0x1634123801c9843 0x23143388a1b0fe2)) (q (w 0x22fc1f9801f08aa 0x17c43704a1b843e 0x23343498a3d0dd2 0x2f2c15088b51436) (w 0xbc417582f31166 0x21e44628c211076 0x108423f802508aa 0x22fc1f98433003e)))))) (q (q (q (q (q (w 0x27a428b87f9043e 0x1fc228bc01f08aa 0x31d415088b501c2 0xbc417582f31166) (w 0x231428f84a51076 0xa2c42d802510f2 0x11541f985170f56 0x145e10f88bf003e)) (q (w 0xbac4598a0b1075 0xfcc28b8bcb1536 0x9445f8879118a 0x7c10f842108fe) (w 0x1bd452445178866 0x11fc28b88c70ff3 0x10cc00f821f0842 0x15f43f586788a2f))) (q (q (w 0x11ec64b88c89437 0x7c28b8bcb9176 0x145c2058bca8a2f 0x3a44d64517803e) (w 0x2324156897f1166 0x9428b88bd08ea 0x9600f8879118a 0x19fa28bc9930875)) (q (w 0x26b6377897f8b2e 0xa7413d81db15cd 0x20ec18e80e113ce 0x216c1508a0b116a) (w 0x2e1446383f309b6 0x11ec45d84cf0d3e 0x183c00f8475117a 0x155a573c21f117e)))) (q (q (q (w 0x16c45e5c58d0a96 0x2b8c35683471182 0x19844f4899905da 0x1eac5aa85289183) (w 0x231c1f984a308aa 0x22ec267869f170a 0x22cc01288cb08f6 0x22fc307847515ce)) (q (w 0x109a34fc01f043e 0x198422a869f13d2 0x128c23a88bd0816 0x7c307847b1176) (w 0x94465821f117e 0x9464a88ca8d3f 0x2d56338898695cf 0x164433f86ef119a))) (q (q (w 0x148c1f98329118e 0x23043d5880f0a3e 0x128c205845515ce 0x11d445e847b1176) (w 0x94465860f003e 0x2b9e34f821f117e 0x23342f186ef04c1 0x231c42d859116aa)) (q (w 0xfcc0bc8329103e 0x147c29183e507ea 0xb7446087ab101e 0x128c34f8ae71166) (w 0x11ec45e88bb0816 0x94465860f08ea 0x87c45f801f08aa 0x2e3200fc879118a))))) (q (q (q (q (w 0x10542274025848e 0x2a840ed87b284c3 0x9d45c789848c1f 0x207e37a897e8d3f) (w 0x20043d4863d0a2d 0x148a28bc6710a4e 0x152c00e485b9566 0x163433f48bb8b1a)) (q (w 0x23062ee86c6917b 0xf3a463c2150f89 0x264c2ee83670792 0x9456d43c9935e) (w 0xf3e51e86e50dc6 0x25fe14e804702d1 0x982559ca330851 0x2f9c33c426181ee))) (q (q (w 0x2b9e486857717c2 0x10c25c6c54b0ca9 0xa9c4744b8f806a 0x30862ca868297cf) (w 0x2f9c45b8c2b88ea 0x128c3308be89873 0x2104090886098cb 0x31e604c833498eb)) (q (w 0xdfc1f985911231 0x1dc419b83390aea 0x11743cb867f18f7 0x24945d8886098ff) (w 0x31fc21e8aa701a2 0x8a415e820d08ba 0x221c19c86b90d7a 0x1234248833b1226)))) (q (q (q (w 0x31925d8c6750916 0x11ec63d89010f16 0x117463fc6810cfe 0x30e44828bb11242) (w 0x5fc5684bb191d2 0x1bbc09089191082 0x2a9c068892510c2 0x27a44c987ab087a)) (q (w 0xce463284a30f0a 0x31e2642c6750676 0x122c247847b171e 0x323615088d0990f) (w 0x22ea647c8e90172 0x325e4868c958bb6 0x1dc440a8b0d0d9a 0xc043cb8abd1933))) (q (q (w 0x24941f98aa709b2 0x248437a86e91232 0x11f44848bb1190a 0x241419d833908aa) (w 0x23a461c8c871202 0x12940bf8ad29943 0x249419a81231082 0x321449086e9191e)) (q (w 0xcec19c8bb108ae 0x2414245848d0922 0x23a461c8c871202 0x21045cc88609763) (w 0x48c09389251242 0x1a0419a86f10dee 0x24044828491191e 0x30e45d88909190e)))))))) (q (q (q (q (q (q (q (w 0x48e246848b1942 0x1364252817f0a45 0x17ac372412788ae 0x2ec605d8c789733) (w 0x34426d8173194d 0xce42c18afa9873 0x5fc63a4c85866e 0x100c2a04c7582f2)) (q (w 0xaa448e4c878df2 0x48e4748123191f 0x1b7a2bfc57f0aa5 0xaa44744ca18bc6) (w 0x2f7e5ef879a994b 0x32a60c7818b0255 0x1102655c2ad11a1 0x2f7e19d833917be))) (q (q (w 0x32b600c800f0669 0x247a657c1ff00e5 0x6ac2bf4cb185c6 0x6ae32e833d066e) (w 0x2f7a2bfc4c90d7d 0x2342659c0d109b6 0xaf41508cb5977e 0xbc45df4cb7825a)) (q (w 0x1e144c98a629973 0x115423a8423120a 0x32ee19b833b0672 0x32de65b8cb91919) (w 0x1b3265ccc7b0f15 0x32dc19a4cbd8bfa 0x4b265bc8e90246 0x32dc05182c7017e)))) (q (q (q (w 0x113a163c3350246 0x10f265bc44d07b2 0x32fe19d83390cea 0x2f12659c6751965) (w 0x2641634cc18dd2 0x2f7e17f8bde858f 0x330e285836d08a5 0x23441668bbf18f1)) (q (w 0x201c136826f0d4e 0x31943c28a3f0fc2 0x128c19e833b08c6 0x249434486730cc2) (w 0x265c4304c799986 0x10fc225892502b6 0x32d61668cb4887f 0x1f84353826d04de))) (q (q (w 0xcf419d86730d12 0x329423a891c9987 0xb2416186e6998b 0x27c09189ab025e) (w 0x26ac66189249357 0x331421f82c107b6 0x1e1451f89af100e 0x27c19a846318ca)) (q (w 0x242425188e918f2 0x24845d889010cc2 0x2cc095443f858e 0xb345df49ab81c6) (w 0x9bc65a86a698f3 0x1e1451f87e1100e 0x48c4d54cb598ca 0x221c21f841b0686))))) (q (q (q (q (w 0xdb423a84509357 0x118c65a4cc38a16 0x330c49286730d12 0x194c20d83431356) (w 0xcf419d8887087e 0x128c652891d11d2 0x2ec448086611212 0x10fe48282c71242)) (q (w 0xcd408e82e31081 0x9b413788d118f2 0x19cc34487e10d4e 0x1e14490833d0676) (w 0x11324d5ca3f100e 0x243263cc0a508ea 0x156a65ac339161a 0xd6c226864f0066))) (q (q (w 0x15d4630435b88ea 0x1dc41f98cb506b6 0xd6e4908c650f16 0xd6c65acb851231) (w 0xcd400789011212 0x2494071891318f2 0x241433084a31356 0x2404490890918ca)) (q (w 0x24640bc8ad086b7 0xb2416186e30dde 0x4bc6358c789987 0x21844cb89251986) (w 0x26bc48284a306b6 0x31944f487ab0f0a 0xd6e48089211212 0x21844cbc1790a45)))) (q (q (q (w 0x31944f487ab0946 0x31ae26789211212 0x31ac0a289ab1845 0x24242518c6506b6) (w 0x241449089010cc2 0xa8e15188d086b7 0x23a421f846306b5 0x2424652891d0246)) (q (w 0xd6e1638bb11202 0x28c21fc41f1719 0x31fc30c86d10132 0x22dc029854b1176) (w 0x15e42c38381121a 0x244c5c2891907e6 0x1dc42198123066e 0x249456684cf0f16))) (q (q (w 0x329448e833914c6 0x115c63287851326 0x240416389211212 0x266474835b1762) (w 0x26463083f31969 0x2b3453184cf124a 0x1e143c589930ee2 0x24041ad845718ca)) (q (w 0x23a419c89091762 0xb1c4908ca5123a 0xb2416186e28133 0xb1e3448a008247) (w 0x1a0c2ca8067116d 0x247404c847d06b7 0x197c5f04099994a 0x163433e49ab921a)))))) (q (q (q (q (q (w 0x9bc33186469763 0x1a24339833d0676 0x1d1e378874698d7 0x113263cc6f10cfd) (w 0x22da63fc44b009a 0x32e45f44cb58b2a 0x2fa633084a308c6 0x2fa44848ca90215)) (q (w 0x31fc2288419008a 0x240423a80e70022 0x24944c488609953 0x24244d784fb09fa) (w 0x24645f08be90f76 0x240433085750b22 0x16344908ca9099e 0x262420a8c329313))) (q (q (w 0x26447480e708ea 0x10c41d985d69313 0xaf416484c90afe 0x56c097812b0406) (w 0xdcc2c8858d089e 0x10542368c7f091a 0x56e4c480990022 0x4bc15e85cf0545)) (q (w 0x264005801111d2 0xb262c68595116e 0x118c63d878b0851 0xcec16484fd1212) (w 0x16344868665066e 0x11420adc15b1202 0x2641b9815b01ce 0x123463f415b88ea)))) (q (q (q (w 0x26423a815b091e 0xce42318afa82b7 0xdbc22842c9866e 0x15fe15388b68993) (w 0x173e20a846d18fd 0xb220adc15b1695 0x11b448086651562 0x243419b833b08aa)) (q (w 0x26261af855a88db 0x4b40c3813f0a7d 0x4fe37881230022 0x122c37181550a7d) (w 0x4fe378813f0922 0x4bc24883210dbd 0x2640088123027e 0x5b45ef413f8de2))) (q (q (w 0x5320aac0d10cea 0x100441282ff02ea 0x1e6c39781550a8a 0x4ac26180d10882) (w 0x123428188a110c2 0xcec4898339099e 0x1bc433a8011021a 0x241404c88e9027e)) (q (w 0x2644302412b82b6 0x16cc32f83f30a9e 0x19f42ba858d121a 0x330437289210bb6) (w 0x2e1448c833d066e 0x95c1f98a6a827f 0x16542a788b7131e 0x16cc19e83370aea))))) (q (q (q (q (w 0x61e33e81558cbe 0x11741f98b670705 0x14445b805304ae 0x158c2b085750b2a) (w 0xce4548867d0bb6 0xc865c28919066e 0x24840c38bb11219 0x37c09f815d0642)) (q (w 0x24320aecb851232 0x2484341858d02aa 0x61e09589090dd2 0x21840978c751965) (w 0x48c09f815d05f2 0x23a45c28919030e 0x241404c8011021a 0x436095890902b6))) (q (q (w 0xce422e8c7b1685 0x2462091c6750676 0x48c33e8c4b030e 0x4ac484810d099e) (w 0x4360ad890511d2 0x1364095c1230d05 0x4fc1ad8908827f 0x2414474810d124a)) (q (w 0x1e2c533410d82b6 0x19fc2c68c7b121a 0x11ec23e89011212 0x4fe22a83370676) (w 0x24341648b17158d 0x16542c68919116e 0xcf419b85750b22 0xdfc58b8be082bb)))) (q (q (q (w 0xcdc19c890d0af2 0x123c23d841e830f 0x61c45d86d1171a 0x246449083f30cc6) (w 0x115400886ef0dd2 0x15e464b4321827e 0xfcc180837f0d9a 0x31ac49086f51232)) (q (w 0x1e5c55e8771102a 0xc8449284d9154e 0xcec19c827f0146 0x4fc22a8905066e) (w 0x23a404c815b021a 0x1bd416389208643 0x22dc0eb89c48883 0x15e42c38053121a))) (q (q (w 0xfcc1c0c37f0702 0x1dc440a84411232 0x13645538797157a 0x110619b833b0672) (w 0x27a4632847b1201 0xce421b87930917 0xe02246c4550676 0x1db21c0c3370672)) (q (w 0x24841f983810916 0x249437786e91232 0x241419088d10882 0x56c09f867b08aa) (w 0x26608688e90132 0x43404c847d1211 0x4362ce867e8133 0x234209fc59b0cfd))))))) (q (q (q (q (q (w 0x24920adc0bd0556 0x2a9c54586ef00de 0x1bbc37a89251242 0x2342190c33b0672) (w 0x275c4804381817a 0x23a404c8c8e8883 0x1dcc3fa86788133 0x1102245cc850b06)) (q (w 0x329448e4441817a 0x2dc17288408923 0x228621489008987 0x264648980151959) (w 0x13224e2c2390c49 0x275e27c84c981ce 0x293a533c54b0ab5 0x13e44c84a6b89e6))) (q (q (w 0x1a642494a8b89e6 0xf543724ac789ea 0x95c62d43d587a6 0xc488888304a6) (w 0x2b761708adc95f7 0x2d0e12c83f70c15 0xd6e652835b1239 0x1a125b3c0ab0669)) (q (w 0x24825c2c6fb0b3a 0x11f41ad49ab9356 0x24121adcca5123a 0x3184480845d1786) (w 0xd6c48483f30592 0x30a25c6c7710aea 0x2a442f889011536 0x133c49289ab08f6)))) (q (q (q (w 0x1db40918aa7131e 0x115423a8c61120a 0x221c19c890d0d02 0x23a419b833b1226) (w 0xfcc5c687970aea 0xa8c2c6835b1212 0xa8e33f8cb511d2 0x32625c6c2570c15)) (q (w 0x24043cb8abd07e6 0xce422a847b086e 0x4ac5efc4d90676 0xd6c48484d90602) (w 0x1a0a095c8e90cea 0x23a433a8123091a 0x1ba4490835b1212 0x48e151812b124a))) (q (q (w 0x22ea246c99518c1 0x14a40b681650db2 0x31940c389e90f56 0x248404c86610946) (w 0xa8c09589250dd2 0x48c26d8861099e 0xd6c484845d07e6 0x263c2c689aa8133)) (q (w 0x48e2ba8c610eda 0x2645f0cb511201 0x11740918cbf0192 0x1ba41ad890907e6) (w 0x23a4151812b124a 0x27a46328be08133 0x117409180990f26 0x2494374892107e6))))) (q (q (q (q (w 0xa8c1ad89090256 0x2645a589048133 0x24241f986a10246 0x1c8c06b412386b6) (w 0x93c57d8739051e 0xc3c305863f04a6 0x244444186c91812 0xd6c48480070006)) (q (w 0xe47483010ce6 0x24142ca846d0d05 0x1f7400185db1176 0x1d3c3b589af0ee6) (w 0xfcc04c8c610eea 0x48c49086e9124a 0xe1ad89090546 0x15fa003c0b51081))) (q (q (w 0xd7a001c8e90006 0x2cbc2ad8aad006a 0x274c36640d7837a 0x152c06b8c8c8257) (w 0x161c2bc88b7121a 0x48c49080030aea 0xe04c890511d2 0x23a204cc0bb16cd)) (q (w 0x2f448040d78542 0xd6c48484630247 0xe06b88d10006 0x24642ce8be7116d) (w 0x19fa06bc6830006 0x246423a89050642 0x11541ad89090006 0x24642c888e901ae)))) (q (q (q (w 0x1bac60640038006 0xa8e2f6862081af 0xcd2001c0030921 0x7ca190c05f00c6) (w 0x15f433c435b83ae 0x12462ba867888db 0x22822bfc4190899 0xabc4684723817a)) (q (w 0x6fc0e182af916e 0x106c1b7855b066a 0x3a422684510c9e 0x1ce60018683123a) (w 0x171c4f48c651241 0x228633c89190fda 0xf64227864f0ad5 0xc074873907be))) (q (q (w 0x21040c688248e73 0x27cc1bf8b2507ea 0xce433c87f50ee6 0x5b432d8469066e) (w 0xa7413c86b091d3 0x7540f981f50536 0xc4898589116e 0x23a6474810a9223)) (q (w 0x19ac47484311201 0x12242828909124a 0x106422684cf1516 0x247448887391322) (w 0x1ce600180e90d06 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(3,12147253276),(4,14499438098204019703812),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(14,1121527164670066785),(15,1376296),(18,131403921899695),(39,23477968391372151219535215084577625337630391591044),(48,7674566190327676371077),(51,1843241),(52,8892267485169968095374),(53,3166850113202627131669033295454383770228203537),(55,14093884498192760496183),(63,113260906021007),(65,113260906135695),(76,14295285827),(80,981902380739747991),(81,100067639189659),(107,631425893486019173392600809631),(134,140754200436905),(135,2535600813381616266737337235669021),(141,1270082716897075218),(143,67102393593621030745907350),(145,12147392579),(147,12987079838376353505309),(149,314470019017617729175188652064),(155,299617157098894243277373636640),(156,102265387204763),(159,140754200338601),(160,8154397717272777048200),(164,13872496543863466238040),(170,75264229016761097383583811),(171,2393564521407059343750799686885398),(173,14294736937),(174,9187527940752552779829),(179,129359674934286682879205468),(183,8449626707038779580580),(190,118761484255272),(195,76170738873498934650208323),(204,1324083581899038726),(212,309521885896220996390659399721),(213,13134626771565946511401),(217,10773132750418941878276),(226,1026915284316102788),(227,1026919682631049348),(228,1044961022799618212),(229,11953940565911115702276),(238,8560307172580884021382),(254,14794766160564486242338),(258,633898146676441616215547707565),(268,279807093712985204193801535505),(271,15100870696),(279,14093884496544902029359),(288,8191178623676855869590),(290,2535588435190149223542019976560672),(294,14905446625006944854050),(296,1085495068713214127),(298,139654620700759),(304,7969961830873688367239),(307,9445881522748665798861),(318,11806425148020893155345),(325,12986944725439730024479),(337,77380144848956864486310063),(343,98967321780291),(346,3449173),(347,126035017979635242799349786),(351,138004615635100),(352,14966907031),(355,1720444885033271351),(356,12101573076292473626691),(361,1711436585662906427),(362,948300457841202021045948170271),(371,8633927506343123763357),(373,9335106447525364908189),(374,1032479775975929111078129664060),(385,139104932995288),(389,115457101795695840444506143),(391,115457101777677044089806879),(392,15348200029416728494112),(400,92918531563587),(401,628940642055360348704992313486),(403,4686035998007800537158),(408,1878056575856975954),(410,80273342496835),(415,887298196832829572),(416,896305396087570564),(417,950348591616016516),(418,124804368744580),(427,1468220762757849094),(429,1044928033289470087),(431,116561924366468),(432,125358017388676),(433,125358554259588),(437,1648379043718479918),(442,117661570228358),(448,14294736948),(452,15053020595190753755202),(453,1148548761762848927),(454,923326993851793540),(456,932334193106534532),(458,16712007905),(459,986377388634980484),(460,119860593524899),(467,9335178527112722612397),(471,594278926303732231058777817224),(474,887303695062114436),(475,9445872513899875115196),(476,36574359997418665543393365),(484,1022576860013884418950655770703),(487,633902377769191259588846256290),(490,1153061706366836926),(504,106389641527147773028835360),(519,2150145892881844370974053398265860),(526,4612231011162743545885),(527,981902380739747986),(530,1531274456747122756),(533,309520072655056519838460051516),(534,287231408959931151598462992416),(540,12617996333166656798742),(543,75566313316602463133253778),(544,54708357873014006293758019),(548,131953610063925),(566,13872496543863466139736),(571,140754200305877),(578,2793757),(579,126035018123768025208995866),(581,36574359997423613681270851),(582,1544791852698959939),(584,13873000948671133417560),(609,959335444603445301),(612,999917878962151559),(617,119688342092277903713206338),(618,106389051204313617334009887),(643,9150589481488032718968),(646,1144050652847530039),(648,5152286701149998147341654684778638),(651,2576106208444387287372540024184854),(656,240188780772717486580787871776),(662,9335178524913900683425),(666,1720444885033213983),(669,13872496543863466164309),(673,77380144799408473029337248),(676,222108060508226),(691,1135007172124975158),(703,999919528296767638),(724,76171182140357687318487176),(727,100067638149161),(736,77380661380303427791585442),(737,13429788193594314162220),(738,2515288693821595319438654726225964),(743,1121518367436087431),(747,1080994217999302828),(748,1135039063399170220),(752,1143997327339405366),(755,1148557009375109293),(762,1144046262788145326),(765,309521885637935051961304080413),(775,1121522213579014279),(777,77380587633869978248642737),(780,5213203265182545509298726564601992),(782,972895730301067430),(788,77380587593332631719485609),(803,129359564235807841105625138),(845,1148548761762881695),(846,1017933926738911415),(847,104465887043719),(853,76775202085084813036077206),(856,1053947328648847525),(870,1720444884026638398),(871,1139540462862303419),(873,42706621913894438075605797736637579396),(874,118757927297159),(899,14499618255385133416482),(900,115154464377298079441371204),(901,14647012050793696116740),(902,14942159955973048942596),(903,15089733908562725355524),(904,1878051628054650948),(905,2535588435190296797494609988698172),(906,1042382087364464605039352807492),(907,37783101282031965873807396),(908,11400650838089365364796),(909,3547445),(910,104465887019167),(911,3547409),(912,14462490564662384541702),(913,102765372911064103497793603),(914,10293760624173689438274),(916,3416349),(917,4612235505416387600413),(918,3547421),(919,3547423),(920,3350821),(921,3252519),(922,3350823),(923,124826092160020613624643610),(924,574473397201551210999197007939),(925,14352044320389790793794),(926,9335178533710866424028),(927,15089914065743839068194),(930,3416373),(931,140204444491991),(933,1044961022799282245),(934,13577366650333038419985),(935,3547447),(936,14499618272979467206722),(937,14794766178158820032578),(938,129202415255684),(944,3547457),(945,3252549),(946,3252551),(948,14942340130748496445506),(951,140200014946463),(952,3481929),(953,3514697),(955,80273342496803),(956,124826092304153396034289690),(957,12544348968460132958237),(958,224307083763778),(959,126035018231867610875183154),(960,127243944051482240049889330),(961,80273342496875),(963,17613853160286055090968586459025743899),(964,14130714927699528908848),(966,20771540473459218784335752075059691556),(968,16712081633),(970,139650795937950),(972,12654975394655268175904),(974,756685010740740136),(975,1026900988382969956),(979,954843394345042004),(984,127558718374054),(985,136904567210150),(987,1134987379439861884),(988,1143994578694602878),(990,100617260753055),(991,3449189),(992,3481957),(994,307042983687519092713074475052),(995,114852565098911132782731356),(996,314472436869243447634991497248),(999,1080944183911415920),(1004,3481969),(1005,118757994446981),(1008,124826092412252981700476978),(1009,963850593599782998),(1010,819735405523927094),(1011,1008886589873487968),(1012,810728206269186100),(1015,299617157098894249324284608529),(1016,1053946778691666070),(1020,16980582641),(1021,77380587593326035388268757),(1023,633902378027499741256382431391),(1024,38387896309796549677416479),(1029,9408915966558156980386),(1030,1117012568181407864),(1039,139104932995301),(1045,12581147881015041622024),(1057,887309742778802308),(1069,2576168112700238546999185020272672),(1073,77077654900917355112841366),(1078,3121509),(1090,1116993323036344440),(1092,14020088513050473963580),(1104,322625735446892757534245778289360861044803),(1116,9445872513899875238061),(1117,136905171443809),(1118,17181909221),(1120,115457101795695841719861327),(1123,307042983687519092713074475045),(1129,77380587633869427754893516),(1141,1080968925809049744),(1153,77077654900915705845399702),(1155,2292184663456931934276724996833312),(1157,125358553636981),(1159,12215287929),(1160,8559964864920249245763),(1162,9445881516151260184745),(1163,77380661434346623051677854),(1165,65969876167093161339265910414778744836),(1167,14020097521899197399100),(1169,1144039658134085701),(1171,8855464076159304409142),(1184,981902380337037398),(1208,1144034165945630846),(1215,67102393575606632236368007),(1216,1008923978503233625),(1217,68725114380340),(1218,104465887043734),(1219,14093884498194169839678),(1220,70126147164364328817426564),(1221,103367511432038939215175702),(1222,1720444882952806462),(1223,3416421),(1225,3383639),(1226,2810185),(1227,12986944728738600517663),(1228,3416445),(1229,2531777676972748910353812396277695066994422363388094283810),(1230,2535603292888878138225496202870864),(1231,2535603292888878138225496202870816),(1232,131401304367238),(1233,130857454428326),(1234,1026907584580100126),(1235,1153061709319864540),(1236,1531287651155107925),(1237,13135216812939207835715),(1238,140204444623077),(1239,3383679),(1240,3137917),(1241,38388006981251043833643039),(1242,115759001083088888255889430),(1243,103366375415941),(1244,2535603292889062655211326757535792),(1245,2535603292889062664220725840937040),(1246,981885336094474395),(1247,1148557009912430812),(1248,71334740735372763992096820),(1249,1013428674085699720),(1250,77380144857966262831538351),(1251,38388007003775639510253630),(1252,292188911588520834529724375062),(1253,277332120402534598015944507438),(1254,1153061709319733436),(1255,2892119),(1256,2576168112700718175857000131002400),(1258,2393611563733015098010213064146966),(1259,1013428677844263047),(1260,106389936675054051826204704),(1261,1117016413451517982),(1262,9408979012007419617453),(1263,633902377769191254640641196191),(1264,1148518521434792086),(1265,1148518521636118678),(1266,107598678058756989319151652),(1267,1148518522240098454),(1268,3416405),(1269,2892117),(1270,9335137996365948010692),(1271,972895730301067411),(1272,1044959371652948137),(1273,3514721),(1274,11843246595068828188704),(1275,240188780625111996147993804832),(1276,2352987320683521518265183074754572),(1277,14093884494345342271571),(1278,855784545856962695),(1279,1153061709319864508),(1280,1720444884831944759),(1281,1148557008301686972),(1282,5637570588),(1283,8191070527389791600782),(1284,4103816276144165773997616754870209056508084256),(1285,3579060210201847570461),(1286,107606942200102011533959204),(1287,100061195714612),(1288,136347495596084),(1289,9445872508951536042172),(1290,139646433132596),(1291,8560320674033514651784),(1292,131948912214068),(1293,15200662117170553856088),(1294,2150158270771006118241827568320546),(1295,824256599686299783),(1296,15237542081323005026326),(1297,9445872513898734067869),(1298,1135032458745126981),(1299,633901773306272447823716139170),(1300,98966583279668),(1301,1144046262788087982),(1302,1116972980930379896),(1303,9445872508950931939516),(1304,2793781),(1305,103065206253218178899132484),(1306,2353017036080758031746395856732196),(1307,29319661241973535297241117),(1308,1071984267952054441),(1309,855784546259771542),(1310,9408893424920318804130),(1311,3514709),(1312,140204713124072),(1313,9335178533710396661980),(1314,127554691555464),(1315,3449209),(1316,17181909233),(1317,14093884494344469831742),(1318,116010759012502),(1319,9335052421375286984858),(1320,77380587521269540660576461),(1321,14905446625006743552034),(1322,1148557008301629628),(1323,1044931881915711623),(1324,711649014467035166),(1325,83021986971678),(1326,10939973686),(1327,824247802385170518),(1328,103367622126017478889357334),(1329,12618144956902162473030),(1330,309521584107501461302619562044),(1331,127558718357668),(1332,136903694803111),(1333,76472860116370793573269658),(1334,1135023662652203097),(1335,954862083559333940),(1336,20771641892934876946358760133938937916),(1337,954863183070961718),(1338,309521886338902319565160202300),(1339,1531279404549447762),(1340,999917878962200726),(1341,116559507521589),(1342,309521886338884303517181771805),(1343,8458052039456695282286245492465732),(1344,16712007769),(1345,38388006855146405641027613),(1346,1017933926738911410),(1347,38388006855147505152417814),(1348,3449175),(1350,3449161),(1351,257520848090868998546137546760),(1352,1153061709319880926),(1353,99136086640987944151187464),(1354,623994323983129723818510745796),(1355,34155881083315910609518624),(1356,16644489257),(1357,9335106447525834768546),(1358,15827743316089602965536),(1359,37783433354950490037330002),(1360,109413689344135),(1361,2535603292888472296343975930331168),(1362,1026919676791791668),(1363,103367843486943064869191750),(1364,14093884496545103724606),(1365,1139531116677685405),(1366,9335097462319832735908),(1367,15385107023414757572676),(1368,12138480066441876488260),(1369,2353026940507877405001654930653252),(1370,1026920778719633462),(1371,1126024165750956215),(1372,56496977043998783962672026143597174866),(1373,3121495),(1374,3514711),(1375,8633900483645847994530),(1376,14020097521899197530204),(1377,102762273731957281459183645),(1378,130857454837926),(1379,9408852908469007302810),(1380,2393564522011669832017055712854048),(1381,12581116359116990382112),(1382,103366625961301253502320695),(1383,8855464076159572877366),(1384,12987016787981905887264),(1385,314466089824209518745889587232),(1386,12544308438262711246933),(1387,9445818464106941382829),(1388,1153061709319880894),(1389,1148555905367113890),(1390,14020088513050675388461),(1391,9408852906269715611798),(1392,106389641527148872540094481),(1393,12544240884268300673106),(1394,3121493),(1395,623990693036193246785116504131),(1396,63473212966842433723160152819062112290),(1397,1026920776303419446),(1398,1026937271394050132),(1399,125358554259621),(1400,103366375415972),(1401,810727104274112564),(1402,99517076930588),(1403,38388007003775639376035900),(1404,8633913990596103823522),(1406,14056941452306894463058),(1407,8855464092651978825812),(1408,107598936367221066481573956),(1409,131956697014313),(1410,14610298737421724516418),(1411,3023201),(1412,2292179711696774792755625400336416),(1413,98966516506685),(1414,99136086627472197265522758),(1415,9482747975546707083364),(1416,1157565308677881968),(1417,1157562001888608368),(1418,287231408812343685460319797277),(1419,2924873),(1420,250093207781369743351489265696),(1421,139104932995304),(1422,2292162378420493914625685722808352),(1423,1878109352683569237),(1424,9335097462319832473764),(1425,14093884494344268267571),(1427,12618253041644019048518),(1428,100617461874751),(1429,63777589254200074196631684),(1430,6715317457704702353462),(1431,136904768676053),(1432,1711436586065690677),(1433,972895731106103391),(1434,139650191573045),(1435,240188780625143531241661005846),(1436,15200626083974682902576),(1437,139649252048951),(1438,138553766912117),(1439,138549740404789),(1440,103065538357668497993728060),(1441,1657386792662138897),(1442,8707894651363545030837),(1443,2535588430354113872149584139403300),(1444,9297861642867715055701),(1445,16712007895),(1446,70427898954381372840886422),(1447,102767107193252801845829684),(1448,16712007893),(1449,118209782243382),(1450,14093884498192559169598),(1451,77380144799411771899838671),(1452,138550679928885),(1453,124255954919495),(1454,1121523864791859284),(1455,8597155634079757426866),(1456,16711983320),(1457,136905372737752),(1458,633902378470221580884208165026),(1460,77380661380305079072653519),(1461,3088727),(1462,4464580491881843695638),(1463,115759001083088888255914006),(1464,104465887043731),(1465,138552693170293),(1466,9445872513900143747260),(1467,124807187701924),(1468,99136086640982995006267400),(1469,99135754527527676150095889),(1470,100617260548231),(1471,1950092727538810912),(1472,62870636594538024132477063),(1473,1720444884831887391),(1474,1121528813467664553),(1475,2393611565848856647769397974941718),(1476,125356406153333),(1477,4353886516640704274454),(1478,13577312605488242360361),(1479,990910679573217413),(1480,100617462079638),(1481,127558516785263),(1482,12618104422856248696854),(1483,15348236069760230293592),(1484,9445881516150320775343),(1485,11806195463339580317725),(1486,38388006850629059836379167),(1487,11806488197315359408159),(1488,8597182656227612876950),(1489,14429905059),(1490,5192928284428276727195795363373266),(1491,1026919679208005684),(1492,102763306749625409194074141),(1493,9408924973757210370184),(1494,115460754593322397109829694),(1495,1148550408144494758),(1496,140754200338648),(1497,4686035993059863969821),(1498,824257697989820468),(1499,1148550411298726057),(1500,1148550411500052649),(1501,115461676930526082587607102),(1502,1720444882952609847),(1503,103366241173637),(1504,1026924081684324520),(1505,140754200223957),(1506,1153061709319749822),(1507,123314603042287727034376258),(1508,1139540462862303411),(1509,136905037226180),(1510,102762974748767778006278212),(1511,1080994217999442092),(1512,2576153251072795879985242326941728),(1513,77078171589914098054824056),(1514,1153060607593251003),(1515,19184980752106697886311087351585909644388511967101295580774434),(1516,14093884496544365264951),(1517,13577871053491706593360),(1518,13135108664975164244003),(1519,5050857295674064503928133587066942),(1521,14020097521898996146236),(1522,1711436585663029340),(1525,1148557009375576286),(1526,9445881522747390484639),(1527,76776124449311196661997694),(1528,1139542110049312935),(1529,9445881516150992011440),(1530,1720444884563615838),(1531,881448370657337264750505599044),(1532,1153061709319733357),(1533,7708197100478817945883887129886780),(1534,108312969494662),(1535,8634103167071704154212),(1536,14094172729670101811294),(1537,972895727079120967),(1538,107600485893723258083909700),(1539,13134604256868827963460),(1541,9445881522748665872591),(1543,1148557009375428796),(1544,1837530228068040750),(1545,4259615214973086965939501976721855833262358562),(1546,9335183041156771053688),(1547,115154464449364470646194244),(1548,14094388902452215595102),(1549,8412562074958963245224),(1550,5192923331761462141452026243301538),(1551,9445881514501724684486),(1552,16711876777),(1553,1004420922859872286),(1554,1148557009912430780),(1555,5172640921855320734684142732902562),(1557,16711868585),(1558,106390084249006641569333277),(1559,12617949347),(1560,9297978721614351212598),(1561,972895731106103431),(1562,8458074323888559693652228924153924),(1563,8855419053362740494448),(1564,2393564521407059343750801230389277),(1565,14020088509751603462235),(1566,13023923784179159572562),(1567,287231409033736143941413781536),(1568,77380661434362020442513596),(1569,5192923331759285186911614091829302),(1570,968389929234120836),(1571,14093884498194169970782),(1572,9445881521099398045855),(1574,9372081033455855206616),(1575,1144046262788169902),(1576,37783101282034714652876836),(1577,871608923411475778000564813856),(1578,13134644787616005505101),(1579,12544740797021346791491),(1580,5172611207365368944802145661894815),(1582,130307430326404),(1583,6653437518338680291284817728274438),(1585,106389051190798420002734111),(1586,12544348973408136634435),(1587,9187550532977187938430),(1588,1148554810150944994),(1590,17181909207),(1591,3088737),(1592,12986944728738331623441),(1593,12987052816779059044381),(1595,139104932864216),(1596,140204444549345),(1598,140204444491992),(1600,17114800353),(1601,100617462005910),(1602,12101609110037294940227),(1603,76473450434700800018350225),(1604,16980582625),(1605,9445872513900143747292),(1608,7969817696441608618119),(1609,15680241429891399876688),(1610,136904566497377),(1613,299617157098853705932320948292),(1614,36574286156390378748158020),(1615,92369513250856),(1616,1153061709118578910),(1617,103367696007569365969592342),(1619,2393564522011669832017055712542742),(1621,12080586819),(1623,918830541721149572),(1624,14020097521899197399069),(1627,972895731106570390),(1629,616559728475828936143981420611),(1630,115457101755150248786247729),(1632,1148557009912316094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749243,get4 s2749243 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749243 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43c57b81731845 0x2424490846905ca 0x133c24a84bd098e 0x113446884311082) (w 0x3a420a80bd016e 0x320c468410f8006 0xac40be82ad03aa 0x244439c810f0006)) (q (w 0xc341891d01d2 0x23440548320821f 0x5f615882ad116e 0x754190827b0535) (w 0xc860018589116e 0x9ec25ec1d50535 0x24740be810e8e73 0x1dbc430410f8d06))) (q (q (w 0xc26c84db124a 0xab4468844111d3 0x43c48283370672 0x7540f944419212) (w 0x87c4e9c1bf1323 0x39406d833500ce 0xe044804a8b8006 0x1e1421482ad15ef)) (q (w 0x157a57dc3370676 0x6f414388630452 0x19c10f88d104ea 0xc4898887055a) (w 0x264c21b84ed124a 0x2a2c4e1886115f6 0x2414336833b0672 0x1c8a10fc441021e)))) (q (q (q (w 0x87a220c3370676 0x274c45b421f82fa 0x87a391c0030b12 0x43e087890508c2) (w 0x43c32d865d15ed 0x43c341891c821f 0x13e027810a821f 0x9842e780450a56)) (q (w 0x196c29d421f81ca 0x163c15888b684c3 0x2d8448e810f0a57 0x196c05d8900821f) (w 0xcd408187228a77 0x19e400180e501b6 0xcec21e89930fd6 0xce422a80e9120a))) (q (q (w 0x36c19a853b0192 0x14ec248800301ca 0x1fac07280db066a 0x241419d843d1326) (w 0xce422a800301d2 0x6fc2ad44918192 0x15d42c388b70a96 0x248440f89190592)) (q (w 0x11ec484890118ca 0x1dc4248891d08fa 0x10f43c9879713d2 0x32422a833b0672) (w 0xcd40748905021e 0x124600180e501b6 0x136c1f98179166d 0x11f44d689091232))))) (q (q (q (q (w 0x19b4338891d124a 0x38448288610922 0xc19c80c901d2 0x1fc2248c10f08aa) (w 0x19fc2ad86d9044e 0x16342a58bcb1176 0x24244828671124a 0xc489847d08ea)) (q (w 0x1fc229dc491021e 0xc4898887147a 0x6e40e082ae8b9f 0x12442a585cf0ab6) (w 0x24743358925055f 0x14ec48e852b0a76 0xabe29582ae8a77 0x2f2c2e782270ab5))) (q (q (w 0x1244157891d0b1a 0xbe45ef42af8a96 0x89c30887f11232 0x2424482867f003a) (w 0x11d42c68bcb0ab6 0x1244087891308fa 0x24942a580030a76 0x161445b452b855e)) (q (w 0x15b433c891903aa 0x24842ed862d0b8e 0x20545aa86cd0d96 0x13644c98abd0fd6) (w 0xc19d8339154e 0x244445045858a96 0x240432d817d0916 0x11542c2890508de)))) (q (q (q (w 0x249429d8491021e 0x5f6295891d055e 0x196c19b833b1935 0x326c19089108917) (w 0x242423c89010cb6 0x244c3f882f902fa 0x43c22a83370676 0x2474001853b0922)) (q (w 0x155c2ad82270a56 0x2654642417d8a96 0x11bc4848905154e 0x115419d833908f2) (w 0xc8424589008643 0x5f42ba858b1232 0xabc492852b123a 0x43e29d810f08aa))) (q (q (w 0x5f60f981bd1955 0xabe49283271241 0xc8648c89ad103e 0x12542d889bf1249) (w 0x264c571854f154e 0x1dac0c389e9131e 0x15e416483f30eda 0xcf419b833b0672)) (q (w 0x61e22b890d0cca 0x2482245c6e90d01 0x556486848b02aa 0x11741f9848d086d) (w 0x554492867109b2 0x240423d8b510aea 0x43c19d8339030e 0x61e0ea88b682ab)))))) (q (q (q (q (q (w 0x234443081ab13c2 0x249447484db0192 0x264c5538437087a 0x19e43f687eb131e) (w 0x19b432c845f0aee 0xcec19c8155123a 0x556087890d0006 0x249443085e30715)) (q (w 0xc26784d909b6 0x10dc4c98a1a8357 0x246419d83390356 0x6ae22f86590cda) (w 0xaba1c5c47b0d01 0xce418186850dde 0xabe2c88b511202 0x2494246c6ef0cfd))) (q (q (w 0x2c6c49084a31976 0x2d444808665055e 0x24640d5891d0b22 0x556087890d02aa) (w 0x16c435f82eb1081 0x153c24a84a51242 0x27a44c78c5718ca 0xcf419b8913110e)) (q (w 0xac40c341ab9202 0x9d465541878006 0x3a400181870536 0x61e0aa89050006) (w 0x194c3418565089d 0x3a414e82af8532 0x1db219bc4750006 0x246432582c90356)))) (q (q (q (w 0x1a0c2ba859116be 0x11d40018291047e 0x247448083370cca 0x2414087890d030e) (w 0x57446841ab82aa 0x6ac14d82750d06 0x11d400180e91202 0x5544828187123a)) (q (w 0x2dc10f809882bb 0x2d4420a84310176 0x247423a80031786 0x5560aa8905030e) (w 0x554480846302b9 0xb8c00388d082ab 0x1f04402888905ba 0x249448c86891356))) (q (q (w 0x1a0c63e86fb0aea 0x11f4087890d0d02 0x5544848c891242 0x43c2be890c800f) (w 0x24720aec007123a 0x10c20c3c007055a 0x1bb44d341ab897e 0x27a4220421f897e)) (q (w 0x2434003891d0cb2 0x8fe0c388d1021e 0x241419bc0e90979 0x9d4003891d0cda) (w 0x1106001818711a2 0x247432c823f172d 0x1104087890d000e 0x119c48e410f916e))))) (q (q (q (q (w 0x61c4688123000e 0x2424033810e800f 0x1e003815d02aa 0x43e05e84671201) (w 0x10e02180450c39 0x13a087c10f1955 0x26405b804f8086 0x1c01a8b511786)) (q (w 0x247407484631202 0x11744828003021e 0xd8a091c4551212 0x24740aac03516c2) (w 0x5760038455021e 0x260a0c3c2ab116d 0x1f0440286a505ba 0x24344d5865f0b66))) (q (q (w 0x24645a885750842 0x249434484770df6 0x3224490815d18fa 0x1154087891d0246) (w 0x1154087891d16c2 0x48e158891c821f 0x2d442cd815b116d 0x576156838082b7)) (q (w 0x2b9a0adc15b123a 0x11bc48e89050cda 0x242211fc10f08f6 0x10543b98adf190a) (w 0x26ac48289250f86 0x2b9c2bb866d0cd6 0x110611f890d021e 0x222405e84c311a1)))) (q (q (q (w 0x76c04c44918c66 0x136c21b44c38006 0x2412295c33b0672 0x14ac36d853b889a) (w 0x31f418e890910c2 0x9b43f08689124a 0x130c526829d0536 0x1f044c988050922)) (q (w 0xe2c2ba89ab0f76 0x8fc220891d16a2 0x43c001833d0676 0x56c486865f0d42) (w 0x8fe2ce8b5082b7 0x11064f886510535 0xaac48e823f116d 0xe040ad8919055a))) (q (q (w 0xcd40e9818682b7 0x2344003803504f6 0x14ea0c3c00304ea 0xfe44fb84cf09b2) (w 0x1e5436a882504b2 0x5fc0c3829d05f2 0x234419a884105b6 0x194c13a827b016e)) (q (w 0x24240038035021e 0x246424589251912 0x2484001847b0606 0x32f4145418782b6) (w 0x1d843d488150666 0x2a9c3cd8993157a 0x2184270804f120a 0x83416d817f0632))))))) (q (q (q (q (q (q (w 0x61c42088d1066a 0xbe413a827904f6 0x130c14e829b016e 0xd448489251232) (w 0x3224245838b0606 0x57448e847b16a2 0xcec48988870672 0x248408780070006)) (q (w 0x16545a8404f82b6 0x13c072809882b7 0x554003404f8006 0x1fe448c4099809e) (w 0x242463282c91242 0x28fc04c847d02bb 0x13c480810f0ee6 0xe0601a8362830f))) (q (q (w 0x22f2248c04f000e 0x319449084c38dd2 0x2464164876d13d2 0x2a9c4928491135a) (w 0x2404087833b0672 0x26ac48c42c9809e 0x322423e8b6116c6 0x1f0c16489090923)) (q (w 0x12440ae4187830e 0x27a40278901021e 0x1e5c3b88793131e 0x11d40aa410f830e) (w 0x13c003810f120a 0x5564c888b6821f 0xd8c5778581005a 0x15d40038003121a)))) (q (q (q (w 0x5520aec04f021e 0x156430889190b0e 0x15d4001802d006e 0x91c10640378a96) (w 0x6e414d829d04f2 0xc489888703aa 0x22dc2c3832082ab 0xd7c1d9855902aa)) (q (w 0x152c33f80371086 0x2414484815d1176 0x15d404c847508fa 0xc4438339021e) (w 0xde0278901000e 0x43e45b80998246 0x247419a80a91955 0xd40034123806e))) (q (q (w 0x74c02f817c82ab 0x26445b81550246 0x163c01b891d0006 0x1c0278381021e) (w 0xde27f8c0a800f 0x5400780190f4d 0x2e43d3404f9262 0xdcc62240998152)) (q (w 0x2d2a087c451089a 0x8f42fa41238b2e 0x6f413b828682ab 0x74412f81f482bb) (w 0x2b0c0b98aca82fb 0x1a244cf4173894a 0x27c20c3c6610946 0x1a244e842c98a96))))) (q (q (q (q (w 0xbac36743218946 0x128c1764335841a 0x12dc20c8a6a86c7 0xb0e161812c8703) (w 0x193c3258b450d7d 0x14ae51e8ad88923 0x1ae411482b90419 0x3c61b453b8d7a)) (q (w 0x117c291458592ce 0xc401381ee8b2f 0xcc01481ee804f 0xb0e16181628b9f) (w 0x5de1fa81770a4d 0x193e074847308a1 0x147a164c58f0591 0x198425187e10f52))) (q (q (w 0xfcc205867109b2 0x11d423d888f1116 0x1a240ce819b08aa 0x191c55e898a8d9f) (w 0x102c22b867109b2 0x1c9236ac19d0336 0x128424b80d50bba 0x204428f8a010d8e)) (q (w 0x1f843c086d50f52 0x67400280010336 0x102c26c889b1106 0x21da36ac6711002) (w 0x96412b881d00ca 0x12ac1718aa28e47 0x201622a8c208f03 0x36c412c0b90eed)))) (q (q (q (w 0x210e5c8884181ca 0x26dc04b80e50eed 0x65444e88431536 0x26dc054877690c3) (w 0x65444e88431536 0x9d4430829b03b6 0x210e0ea82968eef 0x16cc444886d17b9)) (q (w 0x218644b865f0af2 0x228c38b858d112d 0x115444584a30b22 0x65c33f86810716) (w 0x265a436c7771156 0x102c26d8887987a 0x222c44786610946 0x22ac22a847b08ea))) (q (q (w 0x22863b788570eee 0x225c32f85b30aa1 0xa2c3d5898f0b1a 0x15d40ce819708ba) (w 0x2e408748b787e6 0x65407489850db6 0x223a0cac8a110da 0x22843418195116e)) (q (w 0x22ac43686ef1146 0x6563b788570eee 0x6560ca8c811125 0xe542ca806710ed) (w 0x1f843c289a890af 0x198425186710816 0x2d4423a888b111e 0x1a240ce819b0d06)))))) (q (q (q (q (q (w 0x1ddc4558195115e 0x3132436c8571126 0x21b42c888a30d9e 0x65445788571126) (w 0x113a0cac7771156 0xac443b46cf81d2 0x21b61a685528eef 0xa6a450c19d032e)) (q (w 0x209245bc1d301ca 0xa6c0e988258152 0x7ca420c2751082 0x1dda014c1bb0052) (w 0x6560ca88a71082 0x10ea3bbc1d91589 0xa9c43b484193f6 0x24060ca887f11d3))) (q (q (w 0x229c0ca82a910fd 0x2412484cc77120b 0x19fa484c90908fa 0x70459049118b2a) (w 0x654153887e9227 0x249648889009233 0x229a498c5e315b1 0x21fc49289678552)) (q (w 0x1ba44b34925832a 0x24940ca887f132b 0x26ae1d1837e933f 0x21dc4dfcc2b111d) (w 0x204c36682a709b2 0x1c8c50b48138602 0x228430588970496 0x16545a8888b07e6)))) (q (q (q (w 0x65443f82a710ee 0x1bd445189091126 0x204c3e087d9124a 0x65443f89091126) (w 0x2d44450888a8e47 0x21fc15388770b2a 0x176c45d8897032a 0x1c8e48488930e46)) (q (w 0x223c09380b5106d 0x1a0c5a884751116 0x27cc15388770b2a 0x65443f87230f86) (w 0x2092391c9091126 0x1c8c4b3481383ae 0x65443f899f115e 0x1ecc11e8a2a8e47))) (q (q (w 0x222c33288971176 0x21dc409859516a2 0x224c0ca887f054e 0x24244cf87031212) (w 0x20962fb8723124a 0x222c0de8665112d 0x16544098b5103e2 0x21fc38182a710ee)) (q (w 0x17dc4928909032a 0x65443f8825132a 0x259a391c723124a 0x21fc39188a30dea) (w 0xd7a391c925032a 0x6f42ad8aad0172 0x15e444b88138a96 0x1bd4451857516a2))))) (q (q (q (q (w 0xa9c4538877124a 0x1c8c0ca887f0552 0x21fc33a89be8e47 0x65443f88e9032a) (w 0x12362ce848c904b 0xb441bc3b306bd 0xa9c61588769143 0x1dfa474c19510fe)) (q (w 0x6740cd86610816 0x24642ca8876833b 0x24665a8888a9213 0x23a4447845d18a2) (w 0x65c42b88931212 0x1862492c7231156 0x6042a5881d00ca 0x1eac33f83f30a52))) (q (q (w 0x128c205842713d2 0x223c44e866108ae 0x1c8c455890911d2 0x249444b88571126) (w 0x207648089091232 0x225e34484d90d8d 0x13640ce880f1401 0x19fc37788af0d12)) (q (w 0x223c412819510fe 0x2074451890911d2 0x1c8c45588571126 0x2b520cac9091232) (w 0x654482419d8946 0x1c443f68260832b 0x14a2391c34d0afa 0xecc2d4481d87ea)))) (q (q (q (w 0x229a2d4c5590ab6 0xf6c1ba4825855a 0x22764f888578ada 0x23a60ca82ad10f5) (w 0x24060ca82ab10f5 0x21da482c8e9114d 0x24962ca89098556 0x229c0ca887b16a2)) (q (w 0x2d42445c88b11d2 0x178c63449678b22 0x267e13c8296932b 0x198c0cb819b168d) (w 0x19fa4dfc19510f6 0x229c0ca887b124a 0xd9416449fb91d2 0x224c25189be942f))) (q (q (w 0x21ec16e845508fa 0x23a4453888b032a 0x222c49286829117 0x65443d88e9114e) (w 0xfc625083f09117 0x147c06a84a10e49 0xf244f9898b0516 0x43a187491326)) (q (w 0x136444d8883000a 0xa841f986d50d1e 0x21ec33486f51146 0x22bc37b8893032a) (w 0x222c45589fb0dd2 0x3242204001920a 0x1364531898b06ca 0xcbc141400583aa)))))))) (q (q (q (q (q (q (q (w 0x144c987a90a4e 0xa8443f83f30002 0x136448088770b2a 0x1bd444988af1146) (w 0x66c4fd86f70dd2 0x65443d8669032e 0x644588ab120a 0x241422b8c891125)) (q (w 0x2464000888b1156 0x654492887a8003 0x1512000c001000b 0x2d6c42040d587a6) (w 0xa5c064865114c2 0x65e26c845f053a 0x65443d80011049 0x66e3778a488003))) (q (q (w 0x43368005114d 0x228c3198860865f 0x1ba445582dd0336 0x19c4457832f0cfe) (w 0x21ec000866d114e 0x1341ba4441832a 0x754164829d0dab 0x17bc33a887f0866)) (q (w 0x224c22088bb0db2 0x229c197867f18f2 0x433888af0cda 0x60ca887b1212) (w 0x1a0a0cac5911329 0x44478475000a 0x1a1c3714001920a 0xcbe19e8548800b)))) (q (q (q (w 0x24c219ec33d0ef9 0x2f404c44418dd6 0x15263798b688133 0x1fea0bec59302f9) (w 0x19cc18747258972 0x1d0e2bc874c861f 0x31423a6c6931881 0x1bb45d2477d88c6)) (q (w 0xbb633082ec8ff7 0x29fa2e2c5a10b89 0x19b41dc48258cca 0x21863188a648773) (w 0x10aa38ac6590e29 0x197c5fd442b8c5e 0x4de23481368c5f 0x21021e4c4e90791))) (q (q (w 0x136428b48418ce2 0x1c8e23387228a2f 0x7a0cbc66d032d 0x1ba43a648778562) (w 0x21ee33888968e9b 0xf221dcc65b0771 0x297459543c987d2 0xe2243fc9ef089e)) (q (w 0x1f82441c4970942 0x334146870f067a 0x10dc21d8b5506d2 0xa240018993135e) (w 0x109a445c0010ce6 0xd341a7888b0f0a 0x222e20584590cc2 0x1f4419e85b306d5))))) (q (q (q (q (w 0xc3410b86470e7e 0x1a9c1b3828d0566 0x2d543638bf50d46 0x26bc40384370876) (w 0x108c3c28a3f1326 0x116433086731116 0x108a10bc0010816 0x11641a6828d9056)) (q (w 0x1bb4548430d8816 0x191e2ce8b1a867b 0x10a21d9c3b30d81 0x16cc12247d18cd2) (w 0x256c5ff424587e6 0x222e34986549057 0x223e2e682ef0d81 0x23f44be876f10e5))) (q (q (w 0x74c0f9489391ca 0x31bc294489780be 0x2c063489b8cf2 0x1e94278400b8022) (w 0x16d42a740118ea2 0x13c632086310696 0x25223d2c41908a5 0x21d2451c4e109b6)) (q (w 0x228e451886709b2 0x2572453c4db026d 0x15c2455c5830afa 0x1b4432a48af8be2) (w 0x19b433788ee91d3 0x23ec33a89449203 0x16cc3f749019202 0x15cc2d5880a8fdf)))) (q (q (q (w 0x35606a853e9017 0x2302482c4c50d7d 0x1712460c63d0c6e 0x84e302860b0426) (w 0x242644880b314bd 0x28723c4c7890d99 0x154c2a883a30b6e 0x1bb45f643a38002)) (q (w 0x149c1ce85229233 0x24c60008ae8924b 0x1aa3c3c0010f0d 0x45eb406b8002) (w 0x26000800892b7 0x1c3a207c001081d 0x4385470f8002 0x1c36000870c8e17))) (q (q (w 0x1cfa4cac00114a5 0x4383473f8002 0x7f600081fc8e0f 0x304a48dc0011235) (w 0x450e49bf8002 0x936000824c93df 0x2c8a000c0011335 0x166c34146398c72)) (q (w 0x11ec23789449337 0x10a40918a2493f7 0x286e4a3893712ea 0x24942fe83c11395) (w 0x8c400385a30a4e 0x17c0e981f4943b 0xd84516859914a7 0x12e42188b8f0156)))))) (q (q (q (q (q (w 0x11341ec8515071e 0x251420a80e9089e 0x115428d897308ba 0x7d42c788d287b3) (w 0x1940ea84950736 0x1c0c417852513de 0x94c12c85fd0bba 0x118c49a83d90bee)) (q (w 0x514361897911f6 0x261c2d181790a36 0x1b2c34886871496 0x1b34118824b000e) (w 0x287440284e1060e 0x1d144f987590666 0x292c36681790e92 0x208a1ecc30709c2))) (q (q (w 0xa8412c81d500ca 0x24a22fec2ab003e 0x464561874988ea 0x53c553809313f6) (w 0x1cbc4f4899302a2 0x149c3da87ab0f52 0xdac1f683c7079a 0x292c366898d0d06)) (q (w 0x24e27086cb0d22 0x46649b86f51265 0x7c42fe809304b5 0x7c156817903ee) (w 0x1f343a0824b0556 0x8c40fe87270e0e 0x1b2c34886cd0b46 0x20142ca830709c2)))) (q (q (q (w 0xf6414181a70422 0xab415082ab003e 0x1384365862d0c72 0x165400f4093860e) (w 0xfcc4fb414f8556 0x19fa0fec68308aa 0x7f4341847b0232 0x5e42708987029e)) (q (w 0x298a08cc093060e 0x108450d821186ee 0x250a118c4550852 0x8c458d84750422) (w 0x264c22a89f70852 0xccc3ac89e90eae 0x18b44c3898d0d06 0x4642ca81fd0d96))) (q (q (w 0x5e4155801f0126 0x27ba049c30709c2 0x6b4292860d074a 0x17742c7895f07e6) (w 0x1f642ba85a30bbe 0xccc3af89f30eba 0x6b62c989728233 0x7540f741198232)) (q (w 0x964417806503fb 0x1b3408c824b035a 0x69c00386911496 0xaac00f83d90506) (w 0xa84156809311f6 0x138431c86cb0c5a 0x28b208cc30702f2 0xa6a108c0a70166))))) (q (q (q (q (w 0x26444d18063110a 0x23ec08c823183aa 0xf6414181a70126 0xab415082ab003e) (w 0x18b436685db0c72 0x24e18384e10d96 0x308408cc2ab003d 0x19dc4fd874884b7)) (q (w 0x9ec05d834086d7 0x2e8c30e829b06e6 0x24d40ea89fb01d2 0xa6a1ecc94511f6) (w 0xdac61043ed9346 0x19ac338811907b2 0x2422292c0930ce6 0x1a0c2238847088e))) (q (q (w 0x16542b889a30536 0x19c436685db03aa 0x24c292898d02e6 0x23ba2fec30709c2) (w 0x19cc33885fd1856 0x2c722fec1190126 0x164c1b2897307e6 0xa6c32889a30ae6)) (q (w 0x1c1e47d811903aa 0x152c0ea858f0ad9 0x1c1c4af81190e83 0x17f44a288fb01d2) (w 0x1b342ed81790a4a 0x19ac33884e1060e 0xf62292c0930ce6 0x1494402811908c6)))) (q (q (q (w 0x24c338866b0ce6 0x8fc47c40938232 0x149658d88fc847f 0x167411f88ed0946) (w 0x148c29383f311f2 0x2cbc477423f89c2 0x8fc2ca8a7308ba 0x464150881513e6)) (q (w 0x148a11fc1790126 0x7540fa45fd9502 0x46411f814f0e0f 0x205c3b083330496) (w 0x8fe0bc83070126 0x20b23a4c3f51061 0x1d2458d83f507e6 0x27cc293823f00ca))) (q (q (w 0x4640a784e1102a 0x20a11fc1790126 0x6340fa808d07c6 0x24cc413862300ca) (w 0x21142d8860307ea 0x1a242fd84a30d4a 0x149c1f2823f0cc6 0xccc12581190bfa)) (q (w 0x203c4cc881513e6 0x53c5a8814509c2 0xc1c04988170ec2 0x20e0a78a8102f2) (w 0x53e231845d07b1 0x5dc41780650e0d 0x20544f984e1029e 0x23ec08c83330496))))))) (q (q (q (q (q (q (w 0x1d8415680830542 0x5e41838093102e 0x6b61f981ac82ef 0x5dc0d6814f0a4d) (w 0xab415081190106 0x1384049881513e6 0x734106408382f2 0x24e32686970536)) (q (w 0x31da086c10d12e9 0xfcc3c4414f88e2 0x6b61f9860a82ef 0x8fe26c845717a1) (w 0x2214516805f0215 0x543f343d98166 0x17ee4a78019001e 0xdfa2fec70f0711))) (q (q (w 0x30b2301c3e706ce 0xec41d9462382fe 0x7d401581f08767 0x1c1e32686b88057) (w 0x2be2389c65f0e25 0x1e262b8875f8342 0x12ca3e6c0e914f1 0x1812259c73b0f42)) (q (w 0x26bc2ee86c7077e 0x1cee3f987d90fd6 0xbd2004c0090e41 0x2c12390c1ff0412) (w 0x292a3d0c4d709a2 0x73455f48178ce2 0x1b9a416c29d1206 0x119c4944909947a)))) (q (q (q (w 0xd242fe4a1b88c2 0x292e2518996943b 0x15ca52fc04506e9 0x16b42d581db1542) (w 0x2996074829a94c3 0x85e34484d9042d 0x108a535c0970215 0x16ec4f74a7993d2)) (q (w 0xa7c1b28b268b77 0x2a06066843a94ff 0x1d5605480b90ea9 0x25aa545c067003d) (w 0xab446f4abf8552 0xcde13a8336958b 0x2b5625f8415171d 0xa7256fca4d0899))) (q (q (w 0x9d414b4ae781c2 0x2bbe070832495d3 0x2bde14380b505ed 0x281a170c2e113dd) (w 0x22409e81610db6 0x157a09ec07501be 0x148a0b0c1eb03ce 0x1a920f5c4a308ae)) (q (w 0x27a455c46a58d12 0x16b42d5801c940f 0x16ac1ca894e8b57 0x117426c851e8b57) (w 0x2c5c1bf45ad87e6 0x1654462494f8a9e 0x77c08c45ab8b56 0x9d45308754918b))))) (q (q (q (q (w 0xaac47b88df0eab 0x27ba2d5c5ab054e 0x29862db88df8b6a 0x1a8c55ccae515c5) (w 0x38c3ed810e95f3 0x128c3914afb8316 0x2c6e3b28356962f 0x12ca58ec5dd0c15)) (q (w 0x183216bc9ef05ae 0x120435144b384ae 0x12842944b238d16 0xc1417d8994964b) (w 0x2d160708984964f 0x16ac4b587551589 0x23dc2d58abe8eab 0x12f443b45ab8eaa))) (q (q (w 0xb41af475584ea 0x23de13a84bc805b 0x1e7a4b5c34d13c9 0x24624f2c0bf015a) (w 0x2fdc21149198a06 0x1e8c25a4abf86a6 0x125c58244b58ea6 0x10dc4928597077a)) (q (w 0x116c205866d13b2 0x165e3028964877b 0x239a3d1c2590c19 0x217447288d91232) (w 0x1dbc4344925919e 0x76c05487e693b3 0x9d4562c29b0172 0x27664ec88f0968f)))) (q (q (q (w 0x2d8e1a783670bf9 0x2d9e47c876f10dd 0xa625b4c1db0add 0x23f25cbc6871802) (w 0x1a441854ba59906 0x1a3c1e384b48617 0x1425e1caa90d9a 0xacc3654bd780ea)) (q (w 0xcbc3f04bdd8d22 0xd241b48b62865f 0x68c0d082968fc3 0x2f8607287e697bf) (w 0x1eda197c6c5065d 0x19242ab46c581ca 0x2fa62f8833c97cf 0xcf42f185ef0b09))) (q (q (w 0x8362d5820c8b0b 0x18623f8c5ab0fe1 0x16ac17546198b56 0xb9e2d582e685d7) (w 0x1ffa54ac5ab1529 0x16ac35847ff8b56 0x28f62d58a3c8d63 0x277a54dc5ab1535)) (q (w 0x16ac5b249df8b56 0x218e2d5886296cb 0x2eaa481c5ab1205 0x16ac0074bab8b56) (w 0x289e2d58a26801f 0x6200ac5ab0029 0x16ac06b40198b56 0x2fde2d58c1c81af)))))) (q (q (q (q (q (w 0x309a5fdc5ab18b1 0x16ac1e74bff8b56 0x14ee2d5853a879f 0xcd2295c5ab0a55) (w 0x16ac48443358b56 0x1e262d587889213 0x20b23afc5ab0ebd 0x16ac049482d8b56)) (q (w 0x16ae0ef88768127 0x255a600c0db17c1 0x1fa2604c8d913b2 0x3c414e4c0b801e) (w 0x20d43b78854981b 0x944844c13907e 0x307605a8848804b 0x643f24c2391b2))) (q (q (w 0x3f429f4c27801e 0xf3c0d0829b01f2 0xf3e13a86ed13ba 0x2b8a4eec0190f6d) (w 0xefc1bf4c2993d2 0xfcc44d43c5878a 0x302a61bc65b185b 0x1562605c019002a)) (q (w 0x17262cc81b90b92 0xc744f3864d0dc5 0x31244ef4c4181c2 0x2a6c18f8b9893bf) (w 0x1f416181689733 0x3844f142c381be 0x312615488fe988b 0x1832625c2ad11cd)))) (q (q (q (w 0x23f2626c2530b6e 0x163c5334c518552 0x3c00a89dc98af 0x316650b843c93bb) (w 0x157a62dc5eb1535 0x10f2630c5990b8e 0x5fc61b4c6586d2 0xba448b4c37907e)) (q (w 0x96349802498d7 0x2062632c0d318c9 0x206a40cc1830312 0x206640c8835031a) (w 0x214a40dc2a9107d 0x2e646074c6f816a 0x2d440d4b998dd6 0x31d61dc84a51037))) (q (q (w 0x304a012c0251535 0x129463a8289016a 0x1fca609c3b909b6 0x2d441f4c759926) (w 0x16c463a867898ef 0xefc1e586b916ce 0x4434986ed1732 0x31dc25884af11fa)) (q (w 0x196c4ec885f1102 0x1254267845b0cda 0xc60983b90902 0xaa447843bf8552) (w 0x315a240cc130797 0x12c440d4881837a 0x31ac501481b8772 0x125426788fd0dda))))) (q (q (q (q (w 0x12041df81450772 0x218a1dfc2a91036 0x22540da81bb1802 0x2bc417780248903) (w 0x120461184b112aa 0x133c2d588bf112a 0xefc13a8c130772 0x206e2d58af4804b)) (q (w 0x2a405c88b70035 0xee4258881b016a 0x232a40dc3bf04ea 0x1eda4ecc5ab079e) (w 0xf3c05480b9116e 0x9d4012881b13b2 0xee424a84cf077e 0x136c622885c804b))) (q (q (w 0xaa446785ab1166 0x5bc0f743bf804a 0x28f43288aa50372 0x74c02f829d0536) (w 0x10a45da87e9068e 0x5be43e80a70166 0x20f433c87ed13d2 0x19b432d840b0962)) (q (w 0x16ac45983b908b6 0x206e01282a9119e 0x1b8c4ecc31b0a75 0x2e663768b678d26) (w 0xefc46c881b11ca 0x9443e82a9119e 0x961dc8495099e 0x921dfc0e513f9)))) (q (q (q (w 0x9941064025855a 0x6f4578481b84be 0xc64189820c93fb 0x2e42f084bc9827) (w 0x23fc2d588cd04ea 0xaa40128c4b004a 0x2b641ef8512804b 0x28f44164513978a)) (q (w 0x206c2f58624905b 0x1aec1d582e91536 0xba634985cb0d72 0x308e42980b511c9) (w 0x236a41dcc9f1075 0xef438585d306aa 0x21740bc80cb0d7e 0x10a43f481d313c2))) (q (q (w 0x20b417980b3014e 0x196c05a88cf10fa 0x10dc01f80c9000e 0x1a4c205866d08b6) (w 0xbbc0da8af0807f 0x20fc41e883910c6 0x324611883b007e 0x6400a801a807f)) (q (w 0xaa401f43bd801e 0x27cc3f689e90b56 0x19e43f589930fea 0x2db4336845b0cb6) (w 0xee425284a3092a 0x287a01fc2ad004a 0x2e441f801b04ea 0x16ac57a80b50152))))))))) (q (q (q (q (q (q (q (q (w 0x2db415484b10192 0x5bc467470b8772 0xaa40b7c8b30816 0xee4258870b107a) (w 0x196c33c87ed13d2 0x1c2e2d5845b0cda 0x218c24082ef050d 0x3002240c89504ea)) (q (w 0xf2c24088398172 0x12062d588bf12aa 0x1eda362c6c511f9 0x20ee47e8ba503a6) (w 0xd9433c8b6b086d 0x73c0f7823b00a2 0xa1454d87e500be 0x20ec3768a0316ca))) (q (q (w 0x32452e80a90172 0x196c205887716da 0x120424a845b0cda 0x9401f870b0772) (w 0x1f84214423b8552 0x127c22d865b0816 0x10dc0b7883d0903 0x1fb43f589e91326)) (q (w 0x19b432d840b0cf2 0x32c2d5800708b6 0xee411d8b6d124a 0xaa4012803f0e16) (w 0x994310403f855a 0x309a0b7c5930bc6 0x128c1dc423b802a 0xd9416489228c43)))) (q (q (q (w 0x23dc0648b6c8e17 0x233401282a911fe 0x27c2012c5ab007e 0x312a41dc4bd0ca2) (w 0x832012c03f004a 0x304c51d403f8596 0x1552165c2ef1536 0xd3c50e45558b62)) (q (w 0x1cd639a8198869f 0x1b22492c0c911ed 0x304c5734a1d8bbe 0x2bd607088f69477) (w 0x107620e8835107e 0xefc57881b51825 0x8e40f74b6b9536 0xefc0e98ba59536))) (q (q (w 0x29640de89fd00be 0x2bd4439885910d6 0x7ca57ac0b90152 0x17c600c1d70b1e) (w 0x2bac3f281bd184f 0x2e4054834d15ea 0x1fb44f4840b0852 0x196c22d866d0cf2)) (q (w 0x2dae0098b6a98af 0x107605a841d18ad 0xaa443b802509da 0x32c2408bc298af) (w 0x26bc20e8535060e 0x1fac4c984370672 0x102c21483a116da 0x19b433c87ed13d2))))) (q (q (q (q (w 0x941dc865b08b6 0xa2c57a883e8673 0xddc19c81270c42 0x27a405a8429069a) (w 0x10dc3fa89f30fda 0x1fac4c9840b18ae 0x116c32d80250cf2 0x299a19cc8770cda)) (q (w 0xaa419c4377837a 0x116c32d8c9c8673 0x304c0dc8c00883b 0x29c3f4805f077e) (w 0x21f4258883d0166 0xb2451587408903 0xf942a086f90c43 0x1b0c1a7803b070a))) (q (q (w 0x22cc46887f50ee6 0x10f419c88d90b56 0x9433c87eb1326 0x102c336845b0cb6) (w 0x28ec2d881608077 0x23c12582630c0e 0x84c5a183e51042 0xcc63088e1065e)) (q (w 0x2543f48063005e 0x285c21e803b0122 0x239425a81310016 0x1da41dc84950902) (w 0x9045528349069a 0x102c21080e10316 0x1fcc3ec87eb1326 0x19b422d865b0cf2)))) (q (q (q (w 0x21f42d588b311a2 0x13a427184cf119e 0x13b442e84d911b2 0x10741a38339004a) (w 0x10dc50b8aa4804b 0x19e43f589930816 0x233c336845b0cb6 0x107419c85ab1166)) (q (w 0x9615682a9004a 0xbe37c83fb0a81 0x12f201dc5df0c0d 0x164c41d40918346) (w 0x16642e38be6812b 0xc4c35841619916 0xcbe1df889714a6 0x153a19cc39d06fd))) (q (q (w 0x196c1648959069a 0x9446185a50b42 0x32421e83650b56 0x264c0ea83b98536) (w 0x19e43f687eb131e 0x116c336865b0816 0x23d413a85ab1186 0x1076154802511ba)) (q (w 0x9b44c9898f0771 0x1dfc13788f503aa 0x169420585a70fda 0x196c33c87eb083a) (w 0x942d588c308b6 0x13145cc40258cda 0x12c41728b4084db 0x3ac516426f9752)))))) (q (q (q (q (q (w 0x215c2b740eb81e2 0x24421dcc59505cb 0x2a842b7441d8dee 0x13a6583860a8903) (w 0xa5c0f7821d1479 0x182e05c88848b57 0x23823bfc6e91221 0x310442e483b8b66)) (q (w 0x30f242bc4cf09b6 0x299e2058127094a 0x28b257ac2851749 0x182c05c80a9143e) (w 0x2c1e0128a1f84ea 0x29f634482e314f9 0x12bc1a9806d13f1 0x17ec37b89dc80db))) (q (q (w 0xe443408a6714fa 0x3f400d8397071a 0x25c20580e50172 0x2f7a4fcc0b5160e) (w 0x27e4103820b15de 0x1ee2103c8f70d86 0x9d405c80fb0b56 0x28f207dc285012e)) (q (w 0x26dc57887b9036a 0x25c13a829701f6 0x122a07dc20703aa 0x22c461782f701fa) (w 0x39407d82010416 0x23dc10380b5160e 0x5e41f9851681f7 0x26de37489cc840f)))) (q (q (q (w 0x16544e6c0fd0d05 0x27e601280fb11c6 0x99452fca5f03e9 0x91c51583db041a) (w 0xa742ca89a313e2 0x2bbe14d82790ca2 0x2bba16ac2d50a69 0x238c43e84330d86)) (q (w 0x2c1e4fc802501f6 0x16544d186d90cfd 0xa6c14e8b0711ce 0x27e401280fb11c6) (w 0x27a418840fb83aa 0x3ee22c80fa8623 0xe524fcc41d12c1 0x27e64fc8b078b36))) (q (q (w 0x1364252817f194d 0x18ac205884b1296 0x166c4e64b418cca 0x3244fc8b4116db) (w 0x943308665143e 0x1a024fcc0b511ee 0x2d065b68b0f01fa 0x2a6c33f81e915e1)) (q (w 0x7a60d08961161e 0xbdc10e810903ed 0x1a0c15c8a9b05ce 0x7a42cd81bd13fa) (w 0x26145c8829b0342 0x287c4fc82751682 0x11643328661004a 0xb9e64a86c683d3))))) (q (q (q (q (w 0x10da17bc1b91641 0xb9c4088a89142e 0x1ba446c88e709b2 0x1a0c33f84550dee) (w 0x238c47288db0b36 0x18b4330866503d2 0x9420580fb0c56 0x12c455c891e81f7)) (q (w 0x37c51641e985c6 0x7a442849f981b2 0x287e012840b016a 0x329a40ec1811039) (w 0x3445a0c4db02f2 0x1bcc3438ca096db 0x16cc40389730d4e 0x102c5718713147e))) (q (q (w 0x12c4012897b0a06 0x92c48a4ba585c6 0x1d644b983330de6 0x1c4c38885b10b66) (w 0x5c4012840b069a 0xb8c5d2887105fe 0x9442884b112f6 0x2d450f80fb11f6)) (q (w 0xf945fd4915804a 0x1eac3118529099e 0x91438885b112e6 0x22a4205834d0e26) (w 0xb8c0bf84b1004a 0x25ec428891512a6 0x1c4e01280b5143e 0x1c4c43880d102ad)))) (q (q (q (w 0x240447d840b02fe 0x214425880fb0866 0x9448a8953016a 0x203454d8a2e82af) (w 0x1a428084f700ee 0x22a464386f90806 0x9c200807280d3 0x9740e8808d010e)) (q (w 0x9e54d82ef00ee 0x2eec14381b50ebd 0x662039c64d0d2e 0x18ec14786c90bbe) (w 0x1afc2d8854f0c86 0xc04399802700e6 0xf141b28011160a 0x1f04632843d1316))) (q (q (w 0x1d3c4c989af0ee2 0x10a43c787850f16 0x22a40ef840b069a 0x460128953028a) (w 0x20bc032806912e6 0x2144257849f02f6 0x254c4bc816d016a 0x28b203bc495004a)) (q (w 0x5f4031805f0152 0xba0a2c8a91536 0x172c406802f8a02 0x51435e86c10d2a) (w 0x1d620bec18b0df2 0xc04199840b155e 0x1ae41d685408333 0x1a4c376850311a6))))))) (q (q (q (q (q (q (w 0x27bc11a8b42878b 0x1c7c1e487d9010a 0x10a43c787850f16 0x66416f82d10266) (w 0x12bc20583f704b2 0x1940084085893e 0x12bc1a68085105e 0x25ec4b98851093e)) (q (w 0x12540c5817d078a 0x2d4012854d12a6 0x46012897900ee 0x97451385310645) (w 0x1004657832280ef 0x1dc04680870a5e 0x2e45168075004e 0x1a44e183c50152))) (q (q (w 0x62c05a88a900ca 0x1a60a28978804f 0x1b0434a85cb1019 0x1be401780690d7a) (w 0x25ea034c18b12f2 0x1a44b983c5010a 0xd34013882f02f6 0x3240c580b510a2)) (q (w 0x23ec00184950022 0x25e42a684331202 0xa1a008c02512a6 0x15c40a2827703ce) (w 0x179431487890c4e 0x264c21e83650b26 0x20341fd8ae30f0a 0x1be40be84b70982)))) (q (q (q (w 0x2e44fc40758816 0x237a03bc54d004e 0xb7c16884e30bbe 0xccc4c58b430c1a) (w 0x1d844c983c90fb2 0xfdc3c787850f16 0x9640bd840b15c6 0x25ec41780858602)) (q (w 0x2d41e2807710a2 0x62c2a688fb0006 0x10cc480807512e6 0x2fa42864077804a) (w 0x22a41668a9b0666 0x25ec37689fe811b 0x18342d8808d010a 0x1d840bd825907ee))) (q (q (w 0x133c3c587d90f1e 0x2b8c3c289931316 0x502042c0250816 0x20bc03283fd00f2) (w 0x1304428880d010a 0x25cc03b84c5096e 0x240447d800300ea 0x1de012818b0866)) (q (w 0x97c03cc5ed0c49 0x28b2042ca9b0d6e 0x23605480b90586 0x12dc260880d0a02) (w 0x62c05a80690267 0x1afa0a0c97900d3 0xb342d8836500e6 0xfdc199860d06fe))))) (q (q (q (q (w 0x20bc180817b04b2 0x23ec1e2802712f6 0x25cc0c580b510a2 0x32405a81410266) (w 0x26bc3b887d900ee 0x1e3c3c2878b0ec2 0x102c0c5834d15c6 0x25e42a684331202)) (q (w 0x46008802512a6 0x25cc013c31115c5 0x1de02f8a2c80e7 0x277a099c0250289) (w 0x4cc60784cd0a12 0x22a437585e705d2 0x2144533897b0d26 0x94210851b016a))) (q (q (w 0x2144252817f00e6 0x44012840b016a 0x2e0a008c02512f2 0x25ec34384ed16de) (w 0x1be40a28a030d7a 0x13b42c2897a80e7 0x12dc2608b8b099e 0x3442fb802500e6)) (q (w 0x94c1e6878680e7 0xccc0a8814d0d9a 0x2af43b0872f102a 0x5c4276898b0f36) (w 0x5065f489528267 0x5060a084cf1715 0xc257813312f6 0xbfc06884331202)))) (q (q (q (w 0x8b4166897311f6 0xbc442888a91536 0x20943c9414590e2 0x4cc4c583530b6a) (w 0x24040a0414d89da 0x23ec43880d10866 0x66612c8b7e8283 0x5140a6814112f5)) (q (w 0x2a6c178822d10a2 0x3444548003059a 0x254c039897305fe 0x23ec219890110e2) (w 0xb7c0994141804a 0x177c55f89ef096a 0x1b3431d84830bba 0x263c40a8b830616))) (q (q (w 0x262c3c98abd13d2 0x1254501897b09da 0x944a989790816 0x51627689c88267) (w 0x175c27f8203122d 0x27fc25b84c1101a 0x5144bd86ed1406 0x10cc48080030266)) (q (w 0xbfc06889790a9a 0x25cc4a988fb10e2 0x254c0398141004a 0x21c44bc84331202) (w 0x1ce01288fb0022 0x1294099c0b510a1 0x1cc26d8179194e 0x102c008887101a2)))))) (q (q (q (q (q (w 0x94219890111f6 0xa3c39a88828023 0x1b3431c85dd0bbe 0x3ec0ab801080e7) (w 0x2e46138a2c8023 0x5064af80a9037a 0x1562008c011004a 0x8320a2c5c70b32)) (q (w 0x2c84106414d8ba6 0x79e1d8835e82af 0x55a008c4590021 0x8dc54d815d16ee) (w 0x5020abc1f303ee 0x4600880250cca 0x1a9a0a0c0d90fc9 0x37c4e1415d9572))) (q (q (w 0x1674341425380be 0xb0e23e8c20851f 0x102c0f442e98022 0xc4658087c685ff) (w 0xd4e2a688f9159e 0x20fc17f848d11fd 0x1f044038353016a 0x128c571878b147e)) (q (w 0x102c47e8aeb11e2 0xba42a6801101f6 0x85e251821685ff 0x102c10b81e91091) (w 0x1f04403831086a7 0x2b8c2d9878b147e 0x212424684b112a2 0x1ee2188c34d12ae)))) (q (q (q (w 0x123440d81f700be 0x16541ad43b18b3a 0xec43e7805f078b 0xb34617828704ee) (w 0x28fc403815d0f8e 0x9a4419427795c6 0x75c3e743b1891a 0x4240fb81f30762)) (q (w 0xc341fa85950d06 0x16fc39881b30042 0x31542a983890b66 0x9dc31d868b0a9e) (w 0xc0ef80a90172 0x1e2c3e0801101f6 0x1db4301840b15c6 0x861a684a30e22))) (q (q (w 0x6ce24682e310a9 0x5740d982e3109d 0x69c38b85530c76 0x2b8c3c587c10042) (w 0x102c1a683110946 0xba405a83530022 0x17c3db402185fe 0x5fc01341b380c6)) (q (w 0x25f4246897504ef 0x2b8c4f487ab024e 0x255405a8853094a 0x4420582e90042) (w 0x2e461387e48043 0xba647981bd0152 0x102c4258a7d12c5 0xc4641b855885ff))))) (q (q (q (q (w 0xd4e6408b0705fd 0x12340bf8ad112b9 0x85c4f489630f56 0x212c4a584b10ef6) (w 0x29f442443b18816 0x1f9a1e6c40b042e 0x309c3dc43fd984e 0xed41d480888803)) (q (w 0x9ac2d8855f06be 0x11c166821d0d5a 0x7cc5bb8345039e 0x424083861903ee) (w 0x2a44d686830cfe 0x201c200859b0172 0xff42518427147e 0x2e41a983b1079a))) (q (q (w 0xba420584210152 0x3ec0088021016a 0xec464082fe839f 0x2d417481cf037a) (w 0x73e010801101f6 0x6cc05c8c010f6d 0xba64b081bd0152 0xba2010c021039e)) (q (w 0x8601086610cca 0x23e40e7c4a504ed 0x15aa13bc83f11e2 0xd041c8834502aa) (w 0x29140fb81f303ae 0x191c2ca86830212 0xba636180b90152 0x1ba40f981d70f71)))) (q (q (q (w 0x1654341867f0212 0xba617480b90152 0x102c17fc0b504ed 0x30921a9c6471912) (w 0x30e21d8c74d0bae 0x2e4c36443b58cea 0xff64f58ae2879b 0x102c42784a5024e)) (q (w 0x43ea8c4c8803 0x16b2241c7bb131e 0x2152257cae313d6 0xf3225acb13039e) (w 0x255c3f3830103ae 0x7426c8c18879b 0x165433f83cd096a 0x18ec2a38785135e))) (q (q (w 0x102c1a68a350852 0xec433a86650d42 0xa14644864706a6 0x6d40d380b50152) (w 0x4401082e90376 0x273c553435381f6 0xc7c66043cd8b5a 0xec45648a9b099e)) (q (w 0x25741e6896302fe 0x27a41a784248763 0x329c3d587c9019a 0x13642d6830102fe) (w 0xda42ca867f161e 0xed443583b106ce 0x19d4350840b094a 0x212a1a7c64712ba)))))))) (q (q (q (q (q (q (w 0x252c1a783b1816a 0xd3e0da819f1912 0xc174835311e6 0xba6010801101f6) (w 0x55e0de8a4502ad 0x1084174859b1025 0x4622c80210022 0x1e32010c6651565)) (q (w 0x22842ac42e98cca 0x152c1bb89110c32 0x20da1a9c1bd0b36 0xdde2ad8559006a) (w 0x1fa21dac5b90b75 0x17c1ad43cd81b2 0x29c17487e9034e 0x239c0f4883d0166))) (q (q (w 0x23842ca86850de2 0x102c46c847d170a 0x236c330802511c6 0x165447141e9954a) (w 0x6b447042e9804a 0x92c00e81950bb6 0x654470435b83ee 0x65601288e30efa)) (q (w 0x14c0328af30619 0x6540d3835a861b 0x85c473802511c6 0x2b8c3c582e90fb2) (w 0xc3407d88cf0816 0x65600886610946 0x151c246883b0a9d 0x239c3c587c1032a)))) (q (q (q (w 0x7a4251821715c6 0x233c01288e30816 0x2a9446d866101f6 0x65600888e50022) (w 0xed20f4c47d16c1 0x176c0d68605049e 0x147c16984d11176 0x1f643d588070c06)) (q (w 0x1e2c4f48a3f0ee2 0x94471840b0846 0xb4e1f984a30cc2 0x1f54174c9e91351) (w 0x2f2c2ed85b10c0a 0xfcc16983471176 0x85c47389ad11c2 0xc0f488d90946))) (q (q (w 0x239433080fb119e 0x9400888e3032a 0x7a65198422832b 0x7a451f863b02cd) (w 0x59e2d986610846 0x44471841d0329 0xda403942d3804a 0x23841f98301161a)) (q (w 0x1dc440a8ae30c8e 0x1e5c55e874f13d2 0x102c4c5879b0f26 0x233c33a800303be) (w 0x94471819501f6 0xb4c46c84d911b6 0x18ec1d140738022 0x28040fd81f9035e))))) (q (q (q (q (w 0x2d3c3c289af0002 0x33433288830e1e 0x125c241807301a6 0x128418084d907e6) (w 0x233c33a82d311b2 0x3ec001801111b6 0x1dac30140018816 0x425740738792)) (q (w 0x102c32388e100e6 0x236401288e3032a 0x4455288db05a6 0x43bf88e68003) (w 0x4401288e3032a 0x34e40f88e08003 0x125c45d85db0425 0x1f643d485ad0942))) (q (q (w 0x9447187971326 0x1ce03983f30a9a 0x5dc0c482591041 0xf7c1f183010646) (w 0x21740e885db0bea 0x32406887b31176 0x19d4531898b06ca 0x238c06985f7119e)) (q (w 0x6be47384d9004a 0x22ec5e585db17b5 0x1cc3ec834703f3 0xc47381af0f2e) (w 0x238c06983f30d42 0x42cd8a41004a 0x65407d802511c6 0x116400882d311b2)))) (q (q (q (w 0x461fd80848003 0x1ce0be849500e9 0x1cc43884ed13a9 0xd12039c6650816) (w 0x55c0a2806300be 0x1d60de80a90b32 0x2165c584cf1941 0x1a4c03a895f0cea)) (q (w 0x3ee2f7833c81a7 0x5f627a84ff1019 0x28b20cac34d03d1 0x99413d8a530056) (w 0x22a40708a3b097a 0xa8447d41af83aa 0x2a1c43881af03d3 0x1bcc4bd84590816))) (q (q (w 0xf6c40d8a5e83f7 0x12f404a82791346 0x3240f4809583aa 0x164c454843303f6) (w 0x10a20fdc001004a 0x19a44448803056a 0x82109c40b069a 0x102c1a682130c76)) (q (w 0x416e82d38b66 0xd6e1a68020861b 0x1164012830d12e5 0x25e44af81fb0747) (w 0xb7410941fb804a 0xee127803a8427 0x7ea20ec1d515dd 0x2d8c21b41fb8586)))))) (q (q (q (q (q (w 0x12744f48a890852 0x33c4078811095a 0x120e4d984ed0196 0x304a24ec2a111e5) (w 0x28b41df88970372 0x12d645480a70166 0x10cc54380c90129 0x12d443844e39152)) (q (w 0x102c395885109c6 0x1b0c37e85990d12 0x944bc81fb0002 0x221403189d2896b) (w 0x1dd2271c58f004a 0xa641c282f916fe 0x9ec0ba825907ee 0x18c0328a2d105e))) (q (q (w 0xb244c8836500a6 0x138c41681b9112e 0x416e88a90b1e 0x1bcc622887112e6) (w 0x17bc1ba44e3804a 0x25ea280c04d09ef 0x25e40fd84b509c6 0xda42fe44b5804a)) (q (w 0x9425a81e889c7 0x7541dc44b58002 0x7ea286c54b0a13 0x5020fdc4b5160e) (w 0x11640fd414181be 0x22140318baa83f7 0x136c52544b583d2 0x1eac0ea89e110e2)))) (q (q (q (w 0x257c22b834d06c6 0x1bfc33484b503d2 0x44bc870505ba 0x12d601281fb12a6) (w 0x1bfc25a8bb903d1 0x7ec00080250e0a 0x14be5438868896b 0x18cc551453192ae)) (q (w 0x262a2afcb4102f2 0x19c42c2c91f1576 0x128c451855f10ea 0x14c620584330a62) (w 0x16122d6c2a111e1 0x2cd42c2c4a309b2 0x23fa2dcc2dd0cd2 0x16b42dc86710cea))) (q (q (w 0x19a4377853101c2 0x16e6064800105ba 0xc364a5830d12a1 0x2d0443582d310dd) (w 0x128c00082dd0816 0x157e26d855e8b77 0x18cc2af815d10d5 0x38418684a30b76)) (q (w 0x416e86690816 0x2186c5b90192 0xb7416984498892 0xc34000849d0002) (w 0xb4e25a81fb0b72 0xc3621988950839 0x57434488b10839 0x128c00086690866))))) (w 0x5b98816 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6235476935654773530676),(1,1491011),(2,1153061707239112827),(3,67),(4,19949268407121976427069444),(5,116560313417863),(7,119860593524869),(8,42540427911502140972838929594485907618),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(14,1121527164670066785),(15,1376296),(16,267426484283635823773781475396),(18,66527433515093),(19,279804977834523941363451052064),(20,1044934630695026821),(21,1044931881915957381),(22,116561924366473),(23,76473450434699699634307231),(27,9445881522748665897167),(29,13577375657532561621039),(31,619027450555899340452879679642),(33,972895729294057607),(39,981901280825409620),(48,7674566190327676371077),(51,1843241),(52,5132063720829440647734033573183608),(53,386578382959305069783817540949021254983697),(54,2353009603604228695642527905325073),(55,14093884498192760496183),(57,1551071085004558745911665091441422273196814858654252040214),(58,1139543212245295273),(59,9150346249170507038840),(60,77380144848943670346776751),(63,113260906021007),(65,572010483016966175),(66,5192928283521618760508833511677974),(70,5030587292977151910264283461812344),(72,100616656674966),(73,76473819180403598646591638),(74,72846340884902545921949846),(76,12147802196),(80,981902380739747991),(81,100067639189659),(105,2854842515468045120370783740277439051132755990),(106,9445746396616225054880),(107,77078356138423475055640735),(117,9150409306713055330424),(125,1148557008301703375),(134,9445868009745927864432),(135,8191327264454925795460),(140,1376309),(141,1270082716897075218),(143,67102393593621030745907350),(145,136905372770519),(147,12987079838376353505309),(149,314470019017617729175188652064),(153,136351589531676),(155,36574359997423613681319968),(156,102265387204763),(158,5213210680428561137117608421687431),(159,140754200338601),(160,819742553490358326),(162,9335137994716478775460),(164,13872496543863466238040),(166,9335119980315284979874),(167,139104932864215),(170,1144046262788145329),(171,9335097462316812542088),(173,16711852201),(174,2535603292888619861287167127601212),(176,77380587593330983257538729),(179,2535581006341135265598331419246660),(183,9445881516151260160169),(185,240188780625134525140777033757),(187,314470926191642827008533577776),(190,9408956494009484279928),(195,314474552895283167754157989920),(202,2353026940507877405003854155259986),(203,7748727277012537989749109739495511),(204,15975389308679251820561),(205,17114800369),(206,102763306875732796233146453),(212,309521885896220996390659399721),(213,9335065929974743187652),(214,13577312605488242499632),(215,74962293191686267042259064),(217,1135000024628928636),(226,1026915284316102788),(227,1026919682631049348),(228,1044961022799618212),(229,11953940565911115702276),(231,34155881083313711586361373),(238,8560307172580884021382),(243,121510263562372),(244,136351656640565),(245,106390084249006641502658592),(252,911199132995802446407207231568),(253,636377350821117182723576488021),(254,824255500174786696),(258,633898146676441616215547707565),(259,38387564173822682860871702),(262,102266259734690),(264,136349979033720),(265,309521886228262387519683469365),(267,4686035998007800537143),(268,279807093712985204193801535505),(271,1148557009039925461),(279,14093884496544902029359),(280,74962182511221824784990328),(285,981897982156128310),(287,314471832406338143370275700768),(288,8191178623676855869590),(290,2535588436701454094533093818335264),(294,1819512527466668073),(296,1085495068713214127),(297,1013428674756862087),(298,139654620700759),(301,16711876661),(304,1693419988264484949),(307,9445881522748665798861),(310,77078356066365881151930525),(311,2535603292888878097688151082835997),(315,4868332957025881383639066526498870),(318,11806425148020893155345),(325,12986944725439730024479),(326,2353017033360305989219557738840072),(327,136905372663977),(337,77380144848956864486310063),(343,75263602232828894423343254),(346,3449173),(347,126035017979635242799349786),(351,138004615635100),(352,14966907031),(353,16711950505),(355,1720444885033271351),(356,125907370434729),(357,626454788375702785757317161110),(361,349852148501399824297766735464565494702165),(362,314474553264177512983009214495),(363,1393940870584360860621218334683927534438301740),(368,2535563670948496279326199804018734),(370,1044959372726550662),(371,945861454095482350678835994718),(372,1878064822462636117),(373,1139514621251829917),(374,126035128795223068785541180),(379,9335097462319832473769),(383,4868332957026803720842752004079670),(385,139104932995288),(389,14093884494344268242975),(390,628948803854209786987368153175),(391,14093884489946423025695),(392,70126147164364328347664516),(400,2576175540340953888138649257287712),(401,628940642055360348704992313486),(403,4686035998007800537158),(407,1044935730206597255),(408,1878056575856975954),(410,76473265944715673285705885),(411,118209782390953),(412,99135754550050072937676868),(414,1148557009174143198),(415,887298196832829572),(416,896305396087570564),(417,950348591616016516),(418,124804368744580),(423,23112771393439715300113175284793702686647267115063),(425,9298280535365139210409),(427,1468220762757849094),(429,32644834507279763644260434),(431,116561924366468),(432,125358017388676),(433,1032479775975951629076266516540),(437,136903760986196),(442,117661570228358),(443,1044961022799675556),(448,1139534415481462938),(452,15053020595190753755202),(453,17181909205),(454,923326993851793540),(456,932334193106534532),(458,16712007905),(459,986377388634980484),(460,119860593524899),(465,5030631844006199289846121802424405),(467,9335178527112722612397),(471,594278926303732231058777817224),(472,125356473090076),(473,1153060606586691772),(474,2535581007852476998544656895000622),(475,9445872513899875115196),(476,9187496479882229366918),(478,981897982155915292),(479,104465886945415),(482,1121489226954768519),(484,15237582624165078949967),(485,123157517115488),(486,6641544021898312056884),(487,77078356066365883635130549),(490,1153061706366836926),(492,614083548232077333611588763768),(502,1071984266945282198),(504,106389641527145573804253216),(510,13023856230184749015122),(512,4868164580556185238746990656544853),(519,262468981064678267941168398340),(526,76775976987948596864499862),(527,981902380739747986),(530,1531274456747122756),(533,37782916805584029322084412),(534,287231408959931151598462992416),(540,12617996333166656798742),(543,75566313316602463133253778),(544,140204713058494),(548,594266231217278955932219007061),(566,13872496543863466139736),(571,140754200305877),(576,8560307164334278361223),(577,286606227137244260151289744208440446663659993107259415),(578,2793757),(579,126035018123768025208995866),(581,140204713124056),(582,140204444623017),(584,76473265985273361317003445),(590,125356540198965),(599,2576145824641596667782664498618450),(601,13577312604388730732585),(602,636377351669667410114215862357),(606,100617260703894),(609,140204713124069),(612,999917878962151559),(617,119688342092277903713206338),(618,106389051204313617334009887),(625,2150158273491163044394182490865668),(628,13023910283276955811888),(632,13134590744420476936269),(635,1148549310981922950),(640,1148549310981922967),(643,9150589481488032718968),(644,9187496479883168915590),(646,9187509990682051027078),(648,5152286701149998147341654684778638),(649,633902378470176560832933511326),(651,314466089676631058704939343894),(656,240188780772717486580787871776),(658,9187564043773116645430),(661,77380661434355418943291554),(662,9335178524913900683425),(663,4543650978658395246307904674480150),(664,42207532517149132564954952080306962454),(666,1720444885033213983),(669,77380587633858430155210914),(673,77380144799408473029337248),(676,9408924968811891458255),(682,107603142224867673034489892),(687,20771540433841510270124888223943745558),(691,1135007172124975158),(703,999919528296767638),(706,21104030026474907640334214511943188502),(715,111230030337156604477898832),(724,623994323909329235071697453192),(725,5172482445580949881309593787973768),(726,123157516910645),(727,100067638149161),(732,190088111591588466354368406464468986715831925266358332),(736,77380661380303427791585442),(737,13429788193594314162220),(738,307042076661112988414421516332),(740,1085493419445690537),(743,96768366002309),(747,1080994217999302828),(748,1135039063399170220),(752,1143997327339405366),(755,1148557009375109293),(762,1144046262788145326),(765,1008926177124515936),(773,1116993325049766008),(775,1121522213579014279),(777,77380587633869978248642737),(782,972895730301067430),(784,9372026979261384868009),(785,12987070831177568550941),(788,77380587593332631719485609),(791,940942028867007175288410374204),(796,1720444882952634419),(803,139104932995241),(807,1013431976379072695),(845,1148548761762881695),(846,1017933926738911415),(847,104465887043719),(850,14020097521899197530172),(853,76775202085084813036077206),(856,105015844151461),(866,9297839136966555172918),(870,1720444884026638398),(871,972895731106496695),(873,42706621913894438075605797736637579396),(874,117661570228375),(899,1153060608667254963),(900,115154464377298079441371204),(901,76773541815037542252732485),(902,1823994134176776196),(903,1842008532686258180),(904,1878051628054650948),(906,127243907112951499488690244),(908,11400650838089365364796),(909,3547445),(910,104465887019167),(912,103915929854108),(913,545000432876617813),(914,9445872508950864920789),(916,3416349),(917,4612235505416387600413),(918,3547421),(919,3547423),(923,124826092160020613624643610),(924,100616656568467),(925,933445177517486532621052477519),(926,9335178533710866424028),(927,1842030525603495980),(928,130857253134505),(929,1657393389933207569),(930,3416373),(931,140204444491991),(932,1134986279256858705),(933,1044961022799282245),(936,14499618272979467206722),(937,14794766178158820032578),(938,100617461874809),(943,102266125492391),(944,3547457),(945,3252549),(946,3252551),(948,14942340130748496445506),(951,140200014946463),(952,3481929),(953,3514697),(955,1071984270032429231),(956,124826092304153396034289690),(958,4612194980717128228900),(959,140204713124009),(960,309521886338924840862032855069),(961,80273342496875),(968,16712081633),(970,139650795937950),(972,12654975394655268175904),(974,756685010740740136),(975,1026900988382969956),(976,119687567288493311217205314),(977,13577312604388730732561),(978,999919528229519510),(979,954843394345042004),(984,127558718374054),(985,136904567210150),(987,1134987379439861884),(988,1143994578694602878),(990,100617260753055),(991,3449189),(992,3481957),(994,307042983687519092713074475052),(995,114852565098911132782731356),(996,314472436869243447634991497248),(998,999917878962200759),(999,1080944183911415920),(1000,12544182333624451366965),(1004,3481969),(1005,118757994446981),(1008,262470492369558261266127536146),(1009,963850593599782998),(1010,819735405523927094),(1011,1008886589873487968),(1012,810728206269186100),(1015,2535600817613557697238882404663313),(1016,104465886970006),(1020,16980582641),(1021,631425893449098665299034153170),(1023,77380661380303426583543967),(1024,38387896309796549677416479),(1026,16711491673),(1029,77077359820568918949675170),(1030,1117012568181407864),(1033,9335097462318893015209),(1035,14093884482799195054142),(1036,88512699531280),(1037,1085469776657326242),(1038,1585320401323098129),(1039,139104932995301),(1042,1032474637598514425730978979908),(1045,1026940575633997924),(1046,9408663730893022838934),(1052,1008906933992874080),(1056,945889557857576023181557948438),(1057,104465887019177),(1067,633902375887434165601551704116),(1069,2576168112700238546999185020272672),(1072,37783396443447944108728380),(1073,9408663735841026490518),(1078,107598678058756990325923876),(1083,1376377),(1085,14093884498193632993367),(1087,534855084039823469914153320502),(1088,125907236200617),(1090,1116993323036344440),(1091,287231409033736143941413781535),(1092,14020088513050473963580),(1093,1148557008368713906),(1095,9445872508950931742893),(1097,9297726534876007923742),(1099,1044935730206638215),(1101,2454463750953809599533818548191264),(1102,70126036429840745764274310),(1105,1144031963700273247),(1107,299617157098894243276903415839),(1109,131956697145449),(1111,1148545461617287334),(1115,100617260703879),(1116,9445872513899875238061),(1117,136905171443809),(1118,17181909221),(1120,14093884491595489370191),(1122,434217),(1123,307042983687519092713074475045),(1129,77380587633869427754893516),(1140,9482775003198496850098),(1141,1080968925809049744),(1147,100617462030486),(1153,9408663734191759048854),(1154,9335178530961348853917),(1155,2292184663456931934276724996833312),(1156,77078245444448234050519202),(1157,125358553636981),(1159,12215287929),(1160,17181909161),(1161,9335097462319832539309),(1164,1148557008301383839),(1165,8052963399303364421297108204830724),(1167,14020097521899197399100),(1169,1144039658134085701),(1170,100617462030359),(1171,8855464076159304409142),(1176,7748194942241508022846698342170668),(1184,981902380337037398),(1191,2353026940507877405001654595010628),(1197,2341916595716149644325083905222889360887269527234044870700),(1203,16712081621),(1205,107598678058756989453492260),(1208,1144034165945630846),(1215,67102393575606632236368007),(1216,1008923978503233625),(1217,68725114380340),(1218,104465887043734),(1219,14093884498194169839678),(1220,70126147164364328817426564),(1221,103367511432038939215175702),(1222,1720444882952806462),(1223,3416421),(1224,1044935730206638216),(1225,3383639),(1226,1819512527466643500),(1227,12986944728738600517663),(1228,3416445),(1229,136904567357609),(1230,2535603292888878138225496202870864),(1231,104466155495590),(1232,131401304367238),(1233,130857454428326),(1234,1026907584580100126),(1235,1153061709319864540),(1237,99135939067030406135652422),(1239,3383679),(1240,3137917),(1242,115759001083088888255889430),(1243,1148557009912299708),(1244,2535603292889062655211326757535792),(1245,2535603292889062664220725840937040),(1246,981885336094474395),(1247,519972560421519405021911862392804667146284),(1248,71334740735372763992096820),(1249,1013428674085699720),(1250,77380144857966262831538351),(1251,38388007003775639510253630),(1252,292188911588520834529724375062),(1253,277332120402534598015944507438),(1254,16712007831),(1256,2576168112700718175857000131002400),(1259,1013428677844263047),(1260,633902378470293655521213210786),(1261,1117016413451517982),(1262,1135026966690889852),(1264,1148518521434792086),(1265,1148518521636118678),(1266,1026920231379976292),(1267,1148518522240098454),(1268,3416405),(1270,9335137996365948010692),(1271,262470492037476332793191841836),(1272,1044959371652948137),(1273,3514721),(1274,11843246595068828188704),(1275,240188780625111996147993804832),(1276,1116980128896811128),(1277,119311306784854),(1278,1031427681043259561),(1279,1153061709319864508),(1280,1720444884831944759),(1281,1148557008301686972),(1282,5637570588),(1283,69290796503428599239371169098795491410),(1284,4103816276144165773997616754870209056508084256),(1285,3579060210201847570461),(1286,107606942200102011533959204),(1287,100061195714612),(1288,136347495596084),(1289,9445872508951536042172),(1290,139646433132596),(1291,125906363686983),(1292,131948912214068),(1293,117661972242521),(1294,115457101795695841719599151),(1296,15237542081323005026326),(1297,9445872513898734067869),(1298,1135032458745126981),(1300,98966583279668),(1301,1144046262788087982),(1302,1116972980930379896),(1303,9445872508950931939516),(1304,2793781),(1306,2353017036080758031746395856732196),(1307,29319661241973535297241117),(1308,1071984267952054441),(1309,824253300950188191),(1310,1148522920622260386),(1311,3514709),(1312,140204713124072),(1313,9335178533710396661980),(1314,127554691555464),(1315,3449209),(1316,17181909233),(1317,106390084249006641569767455),(1318,116010759012502),(1319,9335052421375286984858),(1320,77380587521269540660576461),(1321,1044935730676441223),(1322,1148557008301629628),(1323,1044931881915711623),(1324,711649014467035166),(1325,83021986971678),(1326,10939973686),(1328,2292182188181463838263381710028846),(1329,12618144956902162473030),(1330,118209782366374),(1331,38387674854287125118623773),(1332,136903694803111),(1333,118757994422408),(1334,1135023662652203097),(1335,954862083559333940),(1336,20771641892934876946358760133938937916),(1337,954863183070961718),(1338,309521886338902319565160202300),(1339,1531279404549447762),(1340,126034796753829742013726788),(1341,116559507521589),(1343,6937076842015235608097232731701335),(1344,846786653651262990050518294547),(1345,38388006855146405641027613),(1346,1017933926738911410),(1347,38388006855147505152417814),(1348,3449175),(1349,1843368),(1350,3449161),(1351,257520848090868998546137546760),(1352,1153061709319880926),(1353,99136086640987944151187464),(1354,76171182117838041390874820),(1355,34155881083315910609518624),(1356,16644489257),(1357,1139514621721690274),(1358,15827743316089602965536),(1359,37783433354950490037330002),(1360,109413689344135),(1361,2535603292888472296343975930331168),(1362,1026919676791791668),(1363,103367843486943064869191750),(1364,14093884496545103724606),(1365,1139531116677685405),(1366,9335097462319832735908),(1367,15385107023414757572676),(1368,12138480066441876488260),(1370,1026920778719633462),(1371,1126024165750956215),(1374,3514711),(1376,14020097521899197530204),(1377,102762273731957281459183645),(1378,8264965603271436845152),(1379,9408852908469007302810),(1380,2393564522011669832017055712854048),(1381,12581116359116990382112),(1382,103366625961301253502320695),(1383,8855464076159572877366),(1385,314466089824209518745889587232),(1386,9335065929974877429893),(1387,9445818464106941382829),(1388,1153061709319880894),(1389,1148555905367113890),(1390,14020088513050675388461),(1391,8191327264456335212694),(1392,106389641527148872540094481),(1393,12544240884268300673106),(1394,3121493),(1395,104465886920863),(1396,104465887043750),(1397,1026920776303419446),(1398,1026937271394050132),(1399,628948803485274905514251403414),(1400,103366375415972),(1402,626455393059973521956687593608),(1403,9297996782198054027428),(1404,2535603292888878156238794932265042),(1405,8302034751048260010143),(1406,14056941452306894463058),(1407,8855464092651978825812),(1409,131956697014313),(1410,14610298737421724516418),(1412,2292179711696774792755625400336416),(1413,98966516506685),(1414,99136086627472197265522758),(1416,1157565308677881968),(1417,1157562001888608368),(1418,287231408812343685460319797277),(1419,4612231018860264562773),(1420,250093207781369743351489265696),(1421,1787976336301154310),(1422,111225861386504544165945392),(1423,1878109352683569237),(1425,14020088509751603486811),(1426,106389051190801168849281056),(1427,1819524075560099884),(1428,100617461874751),(1429,63777589254200074196631684),(1430,6715317457704702353462),(1431,136904768676053),(1432,1711436586065690677),(1433,972895731106103391),(1434,139650191573045),(1435,240188780625143531241661005846),(1436,15200626083974682902576),(1437,139649252048951),(1438,138553766912117),(1439,138549740404789),(1440,292183169117072673797705031702),(1441,1657386792662138897),(1442,104465887043743),(1443,1008906933992865888),(1444,9297861642867715055701),(1445,16712007895),(1446,70427898954381372840886422),(1447,102767107193252801845829684),(1448,16712007893),(1449,118209782243382),(1450,14093884498192559169598),(1451,77380144799411771899838671),(1452,138550679928885),(1453,124255954919495),(1454,1121523864791859284),(1455,8597155634079757426866),(1456,16711983320),(1458,77380661434328480908484770),(1459,77380661434346625333387426),(1460,1044959371652948103),(1461,76471310414203474404434055),(1462,292183169117072673797705228319),(1464,104465887043731),(1465,138552693170293),(1466,9445872513900143747260),(1468,99136086640982995006267400),(1469,99135754527527676150095889),(1470,100617260548231),(1472,62870636594538024132477063),(1473,1720444884831887391),(1474,1121528813467664553),(1475,2393611565848856647769397974941718),(1476,125356406153333),(1478,13577312605488242360361),(1479,990910679573217413),(1480,100617462079638),(1482,12618104422856248696854),(1483,945862056861521402186907435102),(1484,77078356066365883635130530),(1485,11806195463339580317725),(1486,38388006850629059836379167),(1487,11806488197315359408159),(1488,8597182656227612876950),(1489,14429905059),(1491,1026919679208005684),(1493,1148550408412930184),(1494,115460754593322397109829694),(1495,1148550408144494758),(1496,140754200338648),(1497,4686035993059863969821),(1498,824257697989820468),(1499,1148550411298726057),(1502,1720444882952609847),(1503,103366241173637),(1504,1026924081684324520),(1506,1153061709319749822),(1507,123314603042287727034376258),(1508,1139540462862303411),(1509,136905037226180),(1510,102762974748767778006278212),(1511,1080994217999442092),(1512,2576153251072795879985242326941728),(1513,77078171589914098054824056),(1514,1153060607593251003),(1515,59847953106111429574983815),(1516,14093884496544365264951),(1518,14093884494344268259387),(1520,8264965586776614797408),(1521,14020097521898996146236),(1522,1711436585663029340),(1525,1148557009375576286),(1526,9445881522747390484639),(1527,76776124449311196661997694),(1528,1139542110049312935),(1529,9445881516150992011440),(1530,1720444884563615838),(1531,633901773896662832675353378978),(1532,1153061709319733357),(1534,108312969494662),(1535,631425893781140035533712720034),(1537,972895727079120967),(1538,107600485893723258083909700),(1539,13134604256868827963460),(1540,8264708851355110244382),(1541,981897982156111924),(1542,855784545655709831),(1544,1837530228068040750),(1545,860288145685758111),(1546,9335183041156771053688),(1547,115154464449364470646194244),(1549,8412562074958963245224),(1550,123157449801756),(1551,9445881514501724684486),(1552,16711876777),(1553,138546787024924),(1556,15385039471619571621970),(1557,16711868585),(1558,2454463750954141672455091759284256),(1559,12617949347),(1560,9297978721614351212598),(1561,972895731106103431),(1562,8458074323888559693652228924153924),(1563,247751485518824757307973573270849391861814),(1565,14020088509751603462235),(1567,287231409033736143941413781536),(1568,1153061707239055519),(1569,5192923331759285186911614091829302),(1570,140200014848159),(1571,14093884498194169970782),(1572,139650191573113),(1573,139650057355385),(1575,1144046262788169902),(1576,138550679928953),(1577,871608923411475778000564813856),(1578,13134644787616005505101),(1580,6937151116301455767495202690449430),(1581,77078356138432821441503394),(1582,130307430326404),(1583,6653437518338680291284817728274438),(1585,106389051190798420002734111),(1587,9187550532977187938430),(1588,1148554810150944994),(1590,17181909207),(1591,138550612819996),(1592,12986944728738331623441),(1593,12987052816779059044381),(1595,100067705274396),(1598,140204444491992),(1600,17114800353),(1601,100617462005910),(1604,16980582625),(1605,9445872513900143747292),(1608,7969817696441608618119),(1610,136904566497377),(1616,1153061709118578910),(1617,103367696007569365969592342),(1619,2393564522011669832017055712542742),(1624,14020097521899197399069),(1627,972895731106570390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749243 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19a42058afd123d 0x258a2ddc4a305ba 0xb7418685bb0b72 0x16ec59a45b98002) (w 0x16e42d680010bfb 0xb4c25a81fb0002 0xa7436c89a28b73 0x1654301c1d5097a)) (q (w 0x186626d89968c0b 0x2378c76d1619 0x59c22446fd8b5a 0x1274251840b069a) (w 0x1bbc30286fd0002 0x12d40fd82d30b72 0xb4e11a89ee82cf 0x145c0a886cd0782))) (q (q (w 0xb6416784a1092e 0x5e4183872f102a 0x1e6c55e80831682 0x324070898b10e6) (w 0xf0626c89210816 0x299a224caa10681 0xf0420e449d8cd2 0x2554000843312fa)) (q (w 0x12d40b388ad03f6 0x5e43cc898a8783 0x324070887309b6 0x25541e08b110c0a) (w 0x2d6425a816703f6 0x21e0c00102ce 0x19441dc45b98542 0x26440db8a3d052e)))) (q (q (q (w 0x39406d81b30d8a 0x23f42ca81d50c06 0xf04338867512fa 0x59c45684b50866) (w 0xf06072850c82cf 0x12d40b386fd8866 0x1bfc302830c8dff 0x252186c1fb096a)) (q (w 0x166c21987011162 0x12d40b386fd0c0a 0x418685bb03f6 0x40fd85ac861b) (w 0x185445d45bb861a 0x1ee403181bf03ee 0x1c0429880df01b2 0x217a298c0c90b36))) (q (q (w 0xe3454a46ff8542 0x1bfc06f80d917fa 0x29142a585a9037e 0x14c437786830206) (w 0x12d40b3859b03f6 0x102c251855f061a 0x3242dd82dd0b0a 0x16a206cc0010cd2)) (q (w 0x152c0fdc063037e 0x23fc42f81410dde 0x157c06c86710cea 0x166c334840b0192) (w 0xc3416e84b502ce 0x36600085bb0946 0x28c090811d087d 0xd8a08ec18302ca))))) (q (q (q (q (w 0x1eac065868b0fc2 0x292c5a08aa31592 0x47442f84db02f2 0x22ec36b86d10db2) (w 0x23e41f98a0b107e 0x9fc20584330842 0x128c00182dd0cd2 0xa8400085fd0dde)) (q (w 0x47442f41218002 0x1b4436c883f0c32 0x22ec39589f30dae 0x19d435388ff100e) (w 0x108409086330ce2 0xb74334827f0866 0x16ec06c84a30002 0x3660b384b5061a))) (q (q (w 0x10cc37e86030839 0x36445681670b36 0x29e4407411d896a 0x4745ac4121868e) (w 0x36622c800101b2 0x264208ec1bf03dd 0x164c0fa41418b1e 0xefc0e983131036)) (q (w 0x2cc45480a7145a 0x29c516416790e2 0x59e059816700be 0x1882109c6890425) (w 0x29c51683bf0632 0x28b2186c0b30d86 0x257a1b1c05f0e72 0x59c4b98213061a)))) (q (q (q (w 0x1a24395885110e2 0x14d20b3c02512f2 0x102c0b38a870906 0x25e416e891d0cd2) (w 0x7a433880250002 0x5020b3c0250002 0xe8c4af8213837e 0x9444280631756)) (q (w 0x940b3897b12f2 0x10fe2818c40861b 0x2eac1b1c06306c5 0x6e40a04483804a) (w 0x20b41d1895f06c6 0x25e424180251152 0xc34012816712f6 0x47e18b811e8283))) (q (q (w 0x94000814103d1 0x247c4d8806e8283 0x50622c814080df 0x3660a080d91221) (w 0x23fa0a0c3150d61 0x6840f841678336 0x4240f7430d833e 0x24141ec8221044e)) (q (w 0x87435f436385e6 0x1f6c2e785390442 0x193413d8363018e 0x3840c58a3b097a) (w 0x15ca1b1c1d51152 0xd942ed84bd0ca2 0x262c21b86cd0192 0xd8c43884ed060e)))))) (q (q (q (q (q (w 0x10a43c28993135e 0x9fc205842103aa 0x9541a680010cd2 0x3644a986ed12f6) (w 0x18ec5c14363804a 0x69c4c788150aa6 0x2e544c88793157a 0x13b41a680c90206)) (q (w 0x1b0c2c987028747 0x278c4bd44838a36 0x12d601280e10906 0x1f42241c48306c5) (w 0xa2c3d5853193d2 0x25ec375897307e6 0x102c25a88710906 0x941a680d90002))) (q (q (w 0x6bc381448386c6 0x12d6361851b004a 0x145c0c683f5105d 0x32406d817907b2) (w 0x14e64548433012a 0x21c40b988510e06 0x102c36184d9096a 0x10cc28d847f004a)) (q (w 0x22bc13544b58842 0x264459b81b706ca 0xac0b6818d09b6 0x22141ec887100c6) (w 0x75406480db01c2 0xfcc50588510c06 0x12d44bd86eb12e6 0xd8c28d847f0906)))) (q (q (q (w 0x36400084330842 0x16e447d4363804a 0xa721b1c02506c6 0x7543a08621048e) (w 0x221403182128907 0x1bb437c84830427 0x16640d744b5804a 0x9436180e10906)) (q (w 0x1c0c2cc85388aa7 0x1b0c210843308fe 0x102c26c817310a2 0x12d42a9887112a6) (w 0x140430144b5804a 0x25ec2c787410592 0x7a40128433096a 0xd8c00080d912be))) (q (q (w 0xcbc5164363804a 0x26fa197c0b3014e 0x54436683c3046a 0x1e6c55e872f102a) (w 0x145c5a0898b073a 0x5e43e484d90816 0x83211ac671060e 0x25ea12ec26304ba)) (q (w 0x221427680631756 0x164c0d7809510e2 0x58a1cec8a90866 0x2c4de82631342) (w 0x12dc06385cf0ae6 0x10f429d8365098a 0x2b9c326865104f6 0x75425e89931476))))) (q (q (q (q (w 0xd3412084290f0a 0x19c4276887101c2 0x22a413f840b0842 0x19a406c8363099e) (w 0x2142005c0250002 0x10fc438817104da 0x3640b6800b12f6 0x133c1b180251152)) (q (w 0x13b44ed800a818f 0x125429d400b804a 0x2f1418d8693084e 0x190c141431b9152) (w 0x42a1e1c669146a 0x221404786c10a6e 0x6dc1118225044e 0x20bc0c8806503fa))) (q (q (w 0x1d84199824b04b2 0x214416d831b0f1e 0x2f1417c8a3d04da 0x25cc063800b12f6) (w 0x4334840b073a 0x133c1b188a901b2 0x40f4802512a6 0x1304406400b804a)) (q (w 0x17bc5b380c7896e 0x7f619e80251152 0x21c441782631475 0x92c199814702f6) (w 0xb6c1e181a703de 0xbe42a084c510a2 0xe0c14e83e500a6 0x1c6c3b881d506fe)))) (q (q (q (w 0x10a43c7878b0ec2 0x22a4334840b069a 0x10d406484cf004a 0x10a451883c2828f) (w 0xe2438783550362 0x139427580cf0196 0x20bc43882db00da 0x63c0c8818b10a2)) (q (w 0x2474334840b02da 0x51c4a9406d804a 0x2c03681e9004a 0xd8c06c800112a6) (w 0x2fb40f4400b804a 0x21c406c84d912f6 0x94267836309b6 0x2e005806d8002))) (q (q (w 0x19a42058255170d 0xd8c0fe41478002 0x2c4a9814701b2 0x18c442417b804a) (w 0x1b0438384bd0b56 0x28d401081a70b62 0x264c4c581d50c6a 0x102c1a684290f0a)) (q (w 0x203426080251152 0x19a40bd84ff09ea 0x51c1b180d90002 0x7a4012800b12a6) (w 0x2eb2010c0250002 0xa7417c84bd0ca2 0x26bc21b81d506ca 0xd3421487851326))))))) (q (q (q (q (q (q (w 0x51e4bd82550816 0x9406480010cd2 0x94005800103d2 0x1754406417b8042) (w 0x2e644d384ff09ea 0x7f6454882d098a 0x16d42ed824f0c0d 0x26541c4833d12e6)) (q (w 0x4441dd84ff006e 0x130409a880d0226 0x1c3c29d8495096e 0x7540d8829d0e1a) (w 0x1c6c39687d90786 0xd34214878f0f16 0x1a4c48e86690816 0x22a4416820f03fe))) (q (q (w 0x416d80cb019e 0x3240fe885102e2 0x246443883630042 0x944a9817b01b2) (w 0x86012800103d2 0xf62065c2d90469 0x32c04140cf88fe 0x20bc43883f90197)) (q (w 0x5b40c681830a4e 0x25ec24e8851123a 0x9544c589930f52 0x33e05380ce82f7) (w 0x214415088fb02f6 0x10cc210897b093a 0x5ee28d8001004a 0x12542d8821912e5)))) (q (q (q (w 0x10cc21080ce83fb 0x14c210cc51b004a 0xfe429387ab069a 0x102c07f8bab12e6) (w 0x7f429d423582da 0x7fc17986bb175e 0x8d441684bd053a 0x5b40c6882f03aa)) (q (w 0x9445480010432 0x3640bd869306c6 0x12940bf8aca82f7 0x102c0bd88511586) (w 0x940f48001004a 0x5ee010800b0002 0x28b402f847f0215 0x10cc21080b3014e))) (q (q (w 0x25ec24e88510a36 0xc920fec0250002 0x1a5c049829903fe 0x23ec24a86bd0c9a) (w 0xc1c06882cd17a2 0x5b40c188710106 0x25ec24e885103fa 0x22a406c80010cd2)) (q (w 0x7f60648363004a 0x8662f8831f15b1 0x21420b7c5cd02dd 0x278c4388173019e) (w 0x102c219842111f6 0x16e428d80250002 0x20b2067c1fd0192 0x9445488fb02de))))) (q (q (q (q (w 0xd8c06c80010542 0x2fe211ac1fd0192 0x1f64213860d092a 0x149c3d587af13d2) (w 0x634417825907f2 0x278c438817310a2 0x7a40b689730cd2 0x102c0fe8235019e)) (q (w 0xd8c06c8001004a 0x2c010817b0192 0x174c2d589fe8017 0x2f1451e8293052a) (w 0x18c0df84ed12f6 0x23ec070888510e2 0x257c15084cf1152 0x12540b086208043))) (q (q (w 0x9042148427068e 0x13b43c9887113d2 0x102c12a897b18b2 0x2032067c4cf004a) (w 0x14ec25b84c10bde 0x20b419e8bc503fe 0x22a4067817b8d26 0x33e01288fb099e)) (q (w 0x21c4276817b12f5 0x19a447d80cf0316 0x257c1b188a90002 0x133c06c80250016) (w 0xd8c00080210542 0x944a980d90016 0x290c1ff8c148043 0x257c2a08621005e)))) (q (q (q (w 0xf8c0b4402f804a 0xfec314861f1826 0x203431085990b8e 0x90401784b70982) (w 0x22a44bd84ed10e2 0xbe01284cf12be 0x125409a8485084d 0x14ec16d81710296)) (q (w 0x2f140ff885110e2 0x1a4c416826d087e 0x32426788a90cd2 0xbc27689da819f) (w 0x102c47d80cf12f6 0x8415080c9004a 0x36400583630002 0x512010c02512a6))) (q (q (w 0x23ea017ca430c92 0x120a067c0250426 0x10a424a834702c2 0x262c3c989e91392) (w 0x19a4205891904aa 0x52e01288fb12a6 0x205436685db0e81 0x19c4183898b157a)) (q (w 0x1d020b4c02511f6 0x12dc260880d0bde 0x1a4c41685d30d72 0x21c40b4817b92f6) (w 0x254c45480cf0296 0x24a067c02511f6 0x171c39e802f0372 0x52e36184828127)))))) (q (q (q (q (q (w 0x20341fd85e50c3d 0x171c04984b70982 0x94454814b0b32 0x3ee27f80fa8127) (w 0x33c064809302f5 0x944a988a911f6 0xd8c00080210542 0x9406c800b12be)) (q (w 0x120a036c06d0043 0x23ec070832f0b32 0x2f1c116873e8127 0x25cc2e98801041a) (w 0x284c36086870d2e 0x33e454891d0d7a 0xb3c0678495047d 0xc1c3e482cd05b2))) (q (q (w 0x24c43881790106 0x1b0c338849d10a2 0xd8c06c80010cd2 0x94010800b12be) (w 0x8f4031811c8127 0x20b429581cd110a 0x33e45482f305d6 0x174c25d8a3d0a25)) (q (w 0x1a4c06789ff0d7a 0x2142067c8a9188a 0x311443880cf02e6 0x10cc47d809312f6) (w 0xd8c06c80010816 0x146c012800b12be 0x4150806d0042 0x86070841c8017)))) (q (q (q (w 0x252a036c8950866 0x30841d180e50a1a 0x1b44348595083a 0x19c444a86690866) (w 0x1bdc374800112ae 0x42d6800b01b2 0x1b606c800b0dee 0x22c421980211145)) (q (w 0x1b426c86e911fe 0x415080d90016 0x23e4010886e8127 0x1072010c433114a) (w 0x47607080cf8122 0x2c06c86e90866 0x5a60c08ae08297 0x5ce21988590839))) (q (q (w 0x1bd437480cb0041 0x1b400380d90016 0xf0443540218002 0x32e0708433069a) (w 0x54436683eb05a5 0xc1c28b830b05b2 0x54633881790106 0x10cc065811d02e5)) (q (w 0x2bac1f981f88197 0x1ba401081510196 0x128400380d90016 0x1cbc03689c9092e) (w 0x20543cb87d90f36 0x27a42148347157a 0x19c4049898b0f26 0x8600086690816))))) (q (q (q (q (w 0x3643748433019d 0xdc40aa40cb8016 0x86c0e388bb0f66 0x1f940eb81f503e6) (w 0x30842ca80a70212 0x1274065883f0166 0x1bd4374800104fe 0x32403680d90016)) (q (w 0x1c2c55740218042 0x5e41458b370f56 0x52c43a40cb8816 0xfcc04986690196) (w 0x1b43508b1311fe 0x36437480210002 0x32420e406d8016 0x8445888ff00da))) (q (q (w 0x2c06c86e90866 0x2a010c0010542 0xc92010c0211222 0x514452406d84f2) (w 0x26d41874093833e 0x32e26c867501a2 0x17cc1ef83e30645 0x92428887b2819f)) (q (w 0x3662fa8243048e 0x2de208ec3fd0a3d 0xfd45bd405980b2 0x54620584ae8297) (w 0x2562067c0cf01b1 0x122440640d986b6 0x5ce0ed8a2c82ab 0x27ba0bdc4a510a1)))) (q (q (q (w 0x15e44b941f98bbe 0x3fc04a41fd92be 0x3fe18681d503ea 0x147a109c5f10ad9) (w 0xae414b42358f56 0x84a11fc81b0576 0x25c2109c20d0ebe 0x832127c5e30bca)) (q (w 0x1a5c12886c10b9a 0x1b8a136c6bd0c92 0x14ac51e85e902aa 0x27fc35e85cd0b96) (w 0x55637586931152 0x192434b82510419 0xa5654588d88527 0xaee47182ab1191))) (q (q (w 0x304c3f842d38ff2 0xc3e070810a8617 0x1ae20a6c6970299 0x22ea18dc5d10996) (w 0x18b44e840cf819e 0xeb44694323987e 0x1af40a686c0865f 0xae417a414d85d6)) (q (w 0xcbe19786b88573 0xbac10685d50d81 0xd5634386b8867b 0xfa41e485dd1671) (w 0x15343328b4e86c7 0x2b642b189e0873b 0x27021d1c31d01c2 0x12540f1898f0aaa)))))))) (q (q (q (q (q (q (q (w 0xa2c0138a8f0f56 0x19941d1885d02f2 0x163442b88db154a 0xfcc1538a41119e) (w 0x23842c386a10816 0x22cc14a88e70dd2 0x256a013c2d30232 0x12cc2ef85b7164e)) (q (w 0x26bc3ec87ab035a 0x1e143c589e90ed2 0x5441ce84a1092e 0xd8c33888d111ba) (w 0xfcc26c82570b0e 0x1f741948a9c82a3 0x78e1f981ad02ee 0x176c45d815111b5))) (q (q (w 0x95c2c384d903c6 0x22cc013829511c2 0x1dda013c2d30232 0x9c15d41518be2) (w 0x294247841e852b 0xb4e28287a4814b 0x2b521cec46f0f99 0x1bb401b43a388d6)) (q (w 0xeee2bc84f0806f 0x24a1e1c6571581 0xcec2074093834a 0x35e28780d68677) (w 0x220a4c6570291 0x197c3e34009800e 0x1662c3805887b3 0x21fa1f5c1790a2d)))) (q (q (q (w 0x13f457d43f98512 0x10d622b8a66881f 0xed2137c66304dd 0x168453043b58b42) (w 0x11ae3268b96887f 0x4204ac5930129 0x19d45b640118df2 0x4f60c2813c8907)) (q (w 0x24c2046c3930119 0x1bdc23b418597ea 0x103e239840e88ef 0x4f2122c65f0489) (w 0x2d4046405b80b6 0xa6c0788324811b 0x1ee40ff81db0d3e 0x9d45e08bff1836))) (q (q (w 0xbc461780ad017e 0x290430787b8827b 0x2fc056813d0b1a 0x73c5a340ad84ea) (w 0x25dc42a8c890bc2 0x2efc6178bff12c6 0x2ffa09ec2750512 0x2e6a178c977114a)) (q (w 0xbe43c788750ec2 0x2a6c14b84290f7a 0x21545f789230cca 0xb3413a89631162) (w 0x2ffc07e8a5c890b 0xbc412b84850916 0x2b43fc8289027a 0xfcc2ed8906827b))))) (q (q (q (q (w 0x95c0bf88bb094a 0x2c4c42a89570b0e 0x163433f8a410dee 0x2b605686a1027a) (w 0x21e4520858d17fd 0x9c20580ad119a 0x4f615388fe815b 0xbc63fc82a711f1)) (q (w 0xa9c2fb827711e5 0x102c1788c81016a 0x2b400f813d0986 0xc5c5fb40ad804e) (w 0x9de2008950827b 0xbc613a80e11589 0x5fc25285db0645 0x254442784d91176))) (q (q (w 0x257218bc6710816 0x10fc1ad427784ee 0x1b2c2ef863b0d1e 0x29dc3c289af0d9a) (w 0x2c2416f85c48647 0x5fc25287c913ee 0x257442583f306c6 0xd341a480b51296)) (q (w 0x9da1a4c6710d42 0x1a441918277816a 0x26bc21b86cb06ce 0x102c53b87851326) (w 0x129429043238ce2 0x2d41f9884b02fe 0xd24191894b12ba 0x23c417888688647)))) (q (q (q (w 0xbfa178c4d909da 0x264c21d80c9130a 0x19c42058a770f0a 0xbe454582a70ff2) (w 0x23cc5a2886a85ff 0xbc417c830705fe 0x9da17fc2a71516 0xbc417f832304ae)) (q (w 0x2a2c3fc8b03000e 0x2d418b4277854e 0x3f45be87e685ff 0x23c405c82750152) (w 0x3f464a81e281fb 0xbc417f858704ae 0xa9c54587f916c2 0x9c056801f04ee))) (q (q (w 0x290415088e6804f 0x3f637b867e815b 0x842d085a501b1 0x9de603802081b3) (w 0x25dc178c5790041 0x15d413b42ff92de 0x1e2c3e082ff1482 0x102c1a6866514ee)) (q (w 0xc8e1e0841c862f 0x10cc45888ff12c6 0xf064ac80208693 0x1ba4520813f0aea) (w 0xd2632383170692 0xc5e0138647062d 0x2b601380ad0691 0x2b42ba859b0781)))))) (q (q (q (q (q (w 0x362056c027062e 0x36620585750b36 0x107426c80c91729 0x1bdc45288f912a2) (w 0x1e1433f89930dea 0x102c2198a770af2 0xc5e33886c301b2 0x32407083eb10d5)) (q (w 0x191c4ae83f3083a 0x10cc44c88f31296 0x4c19143498d86 0x10cc1a483238a1a) (w 0x217a1e0c6c3062e 0xa2c0648819019e 0x264c3d58b9502d2 0x19c4219878513d2))) (q (q (w 0x23c41f984d90d86 0xcac366440191f2 0x1ea440a86090a4e 0x1e5c4c98abd0fb2) (w 0xde45e58a630b62 0xfcc2008429068e 0x19a424e8c9509b2 0xf0446788f911e2)) (q (w 0xc5c2058349103e 0x256218bc0d901fa 0x169447a835b0646 0x10cc18b80210b42) (w 0x238218bc6c30816 0x15e415083238ff2 0x1e2c3e08277062e 0x102c1a6866514ee)))) (q (q (q (w 0xd6e15088da8657 0xa8447043c1903e 0xf0619583170782 0x33a1e2c3c50f3d) (w 0x5a409380c91032 0x205454489f3172a 0x32c366885d1022 0xd6c15088bb0bb6)) (q (w 0x1b0c205843309b2 0x17dc18082890ce2 0x32c15088d88197 0x2b419583170782) (w 0x9c06c80fd004e 0x32e32382fe815b 0x33e0ab81090d05 0x213a065c0cb12c5))) (q (q (w 0x199421a80b50ff2 0x1fe44a842ff8af2 0x33c065857905fe 0x1f0413b80d91482) (w 0xd343328a770f16 0x4241e242778816 0x30841a780b90152 0x9dc1a4890d12b2)) (q (w 0x36452080cf0196 0x9c06c80ad01fa 0x193414f402788b2 0x15e40d78972815b) (w 0xbdc18540cb8aea 0x384065895f0a96 0xa5400585751152 0x238c0f4802712d2))))) (q (q (q (q (w 0x32451040cb804e 0x102c53b81470f0a 0x19a447d80cf84aa 0x25ec276829511c6) (w 0x32e01380cb10e2 0xb2404a83db0da9 0x22a421980d98e82 0x32c4af829511f6)) (q (w 0x3f601388e30542 0x17cc1ba8247077d 0x51e3a082c90c42 0x23ec065895f01fa) (w 0xa5447184330542 0x13441640cb804e 0xac0a0823081fb 0x7542f18441110a))) (q (q (w 0x23ec2ba88a9012a 0x17bc07e83748283 0x152c3a082c905ee 0x5044b9857912be) (w 0xa842ba88a911f6 0x238c14a800b0196 0x32e01389690866 0x3244d78b290d95)) (q (w 0x49c3168ca70f52 0x214421a84a502fe 0x954065840b016a 0x3f6013897b09b2) (w 0x254a067c665019d 0x3f601388fb01fa 0xac07541419516 0x2a6c16581cd04be)))) (q (q (q (w 0x21c40758bbf1152 0x15d406784ed11ee 0x9c4bd89690016 0x5ca015c0cb04ea) (w 0x2a6c14d8bbf0152 0x22a421d80c91722 0x2a2a067c27504aa 0x9c07e88fb0056)) (q (w 0xbc00880c68057 0x50445481bd13fa 0x23ec065802b12be 0xd0a015c0fd004e) (w 0xa6c32a80a903b6 0x2e42a5888508d6 0x27a440a8a7712be 0x102c0678793157a))) (q (q (w 0x25ec13a82551152 0x33e01380cb11f6 0x15342cf81db07d9 0x704609897e81d7) (w 0x17d45b580eb12be 0x2efc054808d145a 0x62c1208a9b050e 0x133c276887101c2)) (q (w 0x9d407e802b019e 0x25ec06588a911f6 0x10d4099402b804e 0x232403a895f0cca) (w 0x254c01580cb054e 0xb2046c02712f6 0xb64408157155a 0x33e2bc881312bd))))))) (q (q (q (q (q (q (w 0x232400580eb8aea 0x10840468973054e 0x9c01580cb12d2 0x3440348870811b) (w 0x1d44af834d00e6 0x33c4b940698d42 0x2a2c005857500d2 0x25ec12a802b011a)) (q (w 0x32c01389690842 0x55462d852a8057 0x1a62f386eb1152 0x1a4c10c813d0881) (w 0x34443880738dd6 0x23603488fb1152 0x30fa067c3b713fd 0x704252895f0cca))) (q (q (w 0x136c0bc8af110a2 0x218c43882ef016a 0x2a644a9827513ce 0x22a420588c91516) (w 0x3f601580cb004e 0x232407e860b1531 0x28b207ec0cb004e 0x34c47d40398072)) (q (w 0x25cc3758069011a 0xac07e800b01d6 0x9c4b484210196 0xa9c00f400b88b2) (w 0x16342f78c68804f 0x21dc005402b8a96 0x11040b78a3c811b 0x6945db40cb8dd6)))) (q (q (q (w 0xbe436640cb8196 0x15c432885db053e 0x10ec1b280c90ade 0x13644c989af154e) (w 0x2c5d3802481a7 0x243a075c00b055a 0x17dc049843301b2 0x3ae00580eb011a)) (q (w 0x32c14480b90bc1 0x310c44340fd91ee 0x196c15488f110be 0x2c22d840b00e6) (w 0x1a4c3758ca1099e 0x6942b6407381d6 0x31242f180730342 0x23407580fd0aea))) (q (q (w 0xd02039c00b004a 0x69455080b901b6 0x1b342ed856d0ae2 0x136421d8abd102a) (w 0x942ba866d0816 0x23dc064800b08b6 0x9d40ea829705f2 0x23dc0398839011a)) (q (w 0x2ad2039c0eb011a 0x2c01280fd8552 0x3ac046807500e6 0x2a6c5ea820c80e7) (w 0x3942be879e8267 0x9405c88f701b6 0x3f4075808d0016 0xd1207ec00b004a))))) (q (q (q (q (w 0x4400a8019001e 0x12dc260864916ea 0x6f4049802f028a 0x3ac03986f901fa) (w 0x1af2008c08d0bee 0x44455402f8c92 0x84a039c00b004a 0x28f414b865104f2)) (q (w 0x91c31040eb83aa 0x4f62c188e081fb 0x440058025055a 0x37e06f83cc8023) (w 0x15d4210854b0059 0x440de800b004a 0x149a005c08d00e6 0x22e44d3401189d2))) (q (q (w 0x68414d402d8d26 0xc1450e40738346 0x506039830a811b 0x51625b84c1009d) (w 0x754302809115dd 0x142402689f08123 0x131c40641558b2a 0x75444e416f8972)) (q (w 0x6be15688d482e7 0x176c2b889a314fd 0x18f44c686c705f2 0x26bc4c984d901a6) (w 0xd141a089f081a7 0x8660db89908427 0x265207ec0fd0e81 0x2c12118c2d105be)))) (q (q (q (w 0x10ec48d84110776 0x9064c984d90792 0x9de5c184ed1945 0xa5a14ac05d17ad) (w 0x176c17c85730ca2 0x10e4420898d06ca 0xb2e4c989af0876 0xcfa17fc59311c1)) (q (w 0xd641cc80150032 0x754069431786ba 0xcae2c980d38ce2 0xe1c1c2834b09c5) (w 0x1654048867e8693 0x12e42638c0a8123 0xd3e15e82f48697 0x10da1acc4131501))) (q (q (w 0x36c39c435b96b6 0x15cc1f1805086bb 0xd6c366438786e2 0x1e5417a435b931a) (w 0x317402f86bf1386 0x2dc0d580fd067e 0xa743268279171e 0x12fc03984bd149a)) (q (w 0x1ce1ae81d508f2 0x22121dbc79511d5 0x1cc15683c18176 0xab44a943c59516) (w 0x2ed21e2c3c5079b 0x2a2c03984018176 0x1da039c3c511b2 0x243c0f4407780c6)))))) (q (q (q (q (q (w 0xf1448788e2878b 0x3c109407380e6 0x1c941ff8399002a 0x11e425f854501aa) (w 0xf161ae85930df2 0xf14136823f01fd 0x1be425f859303aa 0xd0c19f81aa81ff)) (q (w 0x5400780190732 0x151406a872507fe 0x8fe37c8479097e 0xab445480ff03d1) (w 0x9b603984331516 0xf321e2c73f1821 0x3fc487426d84da 0x21f446c88e31516))) (q (q (w 0x1ce219807304da 0x236207fc3610355 0x1cc23d847704b6 0x1cc0d7893480e7) (w 0x1cc4958c890016 0x194c14b41af8016 0x58434a831684b7 0x192c21841619916)) (q (w 0xd8651e844084db 0x832209c4f51941 0x1a5c17b881b0546 0xa8e2cc85c70c92) (w 0xbd420b82bd158d 0x99c501802d1816 0x12fc473823f031e 0x20b411d42a5854a)))) (q (q (q (w 0x14f211dc267005a 0x8ec4b8851907fe 0x8fc0c5872501f2 0x10cc15284bf08f2) (w 0x11e42a48c4a8477 0x164c31342a5897e 0xfec099825f0bda 0xdc4584431911e)) (q (w 0xa9625f82a50862 0x3fe25f8b8f01fd 0x6aa0b0c2a302c1 0x2dc1a741ab8686) (w 0x280c20b8ac7017a 0x2f415c42a3897e 0x35429e818f07aa 0x7ba06ac4ff08f2))) (q (q (w 0x1c840e381d704d6 0x2ac08283430322 0x1fec2a280b70176 0xcbc0168a0308f2) (w 0x21f2082c4bf0d26 0x71e05e81050542 0x3e40e38a5d0209 0xcbc23c80bd0a8a)) (q (w 0x3fa082c4bf0d26 0x13d42e041c78c96 0x172c114804f147a 0x1a4c44686bd0e7a) (w 0x4ca01bc037028a 0x9a40fa4145911e 0xfbc254852884d7 0x21f41b088ce869f))))) (q (q (q (q (w 0x9b613686bc86c3 0x15e02b83511525 0xd821eac0bb0fd1 0xd8647386eb005a) (w 0x23fa218c0d9119d 0x2c50744398592 0x2f419583608883 0xab415488770882)) (q (w 0xd8622f8523092a 0x1fac33c80bd1711 0xd8622f866d06c2 0xfcc1b0800b1431) (w 0xd86156845f0a4e 0x196421d892511e5 0x291c33c86311712 0xd843d487ad1326))) (q (q (w 0x21dc22f866d0552 0x5fc1568a0486c3 0xd8600583610877 0x17dc03a80930861) (w 0x243a218c2ad0866 0x264c21b80bd142e 0xfcc31885270f52 0xab42188a19026e)) (q (w 0x117c336800b0552 0x2c21d836110ee 0x16842d1859686c3 0x10ee05e885c8863) (w 0xe141bf80230395 0x2f462288ce8047 0x136c15482ad0876 0x2520e5c87706c2)))) (q (q (q (w 0xe1647f88b10866 0x2b9c0ff864d0a75 0x12540ea830b097a 0x25dc38183f31136) (w 0x22c40708659070a 0x72c45188ff12c6 0x146c33686770866 0xd8426c887708be)) (q (w 0x1d8c3d0430b8552 0x226c1bf83a10046 0x117c33c87f50ee6 0x22c406c40238cda) (w 0xe1621984d911fe 0x25da21cc3650871 0x2c1c2802307e6 0x10e44b7854d000e))) (q (q (w 0x197450a402389b2 0xaa418581cb0046 0xd8426c88770016 0x5fc05b88548047) (w 0x8c1b084d90396 0x72e32c86788047 0x155a185c58311f1 0xd8620283ad0752)) (q (w 0x21dc15480751569 0xc2a03ac90f0046 0x1d601180750552 0x2e9a1c2c09301b1) (w 0x184a1d4c023055a 0x7d457a82930c2a 0x13402087950ae2 0x23dc065821301e2))))))))) (q (q (q (q (q (q (q (q (w 0x1060ea8275052e 0x10400981a502e5 0x10cc1d480c50162 0x21dc03a80230aea) (w 0x21dc21985f7070a 0x22ac011404180ea 0x28f407e40b18082 0xbdc1ba8013077e)) (q (w 0x1d04164854b07b6 0x15d403a80410162 0x8e21988770046 0x2f437c82a50475) (w 0x12fc0b08a428083 0x6aa03ac5f70126 0x2ec00a83170732 0x11e406a82a30156))) (q (q (w 0x174425f8a030dda 0x1d2049c21f0ba6 0x1bb408240758df2 0xd745f088f68163) (w 0xab447888d90172 0x8c062c8770552 0xe6206aca8b0197 0x3ec13380410e4a)) (q (w 0x11e436180b10dda 0x35401181af0196 0x82c10481448083 0x10605e80408163) (w 0x1ca06ac1d515d1 0x32c02080230126 0x11744a94023817a 0x1ce23d83028083)))) (q (q (q (w 0x24e05e80230575 0x44c08b83690011 0x1a3c24d877915a6 0x24a004c4d90822) (w 0xe2c04940cb8ff2 0x46405e88d8820b 0x8c45938332822f 0x16dc2da80090ed2)) (q (w 0x1f6402b84b30482 0x1ebc3b0898f151a 0x1ed43d587a90f5a 0x19c4003817f0a4e) (w 0x95c1b183f309b2 0x78c2ef8a0508ba 0x237426c825708ba 0x2f4473832311b6))) (q (q (w 0x7c15381191606 0x41408b86e90016 0x2623b80930196 0x192c056856908a5) (w 0x30d2049c6e30dca 0x2372065c579069a 0x41607482ad0eaa 0x45e4b283f30861)) (q (w 0x5862ca86050cfd 0x23d40b082ab1185 0x5ce47a80e912de 0x12ac49780c31099) (w 0x168432f89bb0946 0x2ffa0d5c5a30b4e 0x6ac4b68a410b2a 0xfcc44f854d0af2))))) (q (q (q (q (w 0x26120d5c19b12ca 0x22ec36c88e90886 0x25642a58b61117a 0x9d43a3894d0356) (w 0x24fc47a817311ba 0x4144b4417392de 0x5ce49f88f502e6 0x2cc20d5c4431499)) (q (w 0x78e4cc85a10b4e 0x23d2104c4750915 0x15d408b4105820a 0xbe426786cc822f) (w 0x2e82118c29d15be 0x8ee2d186cd099e 0xbe44c2811911b9 0x26bc2ca82310476))) (q (q (w 0x253434181170fa6 0x3a42d18c890606 0x3a4157411788ea 0xd34497423b88ea) (w 0x256420a865f180e 0x263c2ba8b61169a 0x1a0c2d186cd101e 0xa4417c847501d2)) (q (w 0x8ee08b896d0476 0x8ec2678a6908a1 0x203a11dc47501d2 0x9d446e823103c6) (w 0x45c4b6823b0536 0x45e07485a308ea 0x23d408b810512d1 0x45e6108a8a820b)))) (q (q (q (w 0x5ca0f1c40908a5 0x6b2082c93f020a 0x12ac12241738b0e 0x111c5508374835b) (w 0x15b42b7829b0bca 0xaf409d81288463 0x4ee35e8153013e 0xe3c1c98725080d)) (q (w 0xe0409d857e82a7 0x4ee25b853f0d2a 0xe4c20386170d09 0x1a5425b86b9071e) (w 0x12dc0c5853e8477 0x4a4058890e8483 0xe042bf809f01d2 0x644203818f0482))) (q (q (w 0x12dc1c9853d0a7e 0xaa4477409f871e 0x263c6024129879e 0x23bc3f681cd03e2) (w 0x19ac154826110ee 0x186c30b81291292 0x223c09986b90b62 0x15f41a682ad11ae)) (q (w 0x290c04f8891127a 0xe3c1c98191080e 0x12dc29f853d0d2a 0x8ea04fc65b0016) (w 0x4fc54541298806 0x1ae411481290bae 0xe3c09d89450d7a 0x2c25b853d0d2a)))))) (q (q (q (q (q (w 0x2e445fb409f813e 0x9dc46a80c90162 0x23b401b8939055a 0x1fac4c989af0552) (w 0x19b44858aed0cf2 0x22344948a1b1486 0x6440a9840710ca 0x14fc34a838f0726)) (q (w 0x27c12084b70a7a 0xaf409c40378276 0x12dc34a84170926 0x185c5d8832e8163) (w 0x24d435c853d0cfa 0x1a5401b86bd0162 0x27c12084b70a7e 0x68c0d28654806f))) (q (q (w 0x235400588d6813f 0x2504005804e8163 0xde27980368253 0x4ce354862d0d59) (w 0x4e62f7836d0ad5 0xd0209dc4630859 0x13ec0c980b306e6 0x187456f8159064a)) (q (w 0x9740f6827b0216 0x9e45d1829d0472 0x2020a9c0e90536 0x54a040c15f07c2) (w 0x17c44b8051088a 0x2e8c12e80810d62 0xa7411c829b04f2 0x18c4c8408181d2)))) (q (q (q (w 0x2e8c222834102a6 0x9e414e86b104f6 0x20604080e90536 0x1b20a9c6dd0be9) (w 0x1b614e829b0472 0x1b0435f86930e05 0x152c2c6856a82bf 0xd041a1844a8327)) (q (w 0x23bc00588ec83db 0xe542ca8a8a8473 0x9060728b7c8477 0x235213bc2750132) (w 0x29ea148c27714f6 0x9dc46a82a39842 0xabe2c6855a854b 0xa9423a80910521))) (q (q (w 0x23542ca8a7a8577 0x8643d342bd84ee 0xd7407580e50206 0x24e444685950122) (w 0x86614882a508ea 0x8643418455040d 0x3a449480c9057a 0xa42103c0e110ca)) (q (w 0x8643618433083a 0xfb2103c88d040e 0x7fc0ec87f1048e 0xaf41038b5c83ff) (w 0x24ac23e82a2840f 0x81e13b88d5040e 0x38443282dd0105 0x24dc3c8892b0576))))) (q (q (q (q (w 0x86410389330ff2 0xed2103c27711aa 0x46210cc68d0d16 0x11c45c242778b36) (w 0x225c03182128523 0xa8e1ae81d503e6 0x15ba152c1610839 0x2c215dc1a1034a)) (q (w 0x2bda15ec8d70046 0x82c0cf81a30402 0x2e8c15087e48403 0x1fa4009800d002e) (w 0xa843f4420b8402 0x5c350820a85ef 0x1f92105c013001a 0x4c006801716a6))) (q (q (w 0xc8e155879c862f 0x22643d58b1f0921 0xfcc20481cf0a52 0x27c23184a502fe) (w 0x26400d8895114a 0xc0c35786b30d6a 0x31b414380b5029e 0x4c00681a3002e)) (q (w 0x22b417b8475033e 0x3400b83170416 0x2c04c409f8026 0x27c44880130402) (w 0x68400983b88347 0x68c3f48323034a 0x3400b88a9013e 0xaa43f2409f8026)))) (q (q (q (w 0x4c00680171746 0x68400982e48347 0x82e0d18201834a 0x21f2172c3a10671) (w 0x943d382ad017a 0x5c009800d1122 0xcea105c20b0aea 0x68c10542f780aa)) (q (w 0x4b40b1409f813e 0x6940cf81c8825b 0x128c065823482c7 0x126461d41a387e6) (w 0x7261548a2c834b 0xd0c1a084730895 0x1fa211ac09f0417 0x3a43f282a1016a))) (q (q (w 0x5c41de8473089e 0xe5c11a84fd14b2 0xd0c1c683910682 0xab43f44235813e) (w 0x147c34384951446 0x1edc4d789f31552 0x9844e387eb0fea 0x28b433583f30b06)) (q (w 0x11d43dc87030f4e 0x133c287845508de 0xd0c1a08453089e 0xe5c1c683910bf6) (w 0xef452d85f7013e 0x17ec0bc817f14b2 0xe341c88397046a 0x8d61948433013e))))))) (q (q (q (q (q (q (w 0x82e04f84fb0415 0x114c26686db0a75 0x2e4405a8985017a 0xab43f287e901d2) (w 0x1a4c1048a2d0552 0xd0c1c68341072e 0x1fa218bc20b013e 0xaa415687e5066e)) (q (w 0x9d4369432390ee 0x3a41fc43258d02 0xa8408c84750fca 0xd0c23a83248653) (w 0x20341a083290fd2 0xe341cb83910646 0x118c0d14325813e 0x1e9c267879f0347))) (q (q (w 0x1a0c05e844b0b36 0x1f94153879d08ea 0x203419487e9064a 0xd0418b87b70646) (w 0xe4410585fb0686 0x82e04f8397071a 0x28b218bc2751115 0x196c09b4323855a)) (q (w 0x17ec51687a70cd6 0x8d4239847508de 0xe441c6820b0f72 0x203209bc09f072e) (w 0x14543f282a9022e 0xd0422780e301d2 0xe441c6820b0686 0x133c09b809f072e)))) (q (q (q (w 0xd0409b844a822f 0x4de08b809f0686 0x296c23984e10bf5 0xd041cb845303da) (w 0x10cc1a1838d0722 0x1ee408b8137046b 0x17d208bc09f0416 0x4de2b7856b0486)) (q (w 0x1e72105c0670f39 0x15e42c3882b1102 0xe341c8833f072e 0x56c3d34243813e) (w 0x45c4a08001064b 0x27c1cb838d0722 0xca6121827f0f06 0x2f2c415432f8416))) (q (q (w 0x2a7a19bc5b10b66 0xcbc2fd43398946 0x195434383370672 0xd0c19f834504ea) (w 0x25043d384590816 0x45c05e81290f6e 0x27c1c8838d072e 0xce63308af8865f)) (q (w 0xce425180670bf5 0x7742c6879f0816 0x1e741978341068a 0x4a43db83370652) (w 0x2f43d38459067e 0xe341c881171282 0x17ea1b1c09f072e 0x28fc21184a30416))))) (q (q (q (q (w 0xd8c31d854f0f86 0x7742c6879f069a 0xd0419f8345066e 0x116420583290486) (w 0x4a43db86611282 0xe441c68397022e 0xcbc05e87a7013e 0x82e010879c83bb)) (q (w 0x32e1f980cb0de1 0x11643c182ab0415 0xe341c881171282 0x82e2bc809f072e) (w 0xd142fb82771529 0x2c0ee87e9067e 0xe341c881171282 0x1e7a121c09f072e))) (q (q (w 0x7743f482430416 0xaac3f4420b864a 0x776105879d03ba 0x15cc2b581d50b3d) (w 0x104459184368417 0x9de0ee83228487 0x1e9c13b80bd0fd1 0x7745168583004a)) (q (w 0xe341c881171282 0x15720eec09f072e 0x18b40ca4277857e 0x1f8a0cac63d0c76) (w 0x9d445b42bf8172 0xafe05482be8647 0x22dc156832591ae 0x23bc15688d704ea)))) (q (q (q (w 0x1c8a194c8770552 0x18c3f1432f8962 0x191453a433780be 0x198438c82830c7e) (w 0xda622b861886c7 0xe0600584a312f9 0x27a44c7896b0845 0x17452b43858cca)) (q (w 0x23c1eb808680bb 0xdfc601851e810f 0xe860bf889a8733 0x239a157c54b055d) (w 0x115414743a98232 0x2d7c13a83a8851f 0x2cbc20a82a711fe 0xa3c466845d1292))) (q (q (w 0x25ea147c93908aa 0xa3e231828f08d2 0x64e2a58c670325 0x26e019809b0681) (w 0x113a1d4c6f317e5 0x1b5c38043b581ba 0xf3e0ca83388773 0xf5e07380dd0fd1)) (q (w 0x23921edc0e90b5d 0x2c21fcc47b0916 0xfe61fc88e50412 0x2c4201c58d16a1) (w 0x22203c8e50866 0x10cc058840702b6 0x28ac1f6400991ca 0x134a203c44703fe)))))) (q (q (q (q (q (w 0x7b21f8c52707e2 0x3b608780f301da 0x3ce0048c2b11ad 0x235c07983db1165) (w 0xdcc3f441ed8012 0x32dc1a58b8f0156 0x11d420a81ed089e 0x7b600488d711ca)) (q (w 0x16d417bc2f71525 0x236c55281cf00ae 0x176c2ee8a8d1176 0x14a44838b090f5a) (w 0x23842c383f304ae 0x235453784a50606 0x20f423a817f03da 0xfe447388e511ba))) (q (q (w 0x3cc459800911ae 0x2a9417b8ae283db 0x161c46d805711ba 0x236c2da8a2900af) (w 0x17744f48a8d1176 0x2c243d587ad0bb6 0xfe44738529120e 0x3cc459858703da)) (q (w 0x15a17bc8e107e6 0x1eac4f488250b6a 0x236c1f985870732 0x10245994057954a) (w 0x27a43d78ae30a3e 0x236c02b876d0ee2 0x239c2ed85dd1176 0x22cc00488d707f2)))) (q (q (q (w 0x3b202bc3f301e6 0x147c26783038166 0x15c5c687dd13e6 0x11d405b80e311aa) (w 0x21f417b817910ba 0x161c0f6800911ae 0x22cc470825707e6 0x11d45b0405781e6)) (q (w 0xfc46298b1a85ef 0xc04467434b87e6 0x147442e8177061e 0x1540c6834b02f2) (w 0x164549882100a6 0x235446d8aa5161a 0x27cc23a80b705ee 0x2e343eb87dd151a))) (q (q (w 0x2446b88dd11a2 0x161c1fc88e703da 0x3cc459825707e6 0x2a4c02a835680b3) (w 0x5de1f98587161a 0x16dc593898d14ed 0x27a44d787dd0966 0x5dc3b6876b0ee6)) (q (w 0x2a943b487510ece 0x2dc46a84970942 0x2446e88d10a3a 0x161c1fc88e703da) (w 0x236c1f980f31166 0x217423a83028697 0x1ebc29384cf09c2 0x5da181c87d0ee2))))) (q (q (q (q (w 0x128455287510ece 0x236c46e88d1092e 0x22ec1a583031452 0x15c02c85db0bba) (w 0x2446b83f911ce 0x22cc47083f303da 0x2dc537400981e6 0x15c3fc800880af)) (q (w 0x2392004c8e503da 0x15e00488d9029e 0x239402b84770161 0x108a004c00911b2) (w 0x26bc1a382e70c6e 0x1eac3d48bcb13d2 0x267428f88db0b62 0x1a2425186610346))) (q (q (w 0x26e202bc3f30012 0x128c3be819503c2 0x16cc32f83f30b0e 0x2c631b83fc80b3) (w 0x15e46a8a6f00ad 0xf64079c641182d 0x2a942d9857915c6 0x113a0bbc66111b6)) (q (w 0x7b63f4837307ae 0x11e446b802511a9 0xaa446742e788e6 0xd1e1808bd88607) (w 0xd2e35f86110d79 0x2faa1abc87711c5 0x1cfa1ccc5e90a16 0x1b343638691060a)))) (q (q (q (w 0xf9c3e5837f078e 0x23443e285c309ba 0x11a433585f711ba 0xdfe350800911c6) (w 0x8541bf84a10849 0x26bc4c7886d0a9e 0x2f343fa87730fd6 0x19ac33c87ed13d2)) (q (w 0x2447184690afa 0x190453b42158d42 0x1fb44f48aa5042a 0x236c2be866b0cf2) (w 0x2447184691712 0xf9c28f42158d42 0x3bc14d437f89ba 0x2ec0f643c784f6))) (q (q (w 0x7b623784150156 0xb821ebc0970681 0x1b2c623823317ba 0x195c35242e18d12) (w 0x99e375826687b7 0x1b8c29d82471521 0xf9c63143f18d26 0xff612385f487f3)) (q (w 0x1e9a208c5791685 0xb5a20bc0e501b6 0x19b41e183db0486 0x264c3f689990cae) (w 0x5fc3c042438fd6 0x9ae032826a85af 0xa1a0d2c65f0349 0x8a60e085590452)))))))) (q (q (q (q (q (q (w 0x7643bb8247053d 0x19541628b70850f 0x27613a854b013a 0x152c0ec82290419) (w 0x5e04e801704ea 0x5c13a80970535 0x2760e18376802f 0x15bc09b81db0721)) (q (w 0x9d42a5809d0892 0xc9c3f34229802e 0x1e9c3f187b70f72 0x4e0068013053f) (w 0xa7c2b7804b16f9 0x9d42a5809d0892 0x155a009c0170026 0x171c149834b03ce))) (q (q (w 0xdc414385f51536 0x76c2b7856d009a 0x12e2a5891304ea 0x12c2e3833f0aad) (w 0x152c04f809d0452 0x4e009804b802e 0x2743ce82b11459 0xd942b782c903b6)) (q (w 0x4e00b854b0026 0x76c0f3c09d0681 0x152c2b6856b0342 0x2a6c01f41a1802e) (w 0x1a4c2f88a3d014a 0x152c489804b1116 0xd7a01fc1a104ea 0x176454a85590386)))) (q (q (q (w 0x2b6c32a841f071e 0xfc00b82750a96 0xdda01fc1a10bc6 0x1202025c54b0382) (w 0x70613a854b03b6 0x184433f8a8b0025 0xe4419f81370aae 0x152c0e082130682)) (q (w 0x12c01f81a1002e 0x15ba009c54b013a 0x7642f982870daa 0x68413a854b0026) (w 0x1f3a009c0bd0402 0xdcc5b4403f83ba 0x4de01a833e813b 0xf0c2518a8b0fcd))) (q (q (w 0x162413087ed1332 0x19fc516866b0f3a 0x93c2e386110f6e 0x45c3d3838d0f9e) (w 0x156c2ab81c30b62 0x12c1068a85026e 0xb242b582bb03b2 0x2f400b82750ade)) (q (w 0x12e2a58013013a 0x27405e801703cd 0x4e009804b0a96 0x340cf81631311) (w 0x362a580bd0026 0x159404f83c70681 0x4e05c800d06e6 0x2fc5df803504ed))))) (q (q (q (q (w 0x195404b83410386 0xa6c1ba83930142 0x159413a854b1542 0x4e009800d013e) (w 0x9d405c8241007d 0x36054800d0b16 0x238a00bca3d133d 0x9446b403585ce)) (q (w 0x2512025c8d511c6 0x1ac204bc9350016 0x6f41bb40a184f2 0x4de2c980bf8a96) (w 0xfc20b1c58d0325 0xe7c4d541938dda 0x1fb44cc82e50786 0x19ac33c87f50ee6))) (q (q (w 0x8cc62341a18cae 0x11f418741c196aa 0x118402041c38316 0x54e12381528083) (w 0x204dc19f0135 0x19d41ac419f84fe 0x77620d83b483b3 0xd20f3c59d04d5)) (q (w 0x132c19e40358476 0x72e2bb81ca8403 0x32a114c66510d9 0x168c1e240cb88c6) (w 0x93e1a683848467 0x8d202cc46300b1 0x19c41654235899e 0x9de5fa82e084d7)))) (q (q (q (w 0x2e9c01483230f3d 0x15d416481d506ba 0x2fc55a40298afa 0xa62ba8029119e) (w 0xd740dd8aa10f3d 0x15d45d382750546 0x36447040bf8afa 0x160c05f84210026)) (q (w 0x160c09b88f88027 0xa400988cf156a 0x27c15682a90842 0x4e54580250866) (w 0xa637986990825 0x15b205fc09f1479 0x3663248adb046e 0xc4211bc00f007d))) (q (q (w 0xa1e2a58881037a 0xd041a186cf0fc9 0x64e27d81928527 0xf6214fc3ef1649) (w 0x172410642bb8d12 0x8ca162c65104f2 0x116453b42338566 0xb0c46542b38816)) (q (w 0x263c50642cb80ce 0x9ec38e42e193d2 0xc1c38e887285cb 0x75411842e785f2) (w 0xb2c00989788463 0x49c1568c22861f 0x15d422b80d30f52 0xc3c4aa8979004a)))))) (q (q (q (w 0x31444bc897d10ee 0xaa44bc40d392f2 0x2e405487b6824f 0x20b2191c3230623) (w 0x1b1444b8a530436 0xcf614488ad0f6e 0xd2e2ba88ad0545 0xd2c0db835d0679)) (q (w 0x49c47e80eb0aea 0x25e40128575115a 0x34e4bc887701a6 0x472093c2a71195) (w 0x18b442d434b87e6 0x214c21a817f06b3 0xc3c4aa8457016a 0xdc605a8b4906bf))) (q (w 0x31ba1c2ca4901a5 0xe4e1878955094a 0x2413a82e706be 0x1364338812711fa) (w 0x34c2fb83851626 0x232c155830f12aa 0x6bf 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6235476935654773530676),(1,1491011),(2,1153061707239112827),(3,67),(4,136901278269492),(5,16979255381),(6,15369429173),(7,119860593524869),(8,2292184663456931943283924251574304),(9,123703179010133),(10,119860593524871),(11,9408681751339047633058),(12,119860593524883),(13,702641815212294172),(14,1121527164670066785),(15,1376296),(16,6235476935654840655957),(17,139102516093015),(18,66527433515093),(19,1376311),(20,140203907621083),(21,140204444524751),(22,1153061709319733421),(23,1153060608063275196),(26,1013429225250422836),(27,9445872500154771898583),(28,1116972980796063751),(29,13577375657532561621039),(31,131951194325124),(32,136354474958935),(33,972895729294057607),(37,9150548947440507879476),(39,981901280825409620),(43,616558219273958838063055224884),(44,4612194980717128228905),(45,77682892686553660550946951),(46,1044931881915785351),(48,7674566190327676371077),(51,1843241),(52,77078356169959117942071416),(53,386578382959305069783817540949021254983697),(54,9371770245494181445782),(55,314474553190431071833931874359),(57,139104932995285),(58,9335137994716412027049),(59,1116985626119446648),(60,77380144848943670346776751),(63,113260906021007),(64,67405547439784214637387942),(65,572010483016966175),(66,5192928283521618760508833511677974),(67,7637744768020833730696),(70,14093884496544902553647),(72,1121513967241732246),(73,77380661294731186580938902),(74,8892294514464917831830),(75,1139547059529613432),(76,12147802196),(77,109413420802182),(78,1044959372793798791),(79,163),(80,860288146155643045),(81,100067639189659),(82,117661972979867),(86,1130507972356915350),(88,13023937299926112469077),(95,140200551833772),(98,15033376864),(99,9335169517714511872120),(101,4612194980717128228934),(103,9445881522749269713084),(105,1135043453861421141),(106,104465887043753),(107,77078356138419626764943519),(108,77078282337941878625108130),(111,810735354235617332),(117,9408884413322279329954),(118,8191327264454925869188),(121,115154464449364470646071364),(125,140204712927439),(126,9372026979261921812649),(127,76472970819351584565772492),(130,7181353014),(134,9445868009745927864432),(135,8191327264454925795460),(139,968354193227153521),(140,1376309),(141,1270082716897075218),(142,250093207855174735694440054864),(143,77077212197062438848536726),(144,115761915767733925257584722),(145,136905372770519),(147,138549740404791),(148,9335034403677772824780),(149,314470019017617729175188652064),(150,4503234730088753546258102210412686),(153,1711436585126035516),(155,1085493418506231977),(156,1148545463496663247),(157,35062427851552446051024928),(158,1080962874736451636),(159,140754200338601),(160,100616857968790),(162,77380587593326032837787810),(163,9372026979263465316521),(164,13872514559911377379416),(165,99135754568064470842941457),(166,77380587539282836839481501),(167,139104932864215),(168,1148545463697727663),(169,1080995317175402687),(170,9187496479883168915607),(171,9335097462316812542088),(173,16711852201),(174,2535603292888619861287167127601212),(175,76473708756679523212951740),(176,1148554806459441302),(177,136905171443838),(179,1121528810581246006),(180,12987016787982040104977),(183,9335169515514951745656),(185,13577312605487772336169),(187,56496814655944754755382827487066759220),(189,9150287688079015387221),(190,9408956494009484279928),(194,945824577910340334819348168748),(195,314474552895283167754157989920),(201,9408979012007419895970),(202,37178453918299661143834709),(203,7748727277012537989749109739495511),(204,15975389308679251820561),(205,17114800369),(206,102763306875732796233146453),(207,6678482521300979605589),(208,38388007003775639107510342),(209,4612194980717128302677),(210,14020088505353087230043),(212,309521885896220996390659399721),(213,977399330800853158),(214,309519165702428382434689286173),(215,1144053405653401687),(217,1135000024628928636),(224,115457101809206639326847023),(225,1121520014555603080),(226,1026915284316102788),(227,76473819383094722090934476),(228,1116972980930379831),(229,13872496543863264813144),(231,34155881083313711586361373),(236,12617996333166656675859),(238,118761685827731),(241,999917328065019987),(243,1121528809709158545),(244,136351656640565),(245,106390084249006641502658592),(246,118211795648564),(252,21103786620225480697445307646606786604),(253,76171182117838041390588037),(254,1117024664285020265),(255,127555631177878),(256,77380587431177754084917405),(258,633898146676441616215547707565),(259,136903426236500),(260,140204713124055),(261,74962256325244460224528567),(262,102266259734690),(264,136349979033720),(265,70124449807176877095305348),(266,626470506071560215876713750580),(267,4686035998007800537143),(268,37783470270965980770877486),(271,1148557009039925461),(276,13134550210374361849892),(279,14093884496544902029359),(280,72846340938964434087723177),(281,33854018477709390057422892),(282,64985740206965421769744479),(283,8855419053362740609158),(284,1139528367697477686),(285,2040033),(287,1139543211977121952),(288,12282380423),(289,18932517435208147654963425055788003370925747790310703446212652),(290,309519165702428384635591819296),(294,1819512527466668073),(295,126034354072506568855429156),(296,1085495068713214127),(297,1013428674756862087),(298,139654620700759),(301,116011228913830),(302,837766848812695697),(304,1693419988264484949),(307,1148557009375371469),(309,1022593786930862517658619404310),(310,77380587498748243787415740),(311,309521886043736398337828888605),(315,63473212974270073294717581424648011837),(318,11806425148020893155345),(323,8560320691076280426628),(325,12986944725439730024479),(326,2353017033360305989219557738840072),(327,1144046804959764569),(328,1121528813467656361),(329,65289927088805083517845558),(330,59848063818106017361830023),(335,12986944725439595782176),(337,1044935730206638242),(338,9187442419644270657686),(343,136904567193764),(345,186923755429973),(346,3449173),(347,126035017979635242799349786),(348,860291444757594268),(349,14020097521898996146268),(350,1139528365549494324),(351,117659891974230),(352,14966907031),(353,16711950505),(354,72846230064824316528500898),(355,1720444885033271351),(356,125907370434729),(357,138555177050236),(361,1148538315932745878),(362,314474553264177512983009214495),(363,37783433390982036238041117),(368,15385052987366256058404),(370,104465886863507),(371,9297983269746481528895),(372,1878064822462636117),(373,1139514621251829917),(374,126035128795223068785541180),(376,51081285320315832734769237),(379,16711983319),(383,1049437680566140980),(385,100067638714420),(389,1080963974248079414),(390,127555161366691),(391,1135030809477701717),(392,138550612902012),(395,9408979012556504359093),(397,9445872513899338244253),(400,2576175540340953888138649257287712),(401,1135007723559395452),(402,117656737464372),(403,4686035998007800537158),(404,14362288214),(405,1022611316982625397614672805975),(407,4612231018860264464413),(408,1878056575856975954),(410,76473265944715673285705885),(411,963863238788849750),(412,309521886043794948981678317650),(413,32039670540121858879045636),(414,631425590922293163688132116604),(415,887298196832829572),(416,896305396087570564),(417,950348591616016516),(418,124804368744580),(419,1720444884832075831),(420,29961965646353279914393993900064471592527015772164),(421,279804977834532950761930399826),(423,12986944725439058542621),(425,9298280535365139210409),(426,1153060608667254907),(427,136351522816052),(428,2576158208877692809053328533602336),(429,63477573942413254666952139614689353790),(430,12282306707),(431,9298244473027109249109),(432,72544109497576526230200526),(433,37782326460230224746815524),(436,12986944727638753320991),(437,136903760986196),(440,41874353297837361981579802422301859902),(442,117661570228358),(443,1044961022799675556),(447,12987079838376689074255),(448,9371513496330056687701),(451,8338860657709115572359),(452,15053020595190753755202),(453,17181909205),(454,923326993851793540),(456,932334193106534532),(457,9297974232858130833493),(458,16712007905),(459,986377388634980484),(460,1148557009375387855),(462,122060220833975),(464,2454463750953809599533818548191261),(465,1139534415213011077),(467,9335178527112722612397),(468,9408924972660517634224),(471,594278926303732231058777817224),(472,125356473090076),(473,1153060606586691772),(475,9372026958370261155984),(476,9482761492950243082463),(477,1603343596529541197),(478,981897982155915292),(479,104465886945415),(480,1117009817858400376),(483,118209782268051),(484,15237582624165078949967),(485,123157517115488),(486,136354475016245),(487,309517654655852345189890433106),(490,959365686475407412),(491,896305396423114884),(501,38386973837479377283309590),(502,1071984266945282198),(504,9445881522747390787746),(508,12986944725439192760351),(510,1144046262788145343),(512,959367338024689716),(513,16711983317),(515,628946084066416706930464972966),(519,123709487857823),(520,1657386792662114321),(523,954863736451006548),(533,37782916805584029322084412),(534,287231408959931151598462992416),(538,4685995465611154202653),(543,279807395833728110513388732462),(548,7342628397935618048132),(566,13872496543863466139736),(577,29319845722928921511911455),(579,126035018123768025208995866),(582,140204444623017),(606,100617260703894),(612,999917878962151559),(617,119688342092277903713206338),(618,106389051204313617334009887),(635,1148549310981922950),(643,9150589481488032718968),(658,9187564043773116645430),(662,9335178524913900683425),(663,4543650978658395246307904674480150),(666,1720444885033213983),(673,77380144799408473029337248),(676,9408924968811891458255),(691,1135007172124975158),(743,96768366002309),(762,1144046262788145326),(765,1008926177124515936),(769,9482774999347320135830),(782,972895730301067430),(785,12987070831177568550941),(791,940942028867007175288410374204),(796,1720444882952634419),(803,139104932995241),(807,1013431976379072695),(845,1148548761762881695),(846,1017933926738911415),(853,76775202085084813036077206),(899,1153060608667254963),(900,115154464377298079441371204),(903,1842008532686258180),(904,1878051628054650948),(906,127243907112951499488690244),(913,545000432876617813),(914,9445872508950864920789),(916,3416349),(918,3547421),(923,124826092160020613624643610),(925,933445177517486532621052477519),(928,130857253134505),(929,1657393389933207569),(930,3416373),(932,1134986279256858705),(933,1044961022799282245),(937,14794766178158820032578),(944,3547457),(946,3252551),(948,14942340130748496445506),(951,140200014946463),(952,3481929),(953,3514697),(959,140204713124009),(968,16712081633),(970,139650795937950),(975,1026900988382969956),(977,13577312604388730732561),(979,954843394345042004),(984,127558718374054),(987,1134987379439861884),(988,1143994578694602878),(991,3449189),(992,3481957),(1004,3481969),(1005,118757994446981),(1009,963850593599782998),(1010,819735405523927094),(1011,1008886589873487968),(1012,810728206269186100),(1015,2535600817613557697238882404663313),(1020,16980582641),(1021,631425893449098665299034153170),(1023,77380661380303426583543967),(1024,38387896309796549677416479),(1026,16711491673),(1029,77077359820568918949675170),(1030,1117012568181407864),(1035,14093884482799195054142),(1036,88512699531280),(1038,1585320401323098129),(1042,1032474637598514425730978979908),(1046,9408663730893022838934),(1057,104465887019177),(1069,2576168112700238546999185020272672),(1072,37783396443447944108728380),(1083,1376377),(1085,14093884498193632993367),(1090,1116993323036344440),(1092,14020088513050473963580),(1097,9297726534876007923742),(1105,1144031963700273247),(1107,299617157098894243276903415839),(1109,131956697145449),(1117,136905171443809),(1118,17181909221),(1120,14093884491595489370191),(1122,434217),(1123,307042983687519092713074475045),(1153,9408663734191759048854),(1155,2292184663456931934276724996833312),(1156,77078245444448234050519202),(1157,125358553636981),(1160,17181909161),(1167,14020097521899197399100),(1171,8855464076159304409142),(1184,981902380337037398),(1191,2353026940507877405001654595010628),(1203,16712081621),(1216,1008923978503233625),(1217,68725114380340),(1218,104465887043734),(1219,14093884498194169839678),(1222,1720444882952806462),(1223,3416421),(1225,3383639),(1227,12986944728738600517663),(1228,3416445),(1229,136904567357609),(1232,131401304367238),(1233,130857454428326),(1234,1026907584580100126),(1239,3383679),(1240,3137917),(1243,1148557009912299708),(1244,2535603292889062655211326757535792),(1249,1013428674085699720),(1250,77380144857966262831538351),(1251,38388007003775639510253630),(1253,277332120402534598015944507438),(1254,16712007831),(1259,1013428677844263047),(1260,633902378470293655521213210786),(1262,1135026966690889852),(1264,1148518521434792086),(1266,1026920231379976292),(1268,3416405),(1270,9335137996365948010692),(1271,262470492037476332793191841836),(1272,1044959371652948137),(1273,3514721),(1274,11843246595068828188704),(1275,240188780625111996147993804832),(1276,1116980128896811128),(1277,119311306784854),(1278,1031427681043259561),(1280,1720444884831944759),(1282,5637570588),(1283,69290796503428599239371169098795491410),(1284,4103816276144165773997616754870209056508084256),(1285,3579060210201847570461),(1287,100061195714612),(1288,136347495596084),(1293,117661972242521),(1298,1135032458745126981),(1301,1144046262788087982),(1302,1116972980930379896),(1303,9445872508950931939516),(1307,29319661241973535297241117),(1308,1071984267952054441),(1310,1148522920622260386),(1311,3514709),(1316,17181909233),(1317,106390084249006641569767455),(1318,116010759012502),(1319,9335052421375286984858),(1320,77380587521269540660576461),(1321,1044935730676441223),(1322,1148557008301629628),(1324,711649014467035166),(1330,118209782366374),(1333,118757994422408),(1334,1135023662652203097),(1336,20771641892934876946358760133938937916),(1337,954863183070961718),(1339,1531279404549447762),(1345,38388006855146405641027613),(1347,38388006855147505152417814),(1349,1843368),(1350,3449161),(1351,257520848090868998546137546760),(1353,99136086640987944151187464),(1355,34155881083315910609518624),(1356,16644489257),(1357,1139514621721690274),(1363,103367843486943064869191750),(1364,14093884496545103724606),(1365,1139531116677685405),(1366,9335097462319832735908),(1368,12138480066441876488260),(1370,1026920778719633462),(1371,1126024165750956215),(1382,103366625961301253502320695),(1383,8855464076159572877366),(1387,9445818464106941382829),(1389,1148555905367113890),(1390,14020088513050675388461),(1391,8191327264456335212694),(1393,12544240884268300673106),(1394,3121493),(1397,1026920776303419446),(1398,1026937271394050132),(1400,103366375415972),(1407,8855464092651978825812),(1413,98966516506685),(1414,99136086627472197265522758),(1417,1157562001888608368),(1418,287231408812343685460319797277),(1419,4612231018860264562773),(1420,250093207781369743351489265696),(1422,111225861386504544165945392),(1427,1819524075560099884),(1429,63777589254200074196631684),(1430,6715317457704702353462),(1437,139649252048951),(1438,138553766912117),(1439,138549740404789),(1440,292183169117072673797705031702),(1441,1657386792662138897),(1443,1008906933992865888),(1445,16712007895),(1448,16712007893),(1450,14093884498192559169598),(1451,77380144799411771899838671),(1452,138550679928885),(1456,16711983320),(1458,77380661434328480908484770),(1465,138552693170293),(1468,99136086640982995006267400),(1470,100617260548231),(1472,62870636594538024132477063),(1473,1720444884831887391),(1476,125356406153333),(1479,990910679573217413),(1480,100617462079638),(1486,38388006850629059836379167),(1487,11806488197315359408159),(1491,1026919679208005684),(1493,1148550408412930184),(1495,1148550408144494758),(1497,4686035993059863969821),(1498,824257697989820468),(1502,1720444882952609847),(1503,103366241173637),(1508,1139540462862303411),(1510,102762974748767778006278212),(1511,1080994217999442092),(1512,2576153251072795879985242326941728),(1513,77078171589914098054824056),(1521,14020097521898996146236),(1522,1711436585663029340),(1528,1139542110049312935),(1540,8264708851355110244382),(1542,855784545655709831),(1545,860288145685758111),(1550,123157449801756),(1551,9445881514501724684486),(1552,16711876777),(1556,15385039471619571621970),(1557,16711868585),(1558,2454463750954141672455091759284256),(1560,9297978721614351212598),(1561,972895731106103431),(1563,247751485518824757307973573270849391861814),(1575,1144046262788169902),(1576,138550679928953),(1578,13134644787616005505101),(1583,6653437518338680291284817728274438),(1590,17181909207),(1592,12986944728738331623441),(1593,12987052816779059044381),(1595,100067705274396),(1598,140204444491992),(1601,100617462005910),(1604,16980582625),(1608,7969817696441608618119),(1616,1153061709118578910),(1624,14020097521899197399069)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749243 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x102c14583310f55 0x23f4006896108ae 0xfcc0698009024e 0xd7c4ba830f12aa) (w 0xcc60938b3f1126 0x344b083930695 0x13644ba84570816 0x49c47e800912aa)) (q (w 0x34c187835f0662 0x115c0104127967e 0xc3c4aa812712da 0x15e445e89608663) (w 0x29c19e8b588697 0x15e44b0854b03f6 0x255451b88530aea 0xd2c18785f70e02))) (q (q (w 0xfcc19880d3024e 0x214a19ec30f12aa 0xc3c4aa80a7086a 0xcc0fb435f8cd2) (w 0x25d42ce806504d2 0x2d62019c0d3024e 0xd7c01987b703a6 0x2c4c4ba812703ce)) (q (w 0xa92019c0d3067a 0x49c0698433115a 0x21cc3a483ea86bf 0x23f41af80c901c2) (w 0x115c58980330542 0xcf4069830f12aa 0x34c08681268067 0x5fc019c33d0066)))) (q (q (q (w 0x16a086c30f12aa 0x152c0fd87b706c2 0x1c044b080a70056 0xd2c2bc883110e6) (w 0x25d4010818102f2 0x34c093845712da 0x2d6219ec30f12aa 0x20c40f3812703aa)) (q (w 0x255406981270302 0x434429833d061e 0x15d419840338066 0x7ec14340338066) (w 0x15e44b0810d8a96 0x421089750aea 0x49c019800912da 0xb9c1b8433181a6))) (q (q (w 0x25f426c867104ea 0x49c0048331091a 0xc3c4aa80d30066 0x1364338837085cf) (w 0x25f417388fd0602 0x49c0048331091a 0xc3c4aa80d30066 0x39c06e87b68067)) (q (w 0x2a45be87b681a7 0xcc4a380e90172 0x49e13a80bd126e 0x9d405c80a90891) (w 0x49e0938c5085cf 0x2c62187c66b04c1 0x25d44b08a2507e6 0x16742cd8a6d094a))))) (q (q (q (q (w 0x251c1658b4b12aa 0x214c05e89370066 0xc8c6284331816a 0xc8e0b6833112f2) (w 0x42c23a812712f1 0x6cc05c80d30646 0x24dc01989470152 0xa9c47e40d3817a)) (q (w 0x42c18880430367 0x25e423a80d31196 0x24dc0198947024e 0x3a40d94127817a) (w 0x24dc0198947024e 0x49e06988cb017a 0x1b6c38081230d55 0xb9c4c2845102b2))) (q (q (w 0x11d415388fd01d2 0x22b44bc82cb18da 0x2f449b8033128e 0x21dc09380d31196) (w 0x13640e040d381a6 0xe2c02c88d48247 0x77c0048a8b11b2 0xb940ed83d4824f)) (q (w 0x2174070831d13c2 0x27cc46b845d0516 0x183446a87dd03da 0x16cc2bd83f300b2) (w 0xa9c467825711b2 0x77c54581270e02 0x1662fb80090d42 0x164093c2b111c5)))) (q (q (q (w 0x16f4256833880b3 0x6ce1488a8a82b3 0x1a240bb8ae50575 0x138442d417791b6) (w 0x1d2c21141db82f2 0xc4618381da8523 0x22cc02c858d11b5 0x1a0c2c888e11842)) (q (w 0x5fc17181ac8647 0xb9405987e8835b 0x208442e883d00b6 0x241c0c0817902fe) (w 0x22ec1b085db0db2 0x163445e802b0a96 0x11ec46a84a308aa 0x23841f980090646))) (q (q (w 0x161c46d823b11b2 0x66c470805904ae 0x203a02cc2a7119e 0x504107818505d2) (w 0x233c1b3885d01c2 0x85c193831100ae 0x1154344867109b2 0x236400484a30cc2)) (q (w 0x235c23d88d50476 0x58202bc32308ea 0x16e47388cf02aa 0x264c21183791599) (w 0x147c3d587a913d2 0x28c32a41418816 0x1242b740a3814a 0x5ac0c489a100fe)))))) (q (q (q (q (q (w 0x217406f80a302ca 0x1b4402d82890906 0x22ec0fd83b90db2 0x15e446d802b0a96) (w 0x433d86ef11c2 0x239c02c88b31222 0x2354251840b00ae 0x237423a847b11ae)) (q (w 0x2411d88d90d42 0xb22000c32308aa 0x90a004c161088e 0x3c414a83650342) (w 0x208405780c10fd2 0x16cc3a18b0b0076 0x235446888dd1112 0xf242c188d90026))) (q (q (w 0x2b743f987d90fd6 0x19ac0a487ed1332 0x1a2400088e30cae 0xee27c864e8057) (w 0x2d52024c001024d 0x15e26c819705f2 0x1d041f6817705fd 0x128c17c86c90bb6)) (q (w 0x7b407488d5053a 0x264c4d7805711ae 0x195c34486790fd6 0x12445981d50cd6) (w 0x4471846911ce 0x8540ff82c480af 0x2354473887d0b26 0xaf407484bd03da)))) (q (q (q (w 0x124459800111c6 0x114c1ef83fc80b3 0x236c58683650416 0x16447080fd07e6) (w 0x98432887f50ee6 0x235425e829d149a 0x239415e81ed01d2 0x239c335846900ae)) (q (w 0x22cc0ea800111c6 0x173c3f440578092 0x103c30e806d06e6 0x7541ae887d01d2) (w 0x236401a80491166 0xac42e403580ae 0x3f44e388db09da 0x25417c846111c2))) (q (q (w 0x22cc0ea887d053a 0x239446b80570092 0x44718035057a 0xd4025840111ce) (w 0x6fc5d3402b8002 0xa8c00088e3176a 0x22cc43e802b0aea 0xb145d340358092)) (q (w 0xd425e81ff027a 0x124459802b0aea 0xae00088e310fa 0xd62c781b90545) (w 0x6dc10d8a530fd1 0x2222024c87d0546 0x26642a8863b1306 0x19e42d987ed131e))))) (q (q (q (q (w 0x19b4012846111ca 0x447188d7057a 0x82c36e84528097 0x1fa4025837300af) (w 0x238401581a7036e 0xd45c488db027a 0x12e00088e310fa 0x236435f8495152d)) (q (w 0x1b7c0ba84730e0a 0x884040882115be 0x18c0f78263043a 0xd942b083730fd2) (w 0x19340f688d500ae 0x447089e110ba 0x12c024803511b6 0xa6c328827b175e))) (q (q (w 0x20b40ea829d149a 0x7ba024c02b10fa 0x1d0c410806504ba 0x239433c87f30fb2) (w 0x235c15e866d08c2 0x236c5c4804b0092 0x4471813d006a 0x293414e887d105a)) (q (w 0x238413c827b0ca2 0x754015829b175e 0x163c01a80ea8093 0x11843f788e4806b) (w 0x3a446b82bd0cda 0x238412582631042 0x236c0ea8bab03de 0xac02480351712)))) (q (q (q (w 0xd600088e310fa 0x12401a80631769 0xd40db8bb4806b 0xb0437340358092) (w 0x9e4106880b0be2 0x28f4421864d0ca2 0x754015887d006a 0x41ab402b8092)) (q (w 0x2b6c55b402b8056 0x1a4c3824035841a 0x12e1f385268093 0x1a8a02bc18118e1) (w 0x166253851f073e 0x4471802b0605 0xae2ea815e8003 0x1a441398309056d))) (q (q (w 0x1b637c8a5080b7 0xfa03fc50b17a5 0x30ca040c3a30156 0x2a401f409581ce) (w 0x251c01989368147 0x2be2f18162814b 0xfa060c4e117a1 0x211206fc0f701de)) (q (w 0x13a075c8470026 0xdda027c9410026 0x152c2ca82af085e 0x11f447840ef96c2) (w 0x23b41b184a301e3 0x11ec0008b6108aa 0x69c5b088fd05ba 0x3be07781bd0002))))))) (q (q (q (q (q (q (w 0x2d84077847b0471 0x184400e88f081df 0x3f62c6854b0df6 0x2d8420184750471) (w 0x4f654588f0824f 0x3ba078c0f116c1 0x163414340ef9856 0x3bc15588b482bf)) (q (w 0x4842ab41618002 0x11540b380fd10f6 0x3c400e85db16c2 0x23f4330858d0a96) (w 0x3f645e840b024e 0x5cc2d88a070fa9 0x95c1f985871372 0x2d8422a80fd11f2))) (q (q (w 0x152c078801d0bb6 0x198407788b50b1a 0x23b4205812711fa 0x2d8423d82f711de) (w 0x241c0bf8c7681fb 0x95c22a83f30b0e 0x1a2447f80af11f2 0x58407788b501fa)) (q (w 0x3c42a5801d0bb6 0x16345b0812711fa 0x128c23d88ec815f 0x49c47e8b61015e) (w 0x46400040af81e2 0x292078c00d01df 0x3f63418b5108ea 0x185418682c50461)))) (q (q (q (w 0x152c2c68251027e 0x2460aa80908243 0xb240488009080d 0x16342a581d51336) (w 0x486090899a8013 0x2552078c0f1015d 0x48400441278596 0x2605780f10e82)) (q (w 0x19444f884470121 0x180c36c8297015f 0x165433f868303aa 0xa5c057829c81e3) (w 0x2be2ca868303aa 0x84c1db803100c1 0x40408180e503ea 0x12f4151835d01c2))) (q (q (w 0x313c1f189f10ca2 0x3c412383fd1456 0x165434181d5013e 0x2241db4061815e) (w 0x40c22481f50062 0xa8c1ae80e10202 0xf441ee81d5013e 0x2bc026844706ea)) (q (w 0xa8a018c5950d06 0xc448483d7036e 0x268c160804d0c92 0x18451c856d07da) (w 0xc62ca809f03aa 0x1862d98579079d 0x11d4476802111dd 0x22622a88f516a2))))) (q (q (q (q (w 0x2447985950af2 0xc6610803111f2 0xd9426784090895 0x128c06581a300c2) (w 0x32e2518060815f 0x102c251845700c1 0x23cc005803301e3 0x23e4018813d0012)) (q (w 0x40e0188a8a8203 0x230417d8305087d 0x253c3b589af131a 0x113c2678365161a) (w 0x200442f80e3089a 0x18dc31e8641081a 0x4861f986650006 0x45e07380b3022d))) (q (q (w 0x2c341b281dd089e 0x73c41f8ab107e6 0x486332857b0242 0x208c0c681170215) (w 0x2ac4549814b00a6 0x102420d81cf107e 0x23f410488ff0242 0x40c4788a73015e)) (q (w 0x404477847515d6 0x22d42bd84210cca 0x2447988f90062 0x22d41558a0e815f) (w 0x18ba057c0af0062 0x1e2c51f87c1100e 0x2c42341018566 0x2e40514103908a)))) (q (q (q (w 0x2bc07782750482 0x118c08e40318062 0x200c15a819c8147 0x384205852e815f) (w 0x11540648b51040e 0x30ac152893b0d06 0x191c09388950b22 0x231445f819b12ae)) (q (w 0x273208bc03111e2 0x45a380310b22 0x24b208bc8f1022e 0xc208ec6610cbe) (w 0x28a08bc1170f22 0x317a090c40b09b2 0x134c02a87710eca 0x28c146878b09ba))) (q (q (w 0x160432f81590846 0x128c0908689069a 0x28e5a588ee80ab 0x13640c2413d8816) (w 0xf9c4d780a30ce2 0x4f421180550f0a 0x16442fb86890352 0x197c47a80030062)) (q (w 0x45c2518a730b02 0x2447988ed069a 0xc202ac03102ce 0xc9a02ac05512ce) (w 0x23bc044812106fa 0x23b42518b4b0d06 0xc42c8816716a2 0x22d400488f3022e)))))) (q (q (q (q (q (w 0xc42c8852500aa 0x226524803080ab 0x21ec0e082330d4d 0x28fc4d7880716aa) (w 0xce457185bf0f0a 0x19c4090840b07ce 0x128c344865f09b2 0x16445a540a388c6)) (q (w 0x2c452541218062 0xbe4451886703b6 0x1a2414d829701c2 0x3ba058c4630946) (w 0x15432882750122 0x75408c83248123 0x15412080550242 0xc404486ef0162))) (q (q (w 0x484048811700aa 0x2460048121127a 0xc40488967040d 0x4844a3409180aa) (w 0xc404486f50122 0x1bd42c880fc8123 0x81a058c0310112 0x1ff448f84a316a2)) (q (w 0xc42c880550656 0x117405882dd0cc6 0x3be08c81170122 0x28c16b89e51095) (w 0x259c12082070cc2 0x24426c85f70012 0x9d40588689022e 0x402a868308aa)))) (q (q (q (w 0x246018859101de 0x904051c0a90f71 0x46400082750172 0xda443a80e1054a) (w 0x102c57189e90f56 0x48410389490702 0xa3c04f805512ce 0x2440048963022e)) (q (w 0x2604480310dde 0x32c018c10d12c5 0x2c019842112ee 0x6ec05140558816) (w 0x9a4032805d03ee 0x27a43d5881d1066 0x15409b896315c6 0x115420584210702))) (q (q (w 0xc202ac5951292 0x255c37d89770af2 0x25bc33f819f00aa 0x25242ca800b0842) (w 0x15615080008063 0x22018c0090062 0x226000805d8542 0x2cec2ca80310d05)) (q (w 0x30ac59d40318012 0x2332018c0310012 0xa9c018893902b6 0x7ec0af40318012) (w 0x213a048c5950a96 0x46c09a40a3816a 0x1d4c21e8727019a 0x1a9c26b84d106fa))))) (q (q (q (q (w 0xb8c3118529069e 0x264c3d680a302fe 0x28fc15a872d100e 0x2574571878f0f0a) (w 0x8402e80010122 0x244437789650906 0x115c20586610946 0x19d414480030842)) (q (w 0x24ca051c6a10012 0x28c0cd80b196a2 0x143c07640a38b2a 0x11540d68a048197) (w 0x16541ca892b1842 0x136416b8a04819b 0x33405180310d12 0xdac22a892d023a))) (q (q (w 0x1741ca892b1842 0x435083530b2a 0x3362ca8b5100ba 0x153c1bd83510691) (w 0x15e421f862d154e 0x205c5008bbd131a 0x2a34496854703b2 0x744c78993135e)) (q (w 0x1eac3d487ad1176 0x149c2ed85df0bba 0x24bc14480030256 0x1364004830107e6) (w 0x40c05a8054803b 0x11541b5801d02fe 0x30ac05880311256 0x1fe43bf8c891842)))) (q (q (q (w 0x24066815b126e 0x654137401d8b2a 0x2c62bc85b30962 0x3072066c66102b9) (w 0xb8c60e40ed8962 0x4dc4a580ed019a 0x1740008c2108aa 0x102c0cd80310d12)) (q (w 0x108416189511276 0xbc400e40ed803a 0x24402a40ef929a 0x108400480ef1296) (w 0x17dc350893b003a 0x3b6161880501da 0x49c00582c31275 0x2ba076c01d01da))) (q (q (w 0x27d419940af8cc2 0x2d417e884b02fe 0x17fc0a084d70432 0x4cc01085b30c02) (w 0x2440578be50d4e 0x1bc018819b0146 0x1a8421082890006 0x7425180090cc2)) (q (w 0x308422a805d0002 0x1841d8402181da 0xc40cd80a30122 0x11542108009042e) (w 0x7420584a30d42 0x174000802105c6 0x211a010c0ed1842 0x24449e81ad016a)))))))) (q (q (q (q (q (q (q (w 0x1a8422a84211286 0x79c0eb82be8063 0x2461fa842c80bb 0xd3402e88290302) (w 0x2240188137127a 0x108433084a30042 0x308422a80ed003a 0x55c05483368043)) (q (w 0x129405a81028063 0x5fc216405d8842 0x17405a81030113 0xc449e8665069a) (w 0x2c4a183f30842 0x8405287f900aa 0x16540048c2108aa 0x30ac076801d0842))) (q (q (w 0x2a4c01e833a803b 0x43c073803e8043 0xc406e810e8063 0xf625187108063) (w 0x9a02ac17f1629 0x8da004c009003a 0x18200ec019002a 0x16cc33282bb01e6)) (q (w 0x1762ee812a804f 0x9e1a68579004d 0x132c00e40a38946 0x9645cf40af8976) (w 0x115c251842281db 0x2efc00040ef8816 0x3f61ef815281e7 0x1b2061c0c30001)))) (q (q (q (w 0x2714370406d87fe 0x135c02541038bd6 0x2d605a80008097 0x2772086c9850001) (w 0x208bc3bd05c6 0x2f40004119836a 0x2a60548000817b 0x205cc0b90001)) (q (w 0x9d4000411b8376 0x48613f82f4823b 0x209ac1bd0001 0xbbc0004137850a) (w 0x4fe5788000827b 0x20a0c76f0001 0x2d94000414b9536 0x5565c8800082a7))) (q (q (w 0x206bc0d70001 0x264000415797e2 0x56664180008133 0x20adc9fd0001) (w 0x9fc15c406980d2 0x57e13f81ae82bb 0x206ac0d50001 0xc5c0004145828a)) (q (w 0x36006800082c3 0x2069c0d30001 0x2449a400185ce 0x1b9c02486e482c7) (w 0x12241d5880c8093 0x1e540ae86be82cb 0x1dc14e864d1386 0x22141ae81d5097a))))) (q (q (q (q (w 0x24d423c82a111f6 0x4c424d849f12a6 0xe43874131892a 0xa0c47d81b106ba) (w 0x1cdc3a281150542 0x9c419987570eb2 0xe2421f8b270d22 0x199c48e89690ed2)) (q (w 0x4c42db83a505b6 0x25ec2d989790b62 0x45604f82928073 0x1b7a098c65908d9) (w 0xca0b3c6990a0a 0x3ac42840338016 0x150c063854481d7 0x5ae0048944818f))) (q (q (w 0x16413b41738652 0x61632b86a282ef 0x65634986db13b1 0x293a0cbc3f30255) (w 0xca092c419024a 0xfcc09d419b842e 0x28ba09dc4a502fe 0x13cc406419d8982)) (q (w 0x32241548096833f 0x152440641a1817a 0x8fa0d1c4bf04ce 0xa840d041a98316) (w 0x1af41d981c68343 0xfc20d7c4bf04da 0x1bb410f85d102fa 0x10cc0d0417d897e)))) (q (q (q (w 0x5740d741b58082 0x2a2c1df80750f2a 0x2f405d80ab145a 0x63c0d181b511f6) (w 0x6a437c823f0e4a 0x10cc04b804108aa 0x177401c806a80eb 0xe6c306897b0bbe)) (q (w 0x3fc0fe87fb0822 0xfdc4b4891d12be 0x1f643ac872904b2 0xb6c4b9827d0eba) (w 0xbe405e80b710a2 0x2ec0558a2d077e 0xe40be81468073 0x21c40b68191105e))) (q (q (w 0x1dc59582530216 0x2ac516888500ea 0x115402088fb0176 0x2a2c4548433012e) (w 0xa8450840398082 0x1af201cc00b0072 0x14d2035c6bb179e 0x4c203acbe31362)) (q (w 0x56c00f407788c2 0x51e61888ec81ff 0x58a0adcb2d11d9 0x25220bdc00902f6) (w 0x15ba005c9390016 0x6120bec56d09ee 0x196c31986370e12 0x23b400988ee830b)))))) (q (q (q (q (q (w 0x19dc0b541a391e2 0x6a6323801e82d7 0x25120d7c3f70f45 0x7dc00f41b58652) (w 0x4d609a801e8377 0x2420aac0e902a9 0x2463328463069a 0x37606e80e71459)) (q (w 0x7a077c0ef0065 0x474120405f80be 0x6fe0f9801e837b 0x65e4bd819712e5) (w 0x219c432801310e1 0x71e05c8a2c8383 0x281400980b90fc5 0x3940748c7d038e))) (q (q (w 0x35454541c781b6 0x11e40e340d5863a 0x2d4004817101d6 0x71c05c8a58838f) (w 0x35408e824101b6 0x5fc00d40d581d2 0x5e441a41c78fce 0x5c442441d982fe)) (q (w 0xa240a081d91812 0x35605a80d50d86 0x2a400d817114b1 0x5c40e041d98172) (w 0x11e423e847301d6 0x7640728c908383 0x7060b6811d0382 0x704070811d16f9)))) (q (q (q (w 0x28b4009832483b3 0x2e4054809908e6 0x70e070810b0386 0x1e4419280131019) (w 0xfc1c88115072e 0x2a40848099071a 0x70c04f82890172 0x2d40b681c103b2)) (q (w 0x1f9c0bc8a588383 0x38407280db0172 0x2df40e341c38382 0x70408e80b50152) (w 0x6720e0c0b90386 0x1a4c067419d8df2 0x23bc0118238819f 0x71e2cc89ec8387))) (q (q (w 0xa4a0ecc09f067d 0x76e04f846f0542 0x1f8c01180731019 0xe5c1c8803f03b6) (w 0x2f43db809f071a 0x7c0e3879e80e7 0xd1401f85890afa 0x1bd463641c783b2)) (q (w 0xab4406803f03b7 0x1edc1cb80730252 0x77604f8391071a 0xe5c03981db0251) (w 0x1edc04f8391071a 0xf4c0b241db807e 0xe6230803882cb 0xca03bc66d00ed))))) (q (q (q (q (w 0x118c14f41e783d6 0x48e338812283d7 0x12a018c09f0061 0x118c0e7404b88ba) (w 0x7b62d189ca839f 0x3b20f9c0090091 0x167400f40ed82ea 0x7de131801e82eb)) (q (w 0x7a0fdc265003d 0x46400f41b7836e 0x7fe2cc801e8233 0x7a105c58f003d) (w 0x9a400f420f8b26 0x85612f801e8427 0x7a032c065003d 0x46c00f406380c6))) (q (q (w 0x7360e6801e8237 0x7a0e8c1d1003d 0x75400f41d783ae 0x6e60dc801e83ab) (w 0x7a0e9c1d3003d 0x7bc00f41f183e2 0x7e0fa801e83df 0x4520e2c1df0389)) (q (w 0x4a408ac4730552 0x27c1c68391072e 0x1edc0ed8a2d00e6 0x7260ed81c883bf) (w 0x3a40b0851508a5 0x7741a281c90fca 0xe5c09483430682 0x27c1c680730722)))) (q (q (q (w 0x6a0b0c1df0f6e 0x4a405a823518e6 0x27c1c68391072e 0xc3c3fa89f303ba) (w 0x1edc0e380730f4e 0x17ec0b080d70f72 0x4a40ee803f03be 0x27c1c68391072e)) (q (w 0x76c51680730f6e 0x1ce09a855a8037 0x1f8a06bc1750cfd 0x4a6336866f0526) (w 0x45a0b0c2ad0179 0xe5c1c68391016a 0x45e00d86a1013e 0x29c2039c1ff00e5))) (q (q (w 0x2c5c1a6857d0c6e 0x195c3f38465022e 0x1e7c00d81610f4e 0xfc0ec834500e6) (w 0x11cc0948722822f 0x5843d38117009e 0x27c1c88397071a 0x7641a280730f3e)) (q (w 0x454027403f807e 0x1e9c01f84a30fce 0xe5c1c6801b02c2 0xab4158809f0722) (w 0xfe0048a2c8037 0xb8c037401b8036 0x18c1e3801a809f 0xc7c2f881f280df))))))) (q (q (q (q (q (q (w 0x7ec10a820c80e7 0x45e27c819e822b 0x522094c5b1035d 0x39400d41499436) (w 0xd6a0baca6b0216 0xa7414d82f90ca2 0x264c0ea826b0192 0x17c00d419f935e)) (q (w 0x726053801a838f 0x7660e980f70539 0x7220edc0650215 0x1f6c074810b0086) (w 0x2ab40dc83348087 0x36c00d41c98ba2 0x75453241dd81ca 0x7ce004895283bf))) (q (q (w 0x119c0f941f582c2 0x4520f9c1f51256 0x7d6532801f04f2 0x1ba0fdc0bb02e9) (w 0x28400f406f83aa 0x832050c29d0536 0x28f413c829d039a 0x74c0ac41ff9206)) (q (w 0xac415488f101ca 0x254c05c80a90036 0x83c00f40e58012 0x241e6421783aa) (w 0x86e0ea829a8433 0x83c2f181d507d9 0x18c054801a843b 0x82c3d8422180be)))) (q (q (q (w 0x392119c1d50463 0x2840df40e58432 0x52c1d581028143 0x1a4c2e580cf0d72) (w 0x40e08c81f0819f 0x3c00a80190035 0x6626084b7001f 0xfc20f8c4f916ad)) (q (w 0x2b5c06c42198032 0x3a06cc5e30752 0x56c61b423587f6 0x23c453988ed11f2) (w 0x174c0dc8558846f 0x17c031801a8473 0x4fa11fc27b0477 0x3dc0ac42418232))) (q (q (w 0x4f412040f783a6 0x4f407f806a827b 0x94477406b82a6 0x30b44a140ff91da) (w 0x21920a9c0250946 0x54c4998929114e 0xc7407a80928483 0x1a4c03540938a1e)) (q (w 0x3a4086406b813e 0x90e15488ec821b 0x5d603280b302e9 0x52a0f9c46503e5) (w 0x37c14b80f3039a 0x47409e8903017e 0x27c4ba88f901bf 0x20fc258813281e7))))) (q (q (q (q (w 0xaa40d141338ace 0x1ae376806a8347 0x21c11583ad0809 0x3fa0e6c071011e) (w 0x1bc050422b8616 0x152c04e81d501d2 0x3a456f406f8416 0x2184538409d88e6)) (q (w 0x2ad44788aeb028e 0x85a123c6a10cb6 0x36c18a823b022a 0x7544d183ed052e) (w 0x3a128c5e3041e 0x192406c813907fe 0xa437984fb1942 0x8dc31b81ce84a7))) (q (q (w 0x82c47980b5107e 0x27c06f830b11e2 0x4d41484257855a 0x1eac47989e90a96) (w 0x5fc31b8529039e 0x2d441f815b046e 0x23c418583f304ae 0x196c04f80d301be)) (q (w 0x37e15680f303e6 0x23cc0a38185162d 0x1a844788acf15d6 0x51e08e81de81e7) (w 0x82c09ac13506ed 0x51c07981858a96 0x37e06f81f3055a 0x1bac0678167001d)))) (q (q (q (w 0x152c09a40cf8732 0x2d42b340f3841e 0x7cc0a380f3048e 0x27c2f180cf01a6) (w 0x37e15482ad01be 0x75409e80bf052d 0xcc1944135823a 0x18dc030416781be)) (q (w 0x940a98943127a 0x196c00681c11156 0xaa411541538946 0x7cc156816702a6) (w 0x26920a9c0c501be 0x8740a080c91682 0x19b4012840b156a 0xab425180f30652))) (q (q (w 0x3fe55a80fe81e7 0x54c06f81f301e5 0x31606282a902ce 0x13ec37680fb0431) (w 0xab406280d301bf 0xab40c240f3813e 0x200c05a813281f7 0x2bac56788f30e2a)) (q (w 0x119c06f81471156 0x27c06282ad01f6 0x4c19482a901e6 0x94c19440df818a) (w 0x4c04f80df041e 0x13ec04e40c5818a 0x11402680a0813b 0x152c10587b102fa)))))) (q (q (q (q (q (w 0x454102404583aa 0x140c34d87ff183e 0x1bcc014820f0bc6 0x90c1568146809b) (w 0x4d412140df818a 0x902079c0c5055a 0xa6c57f831d01aa 0x4740ea800d052e)) (q (w 0x19b44c0892b055a 0x24dc5b980df1252 0x31412180c501e6 0x7dc03281ee81ab) (w 0x1fcc3ec8743104e 0x51c494866d0292 0x24dc4968a3d0232 0x1ac0ea800d052e))) (q (q (w 0x24cc156809f023a 0xc2035c0d5018a 0x90a06ac4730172 0x40a035c0c500d6) (w 0xa5c18a8a3d022a 0x90c107811d03aa 0x31404f82ad00d6 0x24e382809280d7)) (q (w 0x1da2035c2b100d5 0x31626a81eb07f2 0x94a06fc16100d5 0x6a079c09f041e) (w 0x75414e40fb8176 0x74c0d584528207 0xf1c11d411586de 0x46610781d503ea)))) (q (q (q (w 0xa6413d80b30035 0x84c10b413383b2 0x23ec10488fe826b 0x69c0c681cc8293) (w 0x92c12c82e1105e 0x2a3c4fb87ab00a6 0x118c28d84df07f2 0x54e0bc834d07e6)) (q (w 0x29c097838f0809 0x1940a1808f010e 0x964417818d00e2 0x2c32038c2030496) (w 0x2a3453b81b10042 0x1d643ad89e905c2 0xfcc23181530666 0x2822010c179069a))) (q (q (w 0xfcc23187ab0faa 0x8414082e0810f 0x5e4038808708c6 0x257c17c831d10e2) (w 0xbcc1d38103136e 0x146c34980e903fe 0x8604f84a1092a 0x26da038c00912f5)) (q (w 0x840ff897305e6 0x12540a4807101d2 0x8604f8433020a 0x128c010800912f1) (w 0x1c60ea89e08043 0x132202ec4dd00b9 0x141c4068211022a 0x4cc18c83130402))))) (q (q (q (q (w 0x1740fc40879556 0x27c074808680bb 0xc1c02e812a810f 0x20c0bc82d9059e) (w 0x1c0c043887109c2 0x125c28d83f30012 0x118c21981050942 0x1c14480210d86)) (q (w 0x17600489728043 0x2447d40218042 0x7a2010c0210542 0x462041c0210352) (w 0x840418087813e 0x20e04381e88043 0x724106869d0039 0x152c09c823902a2))) (q (q (w 0x12544bd81e9013e 0x20c01081fd0aea 0x3d4056831a810f 0xa8455588fb101a) (w 0x118c0cb84e110e2 0x23e28d86c30e06 0x2aac056831b1019 0xc1c47d887101ea)) (q (w 0x176c1fe808f0602 0x7442b7856d06da 0x21c3618703029a 0x152c2ba851b092a) (w 0x27c041802103fa 0x4e4092801c810f 0x724106870300fe 0x27c2a58239029a)))) (q (q (q (w 0x20bc03283ae803b 0x6041b6823d0492 0x21c2b7856d02da 0x7f42a5801d03a2) (w 0x842ba851b092a 0x24d200ec0090106 0x2400e8021816e 0x1fe21989fa803b)) (q (w 0xfe0558095007d 0x1fe03f8415171e 0x24d2043c39d03d1 0x105401f407f80fe) (w 0x2144252807e807f 0x76004801d092a 0x12ac49a80b710a1 0x2400e89790946))) (q (q (w 0x143c039401d8556 0x14fc1ff811680e7 0x10a03fc6f9018e 0x11cc0c781e901d2) (w 0x7400489530087 0x2b63ca815c811f 0x1b401b81f1001d 0xa640f4406d8df2)) (q (w 0x7a2063c5cb0e0e 0x2b406380f581d2 0x1be427e8117033a 0x2b6361847300da) (w 0x11cc20a80950101 0x31e0c881da8103 0x69c11d83b703dd 0x18e4141829d078e))))))))) (q (q (q (q (q (q (q (q (w 0x1d644d7874503aa 0x31c41780ed0eae 0x3d415088fb00ce 0xb6c04089350cd2) (w 0x133c4b986c308e6 0x20627e8871060e 0x2b7a043c0871269 0xa8447d806703aa)) (q (w 0x2b404080f508e6 0x254c0478851092a 0xfa040c01d0012 0x12c449a84730176) (w 0x23c428808112f2 0xfe00e800912a6 0x21a040c09f0325 0x13ec04089790962))) (q (q (w 0x23c428803f12f6 0x125400e800912a6 0xfe18380c0803b 0xbaa040c09f0419) (w 0x27c0a54087813e 0x2b604f810e811f 0x103a060c09f1015 0x27c6094103813e)) (q (w 0x45604f8144821f 0x201ac09f0069 0x27c0654001813e 0x46604f81948197) (w 0x362092c09f04a1 0x27c00b40d9813e 0x33e04f80ce802f 0x8ea026c09f0099)))) (q (q (q (w 0x2ec49a409f8156 0xd941b98a970036 0x114c07e85728177 0xa6c52686510176) (w 0x7544af83c7053a 0xa8447d80e900de 0x21440bf8973003a 0x7ba05dc2ab12a6)) (q (w 0x8ec1db83730136 0xf1c14e829b0c3a 0x75408180c7013a 0x2ec23981e901d2) (w 0xaac04180bb00ce 0x42c053823a8137 0x29e05b809a813b 0x257a05dc47313ad))) (q (q (w 0xfc43840fd8462 0x40e334816d0306 0x21c2fa802f0ae5 0x14403e807b015e) (w 0x424108837303ae 0x21c40bc803e805f 0x24d422a897b005e 0x24d4334870308de)) (q (w 0x254c00e809b08de 0x23ec037895e805f 0xbc4bc82a10146 0x254c22a846f126a) (w 0x272017c97b12e6 0x29c49a84630206 0x26c00e897b005e 0xac00a402f92a6))))) (q (q (q (q (w 0x1f40438081015e 0xb4c039850f023e 0xd3407e401586e6 0x544388179085a) (w 0x41c1b981d700a2 0x25cc1f981090422 0x11bc49a845512a6 0x26c23789350cd2)) (q (w 0x7a200ac01d005e 0xae00a802f0126 0x9144af806f03d1 0xb74015887102f2) (w 0x7422a801512f2 0x32a00ac95312e6 0x1024619402b8166 0x1eac4f48211084e))) (q (q (w 0x7433484630a52 0x26a00ec1790136 0xac438801d0042 0xfcc04d802f002a) (w 0x20c07a895312e6 0x10c04d40158556 0x23b200ac009002a 0x2dc23f401d840e)) (q (w 0x1ea4155819e8057 0xfcc26c817f0a4e 0x20640158174805f 0x1ea40b4828b105e) (w 0x146c02084d9033e 0xaac428894507e6 0x25ec12a8973005e 0x251402082a111f6)))) (q (q (q (w 0x282015c51b002a 0x83c0ea829b047e 0xfe05580fa805f 0x15c0318135105d) (w 0x67c01787a9110a 0x23ec4bd84d904aa 0x544a280410542 0xae155802b0a36)) (q (w 0x7a415580e100e1 0x1140fe40438056 0x176c17c804880a3 0xd2024cb4304fa) (w 0x7bc3288885036e 0x17c414b829d04b6 0x176c008824b03aa 0x146c02086930dce))) (q (q (w 0x1416b403587e6 0xd44bc87050cc6 0x124417806509b6 0x1d843d787d900a2) (w 0x1041f9828b0f6a 0x21c415088fb12e6 0x25140bf82db0086 0x1628d802b002a)) (q (w 0x1940db81d503dd 0x5bc5e4403583ee 0x89c1118a2d070e 0xa6c0f7865104f6) (w 0x2fc0fb8035110a 0x1244178065000a 0x1d84505893505b6 0x7543d787d90f6a)))))) (q (q (q (q (q (w 0x1144af81ad12f2 0x5fc1f9828b00a2 0x10c43882a111f6 0x544a280410056) (w 0x42002c9730a36 0x15cc0f785db0496 0xb04060823b036e 0x194413c827b110a)) (q (w 0x75426d8297053a 0x1041f9802b00a2 0x23ec0bf89730a36 0x251402188710542) (w 0x7ba008c005002a 0xf84032808b044a 0x5bc0b2824b105e 0x2fc08c89f704fa))) (q (q (w 0x25e4002801105f2 0x754022895f035a 0xa2c49a87b50ec2 0xac4b983f31416) (w 0xb6c0bf851b0082 0x21c415088fb09b6 0x49400a89450086 0xaac15088fb0056)) (q (w 0x214405b8096800b 0x82008c015000a 0x25e4022895f01e2 0x251401581e90022) (w 0x25cc0028851002a 0x49401540058556 0x1615581e9000a 0x11e40c5809f03f5)))) (q (q (q (w 0x2514002815e8023 0x4a410f4021802a 0x1d743ec802100a2 0x254c0f4801512e6) (w 0x75400b4021800a 0x1bb452a802d0242 0x12fc01080ed12f6 0x21c442882db12e6)) (q (w 0x254c0f489350022 0x1144bd4017800a 0xb6c4bc8b9d0043 0x7ec0c8882f04b2) (w 0x5c44a2897308f2 0x144a9801110e2 0xa72015c01503d2 0xfc07c82f903a6))) (q (q (w 0x1d0c3ef876104fa 0x5c4bc802b12be 0x25cc0fd8191105e 0x21440b882db08f2) (w 0x7a449a801110e2 0x24d404f800512a6 0x7ec06d823a8023 0x11e4008818f013a)) (q (w 0x7a40028953126a 0x2a0c010895e8023 0x102c4b981e90162 0x4401982dd08b2) (w 0x6fa00bc015128a 0xaca010c1b90416 0x844af8be315ca 0x8440e9829d021e))))) (q (q (q (q (w 0x544a2803305ba 0x27408481e901c2 0x254c0c781e901c2 0xd941194021800a) (w 0x21c403a82d512be 0x7a44bd82550042 0xcc16e84590816 0x402010c015128a)) (q (w 0x1144af834d0b66 0xcc16e89450066 0x7a40108015128a 0x5c428802100a2) (w 0x25cc0f480150022 0x5e0f4802f0023 0x25ea010c1e90782 0x3844388a87024a))) (q (q (w 0x440f480170192 0x24d422c80330816 0x19c00a89450042 0x16004800512a6) (w 0x35a008c1a10039 0xab400240158df6 0x5e06f88fe800b 0x8d2010c0df12ad)) (q (w 0x70c47e402b87fe 0x2e035800a805b 0x208a017c06b1271 0xd6029806516f2) (w 0x7b201fc0050179 0x148c02581230932 0x195c26c887b00b2 0x26bc3f6899908c2)))) (q (q (q (w 0x1a243fa89f30fd6 0x5e15480168083 0x2a64002803f0309 0x1405a40438012) (w 0x126019816a808b 0x30a025c2a91269 0x140544051800a 0x15e00280b880a7)) (q (w 0x4da02cc0050239 0x14507406f800a 0x1ce0028a1080e3 0x50203ac005027d) (w 0x14047407b800a 0x206002815680fb 0x1a2041c00502b1 0x1408a4069800a))) (q (q (w 0x36002800c810f 0x34a000c0050001 0x1404c408b800a 0x24e00281bc811f) (w 0x70204cc0050235 0x140aa409b800a 0x27e0028220813b 0x3da050c0050279)) (q (w 0x1406740a3800a 0x2a600280d4814f 0x432055c005028d 0x49c4bc4005800a) (w 0xb44088805a815f 0x1034089848680b7 0x2c634784e7093e 0x25a059c3e91639))))))) (q (q (q (q (q (q (w 0x24d2024c0a50092 0x844a9402f805e 0x3600680428043 0xd62021c2b11269) (w 0x12204bcbd10c56 0x2142005c0a50016 0x23ea024c0451766 0x247a05ac66b0ce6)) (q (w 0x341548b3d0ace 0x214432f8cb0816f 0x2de00680b712be 0x2e601f82431269) (w 0xac405180570035 0x2e403980a380a6 0x39c00d40b9836a 0x5fc1a788c6817b))) (q (q (w 0x20fc412824f06fe 0x2f3401e804502b6 0x1fd44f489f315d6 0xc21086790fda) (w 0x2ad400688f30cb6 0x2e40f980b50552 0x20fa001c3cb001a 0xfcc022815b0742)) (q (w 0x17dc15488f1124e 0x7cc05a84210006 0xe00680b90cb6 0x148c3d5863d1851) (w 0x2e0205fc46310b6 0x15c02a801b07ca 0x84c032818900a6 0x154048882e80ab)))) (q (q (q (w 0x5fc252866512e6 0x344af834d08c6 0x2fc27088710276 0x2144252817f069a) (w 0xc0405a8a99008a 0x2e44af866511f6 0xe006800312a6 0x15602b80530035)) (q (w 0x1e5408384190259 0x114422980470406 0x403a801b038a 0x20c029807d00ae) (w 0x11e0068005013a 0x25a03ac0a30005 0x1b0c0458047099e 0x11e00282f901d2))) (q (q (w 0xccc3df81e10451 0x247c3ac86411006 0x1a24171803d019a 0x118c1a68581008e) (w 0x2ac0228851094a 0x199404d800505f2 0x1d44a9800d12be 0xe0da80b90006)) (q (w 0x33201ec0990375 0x24001404785c6 0x1d6154895e8007 0x12ac0274083801a) (w 0xfc025404f90a2 0x13a048c0030066 0x13e00182a900a2 0x13c154819b02c5))))) (q (q (q (q (w 0x20c048865f0006 0xb4049808e809f 0xcc03980330866 0x4c2028c04f0006) (w 0x26c22f86710082 0x26c3d481e68083 0x19c4479892d033e 0x3fa041c00d09b2)) (q (w 0x20a048c00d0866 0xfc048845f0082 0x18c0df4041800e 0x83c14d88850132) (w 0x25cc47d805903aa 0x13c00180510082 0x13e0e98c0c8083 0x1ca020c0090081))) (q (q (w 0xc019808b0046 0xc02080330086 0x108415880728047 0x115c02440438082) (w 0xc15889350816 0x2402080230086 0xb601688fa8047 0x27cc5f181a502ed)) (q (w 0x1fd439d8999135e 0x72c2bb87ed0fd6 0x1c34484d90ce2 0x12a020c5b30cbe) (w 0x260449a40438336 0x61a041c43308ae 0x24649a88fb0136 0x9419085f9030d)))) (q (q (q (w 0x257c49688f30136 0x3402184d90ce2 0x16cc0208090804b 0xfc0218083004a) (w 0x8c00184d900a2 0xa9c00e40038012 0xe00180e4803b 0x21c000803b0031)) (q (w 0x600186f9013a 0x257400181b300e9 0x257a011c00d127a 0x257400181b30146) (w 0x3449e802311e6 0x4c01f892c8047 0x8e00680230006 0x2574011879112bd))) (q (q (w 0x6a011c00d0006 0x15c029800f0176 0x11cc37c8037033a 0x42c3ed81c6804b) (w 0x62c07180530077 0x3455a404188e6 0xfec03c40438156 0x1f437c80190d6e)) (q (w 0x20403781ee8033 0x14cc2e58625013e 0x6403f806d022e 0x1be4012807d042a) (w 0x146239814f12e6 0x3c55485cb06a9 0x26bc03681f1099e 0x98410a87eb0032)))))) (q (q (q (q (q (w 0x217c01b807d060e 0x11cc01f802511da 0xc03386f90552 0x19c028866b0002) (w 0xcbc03840018006 0x3e04582a9107e 0x7b42de842b18a9 0xd1c11784ef09ce)) (q (w 0x26bc3df8333058e 0x20243fe88030ec2 0x1cc258834d016e 0x23ec0b8830705c6) (w 0x2d4007887110a2 0x1a240038023008a 0x19c05580010116 0xc03380410006))) (q (q (w 0xc0338015036a 0x19c15480428003 0x2b2007c0010006 0x18c01e401981ba) (w 0xb1c12584cf0032 0x1ff43b089af0666 0x1cc25880b71012 0x21c447d8171060e)) (q (w 0x104055808b05c6 0x114028885108e6 0x3c2ba800300ce 0x5cc00181b30002) (w 0x2ac15488f88003 0x44a1800300ce 0x23a000c00100ba 0x294050810f009e)))) (q (q (q (w 0x662588046801f 0x10cc019804b0059 0x11400c80ea804b 0x1a2449a840b08b2) (w 0x146c01f80250346 0xc00084330046 0x660018067002a 0x1dc276819f0fd5)) (q (w 0x3c49a88650072 0x10cc01180330116 0xc03380010ce2 0x2194070821a801f) (w 0x19e43f589af1706 0x10cc0098aed1436 0xc03380010ce2 0x8c32f868900b2))) (q (q (w 0x102c0244023801a 0x3c011893508b2 0x5401f80190002 0x24ca007c00300ce) (w 0xc4b98013007e 0x6004800f0002 0x18f41dd808d13dd 0xb7c16884290166)) (q (w 0x263c4f48467065a 0x1f643f589af0fda 0x3e00082610fe6 0x31c02b8a6b0179) (w 0x3c13e88230322 0x1d840588773006a 0x119c3fb87ed0fea 0xc1c0b88aeb04c2))))) (q (q (q (q (w 0x20fc42f88ed124e 0xaa4485810511e6 0x11cc00380010bee 0xc01f80670082) (w 0x192c296400f801a 0x17c0858031012a 0x14c02b80dd0036 0x17dc001847300ce)) (q (w 0x15c06e40158002 0x10fa00cc0530076 0x16c3ec81af0166 0x9f43ac875d0162) (w 0x640c8882f04b2 0x54166807d045a 0x24d4180817103fa 0x257c47d885110e2))) (q (q (w 0x17dc045803f001e 0x11405a80070002 0xc033804108e6 0x133c0544007801a) (w 0xc1c3fe89af130e 0x23cc2b3885f17c6 0xc02080010bee 0x2022007c00d0d42)) (q (w 0x6445f1882f0332 0x21c400c82e302e2 0xaa4180895f10a2 0x11cc0208007001e) (w 0xc0338001008a 0x19c055800d016a 0x1e00481730006 0x10cc28d803f0345)))) (q (q (q (w 0x105a007c003000e 0x5840ea829b00ae 0x1c009800f00b2 0x24d2007c00300ce) (w 0x146c01980af0022 0x3c00384330006 0x12c422c80268023 0x257c49a804501d6)) (q (w 0x1c21980010006 0x3401f8011001e 0xe00b80018012 0x3cc010846300e5) (w 0x152003c00112f6 0x194109801f03ae 0xbb43d5881d105e 0x1c01f8163069a))) (q (q (w 0x11442882e30956 0x178c01080a712f2 0x25ec4af820f01e6 0x1e0068001128a) (w 0x114428817b0111 0x58c3328463069a 0x25cc4af83f3007e 0x3e0068003000e)) (q (w 0x3c01084fb0151 0xc4a2897b000e 0x27e408540078002 0x20bc032818900ae) (w 0x2b8c4f487ab103a 0x120c438895f08fe 0x20c219800b0946 0x58c20588fb0a36)))))))) (q (q (q (q (w 0x40018007007e 0x114428400f801a 0x36406880848023 0x1bcc014802b10e2) (w 0x25ec4af820f009a 0x3c4a988fb0cea 0xc003803f02c6 0x42007c001001a)) (q (w 0x25cc20580610962 0x1c22c84330016 0xfc0b1895f001e 0xe00680010006) (w 0x75414d805703b9 0xe004800300b2 0x7401740079532 0x2e0008003007e))) (q (q (w 0x400182b112f5 0xd940f180cc8003 0x79412683830d1a 0x11442882e30666) (w 0x1eac4cb80c5099e 0x128c38887590eda 0x24744b4806912f2 0x257c2c0834d0136)) (q (w 0x21c4074895308c6 0x251400282f900f6 0xfc001800b00d6 0x4ec4284005801a) (w 0x19940028973008a 0x257c1a6800712a6 0x34005800100d6 0x1ec4384005807e)))) (q (q (w 0x128c4f487ab06d2 0x1994002803301de 0x254c4af834d000e 0xfc005800100d6) (w 0x240018067001a 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h36 h64 h74 h76 h100 h115 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2749243 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3875,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1061 85),Z2052,Z2872⟩,⟨⟨(R Z350 u69 69),Z3986,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u28 Z1299 28),(R u37 Z2278 37),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R u76 Z598 76),Z4081,(R u76 Z598 76),(R u76 Z598 76)⟩,(R u32 Z1560 32),Z2417,(R Z3314 u96 96)⟩,⟨(R u32 Z797 32),(R u36 Z1840 36),(R u36 Z2663 36),Z3670⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3901,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1106 85),Z2117,Z2907⟩,⟨⟨(R u65 Z447 65),Z4008,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u32 (R u28 Z1395 28) 32),Z2340,Z3158⟩,⟨⟨Z648,Z4099,Z648,Z648⟩,(R Z1600 u96 96),Z2457,Z3424⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1910 37),(R u37 (R u21 Z2710 21) 37),Z3742⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3947,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1167 85),Z2196,(R u57 Z2926 57)⟩,⟨⟨(R u74 Z503 74),Z4026,(R u74 Z503 74),(R u74 Z503 74)⟩,(R u85 Z1484 85),Z2369,(R Z3210 u122 122)⟩,⟨⟨(R u74 Z715 74),Z4128,(R u74 Z715 74),(R u74 Z715 74)⟩,(R u101 (R u65 Z1698 65) 101),Z2485,Z3546⟩,⟨Z927,(R u37 Z1961 37),Z2776,Z3780⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3967,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1218,(R u36 Z2231 36),(R u57 Z2952 57)⟩,⟨⟨(R u76 Z544 76),Z4046,(R u76 Z544 76),(R u76 Z544 76)⟩,(R u32 Z1515 32),Z2392,(R Z3259 u123 123)⟩,⟨⟨Z771,Z4146,Z771,Z771⟩,(R Z1761 u100 100),(R u115 Z2626 115),Z3619⟩,⟨(R u28 Z1000 28),(R u101 Z1999 101),(R Z2829 u51 51),Z3833⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3879,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1066 85),Z2064,(R Z2883 u64 64)⟩,⟨⟨Z401,Z3992,Z401,Z401⟩,Z1341,(R u101 Z2304 101),(R u57 Z3106 57)⟩,⟨⟨(R u76 (R u74 Z606 74) 76),Z4085,(R u76 (R u74 Z606 74) 76),(R u76 (R u74 Z606 74) 76)⟩,Z1566,Z2424,Z3321⟩,⟨(R u76 Z808 76),(R u37 (R Z1888 u5 5) 37),(R u36 Z2667 36),Z3710⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3908,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u85 Z1111 85),(R Z2141 u10 10),Z2911⟩,⟨⟨(R u76 (R u74 Z488 74) 76),Z4012,(R u76 (R u74 Z488 74) 76),(R u76 (R u74 Z488 74) 76)⟩,(R u32 (R u28 Z1401 28) 32),Z2344,(R Z3182 u64 64)⟩,⟨⟨(R Z665 u69 69),Z4114,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u32 (R u28 Z1612 28) 32),(R Z2461 u64 64),Z3452⟩,⟨Z896,(R u101 Z1932 101),(R u101 (R u85 Z2736 85) 101),Z3758⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3952,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1171 85),Z2214,(R u121 Z2939 121)⟩,⟨⟨Z512,Z4031,Z512,Z512⟩,(R u85 Z1493 85),Z2374,(R Z3233 u64 64)⟩,⟨⟨Z736,Z4132,Z736,Z736⟩,(R u36 Z1723 36),(R Z2511 u51 51),Z3569⟩,⟨Z936,(R u37 Z1971 37),Z2792,Z3816⟩⟩,⟨⟨⟨Z247,Z3972,Z247,Z247⟩,Z1227,(R u36 Z2240 36),(R u57 Z2956 57)⟩,⟨⟨(R u76 Z548 76),Z4051,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1533,Z2399,Z3291⟩,⟨⟨Z775,Z4156,Z775,Z775⟩,(R u36 Z1774 36),(R u115 Z2639 115),Z3645⟩,⟨Z1019,(R u36 Z2017 36),Z2840,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1077 21),(R u57 Z2076 57),Z2887⟩,⟨⟨Z406,Z3998,Z406,Z406⟩,Z1378,(R u101 Z2322 101),(R u57 Z3118 57)⟩,⟨⟨Z621,Z4091,Z621,Z621⟩,Z1573,Z2429,Z3328⟩,⟨(R u76 Z821 76),(R u101 Z1894 101),(R u115 Z2678 115),Z3716⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3916,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1133 21),(R Z2164 u122 122),(R u57 Z2917 57)⟩,⟨⟨(R u74 Z495 74),Z4016,(R u74 Z495 74),(R u74 Z495 74)⟩,(R u32 (R u28 Z1412 28) 32),Z2348,Z3193⟩,⟨⟨Z671,Z4119,Z671,Z671⟩,(R u32 (R u28 Z1623 28) 32),Z2467,Z3496⟩,⟨Z903,(R u101 Z1936 101),Z2753,Z3762⟩⟩,⟨⟨⟨Z139,Z3958,Z139,Z139⟩,(R u32 Z1193 32),(R Z2221 u123 123),(R u121 Z2943 121)⟩,⟨⟨Z531,Z4036,Z531,Z531⟩,(R u32 Z1503 32),Z2383,Z3239⟩,⟨⟨Z749,Z4137,Z749,Z749⟩,(R u36 Z1728 36),Z2563,Z3589⟩,⟨(R u115 Z969 115),(R u101 Z1985 101),Z2796,Z3825⟩⟩,⟨⟨⟨Z287,Z3978,Z287,Z287⟩,(R u57 Z1242 57),Z2255,(R u57 Z3011 57)⟩,⟨⟨Z555,Z4056,Z555,Z555⟩,Z1545,Z2406,Z3296⟩,⟨⟨(R u32 Z780 32),Z4161,(R u32 Z780 32),(R u32 Z780 32)⟩,(R u115 Z1810 115),(R (R u115 Z2645 115) u123 123),Z3656⟩,⟨(R Z1037 u92 92),Z2025,(R u115 Z2850 115),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3896,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1086 21),(R u121 Z2102 121),Z2900⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4002,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,(R (R Z1390 u92 92) u123 123),Z2332,(R u121 Z3143 121)⟩,⟨⟨(R Z643 u5 5),Z4095,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1596,Z2434,Z3337⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R Z1904 u69 69) 101),Z2686,Z3722⟩⟩,⟨⟨⟨Z88,Z3942,Z88,Z88⟩,(R u85 Z1157 85),Z2192,(R u57 Z2922 57)⟩,⟨⟨(R u76 (R u74 Z499 74) 76),Z4021,(R u76 (R u74 Z499 74) 76),(R u76 (R u74 Z499 74) 76)⟩,(R u85 Z1475 85),Z2361,(R Z3205 u122 122)⟩,⟨⟨(R u74 Z698 74),Z4123,(R u74 Z698 74),(R u74 Z698 74)⟩,(R u37 (R u1 Z1672 1) 37),Z2473,Z3521⟩,⟨Z922,(R u101 Z1940 101),Z2767,Z3774⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3962,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u32 Z1202 32),(R u36 Z2225 36),(R u57 Z2948 57)⟩,⟨⟨(R u76 Z539 76),Z4041,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u32 Z1511 32),Z2388,Z3246⟩,⟨⟨Z760,Z4142,Z760,Z760⟩,Z1755,(R Z2589 u122 122),Z3615⟩,⟨(R u115 Z980 115),(R u101 Z1995 101),Z2803,Z3829⟩⟩,⟨⟨⟨Z335,Z3982,Z335,Z335⟩,(R u121 Z1274 121),(R u76 Z2262 76),(R Z3073 u64 64)⟩,⟨⟨(R u76 (R u74 Z592 74) 76),Z4061,(R u76 (R u74 Z592 74) 76),(R u76 (R u74 Z592 74) 76)⟩,Z1553,Z2413,Z3304⟩,⟨⟨(R u32 Z787 32),Z4165,(R u32 Z787 32),(R u32 Z787 32)⟩,(R u36 Z1821 36),(R u36 Z2659 36),Z3663⟩,⟨(R u21 Z1044 21),Z2031,Z2860,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3876,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1062 85),Z2057,Z2875⟩,⟨⟨(R Z352 u69 69),Z3989,(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1313 u10 10),(R u37 Z2284 37),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u76 Z600 76),Z4082,(R u76 Z600 76),(R u76 Z600 76)⟩,(R u32 Z1561 32),Z2418,(R Z3315 u96 96)⟩,⟨(R u76 Z804 76),(R u36 Z1842 36),(R u36 Z2664 36),Z3680⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3902,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1107 85),Z2138,Z2908⟩,⟨⟨(R u65 Z449 65),Z4009,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u28 Z1396 28),Z2341,(R Z3179 u64 64)⟩,⟨⟨Z651,Z4100,Z651,Z651⟩,(R Z1601 u96 96),(R Z2458 u64 64),Z3425⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1911 37),(R u37 (R u21 Z2716 21) 37),Z3746⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3948,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1168 85),Z2200,(R u57 Z2927 57)⟩,⟨⟨(R u74 Z504 74),Z4028,(R u74 Z504 74),(R u74 Z504 74)⟩,(R u85 Z1487 85),Z2370,Z3211⟩,⟨⟨Z721,Z4129,Z721,Z721⟩,(R u101 (R u65 Z1703 65) 101),Z2486,Z3563⟩,⟨Z929,(R u37 Z1962 37),Z2777,Z3782⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3968,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1220,(R u36 Z2234 36),(R u57 Z2953 57)⟩,⟨⟨(R u76 Z545 76),Z4047,(R u76 Z545 76),(R u76 Z545 76)⟩,(R u32 Z1516 32),Z2394,(R Z3260 u123 123)⟩,⟨⟨Z772,Z4147,Z772,Z772⟩,(R Z1762 u100 100),(R u115 Z2627 115),Z3620⟩,⟨(R u28 Z1003 28),(R u101 Z2000 101),(R u115 Z2837 115),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1069 85),(R u57 Z2067 57),(R Z2884 u64 64)⟩,⟨⟨Z402,Z3995,Z402,Z402⟩,(R u28 Z1347 28),(R u101 Z2311 101),(R u57 Z3111 57)⟩,⟨⟨(R (R u76 Z616 76) u92 92),Z4086,(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,Z1569,Z2425,Z3322⟩,⟨(R u76 Z810 76),(R u101 Z1889 101),(R u115 Z2674 115),Z3712⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3910,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1128,(R Z2142 u10 10),(R u57 Z2914 57)⟩,⟨⟨(R u76 (R u74 Z489 74) 76),Z4013,(R u76 (R u74 Z489 74) 76),(R u76 (R u74 Z489 74) 76)⟩,(R u32 (R u28 Z1405 28) 32),Z2345,Z3183⟩,⟨⟨(R Z666 u69 69),Z4115,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u32 Z1614 32),Z2464,Z3454⟩,⟨Z898,(R u101 Z1933 101),(R u101 (R u85 Z2742 85) 101),Z3759⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3953,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1182,(R Z2217 u123 123),(R u121 Z2940 121)⟩,⟨⟨Z525,Z4032,Z525,Z525⟩,Z1496,Z2375,(R Z3234 u64 64)⟩,⟨⟨Z737,Z4133,Z737,Z737⟩,(R u36 Z1724 36),(R u121 (R u115 Z2516 115) 121),Z3570⟩,⟨(R Z959 u51 51),(R u37 Z1972 37),Z2793,Z3817⟩⟩,⟨⟨⟨Z261,Z3973,Z261,Z261⟩,(R Z1232 u96 96),Z2250,(R u57 Z3000 57)⟩,⟨⟨Z550,Z4052,Z550,Z550⟩,Z1536,Z2400,Z3292⟩,⟨⟨Z776,Z4157,Z776,Z776⟩,(R Z1791 u51 51),(R (R u115 Z2641 115) u123 123),Z3652⟩,⟨Z1022,Z2019,Z2841,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3884,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1080 21),(R u57 Z2080 57),Z2889⟩,⟨⟨(R u1 Z417 1),Z3999,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1379,Z2325,(R u121 Z3132 121)⟩,⟨⟨Z622,Z4092,Z622,Z622⟩,Z1591,Z2430,Z3331⟩,⟨(R Z827 u96 96),(R u101 Z1895 101),(R u115 Z2680 115),Z3718⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3917,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u21 Z1144 21),Z2170,(R u57 Z2919 57)⟩,⟨⟨(R u76 (R u74 Z496 74) 76),Z4017,(R u76 (R u74 Z496 74) 76),(R u76 (R u74 Z496 74) 76)⟩,(R u21 Z1449 21),Z2351,Z3199⟩,⟨⟨Z691,Z4120,Z691,Z691⟩,(R (R u32 Z1630 32) u64 64),Z2470,Z3501⟩,⟨Z904,(R u101 Z1937 101),Z2764,Z3763⟩⟩,⟨⟨⟨Z141,Z3959,Z141,Z141⟩,(R u32 Z1197 32),(R Z2222 u123 123),(R u121 Z2944 121)⟩,⟨⟨Z532,Z4037,Z532,Z532⟩,(R u32 Z1504 32),Z2385,Z3240⟩,⟨⟨Z751,Z4138,Z751,Z751⟩,Z1729,Z2565,Z3591⟩,⟨Z970,(R u101 Z1986 101),Z2797,Z3826⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3979,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1248 57),(R u76 Z2256 76),(R u57 Z3012 57)⟩,⟨⟨Z556,Z4057,Z556,Z556⟩,Z1546,Z2409,Z3298⟩,⟨⟨Z781,Z4162,Z781,Z781⟩,(R u115 Z1811 115),(R (R u115 Z2646 115) u123 123),Z3658⟩,⟨(R Z1039 u92 92),(R u36 Z2028 36),(R u115 Z2851 115),Z3862⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3897,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1103 85),(R u121 Z2106 121),Z2901⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4005,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,(R (R Z1391 u92 92) u123 123),Z2333,(R u121 Z3144 121)⟩,⟨⟨(R Z644 u5 5),Z4096,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1597,Z2435,Z3339⟩,⟨(R u21 (R u1 Z847 1) 21),Z1905,Z2688,Z3724⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3943,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1158 85),Z2193,(R u57 Z2923 57)⟩,⟨⟨(R u76 (R u74 Z500 74) 76),Z4023,(R u76 (R u74 Z500 74) 76),(R u76 (R u74 Z500 74) 76)⟩,(R u85 Z1478 85),Z2365,(R Z3206 u122 122)⟩,⟨⟨Z700,Z4124,Z700,Z700⟩,(R u37 (R u1 Z1677 1) 37),Z2480,Z3522⟩,⟨Z923,Z1958,Z2768,Z3775⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3963,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1205,Z2226,(R u57 Z2949 57)⟩,⟨⟨(R u76 Z541 76),Z4042,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u32 Z1512 32),Z2389,Z3247⟩,⟨⟨Z763,Z4143,Z763,Z763⟩,Z1757,(R Z2591 u122 122),Z3616⟩,⟨(R u115 Z982 115),(R u101 Z1996 101),Z2806,Z3830⟩⟩,⟨⟨⟨Z343,Z3983,Z343,Z343⟩,(R u121 Z1277 121),(R u76 Z2265 76),Z3095⟩,⟨⟨(R u76 (R u74 Z593 74) 76),Z4062,(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,(R u32 Z1557 32),Z2414,Z3307⟩,⟨⟨(R u32 Z791 32),Z4166,(R u32 Z791 32),(R u32 Z791 32)⟩,(R u36 Z1822 36),Z2660,Z3665⟩,⟨(R u21 Z1046 21),Z2045,Z2862,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3877,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1064 85),(R Z2058 u100 100),(R Z2880 u64 64)⟩,⟨⟨Z377,Z3990,Z377,Z377⟩,(R u74 Z1331 74),(R u37 Z2296 37),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R u76 (R u74 Z602 74) 76),Z4083,(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,(R u32 Z1562 32),Z2420,(R Z3316 u96 96)⟩,⟨Z805,(R u36 Z1843 36),Z2665,Z3707⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3904,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1108 85),(R Z2139 u10 10),Z2909⟩,⟨⟨(R u65 Z450 65),Z4010,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u28 Z1398 28),Z2342,(R Z3180 u64 64)⟩,⟨⟨Z654,Z4101,Z654,Z654⟩,(R Z1603 u96 96),(R Z2459 u64 64),Z3430⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1913 37),(R u37 (R u21 Z2719 21) 37),Z3752⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3950,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1169 85),Z2201,(R u57 Z2928 57)⟩,⟨⟨(R u74 Z505 74),Z4029,(R u74 Z505 74),(R u74 Z505 74)⟩,(R u85 Z1488 85),Z2371,Z3225⟩,⟨⟨Z724,Z4130,Z724,Z724⟩,(R u101 (R u65 Z1704 65) 101),Z2487,Z3564⟩,⟨Z932,(R u37 Z1969 37),Z2778,Z3810⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3970,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1221,Z2235,(R u57 Z2954 57)⟩,⟨⟨(R u76 Z546 76),Z4048,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1519,Z2395,(R Z3262 u123 123)⟩,⟨⟨Z773,Z4154,Z773,Z773⟩,Z1765,(R u115 Z2630 115),Z3635⟩,⟨(R u28 Z1006 28),Z2011,(R u115 Z2838 115),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u57 Z2070 57),(R Z2885 u64 64)⟩,⟨⟨Z404,Z3996,Z404,Z404⟩,Z1353,(R u101 Z2317 101),(R u57 Z3112 57)⟩,⟨⟨Z618,Z4087,Z618,Z618⟩,Z1571,Z2426,Z3325⟩,⟨(R u76 Z814 76),(R u101 Z1890 101),(R u115 Z2675 115),Z3713⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3914,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1129,(R Z2143 u10 10),(R u57 Z2915 57)⟩,⟨⟨(R u74 Z491 74),Z4014,(R u74 Z491 74),(R u74 Z491 74)⟩,(R u32 (R u28 Z1407 28) 32),Z2346,(R Z3184 u64 64)⟩,⟨⟨(R Z669 u69 69),Z4116,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u32 (R u28 Z1617 28) 32),Z2465,Z3458⟩,⟨Z901,(R u101 Z1934 101),(R u101 (R u85 Z2745 85) 101),Z3760⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3955,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u32 Z1187 32),(R Z2219 u123 123),(R u121 Z2941 121)⟩,⟨⟨Z528,Z4033,Z528,Z528⟩,Z1500,Z2377,(R Z3235 u64 64)⟩,⟨⟨Z747,Z4135,Z747,Z747⟩,(R u36 Z1726 36),Z2541,Z3578⟩,⟨Z967,(R u37 Z1974 37),Z2794,Z3820⟩⟩,⟨⟨⟨Z262,Z3976,Z262,Z262⟩,Z1235,Z2252,(R u57 Z3002 57)⟩,⟨⟨Z551,Z4054,Z551,Z551⟩,Z1543,Z2401,Z3293⟩,⟨⟨Z777,Z4158,Z777,Z777⟩,(R u115 Z1808 115),(R (R u115 Z2642 115) u123 123),Z3653⟩,⟨Z1034,Z2020,Z2842,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3885,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1083 21),(R u121 Z2093 121),Z2894⟩,⟨⟨(R u1 Z420 1),Z4000,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1384,Z2329,(R u121 Z3137 121)⟩,⟨⟨Z624,Z4093,Z624,Z624⟩,Z1592,Z2432,Z3333⟩,⟨Z830,(R u101 Z1896 101),(R u115 Z2682 115),Z3719⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3940,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u21 Z1145 21),Z2188,(R u57 Z2920 57)⟩,⟨⟨(R u76 (R u74 Z497 74) 76),Z4018,(R u76 (R u74 Z497 74) 76),(R u76 (R u74 Z497 74) 76)⟩,(R u21 Z1467 21),Z2353,Z3200⟩,⟨⟨(R Z694 u10 10),Z4121,(R Z694 u10 10),(R Z694 u10 10)⟩,Z1659,Z2471,Z3506⟩,⟨Z920,(R u101 Z1938 101),Z2765,Z3764⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3960,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u32 Z1199 32),Z2223,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R Z533 u12 12),Z4039,(R Z533 u12 12),(R Z533 u12 12)⟩,Z1507,Z2386,Z3241⟩,⟨⟨Z753,Z4139,Z753,Z753⟩,Z1732,Z2567,Z3613⟩,⟨(R u115 Z971 115),(R u101 Z1987 101),Z2799,Z3827⟩⟩,⟨⟨⟨Z331,Z3980,Z331,Z331⟩,(R u121 Z1265 121),(R u76 Z2259 76),(R u57 Z3015 57)⟩,⟨⟨Z557,Z4059,Z557,Z557⟩,(R Z1547 u96 96),Z2411,Z3301⟩,⟨⟨(R u32 Z785 32),Z4163,(R u32 Z785 32),(R u32 Z785 32)⟩,(R Z1813 u100 100),Z2647,Z3660⟩,⟨(R Z1040 u92 92),(R u36 Z2029 36),Z2856,Z3863⟩⟩⟩,⟨⟨⟨⟨Z35,Z3898,Z35,Z35⟩,(R u85 Z1104 85),(R u121 Z2109 121),Z2902⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4006,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,(R (R Z1392 u92 92) u123 123),Z2335,(R u121 Z3150 121)⟩,⟨⟨Z645,Z4097,Z645,Z645⟩,Z1598,Z2439,Z3341⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1907 37),Z2691,Z3733⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3944,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1159 85),Z2194,(R u57 Z2924 57)⟩,⟨⟨(R u76 (R u74 Z501 74) 76),Z4024,(R u76 (R u74 Z501 74) 76),(R u76 (R u74 Z501 74) 76)⟩,(R u85 Z1481 85),Z2366,(R Z3207 u122 122)⟩,⟨⟨(R u74 Z702 74),Z4125,(R u74 Z702 74),(R u74 Z702 74)⟩,(R u37 (R u1 Z1678 1) 37),Z2482,Z3524⟩,⟨Z924,(R u37 Z1959 37),Z2770,Z3776⟩⟩,⟨⟨⟨Z173,Z3964,Z173,Z173⟩,Z1214,(R u36 Z2228 36),(R u57 Z2950 57)⟩,⟨⟨(R u76 Z542 76),Z4044,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u32 Z1513 32),Z2390,Z3257⟩,⟨⟨Z764,Z4144,Z764,Z764⟩,Z1758,(R Z2592 u122 122),Z3617⟩,⟨Z983,(R u101 Z1997 101),Z2814,Z3831⟩⟩,⟨⟨⟨Z344,Z3984,Z344,Z344⟩,Z1282,(R u76 Z2268 76),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u76 (R u74 Z595 74) 76),Z4063,(R u76 (R u74 Z595 74) 76),(R u76 (R u74 Z595 74) 76)⟩,(R u32 Z1558 32),Z2415,(R Z3312 u96 96)⟩,⟨⟨Z792,Z4167,Z792,Z792⟩,(R u36 Z1824 36),(R u36 Z2661 36),Z3666⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2046,Z2869,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3878,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1065 85),(R Z2060 u100 100),(R Z2881 u64 64)⟩,⟨⟨Z400,Z3991,Z400,Z400⟩,(R (R Z1336 u92 92) u122 122),Z2299,Z3105⟩,⟨⟨(R u76 (R u74 Z604 74) 76),Z4084,(R u76 (R u74 Z604 74) 76),(R u76 (R u74 Z604 74) 76)⟩,(R u32 Z1563 32),Z2421,Z3319⟩,⟨Z807,(R u36 Z1844 36),(R u36 Z2666 36),Z3708⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3907,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1109 85),(R Z2140 u10 10),Z2910⟩,⟨⟨(R u76 (R u74 Z486 74) 76),Z4011,(R u76 (R u74 Z486 74) 76),(R u76 (R u74 Z486 74) 76)⟩,(R u32 (R u28 Z1399 28) 32),Z2343,(R Z3181 u64 64)⟩,⟨⟨Z657,Z4102,Z657,Z657⟩,(R u32 Z1609 32),(R Z2460 u64 64),Z3446⟩,⟨Z883,(R u37 Z1915 37),(R u37 (R u21 Z2720 21) 37),Z3756⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3951,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1170 85),Z2205,(R u57 Z2929 57)⟩,⟨⟨(R u74 Z510 74),Z4030,(R u74 Z510 74),(R u74 Z510 74)⟩,(R u85 Z1490 85),Z2372,(R Z3232 u64 64)⟩,⟨⟨Z731,Z4131,Z731,Z731⟩,Z1712,Z2488,Z3566⟩,⟨Z934,(R u37 Z1970 37),Z2790,Z3811⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3971,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1224,(R u36 Z2237 36),(R u57 Z2955 57)⟩,⟨⟨(R u76 Z547 76),Z4049,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1532,Z2398,(R Z3263 u123 123)⟩,⟨⟨Z774,Z4155,Z774,Z774⟩,(R u36 Z1770 36),(R u115 Z2636 115),Z3644⟩,⟨Z1016,(R u36 Z2016 36),(R u115 Z2839 115),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1076,(R u57 Z2074 57),Z2886⟩,⟨⟨Z405,Z3997,Z405,Z405⟩,Z1367,(R u101 Z2320 101),(R u57 Z3117 57)⟩,⟨⟨Z619,Z4088,Z619,Z619⟩,Z1572,Z2427,Z3327⟩,⟨(R u76 Z816 76),(R u101 Z1891 101),(R u115 Z2677 115),Z3715⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3915,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u21 Z1131 21),(R u74 Z2158 74),(R u57 Z2916 57)⟩,⟨⟨(R u74 Z492 74),Z4015,(R u74 Z492 74),(R u74 Z492 74)⟩,(R u28 Z1409 28),Z2347,Z3188⟩,⟨⟨(R Z670 u69 69),Z4118,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u32 (R u28 Z1618 28) 32),Z2466,Z3467⟩,⟨Z902,(R u101 Z1935 101),(R u101 (R u85 Z2746 85) 101),Z3761⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3957,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1191 32),(R Z2220 u123 123),(R u121 Z2942 121)⟩,⟨⟨Z530,Z4034,Z530,Z530⟩,(R u32 Z1501 32),Z2382,(R Z3236 u64 64)⟩,⟨⟨Z748,Z4136,Z748,Z748⟩,(R u36 Z1727 36),Z2562,Z3579⟩,⟨Z968,Z1983,Z2795,Z3823⟩⟩,⟨⟨⟨Z284,Z3977,Z284,Z284⟩,(R u57 Z1239 57),(R u76 Z2253 76),(R u57 Z3003 57)⟩,⟨⟨Z554,Z4055,Z554,Z554⟩,Z1544,Z2402,Z3295⟩,⟨⟨Z779,Z4160,Z779,Z779⟩,Z1809,(R (R u115 Z2644 115) u123 123),Z3654⟩,⟨(R Z1036 u92 92),(R u36 Z2022 36),(R u115 Z2849 115),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1085 21),(R u121 Z2096 121),Z2897⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4001,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,(R (R Z1389 u92 92) u123 123),Z2330,(R u121 Z3138 121)⟩,⟨⟨Z625,Z4094,Z625,Z625⟩,Z1595,Z2433,Z3335⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1898 101),Z2684,Z3721⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3941,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1156 85),Z2191,(R u57 Z2921 57)⟩,⟨⟨(R u76 (R u74 Z498 74) 76),Z4020,(R u76 (R u74 Z498 74) 76),(R u76 (R u74 Z498 74) 76)⟩,Z1470,Z2358,Z3204⟩,⟨⟨(R Z697 u10 10),Z4122,(R Z697 u10 10),(R Z697 u10 10)⟩,(R u37 (R u1 Z1666 1) 37),Z2472,Z3519⟩,⟨Z921,(R u101 Z1939 101),Z2766,Z3773⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3961,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u32 Z1200 32),Z2224,(R u57 Z2947 57)⟩,⟨⟨(R Z534 u12 12),Z4040,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1510,Z2387,Z3245⟩,⟨⟨Z758,Z4140,Z758,Z758⟩,Z1737,(R Z2588 u122 122),Z3614⟩,⟨(R u115 Z972 115),(R u101 Z1988 101),Z2802,Z3828⟩⟩,⟨⟨⟨Z334,Z3981,Z334,Z334⟩,(R u121 Z1268 121),Z2261,Z3052⟩,⟨⟨Z558,Z4060,Z558,Z558⟩,(R Z1550 u96 96),Z2412,Z3302⟩,⟨⟨Z786,Z4164,Z786,Z786⟩,(R u36 Z1819 36),Z2658,Z3661⟩,⟨(R Z1041 u92 92),(R u36 Z2030 36),Z2859,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3900,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1105 85),Z2112,Z2906⟩,⟨⟨(R u65 Z443 65),Z4007,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1393 u123 123),Z2336,Z3155⟩,⟨⟨Z647,Z4098,Z647,Z647⟩,Z1599,(R Z2456 u64 64),Z3399⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1908 37),(R Z2699 u100 100),Z3735⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3945,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1166 85),Z2195,(R u57 Z2925 57)⟩,⟨⟨(R u74 Z502 74),Z4025,(R u74 Z502 74),(R u74 Z502 74)⟩,(R u85 Z1482 85),Z2367,(R Z3209 u122 122)⟩,⟨⟨(R u74 Z704 74),Z4127,(R u74 Z704 74),(R u74 Z704 74)⟩,(R u101 (R u65 Z1692 65) 101),Z2484,Z3525⟩,⟨Z925,(R u37 Z1960 37),Z2771,Z3778⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3965,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1215,Z2229,(R u57 Z2951 57)⟩,⟨⟨(R u76 Z543 76),Z4045,(R u76 Z543 76),(R u76 Z543 76)⟩,(R u32 Z1514 32),Z2391,(R Z3258 u123 123)⟩,⟨⟨Z770,Z4145,Z770,Z770⟩,(R Z1760 u100 100),(R Z2593 u122 122),Z3618⟩,⟨Z989,(R u101 Z1998 101),Z2815,Z3832⟩⟩,⟨⟨⟨(R Z349 u69 69),Z3985,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1288,(R Z2270 u100 100),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u76 Z596 76),Z4064,(R u76 Z596 76),(R u76 Z596 76)⟩,(R u32 Z1559 32),Z2416,(R Z3313 u96 96)⟩,⟨(R u32 Z793 32),(R u36 Z1839 36),Z2662,Z3668⟩,⟨(R u85 Z1060 85),Z2051,Z2871,Z3874⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
