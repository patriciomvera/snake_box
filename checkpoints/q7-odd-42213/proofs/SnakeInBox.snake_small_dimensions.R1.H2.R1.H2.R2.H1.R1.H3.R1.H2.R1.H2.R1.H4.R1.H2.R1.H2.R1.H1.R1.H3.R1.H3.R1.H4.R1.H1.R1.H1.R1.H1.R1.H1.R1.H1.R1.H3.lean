import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2298062 : Store4 := (node (node (node (node (node (lf 57349) (lf 3020234789) (lf 40136939708425) (lf 140203773452463)) (node (lf 92919001325701) (lf 12684992653) (lf 62128917192783) (lf 3260675)) (node (lf 10537345173) (lf 169328817618980) (lf 8255152219) (lf 3350935)) (node (lf 51131384569883) (lf 4228309039) (lf 123710025179297) (lf 3309935))) (node (node (lf 10000343173) (lf 56627600613383) (lf 181425459019852) (lf 8892402629997261095088)) (node (lf 86321394720901) (lf 12819226791) (lf 123709085556937) (lf 3522833)) (node (lf 47832446984211) (lf 101167352037526) (lf 12839366271999406604316) (lf 3408201)) (node (lf 4228079639) (lf 1441187619047702560) (lf 1612349146651181126) (lf 3375485))) (node (node (lf 11208302727) (lf 1333091880732508196) (lf 14832771277) (lf 8255135803)) (node (lf 113261375774854) (lf 62126769446957) (lf 14832836805) (lf 3522847)) (node (lf 18143619768341) (lf 1548349) (lf 69825498701903) (lf 3408215)) (node (lf 6509830173) (lf 1613893) (lf 131957033582760) (lf 1245208))) (node (node (lf 40133852209157) (lf 1532079) (lf 7449862223) (lf 140754603065534)) (node (lf 1543675923) (lf 132503030833321) (lf 118761685827734) (lf 3326251)) (node (lf 7969822186296669536392) (lf 106115557073053) (lf 140202699579599) (lf 3514795)) (node (lf 53330676293649) (lf 56630687883271) (lf 69826572574823) (lf 53330676293649)))) (node (node (node (lf 1204359) (lf 2751766533) (lf 1477224663142137864) (lf 1657386792662171728)) (node (lf 110511187435657) (lf 3288719399) (lf 62128917192781) (lf 3391749)) (node (lf 1237015) (lf 169328817504276) (lf 14967087323) (lf 3473729)) (node (lf 85837127663781805736280076) (lf 106115691405495) (lf 8302034753247350751392) (lf 3441009))) (node (node (lf 13221601413) (lf 10847144912193109417990) (lf 14631420108) (lf 1007715)) (node (lf 112710479126669) (lf 16040583343) (lf 123709085556881) (lf 3408153)) (node (lf 47832446984199) (lf 101717107875993) (lf 15101305037) (lf 3539273)) (node (lf 6375858199) (lf 106115691421881) (lf 13208364209366475784230) (lf 3473789))) (node (node (lf 13355835527) (lf 128105521160329) (lf 13758931085) (lf 208915397312572)) (node (lf 44532435656713) (lf 62126769446929) (lf 120960776175764) (lf 3326247)) (node (lf 1261025489527685140) (lf 499771) (lf 6376087639) (lf 3539287)) (node (lf 4362346513) (lf 13758963909) (lf 925805) (lf 1572928))) (node (node (lf 40134926016521) (lf 4094042157) (lf 14966989007) (lf 141304358904033)) (node (lf 84672462880915) (lf 106114751733905) (lf 14564384921) (lf 3391797)) (node (lf 1946378259) (lf 35738356244535) (lf 1843297) (lf 3424613)) (node (lf 106113677893777) (lf 127007486189767) (lf 69826572574767) (lf 106113677893777)))) (node (node (node (lf 1409359877) (lf 11544101029) (lf 8560262142083443769540) (lf 1657386792661942320)) (node (lf 7379454313395251101828) (lf 3154436111) (lf 62127843385361) (lf 3514795)) (node (lf 1677910023) (lf 1396146124410372118) (lf 1810525) (lf 3178821)) (node (lf 121508719730829) (lf 140200686117039) (lf 9445746396616225063072) (lf 3539313))) (node (node (lf 2617319431) (lf 127005875314855) (lf 7315529805) (lf 811059)) (node (lf 112711552966797) (lf 26941189333009) (lf 132505178546321) (lf 3522841)) (node (lf 118207768879239) (lf 105565532782744) (lf 1008927827197264028) (lf 3260747)) (node (lf 10551960982613844508694) (lf 141300197744801) (lf 127558852591782) (lf 3383707))) (node (node (lf 1122313) (lf 8560118005452542083208) (lf 1695823) (lf 1720444884832075870)) (node (lf 82209907429036952849072136) (lf 91882494649641645491191824) (lf 1540278906820018198) (lf 3457321)) (node (lf 88520954929301) (lf 532541) (lf 8523604055) (lf 3277149)) (node (lf 35736342732825) (lf 112163609419908) (lf 7584194605) (lf 1835104))) (node (node (lf 92918464454791) (lf 7315365933) (lf 16040714439) (lf 141304291786976)) (node (lf 1946361877) (lf 8855234388183685070992) (lf 15101272265) (lf 3522869)) (node (lf 102814874558611) (lf 4362592311) (lf 53332555735073) (lf 3359079)) (node (lf 123705863905425) (lf 127007083520135) (lf 13503584177088541343790) (lf 123705863905425)))) (node (node (node (lf 2483200005) (lf 30239724216359) (lf 8560262142083443753096) (lf 141303419314385)) (node (lf 24740957921293) (lf 11879702695) (lf 132505178595529) (lf 3244301)) (node (lf 47830433718279) (lf 105015642742935) (lf 6510321741) (lf 3211591)) (node (lf 8117414157133615939724) (lf 1144019321196298414) (lf 195720318304292) (lf 3252619))) (node (node (lf 4764917767) (lf 1035923583082487942) (lf 5167947789) (lf 1007707)) (node (lf 3154255887) (lf 35737416605737) (lf 6107619411) (lf 3522845)) (node (lf 819738705199775878) (lf 12819341499) (lf 6510338139) (lf 3178833)) (node (lf 1318945) (lf 9445602264933595545760) (lf 132506789404841) (lf 3506559))) (node (node (lf 40134925950983) (lf 483375) (lf 5436465167) (lf 14093884496544365527102)) (node (lf 7674638256168252850316) (lf 106114751783057) (lf 122609976533143) (lf 3195179)) (node (lf 119309428007061) (lf 4094009373) (lf 123710025162959) (lf 3408225)) (node (lf 53330676293661) (lf 56630687899719) (lf 16108069068) (lf 2080894))) (node (node (lf 110512261111943) (lf 15906250925) (lf 16040714383) (lf 3187075)) (node (lf 86321931657363) (lf 4094058533) (lf 1008925627905540248) (lf 3473719)) (node (lf 119859250954395) (lf 8523358271) (lf 12986944728738600452128) (lf 3539303)) (node (lf 1008894837687255184) (lf 1035941177416278150) (lf 132507192058031) (lf 1008894837687255184))))) (node (node (node (node (lf 141838207991812) (lf 3020234789) (lf 1477224663142154308) (lf 1080995317645164718)) (node (lf 110511187370117) (lf 15906349229) (lf 53331750412305) (lf 3293443)) (node (lf 10268876933) (lf 169328817618964) (lf 6376087635) (lf 3375425)) (node (lf 51131384602653) (lf 69823216672815) (lf 123710025113761) (lf 3342703))) (node (node (lf 11074084997) (lf 56628540203047) (lf 1695949) (lf 9445818464107209818288)) (node (lf 95117487743109) (lf 11745419407) (lf 132505178579145) (lf 3358995)) (node (lf 3691175943) (lf 104465886920854) (lf 15101305051) (lf 3424585)) (node (lf 6375563287) (lf 11806208975238779502624) (lf 1612349146651181094) (lf 3391869))) (node (node (lf 13355786375) (lf 1333088032240467976) (lf 15906513101) (lf 7315628093)) (node (lf 1187857) (lf 35737416572945) (lf 1777861) (lf 3211559)) (node (lf 18143619751945) (lf 4362575931) (lf 6510338127) (lf 3424599)) (node (lf 2214797329) (lf 5167980613) (lf 128108541313192) (lf 1277980))) (node (node (lf 40134925950981) (lf 12483674284) (lf 7449731087) (lf 140754602934462)) (node (lf 82814444134824463330082835) (lf 106114751766673) (lf 122060220711062) (lf 3178801)) (node (lf 7969822190145161576584) (lf 105565801365676) (lf 1008928926708973774) (lf 3539297)) (node (lf 88521223381137) (lf 12027664488512367419398) (lf 62129856897103) (lf 88521223381137)))) (node (node (node (lf 9798992004) (lf 368677) (lf 114912455614661) (lf 1657386792662171696)) (node (lf 110512261177481) (lf 4228259887) (lf 53331750395921) (lf 3416479)) (node (lf 1677910035) (lf 1499191) (lf 14832853147) (lf 3506497)) (node (lf 85837127663781805736230924) (lf 140200686117051) (lf 9445746397716005191840) (lf 3457393))) (node (node (lf 7231862348606289805445) (lf 100617059377319) (lf 1679437) (lf 1007699)) (node (lf 112711552868493) (lf 16040452239) (lf 132505178579089) (lf 3424537)) (node (lf 100615582834835) (lf 106115288604825) (lf 15101304989) (lf 3162443)) (node (lf 6375858191) (lf 141300197744829) (lf 130857454854342) (lf 3506557))) (node (node (lf 11208417415) (lf 6789194545579406164104) (lf 15906611405) (lf 1711434935858593852)) (node (lf 44533509398537) (lf 91880723694654925561987088) (lf 1761367) (lf 3375401)) (node (lf 1261021641035644936) (lf 4094124061) (lf 8523604059) (lf 3359067)) (node (lf 6509830161) (lf 112713432342661) (lf 7584194637) (lf 1638472))) (node (node (lf 40134926082057) (lf 7315267629) (lf 16040730831) (lf 141304358904001)) (node (lf 1220629) (lf 132504104607913) (lf 123709622509769) (lf 3424565)) (node (lf 3959660571) (lf 4362592315) (lf 53332690051153) (lf 3457381)) (node (lf 123705863938193) (lf 113812943986823) (lf 69826438291535) (lf 123705863938193)))) (node (node (node (lf 2483101701) (lf 11275640964) (lf 7969930299079227113608) (lf 1657386792527724592)) (node (lf 7379454317793297612932) (lf 7449468967) (lf 62128917192721) (lf 3547567)) (node (lf 3691192343) (lf 1396149973036613654) (lf 6510321755) (lf 3227973)) (node (lf 6936696433977169445004) (lf 140200551866551) (lf 843875) (lf 3391859))) (node (node (lf 4764803079) (lf 127004935774343) (lf 5436448781) (lf 679987)) (node (lf 918828892453707908) (lf 62125695688745) (lf 132506252353681) (lf 3244315)) (node (lf 118209782161559) (lf 4228358203) (lf 1826911) (lf 3293515)) (node (lf 10551960982613844508686) (lf 141300197728441) (lf 1071984270166769830) (lf 3408255))) (node (node (lf 13745036271623) (lf 8560118009301034123400) (lf 5436465223) (lf 1720444884832075838)) (node (lf 6493974569610265067656) (lf 106114751783081) (lf 1540282755446259734) (lf 3506473)) (node (lf 101715631349909) (lf 35738221912093) (lf 8523604047) (lf 3342685)) (node (lf 53328528777241) (lf 1630279) (lf 893005) (lf 1884262))) (node (node (lf 110510650499207) (lf 7315234829) (lf 13893165199) (lf 141304291786944)) (node (lf 1677893637) (lf 450611) (lf 15101272217) (lf 3359031)) (node (lf 120407060603027) (lf 69823350956087) (lf 1585320401457348688) (lf 3408231)) (node (lf 123708011454617) (lf 127008023109831) (lf 13503584176538181550126) (lf 123708011454617)))) (node (node (node (lf 4630683653) (lf 56628003282983) (lf 647245) (lf 141303419314353)) (node (lf 42333143965709) (lf 12819243183) (lf 114912858284177) (lf 3293453)) (node (lf 47832447000599) (lf 855785096552431766) (lf 53332555702301) (lf 3227975)) (node (lf 8117414155484147122316) (lf 1581121) (lf 195719646969892) (lf 3449251))) (node (node (lf 4765048839) (lf 1035927981531652230) (lf 7315628109) (lf 1007675)) (node (lf 5301739535) (lf 26941055115281) (lf 5839151123) (lf 3359007)) (node (lf 963853893275631750) (lf 12685107355) (lf 53332690001999) (lf 3342673)) (node (lf 2214830105) (lf 9445602264933595480224) (lf 128108608430249) (lf 3539327))) (node (node (lf 13745036271621) (lf 163831125229612) (lf 6375989319) (lf 141304358756543)) (node (lf 7674638256168252850312) (lf 132504104607919) (lf 122060287959238) (lf 3244331)) (node (lf 6789122479188201341064) (lf 499757) (lf 140202833862871) (lf 3440993)) (node (lf 35736342700049) (lf 47833655336967) (lf 16108069036) (lf 35736342700049))) (node (node (lf 84122371432581) (lf 12684992677) (lf 1712209) (lf 3195139)) (node (lf 10268876947) (lf 4094058517) (lf 1794139) (lf 3506487)) (node (lf 119859250946194) (lf 4228341815) (lf 1585320401457250336) (lf 3211631)) (node (lf 1008911880453062800) (lf 1035945575865442438) (lf 140203907735759) (lf 1008911880453062800))))) (node (node (node (node (lf 1106053) (lf 2751766533) (lf 12101424440460528091144) (lf 1144045712428351662)) (node (lf 110512261111941) (lf 15906218125) (lf 53331750395977) (lf 3326211)) (node (lf 10537312389) (lf 169328146415636) (lf 6107586587) (lf 3408193)) (node (lf 33537050976269) (lf 8523341879) (lf 141302345474209) (lf 3375473))) (node (node (lf 13221568645) (lf 56628540137479) (lf 1794253) (lf 9445818464106941382832)) (node (lf 112709673787525) (lf 16040452263) (lf 114912724066449) (lf 3178773)) (node (lf 5838659591) (lf 106115288719529) (lf 123709890977949) (lf 3457353)) (node (lf 4228046863) (lf 1441187619047604256) (lf 1612345298024710182) (lf 3416479))) (node (node (lf 10134610055) (lf 1333091880732508168) (lf 14027432077) (lf 208915397443676)) (node (lf 44533509398541) (lf 62126769446953) (lf 1777813) (lf 3227943)) (node (lf 10330320810210796666888) (lf 4362575931) (lf 8523620447) (lf 3473751)) (node (lf 4362346521) (lf 4899512325) (lf 131957033337000) (lf 1376296))) (node (node (lf 22541666230281) (lf 1417261) (lf 100949364644900102929432590) (lf 1153061708313116862)) (node (lf 10134659219) (lf 132504104607917) (lf 15101272279) (lf 3211569)) (node (lf 7969822190145161560200) (lf 103916332482716) (lf 1144037465621479630) (lf 3375461)) (node (lf 106113677893785) (lf 12027736546106405347334) (lf 62129856897071) (lf 106113677893785)))) (node (node (node (lf 1089541) (lf 303109) (lf 110514274869385) (lf 13577312605488510795824)) (node (lf 110512261243017) (lf 7449485359) (lf 62128917192777) (lf 3457285)) (node (lf 30238247673875) (lf 1396149973036711974) (lf 14967070875) (lf 3522881)) (node (lf 103914654638235) (lf 106115691372719) (lf 9445746397716005126304) (lf 3482023))) (node (node (lf 1105927) (lf 127005338443943) (lf 5436448837) (lf 1007667)) (node (lf 95118293049477) (lf 1450033) (lf 132506252353737) (lf 3473689)) (node (lf 118207768879251) (lf 105565532897448) (lf 123709890863261) (lf 3195211)) (node (lf 10551816850932691550222) (lf 106115691389089) (lf 130857454854310) (lf 3539325))) (node (node (lf 13355901063) (lf 8560118009301034123428) (lf 15906480269) (lf 208914457788476)) (node (lf 82209907356971112272592904) (lf 91882494649641645491191848) (lf 1540282755446358086) (lf 3408169)) (node (lf 1261025489527685128) (lf 4362575917) (lf 69825364418639) (lf 3490139)) (node (lf 6510092321) (lf 13490495621) (lf 7584194605) (lf 1753174))) (node (node (lf 79791760605864921497911300) (lf 4094009381) (lf 14027448463) (lf 141304358772929)) (node (lf 1677893651) (lf 132503030800529) (lf 123709622509721) (lf 3473717)) (node (lf 6107144219) (lf 69823350956091) (lf 53332690051105) (lf 3506533)) (node (lf 123708011454621) (lf 127008023060679) (lf 69826438291503) (lf 123708011454621)))) (node (node (node (lf 4630585349) (lf 11544076420) (lf 8560262138234951729288) (lf 141303419363565)) (node (lf 1155085) (lf 7449600047) (lf 101553901283135817486237712) (lf 3383707)) (node (lf 5838675991) (lf 11437260579116744491030) (lf 53332555816989) (lf 3293509)) (node (lf 8117288054694580748428) (lf 140200551833775) (lf 7315431461) (lf 3506547))) (node (node (lf 1543626759) (lf 127005875364007) (lf 6241755205) (lf 1666398938913718322)) (node (lf 1171471) (lf 35737416622097) (lf 8855446076609906966728) (lf 3277083)) (node (lf 118209782145171) (lf 4228341787) (lf 53332690034775) (lf 3342667)) (node (lf 10551960982613844475918) (lf 7121298999747529801888) (lf 130857387475110) (lf 3441023))) (node (node (lf 22541666164743) (lf 8560118009301034107016) (lf 6376005711) (lf 1720444884831944766)) (node (lf 7674566190327676371080) (lf 97318524493969) (lf 12617996332616565440534) (lf 3522857)) (node (lf 101715094446217) (lf 4362575917) (lf 123710025195735) (lf 3318163)) (node (lf 35736342732817) (lf 47834058006599) (lf 892973) (lf 139653412798566))) (node (node (lf 92919001325703) (lf 12685025453) (lf 16040845519) (lf 141303352131776)) (node (lf 1946329093) (lf 483379) (lf 14564270233) (lf 3408183)) (node (lf 120409073885339) (lf 4362592303) (lf 12986944728738600452128) (lf 3424615)) (node (lf 123708011454609) (lf 118211393151111) (lf 140203907735783) (lf 123708011454609)))) (node (node (node (lf 4630814725) (lf 30239321546759) (lf 745549) (lf 9445818464107210014928)) (node (lf 9887797121270329483268) (lf 11879702671) (lf 132506252353743) (lf 3326221)) (node (lf 3691175955) (lf 104465954168998) (lf 6510321693) (lf 3342663)) (node (lf 8117414157133615890572) (lf 11806208975238779502624) (lf 195720318058532) (lf 3187075))) (node (node (lf 9597689991) (lf 1384489) (lf 7315496973) (lf 8523833435)) (node (lf 5301723143) (lf 62125695672361) (lf 6107586579) (lf 3408159)) (node (lf 963870385950048390) (lf 12819325083) (lf 69825498701911) (lf 3277139)) (node (lf 2214830097) (lf 9445602264933327044768) (lf 132506789159081) (lf 85771570872336))) (node (node (lf 40133315338245) (lf 1433773) (lf 7449731143) (lf 140203773386943)) (node (lf 7674638256168252833928) (lf 106114751766697) (lf 999917878962077846) (lf 3260715)) (node (lf 7969714099905612644488) (lf 499741) (lf 140202833862863) (lf 3473761)) (node (lf 53328528744465) (lf 56629748359175) (lf 15906472108) (lf 53328528744465))) (node (node (lf 92918464454789) (lf 11611185293) (lf 53331750412361) (lf 3227907)) (node (lf 10537312403) (lf 3422855189) (lf 6376104027) (lf 3522871)) (node (lf 1286173) (lf 69823216705591) (lf 1585320401323032608) (lf 3244399)) (node (lf 1008911880453030032) (lf 1646665) (lf 140203907735727) (lf 1008911880453030032))))) (node (node (node (node (lf 1204357) (lf 335909) (lf 1477224663142154248) (lf 1974385)) (node (lf 92919001391241) (lf 8707709976289488437388) (lf 62127843418185) (lf 3350935)) (node (lf 702645114753925252) (lf 1387141673934684180) (lf 104576584825608357357961242) (lf 3440961)) (node (lf 85837127663781805736280084) (lf 8523341871) (lf 9445746397716005191888) (lf 3408241))) (node (node (lf 10000375941) (lf 10847144907794660253702) (lf 1794255) (lf 9445818463007429755056)) (node (lf 95118293082253) (lf 12819226767) (lf 132506252353741) (lf 3375385)) (node (lf 5838921751) (lf 106115288719513) (lf 14832853149) (lf 3490121)) (node (lf 6375530511) (lf 1441187618913386528) (lf 1612349146650951718) (lf 3441021))) (node (node (lf 11208351879) (lf 1333091880732491784) (lf 15906480325) (lf 208915397443644)) (node (lf 26940249612297) (lf 62125695639569) (lf 14832672917) (lf 3309863)) (node (lf 10330320810210796666888) (lf 4094124061) (lf 69825364451415) (lf 3490135)) (node (lf 6509830169) (lf 1459208065542299652) (lf 1941613) (lf 1490998))) (node (node (lf 40133852274697) (lf 3288703013) (lf 14027448519) (lf 140203706269886)) (node (lf 10403111059) (lf 132503030833297) (lf 14564384969) (lf 3375413)) (node (lf 1269787) (lf 1564735) (lf 1144036915530088654) (lf 3391845)) (node (lf 123705863938201) (lf 118211393167559) (lf 69826572574799) (lf 123705863938201)))) (node (node (node (lf 872488965) (lf 95119098552453) (lf 114912455598217) (lf 13577312605488510795824)) (node (lf 7379382255801213173892) (lf 4228243495) (lf 53331750363153) (lf 3482023)) (node (lf 47830433718291) (lf 1396149973036711958) (lf 122060556427418) (lf 3547567)) (node (lf 103914386186381) (lf 140200686117047) (lf 9445746397715736690848) (lf 3506545))) (node (node (lf 1543577607) (lf 100616656707719) (lf 6241787981) (lf 811091)) (node (lf 112710479093893) (lf 35737416622121) (lf 123709085524113) (lf 3490073)) (node (lf 100615582834823) (lf 101717040758936) (lf 14832738461) (lf 3244363)) (node (lf 10551960966120767406094) (lf 141300197744817) (lf 1071984270166769830) (lf 3359103))) (node (node (lf 13356032135) (lf 8560081976655523119240) (lf 8707854109071898083468) (lf 2089087)) (node (lf 82209907429036952849072140) (lf 91882494582086001678942224) (lf 1540282755446358038) (lf 3424553)) (node (lf 1261025489527668744) (lf 4362575901) (lf 6376054863) (lf 3178845)) (node (lf 18143888220177) (lf 13758931077) (lf 7584194637) (lf 139652339056726))) (node (node (lf 84122371432583) (lf 7315234853) (lf 14966972615) (lf 141303419248833)) (node (lf 1946329107) (lf 132504104607889) (lf 119311441666201) (lf 3506485)) (node (lf 10404369013426366930962) (lf 35738356211759) (lf 53332689952801) (lf 3539301)) (node (lf 106113677861009) (lf 118210990497927) (lf 13503521126143398363182) (lf 106113677861009)))) (node (node (node (lf 1409392645) (lf 1368103) (lf 8560262142083443769480) (lf 141303419363537)) (node (lf 15944059559941) (lf 7449468943) (lf 123709085573321) (lf 3178761)) (node (lf 30238247673863) (lf 105015777091751) (lf 6241869853) (lf 3342661)) (node (lf 8117414157133615939732) (lf 864796144299327662) (lf 195720318304324) (lf 3539315))) (node (node (lf 2617434119) (lf 127005875298439) (lf 7315497029) (lf 1040507)) (node (lf 1140973575) (lf 62126769446959) (lf 8855378520966094717072) (lf 3490077)) (node (lf 118209782145159) (lf 94905178124558541550665754) (lf 69825498701915) (lf 3359055)) (node (lf 10551960982613441822734) (lf 9445602264933595545776) (lf 132506789404873) (lf 3473791))) (node (node (lf 40133852209159) (lf 385069) (lf 7449747535) (lf 1720444884026638398)) (node (lf 7674638247921714299016) (lf 132503030849705) (lf 122610110881943) (lf 3162411)) (node (lf 119307280490633) (lf 4362575901) (lf 140202833862875) (lf 3375457)) (node (lf 53328528777233) (lf 56630151028807) (lf 132507057627309) (lf 1966192))) (node (node (lf 110511187370119) (lf 11879686285) (lf 14966972559) (lf 3162371)) (node (lf 10182728842672787832836) (lf 417811) (lf 123709622395033) (lf 3424567)) (node (lf 102265051635858) (lf 69823350956079) (lf 1585320401457348640) (lf 3457383)) (node (lf 864779649611399312) (lf 127008023044231) (lf 132507192058063) (lf 864779649611399312)))) (node (node (node (lf 78582687194285503361908741) (lf 56628540153895) (lf 745551) (lf 9445818464107210014896)) (node (lf 9887797121271134789636) (lf 16040468655) (lf 123709085573265) (lf 3457297)) (node (lf 5838659603) (lf 104465954168982) (lf 6241755165) (lf 3375433)) (node (lf 1812127759) (lf 1441187619047702576) (lf 1892455) (lf 3219847))) (node (node (lf 10134560903) (lf 26940786663461) (lf 14027432133) (lf 8523833403)) (node (lf 113809185431687) (lf 35737416605713) (lf 1522266157846519826) (lf 3490079)) (node (lf 1253401) (lf 104466222637210) (lf 6510338135) (lf 3359063)) (node (lf 4362346525) (lf 9445602263833815416992) (lf 131957033582792) (lf 1179664))) (node (node (lf 22541666164741) (lf 1532077) (lf 5302181903) (lf 140754603065566)) (node (lf 1204243) (lf 97318390276241) (lf 122060287959190) (lf 3309867)) (node (lf 7969822190145161576596) (lf 106115557187741) (lf 140202699612375) (lf 3490145)) (node (lf 53330676293657) (lf 56630687948871) (lf 1957999) (lf 53330676293657))) (node (node (lf 110510650499205) (lf 15906218149) (lf 62127843434569) (lf 3252619)) (node (lf 86321931657349) (lf 4093943829) (lf 6241869907) (lf 3391803)) (node (lf 51129237069845) (lf 8523341883) (lf 123710025212113) (lf 3285391)) (node (lf 1351717) (lf 44535120453701) (lf 140203773452495) (lf 1351717))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f6e0df83710741 0x1d6a3eec3d90999 0x15dc3efc6ab0f36 0x1f8e31b86548fc3) (w 0x9f40c947e5870a 0xe4413147e784f6 0x18ac32a438b8716 0x1fae33685908fd3)) (q (w 0x1e1c3b3c7a50ecd 0x1a5439f84d28fdb 0x1fc60a687ef8d4e 0x14fc26947f38a7e) (w 0x1fde2b084da8feb 0x1c7c3fcc7b10e7d 0xc423fec4d30ff7 0x1ddc37d85a50c62))) (q (q (w 0x1d143a3868f0d22 0x1a3e1ec821f09a6 0x1a9c3ffc7b10de5 0xbcc0a4830f1003) (w 0x20162a287e49007 0x1d64403c7a50f45 0x202e2bb86451013 0x194a406c5d30a32)) (q (w 0xcec0bd480f8bc2 0x1a9a408c195033a 0x534409c4cf0ff2 0x18b4187481580ce) (w 0x18cc26748178caa 0x49c179830e9033 0x20763d887ae9037 0x192432a881f8f42)))) (q (q (q (w 0x1e1a410c6370aa2 0x18243228823900e 0x209e0788302904b 0x1fd2414c633069e) (w 0x164c2d047f5822a 0x20b627a87ca9057 0x1cb2417c7a50e09 0xcac3e248318f3e)) (q (w 0x1d5a419c7c90657 0x20de3d788358f62 0x19b42c548398af6 0x1bae3cd86ea9077) (w 0x20f63bb878d0e89 0x198241fc7ff0dcd 0x20d439f48418bea 0x1d7a421c4cd106b))) (q (q (w 0x2116385875f8ec2 0x20bc37448478af6 0x212e3af85789093 0x1382426c7590af1) (w 0x20cc3e0484f87da 0x214e315865090a3 0xdcc32a4855899a 0x21663d8870290af)) (q (w 0x1c0a42dc7b10f41 0x1bac184485d8ffe 0x98a42fc39d0e0e 0xf24264486185ba) (w 0x2196379830c90c7 0x1e12433c4ad0b21 0x21ae3b888698f62 0x1e1a348c6910d6d))))) (q (q (q (q (w 0x1d5439946b78f4a 0x21b612d84210dbe 0x2152437c5fd04c5 0x2a22fc45f08c6) (w 0xd9c18f485587de 0x96c34386e090e3 0x21ce318859a8dc3 0x21d620a843f082d)) (q (w 0x1f1a43bc7a50dd1 0x1d8437748798652 0x1f2c27787cc90f7 0x14bc07e84c890fb) (w 0xe4c131487f8792 0x216642c87ae9103 0x79c0ae4883874a 0x221e3d88770910b))) (q (q (w 0x18f432a48898eca 0x223644485a49117 0x1eba36fc6df04b5 0x5cc287486990d2) (w 0x22463f484ce911f 0x1cfe34a873f0f5e 0x187a3d7c51d0315 0x21741d0489384fe)) (q (w 0x1a543798310912b 0x1bae37587a68de7 0x192244bc79b0f4d 0x226e18488998dd6) (w 0x218a44ec51d0c91 0x75c2bc489f8a5e 0x228e04481629143 0xc32452c3730619)))) (q (q (q (w 0x1e8a453c373112a 0x22a61d0882f905e 0x22ae37487a50d99 0xc02456c0ff02c9) (w 0x22be1ae851d1132 0x17bc21088310ef5 0x1d0e3cd87429063 0x22ce26688b18f6a)) (q (w 0x22d60e683790749 0x1d6c45bc79b0e45 0x22ee2bd84071173 0x1bde3da879b0ded) (w 0x19f245ec655061a 0x22fe00186db0f32 0x1e24367c79b0d9d 0x230e40486489183))) (q (q (w 0xbcc18048c58afa 0x23263148598918f 0xc32465c53d0999 0x81c2cd48cd85e6) (w 0x234641b8654919f 0x15ca342c6870d09 0x20142a287b90ebe 0x234e3fc87a08d0f)) (q (w 0x1bec3a3c7610e8d 0x235e103824091ab 0x22f246cc6370c91 0x22f631b8545070a) (w 0xee246dc8090af9 0x21141d048dd8712 0x210c2bb48df8aee 0x23861a083ba9087)))))) (q (q (q (q (q (w 0xe82471c8a90c91 0x239e18188e59092 0x10a2474c48d0af9 0x189430f84670bae) (w 0x23b6461857691d7 0x23be31282790c39 0x134a478c8350aed 0x23bc2ee48f391aa)) (q (w 0x20bc32348f58c3a 0x23e61a883a711ef 0x134c46ac8d50621 0x1fca47dc11b05e6) (w 0x1d8439347f3822a 0x23f6075819a8e4f 0x53c358c6930d61 0x24062e3861e91ff))) (q (q (w 0xa481c4930af5 0x219233ec67f0cfa 0x1f840a7467f8d2a 0x189422185dc8d2b) (w 0x1a4c36a47e18c3e 0x1bf634986fc8dab 0x1ac432c48d080d 0x241e34986f0920b)) (q (w 0x15f245fc8bf04b5 0x123420148b99172 0x1b6e36d825a9213 0x1912485c6310619) (w 0x18a42cb490d8c56 0x1cbe3978420921f 0x1e2a488c82f0c99 0x244e3ae878b8f1a)))) (q (q (q (w 0x219624688b910c9 0x22e637487a50d51 0x1e4248ac2c511ad 0x1a4e38686130d26) (w 0x1ab4392c78d0e49 0x2466050819c922f 0x246e0a787df0af9 0x53248ec62d0ca9)) (q (w 0x19dc00148019002 0x1c141d346778cf2 0x1b463c686d08cf3 0x74c2bb491f8d5a) (w 0x248e46a84d09243 0x134a492c38f0cc1 0x71c3f949278212 0x1aae3cd86aa8fe7))) (q (q (w 0x24ae0a489298e0e 0xc12496c0eb0291 0x24c60a7892f9172 0x1342499c2f30621) (w 0x24a40a649358c66 0x53249bc06b074e 0xdcc471493980d6 0x3cc0a7493b8c6e)) (q (w 0x24fe1038242927b 0x3624a0c8951199 0x18b43244943814e 0x1e8c4a3c303128b) (w 0x302345c68b0dd2 0xd444a046e98546 0x1abc43d83029283 0x134c41a857a90f7))))) (q (q (q (q (w 0x245e48b814c9293 0x1d8a4a5c06b127d 0x18b418148ff91fe 0x1eac3778946929b) (w 0x253e422857c928f 0x36c06984450969 0x254e1b888cc92a3 0x23b2472c8e50601)) (q (w 0x19124aac35d0382 0xd6c32349578b92 0x12142b949598ba2 0x257619d836292b7) (w 0xe9a4afc2c90745 0x21a430549618586 0x17a415989638ca2 0x20fe41f830292cb))) (q (q (w 0xe9a4b3c3c10991 0x7441d3492b9256 0xde432a496986ae 0x18c42cc496b8aa2) (w 0x1da44b7c30512db 0x1e9c387879b0de2 0x110c30f46f18f5a 0x154426944438c4a)) (q (w 0x18bc2d0497187b2 0xb8c1c5497389a2 0x101a4bac3b9077e 0x178432849778922) (w 0x5ac0b6886c92f3 0x25f63cd87b492f7 0xbc24bfc0a70339 0xef41dc829f04ea)))) (q (q (q (w 0xbc644b8768853f 0x156426d48978c8e 0x260e2aa84da9303 0x2a4c2c13509c1) (w 0x156c3314987826a 0xd841314989871e 0x1ac40a3498b86be 0x1dc642d8770931b)) (q (w 0x164c2e485a30c8e 0x263e0f683be90b7 0x2646026804f0641 0x17b62f585ed10d9) (w 0x1e224c9c62f0b49 0xa8411c47898f36 0x265e0208162932b 0xc8418f89911329))) (q (q (w 0x216a4cac13309c2 0x1f9242dc6370bc2 0x1fb430549998aa2 0xefc1c6898a9337) (w 0x262c46e499d877a 0x267417282db04c6 0x267e250859091bb 0x1dd23b4c79b0ed1)) (q (w 0x1e343bb497d92fa 0x268624e858e8eef 0x268e24e85590b1d 0x26962aa85250b15) (w 0x25ea4d3c0831159 0x172432349a98172 0x26b61e985b49357 0x1daa4d7c3670fc5))))))) (q (q (q (q (q (q (w 0x840af476b8f1a 0x9426449b182c6 0x1c8e3c487229367 0xe241c682e504c5) (w 0x16c23c4c3b9077e 0x8d418e49b587a6 0x26de4c984d0846b 0xc724dcc38904c5)) (q (w 0x139426f49bb871e 0x26263368988937b 0x184a4dfc0430b61 0x10224e0c6451046) (w 0x1a1400149c38922 0x62c04c897a8d0b 0x27024e2c1bd030e 0x8dc19049c18c6e))) (q (q (w 0x27261ec85a6938f 0x22024e5c3791041 0xa9418e4395872a 0x220642c8656854b) (w 0x168a4e6c723080d 0x156c26f49cf8b26 0x1c002813c93a3 0x85c1b3831a93a7)) (q (w 0x1e8c35b860a93ab 0x1e8e2ef86668d6f 0xe8c386c70f0e19 0xd9c18e49d78f76) (w 0xa6614c831a93b3 0x3724edc4910c25 0x164c2d249dd8966 0x16dc20b49df87b2)))) (q (q (q (w 0x1e6c3ba49e1895a 0x97413083648eeb 0xe3414c83bc8f37 0x278e3fd84068533) (w 0xe8e2e489110745 0xde431b89d712d5 0x1b0638786c093af 0x25aa4f0c3f113c1)) (q (w 0xd9c33149e58c6e 0x27941bc888293cf 0x11e02386e89107 0x117a374c11512e1) (w 0x14744aa445f8a9a 0x1a0e341800292ab 0xa33dc67b0005 0x1a2400f40038d02))) (q (q (w 0x7e346801e8d03 0x96a071c6a301c5 0x1b6412d46898dae 0x96e36e825a8d1b) (w 0x108219bc6ff066d 0x1cb421046a38e56 0x1b6639884208daf 0x108236ec7330841)) (q (w 0x1cdc23244218e6a 0x12fe39e84be88cb 0x141a37fc74b0a0d 0x1e4c31a45078e9a) (w 0x1cb63cb86348e57 0x1aea31ac7950c69 0x1ec407146bb8f62 0x11963d8846481c7))))) (q (q (q (q (w 0x1a0237fc7b10dfd 0x1e9419b46818f4a 0x1cae3d2872a866f 0x7a34fc78d0d3d) (w 0x1d84357401f8f1a 0x1afe3b086be8d5f 0x1ae2283c7610a0d 0x1c3c35046b98e1e)) (q (w 0x1a263ce86888d43 0x19ea351c79d0d45 0x1e7c346467b8f3e 0x1b5e3cf86d68d1b) (w 0x1c4a362c7990d89 0x1e6438d470f8f32 0xe3bf80028e27 0x1b6212dc77f04b5))) (q (q (w 0x1d5434d46d98efe 0x1c563aa87148d37 0x1b72341c7550d05 0x1c0436446dd8eaa) (w 0x1a76380869c8d93 0xe72380c20712dd 0x1c6e1b8881b10ba 0xc02398c2070b39)) (q (w 0x2782399c20710e6 0xbd445f473580ee 0xc0c102873785ee 0x1d9c399473d8612) (w 0x4ac005473390ee 0xc023a6c12f0e97 0x1e9c483876912da 0x81c2e486470f5a)))) (q (q (q (w 0xdc4093830e8eab 0x1eec37e830e8ec3 0x49c17983851332 0x1e361ca831e8eff) (w 0x1e4e16485c913b5 0x134c25d83db0cf9 0x152436e4795899e 0xbcc3b047978a9e)) (q (w 0x1e7624e85868f33 0x5a4071479f8aba 0x26a40da40e385ee 0x1e960da80bb0362) (w 0x206a38dc34f0e35 0x184a3d8c2f3107e 0x124c12388739182 0x1662460c2c700ca))) (q (q (w 0xc0431486ed0ed6 0x25be2e482070eaa 0x26e24b8c3910779 0xefc1dc82d905c6) (w 0x1d54316896e9353 0x23a24b7c3410eab 0x42427049b983be 0x278623d80dc93b7)) (q (w 0x201c2cc86290c89 0x20143ec49e98ece 0x27b6246840893d7 0x86e10d8221117d) (w 0x88617182d904c5 0x222a086c10d0cf9 0x1224210488b8a6e 0x87c4e749ef8902)))))) (q (q (q (q (q (w 0x27ce29c857693e3 0x1efa4fac2c5074d 0x20dc2bb49f78442 0x27ee2af842893f3) (w 0x2ca4fec633061d 0xf9c3fb40b38892 0x164c2f085a093ff 0x28403f80dc9403)) (q (w 0x281605380d29407 0x4321bfc37f0ca9 0x44c187410d822e 0x282640e86a6940f) (w 0x282e3dd86c10361 0x1d5c37e881d102d 0x17242cb48178ec6 0x283e31b89aa941b))) (q (q (w 0xefc1da838f0ce1 0x112401483d09423 0x284e31d86488893 0x4dc4c3434b8696) (w 0xa2c1468652930f 0x285e34486e2942b 0x1a8c39c42d185a2 0xfb426d4a19892a)) (q (w 0xf1c34287169437 0x137a50ec01b0e2f 0xa241894a1f89ce 0x9a43264a218516) (w 0x28961a28a129447 0x273a513c0390b49 0x289a514c28d0512 0x10b41e34a27806e)))) (q (q (q (w 0x28b62fa86249457 0x1252517c5930b2d 0x16aa20ec41f083a 0x28c62fa85b707da) (w 0x15042bd84570ca1 0x175413486469467 0x243e4878646946b 0xe8251bc47d080d)) (q (w 0x102251cc34506d6 0x232451a4a3b891e 0x641214a358baa 0x288e1358a22947b) (w 0x198c33385f50ce9 0x2906273884e947f 0x17ba2d9c5f50b65 0xdd41d24a438efa))) (q (q (w 0x125434e873a948b 0xc4224ac433013a 0x1e0c2f7469d8226 0x291e1c586608e77) (w 0x29262db85f50b59 0x292e15782b90dbd 0x1952526c0c101ad 0x137a527c703103a)) (q (w 0x4dc2704a51930e 0x104a52ac3ef14a7 0xfc21484a30792 0x27fc26d84e10abe) (w 0x1c341d04a5787de 0x296e52783a094b3 0x297619182170485 0x297e35587070741))))) (q (q (q (q (w 0xe92494c929029d 0xe2c33148819102 0x1022531c66b14c3 0x291a532c6ad0e4a) (w 0xc4a523c66b05ca 0xbc42cb48019002 0x174c216864514cf 0x27c422e85a494d3)) (q (w 0x110a535c21f0b26 0x17d452385b70bea 0x20744024a6d8cd6 0x29c62738a1a94df) (w 0x1372539c7730b49 0x128c2144a7587a6 0x1bdc4024a778932 0x29ee05080d894f3))) (q (q (w 0x1f8a454c8a911b1 0x18dc47649f993f2 0x1de253fc54514fb 0xd5c47147798dfa) (w 0x23dc1d048e38a3a 0x150429b86dc91ef 0x150429b872e9503 0x19fe33f86ca9507)) (q (w 0x512422c8450aed 0x247c0a64a858d5e 0x2a262e48612950f 0x15da545c6ab0289) (w 0xb6c1314a8d8a3a 0xf4c2714a8f85ca 0x1f7c2bd4a918212 0xefa54ac14f1527)))) (q (q (q (w 0xf9c2144a9785de 0x1c0c3ff830e9533 0x2a761e584189537 0x1744488c911074d) (w 0x1cc20b4a9f86aa 0x105c012841080e7 0x2a8e15486029543 0x182a552c03f0825)) (q (w 0x1e2c2cc89cf047e 0x15dc41b8650954f 0x1942555c5e11553 0x17ec47a4aad8c6e) (w 0x2abe054819c91eb 0x2202558c5fd0cc1 0x28ea559c54506f2 0xad45224a3b80ce))) (q (q (w 0x2ad651483a4948b 0x2ade1e185d30b2d 0x2ae60898371061d 0xc3255dc03b07c5) (w 0xc42186c36f0446 0x1b6c341810d044a 0x1dec2f8436f8dbe 0x2af62a1857a8be3)) (q (w 0x16aa55fc55f09b5 0x191a560c5f50b6e 0x39c0bd4ac386a2 0x774247857a958b) (w 0x2b262458578958f 0x592565c1090635 0x125c2c74acd8206 0x178431b8824959f)))))))) (q (q (q (q (q (q (q (w 0x178431b896295a3 0x11dc02280c092c7 0x2b5623783fa95a7 0x57a56bc5111041) (w 0x17d45234ad98266 0x2b6e02183f8948f 0x22ea4dfc041137d 0x20242bc4add87b2)) (q (w 0x2b8631584ce95bf 0xd442e48a670c99 0x15dc41a84ce94cf 0x2b9609984de95c7) (w 0x25562a2863712a9 0x1382573c62b11d9 0x124c3094ae98266 0x2bb623783f895d7))) (q (q (w 0x1682577c4e109be 0x195a578c5e307ae 0xfc0b24af38bc2 0x18ac5714af582be) (w 0x193257cc8ed15ef 0x264c3ee48db91b6 0x2bee23d80da9327 0x2bf60e6853f0af5)) (q (w 0x134a152c2a90549 0xab430542a987b2 0x2346468857695ff 0x2c0608781190d09) (w 0x2c0e39784210f2a 0x179c1ea845f08c9 0x168222fc81d0ff2 0x2c162698465907a)))) (q (q (q (w 0x1692506c5931419 0x21a43044b07907a 0x2c262f0897910d3 0x270a585c3950cc5) (w 0x221c4b949c380ce 0x1c7c20349738ff2 0x2c3e2568626961b 0x1662588c97d0ca5)) (q (w 0x12e45714b138b26 0x193258ac5130a6a 0x14642e788e91012 0xd5451183a6962f) (w 0x2c66256858e9447 0x46c2684b1b89d6 0x2c7e1a88754963b 0x522590c1d30af9))) (q (q (w 0x17f43324b2381e2 0x2c9e0e58902964b 0x2ca629f81c115c5 0x2cae08283cd0991) (w 0x197a596c4b30b19 0x2bc4084b2f8bea 0x2cce2ae86649663 0x1dba59ac49f0b1d)) (q (w 0x11bc2704b37920e 0x205c2bb4b3989be 0x205e0ef83710226 0x91a503c2f3140d) (w 0x1dac2cd4b3b8d9a 0xfcc3fb4b3d8dda 0x2a6e54d83a0967f 0x215a5a0c52b0b15))))) (q (q (q (q (w 0x1d1c31a4b438c6e 0x2d161c28a068c6b 0x137a5a3c1ed0b19 0x5ea5a4c4db009a) (w 0xfd426e4b4b8a1a 0xdc40e683a487eb 0x2d3e35f86fa969b 0x18225a8c04b09c1)) (q (w 0x5323f6c5970fda 0x2a8c3314b5380ce 0xbcc1814aa38cbe 0x240e0ee890296ab) (w 0x162a5abc1c70aed 0x2d3c1874b5989ca 0x14ac2c64b4f8362 0x2d760e283a096b7))) (q (q (w 0x156c2c34b5f86e2 0xa6e14d862296c3 0x5721fac13107e9 0x155c2874b6380a2) (w 0x11a4235866496cb 0x2da6041841296cf 0xc3a5b5c1f30b1d 0x22dc3834b6d86e6)) (q (w 0x2dc641c865696df 0x3725b9c109061d 0x2dde2558b758152 0x170a5bcc4990c49) (w 0xfa420b45c3847a 0x2df60ec83a096f7 0x136a5bfc53f0aed 0xd9c1914b8187f2)))) (q (q (q (w 0x2e1608181609707 0x58a5c3c4ad0831 0x2e2e0978b8980ee 0x2ba25c6c38f0635) (w 0x10942b24b8f8086 0x2e4e04681629723 0x3a25cac6c50451 0xd441d0417382e6)) (q (w 0x1fe03f8412972f 0x19a4211849d11e9 0x2e6640c831091eb 0xfea430c2d310c1) (w 0x104420c84710086 0x46c40c830e9737 0x2c8a5cec7f90ffe 0x1cdc1814b238376))) (q (q (w 0x18dc1ae889c8e6f 0x123c0e5857a913b 0x9be137864c973f 0x2e8615584790c05) (w 0x21dc1ad826f0601 0x9841b1426f900e 0x114c1f24ba384ba 0x2e9e2e48598974b)) (q (w 0x134a04fc43d013d 0x20f61ec89df107a 0x2ea628e835711d9 0x1fca52fca5f0291) (w 0xe825d5c06b07b2 0x4cc5204bad837e 0x214e42984ce975f 0xef25d8cb8f02c5)))))) (q (q (q (q (q (w 0x14f43284bb383e6 0x123c45d4bb58c6e 0x19ac2fa87e0976f 0x2eee0e38b7e9773) (w 0x9525bcc5fb16f1 0x13dc4334bbd841e 0x259e075896690cf 0x28cc229862b1195)) (q (w 0x2efe23d857a9467 0x163a427c12d109d 0x13225e0c1f10966 0xc7a224c19d0892) (w 0x2f0e193838f0266 0x25e25e2c0511175 0x13bc427497d92fa 0x1cd627b8734909f))) (q (q (w 0x38a3cfc6690f3d 0x6fc38d40e381de 0x29160e48a448e37 0x29a2471c1d911c5) (w 0x139c52b4a69885e 0x2ace0e68ab294af 0x2a7a51ac2671469 0x153422f4a9f8582)) (q (w 0x22c3df445f88fe 0x1e40054bc78f8a 0x3942704bc98f8a 0x233e2c988ce9797) (w 0x22fa5e6c55d0cbd 0xa2c19980e1144e 0xc4412083050602 0x1bf436a8907119a)))) (q (q (q (w 0xc02199c21f05e6 0x241c199824104d2 0xcce10f82f30daa 0x28a414a867f0481) (w 0x1a0a33fc9f1043e 0xc4400d8a2701c2 0x1d9c3ff83050b36 0xbcc36686cb10ee)) (q (w 0x27c610f82070b26 0x241c19980110609 0x10dc1e3433385e6 0x166c2cc80150802) (w 0x27c412183330ede 0x87c2d286df0e2a 0x81c179867f0b26 0x190425e872c8cff))) (q (q (w 0x1cbc38783c6897b 0x1c5a396c4370c83 0x9ac33f872d097a 0x166c2cc8401086e) (w 0x90453583330ede 0x87c2d282430066 0x83418242418b26 0x10063348b2c8667)) (q (w 0x10de3ff87f91731 0x168a25ecb3d0609 0x172446d47179216 0xf642d0472d891a) (w 0x52a4f8c5931217 0x13c42c34a278236 0x43c2674a29895a 0x14ac0f6859094d7))))) (q (q (q (q (w 0x2cb633784ad09e2 0x165a59ec3d909a1 0x2e6631783c30b96 0x2f3e27981f302c9) (w 0x1f3e2a2853f0f9d 0x224241ac83509a5 0x22460938551070a 0x2b425e8c8c91355)) (q (w 0x72c3de4ad18b92 0x14b42c647bd8382 0xa4c3084bd3894e 0x1d9c3804bd58512) (w 0x2f6641c897897af 0x1fa5edc3ed1305 0x151c328407f879a 0x15242674bdd8c7a))) (q (q (w 0x15344364bdf822a 0x7140a64be18a8e 0x10bc2bb4be3822a 0x14242b14be58af6) (w 0x2fa623e886c97cf 0x1f325aec37916b9 0x165a5f5c7c109d2 0x2a2cbc86d0786)) (q (w 0x89a5f6c0f901fe 0x6ca363c6830d8e 0x159201ac1b1006a 0x15143f141b18a12) (w 0xffc2d2450986f2 0x1ecc3b385930b36 0x1eea1ffc7b50eea 0xde42848a5994b2)))) (q (q (q (w 0x5ec0cd4509839a 0x1b433b869697df 0x1a5e246861080db 0x2a325f8c6850841) (w 0x262c4c74a8d83b2 0x2fce0f483ba931f 0xc125fac13509bd 0x2fe61798bf7840e)) (q (w 0x2fee0f984ed0b21 0x2ff614282830339 0x2ffe351874f0a41 0x1ec11080a301a5) (w 0x14ec29a872e8443 0x300e1ca86669803 0xdc4187885d0fb5 0x40c27a84c8980b))) (q (q (w 0x842094c07879a 0x26b2604c3cd0992 0x46c18749ad842e 0x4542674c0b85e6) (w 0x81c1234c0d8aa2 0x1cbc38983e4981f 0x304e09983209823 0x30560b180e502c9)) (q (w 0x203a60bc21f1199 0x70c0a6480f8c6e 0x169e53a85a69833 0xc041be82710cfd) (w 0x1ffc43b82f3182e 0x1d9c2cc86cb110e 0x29d62c982070d9a 0x20c60dc103179d))))))) (q (q (q (q (q (q (w 0x307e2888966983b 0xc02610c1f50b21 0x81c17982471156 0x309608d84369847) (w 0x249a613c2170b59 0x182a493c32307a6 0x12ec3954c298b92 0x48609084ce9857)) (q (w 0x2b624cbc04b132d 0x3ec0b04ad9864e 0x4cc0b14c2d825a 0x30c607c800a985f) (w 0x30ce0f18bed02b9 0x16624fec9fd1639 0x1b82136c26d04e2 0xe7a61ac343069a))) (q (q (w 0x2d245c04c379092 0x30ee10283009873 0x264a61ec35510d9 0x4a44db499387b2) (w 0x77c1d249b787c2 0x31060358246987f 0x572621c1330645 0x2b2a56dc4e115b6)) (q (w 0x13c5a84acb86ce 0x1fe4443899296a3 0x311637087829327 0x21b2623c04f07f1) (w 0x222433f45e58bca 0xd6c1a482071626 0x302a624c5c90eaa 0xd444d54895912a)))) (q (q (q (w 0x203c3d988070c6e 0x1fe459e4c4b86e6 0x313e28985ec989b 0x1dd4589823f0b45) (w 0x1da45534c518ece 0x1e843d387a9110e 0x14f42b94aa78b26 0x57a62ac48d18a7)) (q (w 0x21141d34c578202 0x17342e5886c908b 0x24a649483a68b9b 0x184a459c8b312f1) (w 0x1dd44854c59890e 0x25e445987b50c5e 0x58a459c3d90bc2 0x81c180406f80de))) (q (q (w 0x23fe47f88e89217 0xfe262dc6f7101d 0x81c5d34c5d8092 0x3b41b74ba78b26) (w 0x31860768bf098bf 0x1942631c2f50601 0xf1a632c5410bd6 0x28d445f4c6781e6)) (q (w 0x31ae3418a4a98d3 0x1b92636ca4b074d 0xb3c03080570cf6 0x31be0358408859f) (w 0x19f2638c4af0b11 0x27ba639c6db043a 0x31d62bb857b0a26 0x31de31d83490c8d))))) (q (q (q (q (w 0x18dc4bc4c7990da 0x31f60ef8b9698f7 0xcda490c51d1241 0x1a34361433785ea) (w 0x3206336866498ff 0x1b7a63fcc7f044d 0x188a641c37706da 0x18a42d14c858966)) (q (w 0x32262f08979190f 0x14fc09388190ec1 0x322e14a86108ec3 0x3de33b86a501ed) (w 0x168a33bc225136d 0xc02352c28f052a 0x241c1cf88cd047e 0x57a11fc70d0dfa))) (q (q (w 0x11ec20949b789d2 0x323e2468572991b 0x315a5c9c4ef1725 0x80c36f4c5783ca) (w 0x175432342038dba 0x91c14482289923 0x1941234c938486 0x325e01d8242992b)) (q (w 0xc2264cc63b0c8d 0xc2264dc207069e 0x104264ec34d0416 0xd1464c4c9f8b6e) (w 0x2e361938b8c868b 0xc7a5cacb950db5 0x2bca64cc327071e 0x98a4eacc8913aa)))) (q (q (q (w 0xc7c650c389071a 0x28f60088a3c9947 0x1822652c6c31925 0x1b6a653c45308ba) (w 0x18fc1bf42b18562 0x914149860c86ff 0x79c433460d8566 0x32a6193815e90cf)) (q (w 0x32ae15e82b30db5 0x318a158c2bb0561 0xdd436d42bb8692 0x1b241144c6386d6) (w 0x1b261ea83d90842 0x325a58cc4f71631 0xbc1214cad8066 0x32b665684d1006e))) (q (q (w 0x198a657c2f70d09 0xacc3094cb1871e 0x104a659c6090be6 0x17f44c54cb58116) (w 0xefc16e838a996f 0x21841de4cb98772 0x28401548618716 0x32f61a8864c9977)) (q (w 0x1b7a65fc62d0601 0x1922660c343069a 0xf6c2684cc3997e 0x331e2c9859a998b) (w 0x592664c5df0cc9 0x17242ce4ccb810e 0x333607381968b3b 0x32e41af836110c1)))))) (q (q (q (q (q (w 0x45459148618cda 0x33160928cc49973 0x11bc667c4710cbd 0x19a4597446f87f6) (w 0x89e147822699a3 0x194a669c4f71715 0x12742c64cd58bd2 0x336633788dc99af)) (q (w 0x100a66dc5e90c15 0x244c3084403885e 0x12841e5841299bb 0x208e41189aa99bf) (w 0x10a2670c5f90b59 0x12a42144ce38a4a 0x14b42144ce5893e 0x2c72673c55d0aae))) (q (q (w 0x12cc2c84b07960e 0x117c1ea8b0c963b 0xe8e16483a2961b 0x1e42674c1e90769) (w 0x285466d4ceb8e1a 0x12041ef8948942b 0x71c5714cdb8a76 0x33b667583a495c7)) (q (w 0x194a571c53f15c5 0x115c3054cef8526 0x1ac45f14cf18c26 0x2996532814c99e7) (w 0x338a4f1c05713c5 0x15742144ce38a5a 0x17f43f04cf58aae 0xfea67bc98b06c2)))) (q (q (q (w 0x33e620a841908ce 0x2c1267dc3d91401 0x10a2582c54d07be 0x22e40a44cfd8942) (w 0x273e58889ce99ff 0x10a2588c9910015 0x18a42324d0188e6 0x119645983d90fba)) (q (w 0x1642681c67d18c5 0x70c3df4d05894e 0x342625186269a0f 0x2182685c1c50291) (w 0x262c1df486183da 0xf7c5f84d0d83ca 0xb241d24d0f87c2 0x1c8c3044d1183c2))) (q (q (w 0xb7c16a82629a27 0x34562ef85ac85ab 0x1f1a68bc2c1074d 0xb245754d19824e) (w 0x23861b388e095d7 0x11920dbc16f036d 0x1a9c0a444658bc2 0x342e08a8d0a9a37)) (q (w 0x244e30489130af5 0x133a68ec8870481 0xf6c49148d591aa 0x1b5468e4d1f843a) (w 0x81c2cc876f0eca 0x16ba68ec2f30b26 0x276448e45f78bee 0x348e45c814a9a43))))) (q (q (q (q (w 0x2a692c5e910d9 0x20746444d2780ee 0x26c4e24c89910e 0x22e4184409b8316) (w 0xfa61f485f6938b 0x349a2fbc5b70f95 0x5d42874d278106 0x34ae3b58b129a53)) (q (w 0x24fa696c8591239 0x2c4a697c051042e 0x1d04656499b9336 0x1bdc5794cad8d9a) (w 0x1540a64af3982e 0x34ce15b8cc09a63 0xe9a2f2c5e30bc9 0x8041804847908e))) (q (q (w 0x66614281989a6b 0x239a48cc0ff1231 0x4a468f4d2d9a5a 0x2ce01480b29a3f) (w 0x138a5edc4eb17b5 0x13a45724d378abe 0xfa62db83e89a73 0x2f7a616c4e91859)) (q (w 0x7b466c4bdf8972 0x34ee2a28b2699b3 0x902586c47f1619 0xf6c3644241840e) (w 0x33de3358cf68d93 0x8823d2c1bd0f49 0x454571422183de 0x289e0358a2695c7)))) (q (q (q (w 0x902695cd2b0dd9 0x206a69ec8870da2 0x125c2144d3f8dee 0x1de42d24d418942) (w 0x350e0e881488b4b 0x17ca379c6f30d4d 0x8141824c45988a 0x34b669683a09a8b)) (q (w 0x46c58386311245 0xb0415b86e0960f 0x1fe44da88ca9a8f 0x26d61ca831c9197) (w 0x352668581151025 0x522498c2071261 0x33fc18248139026 0x204a6a5c2f7021e))) (q (q (w 0x522087c4bb021e 0x83439b47ef8fde 0x2f5a409cc9d0612 0xc41144bd790ee) (w 0x15ea114c915048e 0x1f7c0a4491599ba 0x1ac2468a948fbf 0x28ce519857a993b)) (q (w 0x33761d08d330749 0x8146494d339906 0x284082819c9927 0x11a623480da9a9b) (w 0x1822685cd0b0f91 0xde46964d4f890e 0x320e1608c829aa3 0xd9c2ef89270b5d))))))))) (q (q (q (q (q (q (q (q (w 0x232c31587e90ca2 0x232e40e87f90a7a 0x249e1d08c83074d 0x2f7421085cb1a9d) (w 0xd1c1ac86de9907 0x12e45cc872e9a9f 0xf426a9c4cf0f2a 0x542cd4d55887e)) (q (w 0x249c12b8cc09aaf 0xbd418142579a66 0xf4c2ef85b4924f 0x1fe440e84d310a6) (w 0x356607e800a9a67 0xd341848267074d 0x1fe440e88909ab7 0xdc40e288949123))) (q (q (w 0x1e5422e8a42912b 0x1fc2521c4d310a6 0x32926aec05707b6 0x4646984ca58cf6) (w 0x357608c8d5c9a63 0x214c26782950fd1 0x1fa63fc881d1486 0x10a2521c2c118c5)) (q (w 0xbcc55c4d5f911e 0x2a4e549814c9573 0xf44014802501a9 0xa625c84ce804b) (w 0x4943ca4d618a8e 0x12ec0904d638cfa 0x123416288468243 0x10fc2358428908f)))) (q (q (q (w 0x1ccc4b383089acb 0x1cee370873a92cf 0x22ae12388ab0611 0x58c0af805101d6) (w 0x1cf6016873c9acf 0x242a61bcc371215 0xbdc50e4d6985e6 0x3ec0054d6b8612)) (q (w 0x35be10f84369adb 0x1ddc5fb80f50481 0x1bd437c88770da2 0x21dc4144d7185e6) (w 0x3c465c8d490d52 0x52445c8b549053 0x35ce1e08a2e9a93 0x3c443dc87b0291))) (q (q (w 0x35d6179811b03a6 0x21dc3fc88190605 0x35de0a486a90d4e 0x206a6b7c1271add) (w 0x23ce1c2812711e6 0x1d863ff87f90ec1 0x35e63df80670f95 0xe6612e825f0731)) (q (w 0x1b544838a3d17ed 0x81c68e8b130ede 0x206251ec21f05e6 0x2fda68ec6a70ff2) (w 0x35ee07881d319fe 0x53a6bec28905a1 0x27161a780f1138a 0x101a68dc4371a35))))) (q (q (q (q (w 0x18bc2d24917922e 0x18cc2d2c9230622 0x111c2644923960e 0x35fe1e08730960f) (w 0x2f8a6c0c557165d 0xf142cd4d8380d6 0x46c6a442098412 0x23ce2a888f28b37)) (q (w 0x248a6c2c1151aed 0x7cc3f549238236 0xf6449147eb89e6 0x125c2c34d87843e) (w 0x3940834d8989e2 0x13c425085869b17 0x20fe41f8c0a9b1b 0x363e5ce86a717c5))) (q (q (w 0x2712497c92f144d 0x1c6a4e2c1d1040e 0x18143114d918586 0xb1c0328b3a9b27) (w 0x1fe41e989fc9677 0x85c35385af0ffe 0x27f608d8801029a 0x2dfa6cac2af0749)) (q (w 0xddc6ca4b7f839a 0x1d863b0875686ef 0x365627a80890831 0x365e0f783270779) (w 0x1196459862b08c9 0x22ce3ca811f1ac5 0x81c4858d6b0e65 0x2c0602f8b009ac7)))) (q (q (q (w 0x20aa6b5c05f1279 0x28ca6ccc5e307be 0x2fda519c81d0ff2 0xae41d34d9b943a) (w 0xa542f7435386a6 0x17845ee46518ca2 0x36761c3865697bb 0x354a6cfc1031ad9)) (q (w 0xa4c2f84d5387aa 0x17c64f889df0dae 0x1a1224dc49b16f5 0x2c4a4f8c0f301da) (w 0x8346ab42f985f2 0x1d7c5df4b7b927a 0x154431587dc977f 0x25ae40e87f912d6))) (q (q (w 0x2eb26abc1f10b11 0xf842694bad869e 0x12ec53541198232 0x29ae0f58c708977) (w 0xcfa638c2c71929 0x354c269433f8712 0x38607080f6992b 0x11926a9c34f0a11)) (q (w 0x1d8457e4da18a7a 0xe9c424890a8ec3 0x19e2424c1d9069e 0x1dfc3e346798e66) (w 0x2e0a6d2c7d91b47 0x1743404da7842e 0x8341e280f5012e 0x18fc1be865480bb)))))) (q (q (q (q (q (w 0x156c27584da8c7f 0xe3c33588408d03 0x36ae2ad89bc9b53 0x29c26d6c35111ed) (w 0x20c5c24daf8ab6 0x36c627284da970b 0x137c1b385330cad 0xde46d64db38636)) (q (w 0xd744764dad838a 0x15e26dac1d30a3a 0x8646394db78a86 0x1cbc28b80f698e7) (w 0xb144244db98cfa 0x27621e809c9093 0xc426ddc51d0e59 0x3b40798c73021a))) (q (q (w 0x88c4e7410d85e6 0x240432549cf8706 0xcec0c681769203 0x33ac307418d81ce) (w 0x183e5a483f88677 0x32c2675c04f0645 0xf9c26d4dbd8aae 0x24fc14482469b7f)) (q (w 0x36fa6e0c20700d6 0x2b3a6dfc55909d6 0x3062567c4eb0ab2 0x156459a4dc380ca) (w 0x37160028138966b 0x16aa6bac35d1ae9 0x5226e3c5ff07e6 0x248a6e4c14d0022)))) (q (q (q (w 0x1b6a6e5c22507c2 0xb9c06e4dcd944a 0x31443da4dcf8962 0x31ec2f089630f66) (w 0x33624b1c5c90b26 0xd6c69a4c51864e 0x374609a80e89a6b 0x237a6e9c3510a11)) (q (w 0x237e0df853f0a3a 0x2bf429f89930ead 0x375e2f286089bab 0x2adc59e85030be1) (w 0x11543b387f9110e 0x53448b86a90d4e 0x140e1ec85930fe2 0x7b42f8c98b0771))) (q (q (w 0x4ee072813a967b 0xe7a41fc2f3107d 0x12344a44dd986a2 0x13b42c74ddb87b2) (w 0x100e21a84029bbb 0x377e26485110c99 0x4cc69c8aed09c1 0x16546ef4aed89d2)) (q (w 0x116c43645958782 0x377e375889c88b7 0xfe26f0c3f909c5 0x14a44cf4de388ce) (w 0x203c5658972933f 0x15ca565c81d0bc2 0x156c6ee4de58a86 0x33b434b4ddd8cda))))) (q (q (q (q (w 0x33b61ea84d28d2f 0xb2a6f3c35d0ea9 0x4e42714a17942e 0x37ae2f08ab29bd3) (w 0x16862d18abb0b41 0x21dc3b3896d0665 0x34f437645a3841a 0x13224b6c2f30dce)) (q (w 0xe145794abb8a56 0x18dc411860a95e7 0x162a411c5c90bc2 0xe9a69ec5550a46) (w 0x2a6a0edc2c903b6 0x32d26f6c2f306a2 0x26343b14cb5895e 0xd6c1058cbe931b))) (q (q (w 0x28544364cbf92b2 0x2aee2798aba9bdf 0x2d226f8c5591691 0x7cc41d4df38aaa) (w 0x220e0e488829077 0x1f626fac62b09a1 0x12cc6104df78efe 0x3b433d4c218cde)) (q (w 0x164c3528ab48cf7 0x201c4a2890a956b 0x7844b0494590ee 0x21dc4038cc292c3) (w 0xb0c0e483a69987 0x37ee28f886c9bf3 0x15f26feca87048d 0x38062428dff8a32)))) (q (q (q (w 0x24ca549c06b1525 0xbcc4974933843e 0x37423680d2925f 0x1d62702c1e91c07) (w 0xb644c54e079986 0x23961a888e485b3 0x253e247894f12c1 0x382610f83d90b49)) (q (w 0x376a705c2c51bb1 0x212c3774e0d8a7e 0x37d66fa86449097 0x383e29d847d1291) (w 0x894379c6f30299 0x18b44d54e1180ae 0x241c3d483011c27 0x1724589876f0ed6))) (q (q (w 0x385e1c086c69c2b 0x2a1e0358a87127d 0x386629785270851 0x137a1f9c3f31301) (w 0x14a46824e1b8aaa 0x3876650831c9a0b 0x387e07280e70325 0x3886078835d0611)) (q (w 0x5ee0ce850b02f5 0x15da711c34918e5 0x25740ce47cf8f9e 0x7541d3495d832a) (w 0xc9c5d84e2586ae 0x1ea470983069763 0x2c4c3b7876b120e 0x87c4464e138b92))))))) (q (q (q (q (q (q (w 0x25b2446c593119e 0xbcc485888d078a 0x2aee0808aba911b 0x9a613482670611) (w 0xbcc0e880f111cd 0x2d0c23086529c4f 0x3bc01b881d1b72 0x2a6c28f87030032)) (q (w 0x24ec1d088e511ce 0x389c31b82f3114e 0x28b2453c35706e6 0x175c6844e278cd2) (w 0x108c21385309a13 0x29f629e8a7c8a63 0x2cc6212852d1661 0x22a2714c2ab0181))) (q (q (w 0x207c4ab48a986f2 0x1982715c6370fca 0x7c458e429f853e 0x220e1618882963b) (w 0x1b5c541863d12f1 0x41a31ec7190e26 0x1dd438b4107800a 0x7a454b47178dfa)) (q (w 0x12440e18a649507 0x38b616e8214952f 0x187630e82db0c09 0x15ca717c3f714a5) (w 0x262c1dd48c39186 0x38ce5b3858e9c63 0x25c60f289711a19 0x1ed230ec61d0c4d)))) (q (q (q (w 0x1c5e32987bb0e2e 0x20742d0c63d0b41 0xaf4309463d910e 0x267416c89a8857b) (w 0x1f7e3ef857c85b3 0x38a2307c60f157d 0x15c33e447988f2 0x103c1e84d0d80c2)) (q (w 0x2b92207c4c9087e 0x19ac5974ae589de 0x119e23387f69c53 0x15ea3fbc4931141) (w 0x1372450c545038e 0x1dc20944dd9532 0x2e462118b9080ef 0x2fca71ac0af089d))) (q (q (w 0x194432a4bf385de 0x150423e85728ca3 0x94c71682509c6f 0xfde1fb84e09c5b) (w 0x321271cc1350641 0x2a62642c2ef0cde 0x40c4d94e3b9c36 0x38f602184e09367)) (q (w 0x37271fc53910d9 0x1822720c1ef05de 0x404442486b90d6 0x2d5e2a28b56910b) (w 0x41a721c66f1a09 0x7745a941078012 0xe9c1ba8c3c96a7 0x30f60ef8a39187e))))) (q (q (q (q (w 0x2af261fc1eb0b11 0x21bc6014e4588fa 0x391e15380c090df 0x243e3b38807121d) (w 0x39262e486090f0e 0x392e1e689871481 0x79c00380ff1661 0x19ee079867a9663)) (q (w 0x2ea2519c53d1465 0x2942274ba983b2 0x4446814e4d879e 0x44433e4e4f8216) (w 0xdac3444e518216 0x7ac5ad4e5386ea 0xe9c52183a09cab 0xe3c1da4e579a1a))) (q (q (w 0xb0c7124e59864e 0x2e1627a8b849cb7 0x128e1e484a30831 0x1934145843110d9) (w 0x288c51283a70742 0x39760fa8b34944b 0x2fa2200c1eb0801 0x2f942bb857b0a26)) (q (w 0xc3c113831097d3 0xe7c1358646844f 0xa54556426b86aa 0x14a42144e5f8fc6) (w 0x9cc04e4e618a46 0x88612f8220813b 0x3632139c1e31231 0x7cc6ee49198a52)))) (q (q (q (w 0x221627988849b1b 0x9025d8c12f1761 0x17ac582424185e6 0x2c161ea8e0e8bd7) (w 0x346a6a5c0ed1a95 0xd5c46f4d1b8236 0x2b6e59c8ada91bf 0x384254bc067152d)) (q (w 0x7844a74117822e 0x26e0de809a83c3 0x218a4a7c8771ac5 0xa740604d6381fa) (w 0xcfa14ec0dd01aa 0x360219fc98b02ea 0x291c7134d818cd2 0x2d1e3368b469bbb))) (q (q (w 0x383e31c84fd0c91 0x21664f2885916b9 0x2c605885d7089d 0x97c13086031805) (w 0x2409a8de09807 0x384631b89569bc3 0x12f2413c35d104d 0x90c4b680150022)) (q (w 0xbcc10f8a75118e 0x2d22008c2070b26 0x15642c440158ab6 0x2a14377449f893e) (w 0x25b60f88cca897b 0x363a53ac2f311cd 0x902542c37100d6 0x1bd443b8bf701e6)))))) (q (q (q (q (q (w 0xc4437c87770da2 0x363e2958b2a9997 0x28ca5dec0851779 0x28ce35386b10ec6) (w 0xfea14fc38f053d 0x19ac5164e278b6e 0x4c42778b88945b 0x13b409689d09713)) (q (w 0x1a56035869493a3 0x2c060a48b01029d 0xae41aa85d51221 0x10844f78dfe86ab) (w 0x244663a853b0a6a 0x177263ac10102c9 0x397a226c285089a 0x19a45144dff8a7a))) (q (q (w 0x38961648e249453 0x1ca451c1ef1145 0x1c54515407387e2 0x18bc10443f18dbe) (w 0x1c561ea8a368413 0x1ffc3fc8935061d 0xf3e1e784c8926b 0x3a251bc0851539)) (q (w 0x2246194a9d82ce 0xd5c6dd4c3387de 0x20d45bf4dbb83b2 0xf5445d48358a7e) (w 0x4547064e6388fa 0x26be4d7831c9c1b 0x36f2732c50d0ccd 0x14745904e678cda)))) (q (q (q (w 0x39a623e857a9643 0x343a735c3d31069 0x10c43224e6d9b92 0x39b2218c5190ae6) (w 0x71c3fa81150976 0x4542694e6d8a7e 0x218416c829e9cdf 0x174415e429f8cda)) (q (w 0x21862fd8bcc857b 0x30fa5e6c43f0991 0x109c5514e718a56 0x31762398c5c9ce7) (w 0x2682457c637115d 0x157466b49a18aba 0x39d62ab883a99af 0x377625685b71bb9))) (q (q (w 0x37c66f98df10851 0x34f273bc01b0c81 0x14fc5494d3d89ca 0x1fe464a4e79838e) (w 0x48c07b4e7b8ece 0x39f654d8019023a 0xdc417988e511ce 0x61400b809e9cff)) (q (w 0x28406b401784e2 0x6162b089fa813f 0x2a138ce4b0829 0x14a41e749fb87ee) (w 0xfde09883f69c97 0x332a740c1051ab1 0x81c7104ccb843e 0x29e653c8b449d07))))) (q (q (q (q (w 0xbcc0788cff104d 0x171c6958e2099ff 0x377e6ef8e209a57 0x2152665c2f31995) (w 0x2d02742c55f111e 0x1bdc3f24b4183da 0x35fc26446f7968a 0x2a6bfc5110c86)) (q (w 0x13bc42783ed00ee 0x3a1e2af84de80ef 0x218a744c5231075 0x213c4ca48638a52) (w 0x2e245c989b10016 0x32a24cac13309de 0x2e2627a8b8b1b3e 0x10625c5c2f71855))) (q (q (w 0x302401083ed0b82 0x13ac25085291c96 0x30743a54b93879a 0x7cc1938cd31712) (w 0x28dc5de85dc8e97 0xc9417585bd161e 0x342251bc4ad0cde 0x389c66f4b8985ca)) (q (w 0x1427b8083170e 0xc6a041c3cb0846 0x2612020c041007e 0x261627581351c76) (w 0xe3454785d71b25 0x2a3e21183891942 0x16f45c489871945 0x218a5c3c66f064a)))) (q (q (q (w 0x17d4492486389e2 0xd840bd8192924b 0x64e12f80ad02f7 0x2b9a5c4c38710d9) (w 0x313a573cb290382 0xcec1d34b298a32 0x2ef60798c608677 0x2b0a60ece070aed)) (q (w 0x155c3314c2b8c5a 0x31863758ac2989f 0x1cb2478c8f109a5 0x27b266fc35103be) (w 0xf1407985a30e42 0x2a0412b49ed80c2 0xb1c4398c7084af 0x2f5c0758d7e90e7))) (q (q (w 0x2a06103876713d2 0x1642684c96510d9 0x14d44054d7f8952 0x31841814d938c72) (w 0x31861a886330c56 0xa7a615cc2b0605 0x21dc4b3429f83da 0x14444a24967840e)) (q (w 0xe3411a4e0792ce 0xae41578be8846b 0x14fc0e68a39074e 0x27ee4c389fa871b) (w 0x39e2488c6851221 0xdb461b4e3b822a 0x2a1a1c2f50686 0x59457a812b00f6)))))))) (q (q (q (q (q (q (q (w 0x201c5e84e7982be 0x35425e8c5c90ece 0x224c3f04d51838a 0xa5614a873a8fc3) (w 0x224e0a286af128d 0x2122745c2830bb9 0x14d4014484985e6 0x2cde59b859c8053)) (q (w 0x39ee3c38e7b0f09 0xf3a676cced1605 0x2d521e7c4291c32 0xf6c48b4e8d86a2) (w 0x4a41ed84d29d1f 0x144c31c88c28253 0x16bc6b284169187 0x73473f45af882a))) (q (q (w 0x256463c4d6586a2 0x3a461b88a9a98f3 0x2cca749c1310015 0xbcc11f4b338bfe) (w 0x20c41578c36847f 0x194c27e843b08c2 0x165a230c6471686 0x118446c426d84da)) (q (w 0x18dc11f87ad0f76 0x137a11fc35105e6 0xd6c71144619d26 0x137a5a1c3010b2f) (w 0x2342230c461025a 0x388e2a283850382 0x1724487859517a1 0xdcc11f4595900e)))) (q (q (q (w 0x23264648ac2847f 0x80a3b0c48d0ec1 0x18a430985990912 0x222c42b863f0b9a) (w 0x179c40e87670f16 0x1c0c38287090bd2 0xdcc16283a51102 0x18fe6a08aa08407)) (q (w 0x16be01f804b0b5d 0x10a242bc1eb1afd 0x7ac42b89a5166a 0x22062548c3e90af) (w 0x1c52445c5e716e1 0x1ff629d83d50ffa 0x1a5e14482930d2d 0x18449e88b90665))) (q (q (w 0x504188433381e6 0x1b2c43b87ff17ee 0x1ac179893f0d9a 0x22e66918bf68283) (w 0x22e2550c6f11c21 0x184a561c0f300be 0xc42216c731085a 0xbcc37e89071686)) (q (w 0x1dac3d688c8966b 0xd4418086ed120e 0x5340768d0c9193 0x22e603588b89687) (w 0x22e454380ed0b2d 0x2f461798113038e 0x2f4461fc8771ad1 0x71c56189390d52))))) (q (q (q (q (w 0x2cea5e8c2f30226 0xdc46f64b3b97ae 0x191c3758b549aff 0x17a44348cd48dd7) (w 0x34340a648698706 0x434103892e99ab 0x1ffc18882190db6 0x209a086c2f30236)) (q (w 0x1baa497c0f11a46 0x3522375c0f106ba 0x5045434d238376 0x1cbc27e864b0b2e) (w 0x347c268867d07aa 0x16641e186290c5e 0x1dbc3d68c950e62 0x81c0768b350e92))) (q (q (w 0xbcc2e488b91586 0x34d408641418236 0xd9c41f410d85e6 0x136c6678c3889a3) (w 0x283a2cbc55b09b7 0x2cd663d8ac3903e 0x28bc63b820d07e1 0x172458989cf1612)) (q (w 0x18dc4ac87670bc2 0xfc663d87b3100e 0x273e5a2838518b5 0x18f21b9c3731bd9) (w 0x255c41287a10912 0x18dc2c985e10b92 0x15ac43585a08c7b 0x31ec632863d0a32)))) (q (q (q (w 0x17842e486370b26 0x18f61e68cf88b43 0x33fa412c0071b89 0xd9c3d8486b8376) (w 0x316e40f8e108f63 0x17ec32f45a18b42 0x33e6080889e999f 0x2dd265bccb70cc1)) (q (w 0x358a5bac1e905de 0x34a67fc52f09ce 0x28846454d1f88f2 0x322e65b8bf29443) (w 0x287c2738b2b130d 0x26de08089b6996f 0x358e03080f30295 0x250c06980431bc5))) (q (q (w 0x28926e2cc5d014e 0x6fc4534e0f9c1e 0x17f414d86609d2b 0x24f6686893c8537) (w 0x183a734c53b1cd1 0x23b2307c4270abe 0x21b274bc6390a26 0x2ad43d482c1068a)) (q (w 0x1c143b9876b074e 0xd162e48595145e 0x2ad62e9848b11b5 0x238c0ec862d11cd) (w 0x40c7254e99869e 0x119c6c64e4b89e6 0x3a6e25580dc88cf 0x35fa74ec4ed0c1d)))))) (q (q (q (q (q (w 0xa642f84d7f824e 0x9144d684068533 0xc261008308848b 0x10a22f8cdc110d9) (w 0x1ac47f4e9f8a5e 0x35160798d4491ff 0x15741c7866d1c65 0x22c2dd849a9c67)) (q (w 0x254078818a8937 0x27d43e24ea181aa 0x1f4c6b984129d47 0x1f0c750849b08e6) (w 0x11cc71287be88e7 0x1c3435c87691d46 0x398432687ad0f4e 0x172427885890a22))) (q (q (w 0x1f0c0e883570fae 0x1c1471244738f92 0x1f243e183570b2a 0x38962788d738f7e) (w 0x2c0738b831759 0x1cc118850f079a 0x1f1c73084290832 0x3a8c5af849b0b76)) (q (w 0x33d427885950e0a 0x1f240e8835710c6 0x82c3528dfa80e7 0x2eb45338d991472) (w 0x29443e680f11c26 0x132427d83c1079a 0x7444318e610852 0x2d7c3e387730b26)))) (q (q (q (w 0x13c43e985950e0a 0xd1224dc7c906ae 0x1ea4326851f0a2e 0xd5c2e48a2f0ed6) (w 0xf9c237434583a2 0x1324209858507d6 0x126c22883450782 0x11cc71280730fa6)) (q (w 0x33d43eb84f10f82 0x1ce3e487c310c6 0x3a8c1a2c5950e09 0x13c46b984f10116) (w 0x1f243e181d106ae 0x1cc2578d728117 0x1f5c27887c10116 0x1efc1a281da80e7))) (q (q (w 0x33d4278852b14d6 0x1cc1a887c910c6 0x1ce3eb87c10f92 0xd74045c0f10f61) (w 0x1a043e387cd0cc6 0x13242c38dbd0816 0x2d043e18e610852 0x19b44318cf509e2)) (q (w 0x1bbc348809a86af 0x3c441f8b550702 0x1f3465887c706ba 0x11445a087c31b7e) (w 0x7d43df8d890a22 0x19b41ab84970b1e 0x1cc4318cf509e2 0x81c59d40738f82))))) (q (q (q (q (w 0xd5e35080d08137 0x39ca1f5c50b02f1 0x163c58d8d4117b6 0x33f42c8440b8ab6) (w 0x2b3c2758ce3134a 0x11ce56187e288df 0x1f5c3e282c512d1 0x2da403b44978f92)) (q (w 0x394039407787da 0x36ac00a8a290016 0x82c70a449b8ab6 0x2b7c44e450b86b6) (w 0x2cac6ac46818a3a 0x155c29284008f63 0x299e27389fe8a4b 0x30aa567c62b1751))) (q (q (w 0x1f3258dc877100e 0x20a6299855b1052 0x1f2c0a280e31a19 0x1f346d58a710212) (w 0xb0463188291a16 0x25a43548c610736 0x3c458d87050742 0x18dc3ec86e703a2)) (q (w 0x1eb4326851d0fa2 0x18b41a78827120e 0x1f5c334884081c7 0x1c141d0836701c6) (w 0x1f440e880f11636 0x241c3d6864d0a3a 0x1f641a7862d104e 0x342c3e640e38c6e)))) (q (q (q (w 0x20a633486630ab6 0x33d456a83c91969 0xfea59dc4f10ab6 0x2cc01384130936) (w 0x2e8430180d704ba 0x2f1c0838b3b0cce 0x1f2c2788073095e 0x1efc436845115e2)) (q (w 0x125c0ed82c113ea 0x38c3e988290fae 0x1aa41cd817d027e 0xa2c15683670ee6) (w 0x2c6c38283a112d2 0x18e431481d101e2 0x1f6428f85110c76 0x193428e87d10c6e))) (q (q (w 0xd3c41389070f5a 0x156c51440b38c5a 0xa2e12e8a4c81c7 0xc8c10b896714e5) (w 0x19bc5c38a8f0f8a 0x1f4c2c98b350fae 0x1c4c484a106ba 0xf4c5fa853301ca)) (q (w 0x218c2758bcb07da 0x33fc3e189890fb2 0x2c6c787c2892f 0x1f6224dc4eb14aa) (w 0x260c6a046039312 0x2802414c4eb1812 0x1f4c1e98a0f0ee2 0x2a3c52e477187da))))))) (q (q (q (q (q (q (w 0x81c4b384290d9a 0x1f142aa84d900ca 0x308451b85870f7e 0x1dc43eb84ad0cde) (w 0x180c3278dbf07da 0x126c1ae8c070f82 0x20a42758a550016 0x126e2758a550016)) (q (w 0x125e24d84971309 0xd443ec8d510f81 0x1f2407580fb0937 0x2614299855b10c6) (w 0x180e24b84eb17ea 0x393416a828b0bb5 0x7dc6018021004e 0x2b942c4800b1726))) (q (q (w 0x156c6d780e3196e 0x125c6df84eb14aa 0xa2e43184a10c06 0x1f0422785c71b59) (w 0x2c31b8c07004e 0x218c3e4828b0fb2 0x13ac52a84a10792 0x19ca145c603092e)) (q (w 0x7dc06b861b1806 0xb562c385890832 0x300c0fb86730b15 0x30416a84ad095e) (w 0x84013817704c2 0x10a426485550a1e 0x29546c78c07079a 0x180c24b8dbf09d6)))) (q (q (q (w 0x13ac52a800b0516 0x2f6c21440218c06 0x866df828b0042 0x36fc2148bdb0fa5) (w 0x104c01f800a84c3 0x29041f6882901ca 0x12841e488630fa6 0x1382130c4eb04c2)) (q (w 0xb561f7828b954a 0x3940058c070271 0xf2416a88630042 0x1f1a227c4eb0942) (w 0x14cc3eb87d907e2 0xff42278dab137a 0x35b2130c2610042 0x1ffc5a243f1980e))) (q (q (w 0x113e17988270dce 0x1f643e387b10f86 0x98407180210f82 0x12841e482d507e2) (w 0x1382071c86309d6 0x4e4130ce1b1532 0x38c01084eb1be2 0x13ac07282608043)) (q (w 0x2a010c02101c6 0x301c07184eb1be2 0x10a2010c02101f6 0xf3400540e58aaa) (w 0x38c0108df10992 0x39c287402189d6 0x84214855509be 0x8627580e31b7e))))) (q (q (q (q (w 0x13ac2148a991301 0x8601085290a46 0x38e32f83b10ccd 0x32a2130c55f0cbd) (w 0x1b5465242d58e9a 0xfc65f6815a8763 0x97c3df89f71409 0x5ee12f817a892f)) (q (w 0x87610e81230621 0x156c6c684411075 0xbcc1a78a9a8943 0x19ac16d83b68bb7) (w 0x1c5c3bb8c8685b7 0x21744a946038df2 0x12d414e461b8fb6 0x2844088427084a))) (q (q (w 0x78c003800501fe 0x233c00d824081ff 0x305a00dc2f317ee 0x272a120c21f0c06) (w 0x354c3e1429d86a2 0xd7428e868a896b 0x1c5e0d081448c07 0x2ac2026c04d19d5)) (q (w 0x1d7c5bf47718cd6 0x1f32414c64d0f56 0x19b42c749818a7e 0x14fc3e8498399ea) (w 0x2c0469889f0930b 0x27de5ef8e6c93eb 0x1abc3af8dc91221 0x173c4868ae29223)))) (q (q (q (w 0x464488490d8a32 0x202448649118e8e 0x214a486c53f17ca 0x214e40e87f90a7a) (w 0x2ffa502c4f114d5 0x16422a5c54b0aa6 0x15141bf4a37881e 0x29762978aae949b)) (q (w 0x176e1b881270bb5 0x29664f2837914b1 0x355a539c47f0c11 0x2f546434a8f89da) (w 0x11541a88e0e9537 0x32406583a688ab 0x32e1a08d488193 0x1f32552cdf70f99))) (q (q (w 0x25b2154c7cb0552 0xb243e287bf10f2 0x6fc2ed4879858a 0x25b64be8a008bb7) (w 0x23324bec37b1035 0xe0c3ff881d19de 0x1f4038800a919b 0xb1406980718f8a)) (q (w 0x207c4f24a01855a 0x1764143481f941e 0x2fa47228e3e8bb3 0x75e0eb88da9563) (w 0x2ee2a980bb0365 0x104a505ca0b0ca9 0x9543e24ae394ee 0x213c40287d484ab)))))) (q (q (q (q (q (w 0x215427047d58016 0x2c09887cb10fa 0x2c060968e9295cb 0x388a037c1ef00dd) (w 0x18dc3e387c30a3a 0x2b9e28e8ae69677 0x1a0203ac0750f89 0x11b406046818a8a)) (q (w 0x974171822101ba 0x2fea110c07b03de 0x2bb212ec52d094e 0x81c455446d9762) (w 0xd7428e864c9157 0x138458887c696bf 0x2c46616800b0262 0x92c0ff884b060d))) (q (q (w 0x1f1471685bf05d6 0xd7428e848f111a 0x1f4c57287bf0fa2 0x14cc1e988550f86) (w 0x132c5a48b5109c2 0xfdc58882f3185a 0x7cc0dc806f18ae 0x4c40b080eb02c6)) (q (w 0x4c612887c480df 0x175c31184411799 0x2b96093843684a3 0xe9c1b682b90dc1) (w 0xdb61bb8c350742 0x3821bbc4ed08cd 0x77c49b40e18032 0x17fe2ff866688cf)))) (q (q (q (w 0x1f020e2c1c50f81 0x1f4a49bc7c303a2 0x2c463ec87d712c6 0x148c2798e750731) (w 0x2d863348b6096d3 0x1f125bfc0c101b1 0x11472345bd8b7a 0x2e4e3348cd6970f)) (q (w 0x267a1e7c105079d 0x14b4440499f89e2 0x22062558b748a5b 0x286a502c52b1409) (w 0x13ac2054a1b8ac2 0x128627684a08817 0x1dc216dc39105b5 0x7a416c47718722))) (q (q (w 0x1de277807685b3 0x30ca110c0050441 0x14ec7314b7589de 0x2c6e1a88b1a9743) (w 0x364a5d4c6371b59 0xa3c34b4bcb8a26 0x24360e3890c8d2f 0x381a216c5cb0859)) (q (w 0xb743e245cb9502 0xb7e16f87c485bb 0x1f12170c2e10f89 0xb4c3e2420f841e) (w 0xba617487c485a7 0x1f12175c2eb0f89 0x16ec3e245b98b72 0xc9619287c48b77))))) (q (q (q (q (w 0x1f12176c2ed0f89 0x21c3e242d785ae 0x23604687c4810f 0x1f12040c0810f89) (w 0x1e43e2407d80fa 0xca619487c480f3 0x1f12124c2490f89 0x8b43e2422b8456)) (q (w 0x8ce11987c4845b 0x1f12118c2310f89 0x8bc3e24085810a 0x93612687c4845f) (w 0x1f12125c24b0f89 0x93c3e2425384a6 0x8e611e8238849f 0x842109c23d0425))) (q (q (w 0x8f42e24211847a 0x170611e85c08b8b 0x24a048c23d0121 0x8f41984093847a) (w 0xcbe11e832e8663 0x27ca11ec23d0659 0xbac129432d8a26 0x16c611885b08f8b)) (q (w 0x27ce04685bd0829 0x75a540c32b12e1 0x27ca0ebc35d0a3a 0x16463549f389ea) (w 0x2fa61a8893a80b3 0x303c15d803718d1 0x1ac103894b1b82 0x90c51a8d7c806f)))) (q (q (q (w 0x19a42cb4247848e 0x2fd619283bc8b2f 0x2fee1568c0f05d5 0x28417681eb13b9) (w 0x300e0e38e0c93bb 0xec1ec8d630d8d 0x52c00983049813 0xc943e24c2b81e6)) (q (w 0xc741078ca08f8b 0x304a619c3250262 0x8bc0054c138652 0x31861768e9a986b) (w 0x98a40bc545102d 0x235a634c2e105ae 0x137202cc93f00b2 0x108c26587cb10fa))) (q (q (w 0x21745a644dd884e 0x21761b882c5182e 0x5845f683ef15d1 0xca404684ef0266) (w 0x21f62408db687df 0x18f600284f50c79 0x1f2c3e683d91cdd 0x3962ac80e495d3)) (q (w 0x26ee11883251375 0x2d3637786af1a15 0x25da635c55108c9 0x25de3e587bf1af2) (w 0x14cc2ef838b1901 0x1ba473789730fb2 0x32063fc83d9022a 0x321e29981150fe1)))))))))) (q (q (q (q (q (q (q (w 0x3622f1c5e314e5 0x3162539c0dd007a 0x1b8c29082cb0b9e 0x316637086890ea6) (w 0x19b465acda50f99 0x32a607d8ca8996f 0x2a60dc0811835 0x335e60a8163025e)) (q (w 0x2a654c12b1951 0xc82020ccd70082 0x33ae1188d330212 0x33be66b80750015) (w 0x22cc00080631925 0x2ec461840018d8a 0xc9c0f28ad91362 0x2d4457740638266))) (q (q (w 0x172a5a8c1330636 0x1d40374bb18b92 0x8bc09b831a9927 0x33f60438162826f) (w 0x58c0af8b8f1861 0x68c32a4c318266 0xc0c0c3862d0342 0x3b417b83048cab)) (q (w 0x2fd61c78bf49a67 0x3a126abce191655 0x299c6ab8abf0a4e 0x356619388dc8a4f) (w 0x18820b8c17101d1 0x2c2dc817118d2 0x29d26b9c5f507ee 0x8e418e4a7586e2)))) (q (q (q (w 0x26ac075894c9afb 0x35a4a6c8070b2a 0x8bc5c64d898956 0xfb4138412f825e) (w 0x85c2d342718b76 0x20744ea8db30a66 0x1ba2d3c5e1110e 0x1be1938005171e)) (q (w 0x2756002832b1925 0x4c416e8c330429 0x4c62dd823104a6 0x38f2566cacd19ad) (w 0xa8411c403f807e 0xa8609a8e39063e 0x4ac0f7809102c1 0x2e36193800b1952))) (q (q (w 0x8c45c7c5b904a5 0x30a414988d69867 0x28c11042938566 0x8861a489268147) (w 0x235e15e8c450c11 0xc82493c12b1931 0x1a9422d4c29845e 0x17b4329882b155a)) (q (w 0x166222dc6370b26 0x225c329c5d50416 0x192a352c35b0baa 0x1d9c403859905fe) (w 0xf3a325c62f0c56 0x12c11c482b89ae 0xbac17289b51946 0x8e61c783b705b6))))) (q (q (q (q (w 0x8e244bc9071ad1 0xc9409b4c93864a 0x8bc3e24137871e 0x2a1a6c7c0790b7a) (w 0x8ac18e4a87842e 0xb6e3cd82da9b27 0x33862dc822d19c1 0x347a3cec5590f39)) (q (w 0x2e0268fc00500fa 0x13225c0c55b002a 0x28c5304d999aaa 0x36342508461096e) (w 0x29862ad837709da 0x36c433284711701 0x10a2238c55b09ca 0x249c71980411c96))) (q (q (w 0xe3c279832703e6 0x30242694b819cce 0x7cc1df4c098976 0x313c2144d8d8656) (w 0xcac5d94da59666 0xddc74e84289767 0x268421443778942 0x341419c836516d2)) (q (w 0x7cc4b88d8d1766 0x128617584f30656 0x10a24d0c1ed1c61 0xbac5168443093a) (w 0x2da62fa8d810b72 0x10a25b5c4f316d5 0x148c2144dad9a0a 0x2dac682858b093a)))) (q (q (q (w 0x35f224ec4f303e6 0xef402082eb000a 0x33ba6becca9064e 0x7cc65483271836) (w 0x34f46d64cef89e6 0x10a26d6c4e51346 0x7cc4d189a504ba 0x162c2918d4084bb)) (q (w 0x267c67a84f10b1e 0x1d4040800a8a47 0x9e413f825480eb 0xc841078c3484f3) (w 0x393c3418cdc8b1f 0x268e1e98402933f 0x30f44d2cd470841 0x30f623e8de4986b))) (q (q (w 0x10a2617c329185d 0x29cc06d80a9017e 0x357c6f440bf99ca 0xfe6213842507f2) (w 0x351e16080611c9d 0x27824e4c2171391 0x163c12a49e18142 0x364c4c5458f8f1a)) (q (w 0xa7a6c9c38f1926 0x190c6eb429f864a 0x22b26d7c5130a32 0x120455e48ad83ca) (w 0x6b429c816e957b 0x269c66b41ad836a 0x79c0468329036b 0xba46744cd789ee)))))) (q (q (q (q (q (w 0xef41698b3c99d3 0x4cc2c742d383da 0x163e192808d124e 0x2afc50d88750851) (w 0xfb42dd808d09de 0x1d46348c3290eb 0xc8418e812b0726 0x2cba1c9c2310652)) (q (w 0x16b259ec6690ab6 0x1e8c30445ad8462 0x9846e384288f47 0x2982634c5f50cd6) (w 0x36ce3368b6910ea 0x16e416b822d04a5 0x16e42218c6885af 0x31a6175866b0bea))) (q (q (w 0xe0409481210d8d 0x36de29f8b268d8f 0x2aba662ccc51a05 0x102c5304aaf83c6) (w 0x10a2205c66d03e6 0x1dc2308abf0796 0xf2e27783ed1436 0x230a530ce011561)) (q (w 0x2e5436483490a6a 0xf6c1ec848d17aa 0xaf624682bd1296 0x173c63b860d11ad) (w 0x241438a83d9057a 0xaf6403848d00d6 0x284a364c38f1b2d 0xdac55847158692)))) (q (q (q (w 0x2a8e5338aa29427 0x394427189a30e5d 0x19c16749a38212 0x2f563c58dae859f) (w 0x267a61aca391869 0x30b442a499f8216 0x4cc0468b8509c2 0x138a681c4e70652)) (q (w 0x592623cc470096 0x7a44a84d9781c6 0x36be10a824a92a3 0x199a6dec66d0cc5) (w 0xb7c0694d1f9a3e 0x31860548c6085bf 0x149c42a887f1531 0x36fe53384e71aae))) (q (q (w 0x136a5fac66b17e9 0x13940108b3d0cd2 0x375e3368b409b8f 0x2a557c101155d) (w 0x21c61681650206 0x379627481b90f7a 0xc7a6f4ce3913f5 0xc7a6f8c4c909ae)) (q (w 0x3a046f84dfb930e 0xa6c4c54df19c32 0x7942648449088e 0x4045e6866b0202) (w 0x234251429b8a5e 0x13642d54bcd8b7a 0x132421f84471ae6 0x10a429783cf0202))))) (q (q (q (q (w 0x16e427485610abe 0xfb464f44d98bea 0x327e11885b28b57 0x110420787b11b15) (w 0x105420885af010a 0xf2427383ed1482 0x304a220c5bb082b 0xcac1da45af8462)) (q (w 0x2e0c48e432b83ca 0x15bc1b684209707 0x21b21b6c537090a 0x1f022b7c5ed1b3a) (w 0x15044454d738652 0x356a445cb711a4a 0x7f25b8c70d120e 0x27e00280c1013e))) (q (q (w 0xbd468689a51251 0x2692494c72f05ee 0x24ae52f892b06d6 0x2a692ca510f8d) (w 0x23926adc0fb07ee 0x367653a83711cfa 0x294a706c3511cfd 0x1f1c6b98aed1322)) (q (w 0x132c5f587c11c1a 0x2c0469483ce9323 0xe4c67084df072e 0x2fac26c8a3f167e) (w 0x1f1a1cbc4cb0f82 0xe5c4c88e0d07de 0x15a41cd87c1039a 0x44c74843978f86)))) (q (q (q (w 0x77c1a887c705e6 0x1366288851d072e 0x27c15182a70645 0xbb4255807d01ae) (w 0x1c057881103fa 0x2c45df870a813f 0x77c1b3839518fa 0x28e4522886c815f)) (q (w 0x1d8c45d870d07ae 0x12ac2bd87bf1af2 0x98c13280b108f6 0x8ac117800b02e2) (w 0x130c04f80af0646 0x4fc2b4839b098a 0x61429987cb03be 0x1f4c26b85610abe))) (q (q (w 0x2be5a18a5e813f 0x2dec722872f1346 0x1d9c45b86ab0ebe 0x31f438287070e16) (w 0x77c289851906a2 0xf5c2a18bc48163 0x83c436802b08fa 0x34a44378265015a)) (q (w 0xc8a015ce350852 0xac4c3800b188e 0x17ec30a86171bc2 0xdd41b586630cce) (w 0x130c2c980b106ce 0x1f2c3e981df098a 0x1f0c1cb84d9013e 0x144428c85130a3a))))))) (q (q (q (q (q (w 0x42c49e8e508057 0x1d7c722872f015e 0x31f4383870b0d56 0x2bba04fc1df06a2) (w 0xf3c4c384e1009a 0x199a057c60f0ac2 0x2bc52883cf0bf6 0xac04f860f06ce)) (q (w 0x144c28c87cb09b2 0x14743ec83970f86 0x227c214402b8a22 0x295c4ff85270f62) (w 0x16b43e340af89ce 0x16e43e5809f06e2 0xe5c057802b0bea 0x144c28c85110fb2))) (q (q (w 0xae6e9851d0f86 0x1f1c1b881cd172d 0x1efc04381e3185e 0x1654382878715d6) (w 0x1f045f581010b92 0x2c63eb83510996 0xe9c4d285c90bc5 0x1d8c3ae870d0f16)) (q (w 0x332419d417186d6 0x15ec2e689a50a66 0x5c43e941fd957a 0xc8c415898682e3) (w 0x5c411886630abe 0x1c341d389a508a2 0xdac3e381fd0ec6 0x1f641b3837106ea)))) (q (q (q (w 0x12341a88509013e 0x1f2c05881df0fae 0x3ac53a87c68163 0x10a4270889f130e) (w 0x1f644ff8dbf0a4e 0x2cac2738509039a 0x19d4058817189ce 0x146428987c30056)) (q (w 0xe6c288851d06a2 0x6462f402b8ad2 0x231c74683690582 0x241c63e83a7061a) (w 0xbcc1a8870d0dfa 0x2a4c6b58e4e8163 0x1d8c23e85430d62 0xdd40ef8a1310da))) (q (q (w 0x1e320fec09f06d6 0x99415c84670212 0x27c1b887c703fa 0xe6c09f833106a2) (w 0xc366e987d88547 0x572151c7cb0546 0x1f1c0998c431a5e 0x7341d0836706e2)) (q (w 0x1efc191c1e306a2 0x1ccc38286cd12c2 0x2fac08084c90782 0xd4426582a30f82) (w 0x144c1a887c302e2 0xac288851d0a32 0x5c644b876e8057 0x2ea452d843b0a95))))) (q (q (q (q (w 0xd443e081c506f2 0xa8e015817d0c6e 0x2e8c198c0c11401 0x112444786130142) (w 0x127c672847b1aaa 0x76c3df8e7103d6 0x17242ca87050f0e 0x371c74087d70992)) (q (w 0xa8c3ec855b002a 0x144401084e506a2 0x1f0401587d10736 0x2fc050800a8547) (w 0x1c405fc1eb1c06 0x37405484288677 0x1c40f58ce50676 0x5246a3814e80e3))) (q (q (w 0x1c1435483a1074e 0x2a45398b7e8677 0x12cc24f8a8f01ca 0xe7c6fc82ad0f7e) (w 0x2e8c1a88e070e0a 0xe6c27680210892 0x19a43ec83790202 0x296a1b4c1e71b5a)) (q (w 0x21c1b5c7bf0392 0x15541e78b01110a 0x18dc27685330ab2 0x7241b9439786f2) (w 0x12cc3e381090f7e 0xe5c2c48d39137a 0x19a41a887d906d2 0xda60f384ed1b5a)))) (q (q (w 0xde41b5808718c1 0x156c07287d90c6e 0xdae1a881e70a66 0xac3e883690545) (w 0x19cc42b43738a22 0xdcc2ad84ed0736 0xa8c01587d10a22 0x130e58f87d6872f)) (q (w 0x35cc61844c586e6 0x20743f244d7827e 0x135c3e383a50e06 0x1efc0e482c9098a) (w 0x1f645988379072e 0x13b4299855b01ca 0xac3e882a303ce 0x1cbc3730fae)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8052963453100858569074884066328617),(1,220453289377796),(8,572013781551865897),(10,1148541614534877319),(11,1207024627612819469),(13,108211996324561212200640553),(15,128450877253388956818538501),(16,15101255881),(18,62871669792371028689821838),(20,1540284404982276118),(21,118204010307649),(26,10551960982613844508679),(27,63145551100262931361456788573318692868),(31,118761685328007),(32,534847527736942039470343078020),(35,13825794191),(38,109414159147143),(44,732882568551491050625887780868),(46,1878041178734206981),(49,7969961819877565243545),(54,21762140573662811898560516),(55,7969961819877565210759),(56,68010120926458884320796712),(57,9408920465210988494996),(58,84122438541352),(59,8523364150336397279385),(60,110510113611816),(62,79723788017704),(63,7969930299079226695813),(64,84121834528808),(65,72846082630497610763542661),(66,110510113595432),(67,84122371432488),(69,7047048082313670008857),(70,110511187370024),(72,7379346223155702169641),(73,7379382251952721133609),(77,4169450571959780933649),(78,1207024624592855044),(79,29319771881901733423071257),(81,869289846107152517),(87,9408924966062776721565),(88,1072090229976009595422668750873),(89,554002132156784665),(93,86442881931259165788028945),(95,557138911773334887366260826248),(100,11806281034482084618249),(101,6973116975435579834388),(112,1365185175439756402694),(113,1148548761762930849),(114,123710025162956),(123,1033125766064871882756),(127,4868332968512300235693847414374533),(131,85772108734599),(134,1022631562947896697000917540889),(135,3468379716618840866835),(139,31132533327436932286980103),(140,12618036868861837647879),(144,1540282755446136851),(148,12617996332615961337863),(151,9408708772935536533544),(152,69822882543158361513328680),(155,9408807857626910089256),(157,963853893275656326),(160,4169356013961805635609),(184,196266852540457),(185,986374640124461203),(189,58337054090517623159799948),(194,140202699579596),(198,103914654621847),(201,58337054090517623159799941),(204,71636972226331059244212378),(214,47525620728998080338904898745546194958),(216,1144037465621504206),(218,534850852282945979700842012808),(219,47525620721578902731620965680362438670),(226,10201079841),(235,486442091438907409),(237,11806425149670160539665),(240,29319845655362830996938769),(254,240187571256539000200591908889),(257,314470925711982427501008068640),(260,1603327101975732229),(263,95118829854760),(264,11544076329),(265,11074043945),(269,31131979875570177766735876),(270,1396146124410396679),(272,20670013460),(275,767611684168060962188527058950),(276,49187399152270639773761567246894047268),(277,100617059360808),(278,127005338427432),(279,100616522227752),(280,127005875298344),(281,127004801294376),(282,1040437629144195247),(284,633902378027481710916028268727),(286,105565532897321),(287,4685977453959947149353),(288,4685968447310246895657),(290,6653363282440613867338033996832776),(291,63145551070496759498940565697562017800),(292,128105520898088),(293,6789194543930004275240),(294,8560118009300832780328),(295,8560081975006121230376),(296,633898146676369551473140670612),(297,8560118009300832550952),(298,8560118009300698333224),(299,792320012706817202465853153312),(301,220455974060076),(302,633898146196754211055391187097),(304,1153061708313092311),(308,169328079380500),(309,14020966714974589665325),(310,7220805243570483658877189371674670),(311,229254348816429),(312,69823436044569110450864168),(313,8117414155484079988869),(316,8744801627218558124072),(325,65289927296000907242143879),(329,1657487398176940073),(330,33854018585804027585839148),(332,633883637795502617563149607062),(333,631422265786092509336582725785),(334,69825163092033),(335,77077876451004021784944680),(336,69521167556555819269013545),(337,968360241748746305),(338,131403989049519),(340,12618536826695666352150),(344,1783457341564592145),(349,20670013476),(350,4650206324042094278847692664151046946476597273),(359,2271810629665761341916591599796233),(360,33852284393686771224117264),(361,77379554359468630515884072),(362,65289115526649130328948868),(363,8892371076208741384232),(364,9445602261634724896913),(365,9408924951217289158812),(366,106114751766568),(367,52291945309536319553208360),(368,132503030833192),(372,106114751537192),(373,132504104607784),(374,132503030603816),(376,3121509),(380,1603340847884509235),(388,1387141673599180820),(390,17046446145),(401,435610615476178111182054253637922768560169),(402,106115288719400),(404,101717107744808),(405,58337681405927364815429672),(406,193520556793888),(407,101717040627753),(408,34231150426917562831850779555003899953),(409,328790262736429061),(411,15385134030717192724506),(413,1030000267533357903715126943764),(415,8080543201829485658269),(417,571992890763771945),(418,1445774237574766652),(421,208913383776285),(425,11806208965891655467037),(426,414366902866223136),(427,130869171668525777130995720),(436,72846082657524703133114433),(437,596755109241122832508730744872),(438,6490685539258469394116162760482857),(439,51509674068472335329081600336944316420),(441,1085485718233129025),(443,77077507516134643362963609),(447,210015244501051),(453,140200686117036),(454,871606505301537087466731175977),(457,9408924972107942797352),(458,140200551833772),(459,1004420924940460097),(460,139650796011693),(465,34155548897790901409284113),(472,8782535914471198871096259996860420),(485,77077544396111992436891801),(487,981903479848280197),(500,1085494517682479270),(501,121508518396059),(503,7933005275836059951144),(504,55616491367525793297137798),(505,1040455223477985487),(506,8191327264457945718919),(507,1040450275608043655),(508,38219808118508155924010562862451982470),(511,14130669875758255882276),(512,77077913344508114605678737),(513,1477231810236194886),(517,9408920465211928354969),(519,8117540284860613075076),(522,574474001738247995158714056744),(526,12396716470724299653136),(528,224306412503116),(534,13578406981845148631081),(536,14021110830164813267021),(539,15237433991081509568534),(544,69823509831547605520416808),(545,9445818464106941358256),(548,66498889973067737440952468),(550,1941645),(551,69822679588889),(554,114859759207489493281546272),(557,945894393560822954301036380204),(559,15237582624165011775561),(560,999917878961709188),(562,4685981958111276752969),(563,240182432915918712263783161878),(564,67405252188283597323616392),(566,569517707998534894164766883993),(567,9445746393866438967453),(568,77380661330765482835902654),(569,572019281391763516),(572,16040190086),(586,277323052425788736680382013444),(587,58337054090517622757064720),(589,1143997874544582676),(590,9445818456959444590745),(591,68010194893611054184792209),(592,633902378027459192917488508968),(593,8892375597402568597640),(602,85770430586945),(605,1540282755445891091),(606,11400231966485950660616),(607,1801489334743490578),(609,16106659881),(610,968360237789093929),(616,7047048082313669976084),(619,534855083486317558314568810536),(621,77380661330763833635692744),(622,8191322756456647934024),(641,2555860939761960315924824438521864),(643,129661795582611912733114394),(644,69825498456124),(645,7584145453),(657,1153061707440529568),(658,9408924968811823866001),(659,9408825884671951315101),(662,8302034751047588880529),(664,123160135065756),(695,7748194936498224836867085530775596),(711,5172588918096583639253396860641320),(714,1878119801802334268),(715,77077913367027761742012616),(717,3210003715041821663252),(718,195720653602852),(720,38387564200849228763414600),(721,229255422312453),(722,31133049903827740552118294),(723,8377170021391663199715618162876519),(725,72846304000439192561197252),(727,1040449723704746024),(728,1044962120432017448),(729,9408924972660920205478),(732,132506789404712),(733,128108608430120),(734,132506789158952),(736,131957033582633),(737,128108541313065),(738,131957033336873),(741,229262670790697),(742,4169455102501000265774),(748,72543076295233322559504524),(749,47833118335005),(754,34156250045217882449068076),(757,4685936919365754150934),(758,38387490413869084560539692),(760,6003816095464823530317002570014745),(763,132506789404744),(767,1148544913472348350),(769,229254684188692),(774,911213333594141958286417928200),(775,9408875425917187055816),(781,292766964819214365),(782,5192925804921273141655915116216513),(794,1544801748974714930),(798,70126184003803229971349637),(799,70125999554385140944257157),(800,3320765255824928448516),(805,1878060424416092181),(808,945896811412547764048678862926),(809,23891558445),(810,63476884484075986748987266635114143764),(827,13209409044479287418887),(828,2509049960988848496672),(829,216055712751622),(830,218254266122244),(831,13208332659427186671657),(832,572010484358971421),(833,222652312633348),(834,224851335888900),(835,572010485164671031),(836,213858904293420),(837,229254348898324),(838,216057927548972),(839,31133308234815862091358230),(840,3514653),(841,1445717610041311280),(842,240188780772654411993527296020),(843,34155733401262083918848032),(845,3318029),(846,1396146124410372121),(847,3481873),(848,3547409),(849,213861052039244),(850,8188084269),(855,3514649),(856,3547417),(859,1715933587817988144),(860,3547421),(861,3383583),(863,3514655),(864,3547423),(866,3252519),(867,56826565858343750252757496089574432772),(868,77380661164109204261380241),(871,3449129),(872,3481897),(874,3547433),(875,216060075294796),(876,220458121805900),(877,217707194990636),(878,222657145061452),(879,222105241501740),(880,224854020571180),(884,12618144960200697258009),(885,549498531858325529),(888,209464213143572),(889,16624574865262901811396616),(891,69825297047577),(894,3547447),(895,124826092304153396034289690),(896,1603450799382667284),(902,3547457),(903,3252549),(905,3252551),(906,25502122043),(907,84627131806907362793652232),(909,391848905400516637),(913,3023177),(914,3481929),(915,3514697),(917,1878068121400131634),(918,4169401060404647919648),(919,217709342736460),(920,195720318058537),(922,8892371098750474723463),(923,93089501926805065055649796),(925,33854018585804027250196524),(926,93092269001467617394106388),(927,15237582613719651172374),(929,3449175),(931,3514711),(933,1013420430030463129),(934,100615582834820),(938,7583793193),(943,3514721),(944,4169401057655868891191),(947,3416421),(948,3449189),(949,3481957),(952,140203907358895),(954,3449191),(955,3481959),(956,2941239),(959,8523538487),(964,77380144655277889710121120),(965,3481969),(966,1148519072331563158),(969,1657386790178791441),(970,119998505593084561550655492),(971,222657480679500),(972,170430141308983),(973,12685009052),(974,77380144799410672119767247),(975,9408924968811891458255),(977,111230584243927054409367632),(978,708130115032182807599855616017),(983,85837312131222542831747084),(984,8117540280463170642054),(990,85771571437601),(994,72846340790326953545629736),(999,12987651859851130929184),(1002,63475789063144031515900864532669276215),(1005,1441187618913443869),(1006,12618036868861838114889),(1007,29319845686869884097708052),(1008,9445818464106941120677),(1009,210015244501054),(1010,210015244501047),(1011,6383316631413488566420),(1012,8376949636931804880066891426742276),(1013,9408852908468268966041),(1014,4169459615997574643780),(1015,28412966809682178847457300),(1016,28412966809682178847457288),(1017,436896997308571656),(1018,1540284404713701401),(1019,106389641527148872808505361),(1020,3383639),(1021,2810185),(1022,3579060206902842671112),(1023,3383607),(1024,18740379517029239962648584),(1025,2287643980713353723924),(1026,210015244525623),(1027,3416445),(1028,3121505),(1029,4501491996077509541920),(1030,549492487162011680),(1031,1720444884228038718),(1032,66498963579883003948712076),(1033,11363487116369298882566),(1034,232759024547822918320613670929),(1035,4685909894467978453017),(1036,1540282755446104086),(1037,170430141284407),(1038,3383679),(1039,572019280922026044),(1040,572007736049909820),(1041,572019281995726896),(1042,100065759912069),(1043,169328146358297),(1044,3984933619668491968572),(1046,14563876936),(1047,3121473),(1048,33854018585810625662386222),(1049,101715093749800),(1050,3579082729298825060374),(1051,3137889),(1052,1724931989905735712),(1053,77077323035185857238147225),(1054,3800452665382795526166),(1055,3210012724991398977556),(1056,1153061708514517182),(1057,29319919527919614859722784),(1058,29319919527907518755242016),(1059,279803768797938281253037219872),(1060,4169401045560032829469),(1061,11400524738399579013152),(1062,15348127970173423058976),(1063,1040449724912705683),(1064,101709120864280),(1065,15237582622516415488022),(1066,968384434159108228),(1067,77379554481080116186423441),(1068,572004985794428953),(1069,572019281995726886),(1070,4169428084750654300201),(1071,19647332235245232410853396),(1072,1153061708514468047),(1073,123708817088660),(1074,34155733486834876428845064),(1075,77380144799410671112659097),(1076,38387896287284598317441071),(1077,30238516125718),(1078,3320765255823988736044),(1080,101167351906367),(1081,34156139261143708042731537),(1082,9408879927316784029736),(1083,3416373),(1084,557138305318050595106783150129),(1085,2213834486420378664980),(1086,12987016787981905813536),(1087,972890232944042131),(1088,8892253987565024190600),(1089,572004985794273297),(1090,1013396238090027144),(1091,3383655),(1092,2941285),(1093,172882219708903692861479512153239513825312),(1094,3800358080443899633705),(1096,227057674674231),(1097,27807507604554249612197896),(1098,391848905736118297),(1100,169882734526524),(1101,549489736100904980),(1102,208915732897821),(1103,972890232944042132),(1104,1585336894332993561),(1105,65289410719603500095029393),(1106,11437553318590417354790),(1107,571992890495205405),(1108,572007734573498400),(1109,270242368672923656),(1110,65289115531151080688779397),(1111,572010482345738269),(1112,3137879),(1113,14648255077280830267396),(1114,1441221706257014832),(1115,3449161),(1116,2693449837284629331988),(1117,29319919473868721944264712),(1118,572010482681397286),(1119,2140029502323630850052),(1120,34156139337704901708029969),(1121,436900847009005628),(1122,4501442453731889610784),(1123,169328817659940),(1124,59377990385700),(1125,1022608598670481767612419940439),(1126,1860056473280110639),(1127,195719982514217),(1128,38387896215219308503482400),(1129,3121495),(1130,28412966863738020437475350),(1131,61147043669523283903170201133261373481),(1132,208915732856892),(1133,3984933619668022165536),(1134,77380144655275690619568285),(1135,436896996973330461),(1136,9445602257235134111805),(1137,549492485215731741),(1138,292768063995281440),(1139,2398355985747843219476),(1140,12987016787981905764384),(1141,633898146676441616215547707565),(1142,4501442454832206544928),(1143,9445818464106941382829),(1144,29319919527919614054105110),(1145,69824827408439),(1146,1148550411701723343),(1147,4501491978483175751712),(1148,549498532529569824),(1149,3468379737511575207961),(1150,8117414155484147056661),(1151,279803768724151291762180300820),(1152,7707949547534311202693076124139580),(1153,12987016787982039588881),(1154,99136086609449551411879961),(1155,3547445),(1156,12101573072442572193860),(1157,169328817618985),(1158,508960090045915161),(1159,229255422705724),(1160,71282143441296294335518267652475895826),(1161,34156213174251582665654304),(1162,34156213124710336557350944),(1163,24181209932196912868540424),(1164,1153045214564819145),(1165,29319845686869884097691656),(1166,1720444882952634419),(1167,2433305),(1168,1585320401456832537),(1169,3800421130838347137049),(1170,9445881516150924779703),(1171,1148524020133732499),(1172,153822585245432903825111716198839669170196),(1173,18777171050467883472543393971406290964),(1174,1261089811427696662),(1175,225195925965029384),(1176,1844859072549541281800),(1177,1396172513025007638),(1178,15237402456538739040278),(1179,85772108046369),(1180,10330505466592283009046),(1181,4685887361626099081248),(1183,162730472685576),(1184,292768064330842144),(1185,62870636653085369849487502),(1186,229254348898345),(1187,235301662851092),(1188,29319919505397767626555414),(1189,1333105624627855385),(1190,1878170383900614716),(1191,15384926870631891673094),(1192,39881383643390443759082513017571754120),(1193,170428664832038),(1194,8523620381),(1195,208915397484636),(1196,208915397484589),(1197,12986944728738600427593),(1198,66498004403236016451911820),(1199,96718234826099057001496593),(1200,11806353092076122742801),(1201,572019281996005417),(1202,38387896287284599256899625),(1203,1878122005388558377),(1204,1441187618107924505),(1205,15237582618667453587521),(1206,4686022496006085263430),(1207,12684501033),(1208,77380661164109754017226905),(1209,15237506057473788264470),(1210,77380661164111953577377937),(1211,12101964911451361034265),(1212,14093884496544566927454),(1213,2878034374362090676251),(1214,170430141259831),(1215,66497856833787026402869393),(1216,14362091615),(1217,77077323008157661598851232),(1218,15033163863),(1219,118209782145156),(1220,1148541614467588279),(1221,106115557081245),(1222,13023545444972391202824),(1223,77379554359465331444269213),(1224,569517405213069598223717597208),(1225,15237474527328594370598),(1226,7933005276387560652953),(1227,7969822193993922060423),(1228,210015244443703),(1229,4169459615997909925924),(1230,77378373727311667630702749),(1231,6490650867264081057950391657873412),(1232,77379554359468629979152541),(1235,65289410679057909577621637),(1236,77378373745326616365760657),(1237,208915397484604),(1238,130857386434599),(1239,14094141235261988659294),(1240,7969822190145161576581),(1241,990910675546087557),(1242,1148519072331563174),(1243,7932928701998010933398),(1244,106389641527147772022104089),(1245,1148544911525994536),(1246,123709958054038),(1247,127558852092039),(1248,4685981960859921547312),(1249,12101573059248096747537),(1250,292756517713813512),(1251,1040432681274491015),(1252,13208620918393862283337),(1253,572007736049934396),(1254,1661872247864344584),(1255,572019281995685913),(1256,1148541614467260563),(1257,117659959222405),(1258,7969961819875551797288),(1259,4685864843627962171424),(1260,101167352037439),(1261,118761685827607),(1262,72846082373759442292351016),(1263,1612345297286537254),(1264,53198639728292135961665617),(1265,12654826762671814287367),(1266,210015244443713),(1267,140754602934335),(1268,229255422902308),(1269,210023767351351),(1270,4169450602749327777797),(1271,1837530776884428881),(1272,224851805773830),(1273,8892235975917911089192),(1274,15090697708021584494617),(1275,103373488217656165558485017),(1276,4685909895569302077472),(1277,8523368657783106977924),(1278,4827787959666002072814074915397640),(1279,1148536666665377993),(1281,62871559003799854209179781),(1282,1013431975439212689),(1283,170428463505433),(1284,3137817),(1285,38387896201690913408499734),(1286,195720653889604),(1287,208915733028924),(1288,594278925824170941534547869856),(1290,115465993148859566883962927),(1291,19344953156848290564997136),(1292,33853243727977340482420752),(1293,9408879927867479810249),(1294,2804229396311583113222),(1295,122060220735638),(1296,911217564834384499353651109910),(1297,14020966698481915109408),(1298,7708107958821392034380084798783520),(1299,84628017435285879810891796),(1300,9408924968812025708745),(1301,1459210814321369092),(1302,77077913376038258994585776),(1303,195720318345284),(1304,1148550411634532553),(1305,10367642179909597126688),(1306,208931100434477),(1307,633893310309008281562007019652),(1308,175926223003680),(1309,12101501001654058819601),(1310,59380540563497),(1312,127008023060630),(1313,1783487579208278065),(1315,1148550411634352305),(1316,1148550411634417830),(1317,1819489987478298665),(1318,210015244525627),(1319,1445725307562344510),(1320,999917878961954948),(1322,972895730502393991),(1323,1148550410560675975),(1324,572004985794428960),(1325,38387896201692564689485856),(1326,7564011834922329342097),(1328,106389051123232328749776928),(1329,1148550411030372524),(1330,24181209923189713613799432),(1331,140202162643145),(1332,67076786626637),(1333,68010268698602296885616785),(1334,9408924972109419585729),(1335,227057674756151),(1336,127008492937417),(1337,7674638256168252833927),(1338,292766964819165204),(1339,132505782591689),(1340,69825498374169),(1341,62870636594536924620898437),(1342,4685909894469454888992),(1343,572010485164507168),(1344,77380661164105354695614504),(1345,77380144655277889709908113),(1346,28412966823211121684848665),(1347,6161541305933924343830),(1348,202317723467824),(1349,15532302638996890222600),(1350,1585320401457127453),(1352,122060219670551),(1353,240188780329932554224498057238),(1354,29319919473846178935898120),(1355,4169292960816229957649),(1356,981902929958609095),(1357,911232072313303401007386591279),(1358,82473305399323),(1359,508957339790188576),(1360,4685981960859921186836),(1361,77380661375804228358561993),(1362,17047404599),(1363,14056927951404959326249),(1364,38387896273767753061204000),(1365,314473646385412920766806851616),(1366,210015244632158),(1367,8117490733720444018833),(1368,871539106912267262152044544032),(1369,572017632325673008),(1370,3579082723800595562513),(1371,195719647043657),(1372,170428664832025),(1373,123708212748441),(1374,1585329197751590944),(1375,1148538315999994054),(1376,1148550411634417862),(1377,210565000470588),(1378,119859250946199),(1379,12986944728737324933137),(1380,106389051217826614702506001),(1381,8377090783557078043452415968731206),(1382,7969822202790015082632),(1383,436900846472011805),(1384,572019281995989072),(1385,122607224676495),(1386,1035950524204638342),(1387,995365342476222524),(1388,65289927228437014676447380),(1389,569517707998534876020811677844),(1390,255044968012293734397047472136),(1391,14056855885013754445856),(1392,1540298698834763798),(1393,72845824385085578860331144),(1394,1860038328989442086),(1395,3579091736497408417814),(1396,12618536826695666352153),(1398,8486470657789723353222),(1399,8486475169636828758150),(1400,13208377720165357969481),(1401,4685981958111276490793),(1402,7969822190145161560199),(1403,37178048044889095121666070),(1404,29319919527919613383016470),(1405,6493974569610265034833),(1406,1585320400987488321),(1407,1657421977235603564),(1408,118207768879236),(1409,6936816844380297962602180143947780),(1410,3579060206902842753046),(1411,1067474072463057044),(1412,38387896287284599861264464),(1413,1153061707239055532),(1414,4685981949314176983048),(1415,77380144848956865694474416),(1416,1144046262183247913),(1417,195720318345252),(1418,436899197472735254),(1419,4169401052158310711328),(1420,77380144799411770624311449),(1421,229255422681108),(1422,77380144799410672119259281),(1423,7583834153),(1424,1585320400517308441),(1425,153933574250518),(1426,9445881516150320775343),(1427,1585329197751713809),(1428,38387490413872933992087596),(1429,990910678767476869),(1430,1085491218744877213),(1431,1153061708514517214),(1432,1013422626637553797),(1433,9445881510652964102334),(1434,572019281996005436),(1435,169882130350116),(1436,118761685901462),(1437,100066028150881),(1438,1148550411634614487),(1439,1148544913069760719),(1440,9445746397715736567965),(1442,170432825581593),(1443,77077323035185856701276317),(1444,122060287959175),(1445,122608030015634),(1446,1391717843812425748),(1447,28412044404934395033763862),(1448,569517707998534892515566739609),(1449,10330613570575056158737),(1450,169328817659924),(1451,1585336894333091865),(1452,9445746397716005183648),(1453,9445746397715199426717),(1454,1441221704109490201),(1455,208914457829405),(1456,77077913344507014826090704),(1457,7969714099905612644361),(1458,1148541614803345562),(1459,1153061706366836926),(1460,77380661380308377942892584),(1461,9445746397715199697049),(1462,11437553318590417354774),(1463,2695489),(1464,1950094375799488532),(1465,1396198901773951026),(1466,64987179291706597158600849),(1467,72845344589573134576918664),(1468,77380661380308926490812592),(1469,13135342842255081938949),(1470,11806353092076257116189),(1472,1148541612991111321),(1473,115459168029208073919512627),(1474,905324690440110213),(1475,113262516691087),(1476,38386715538020300621299756),(1477,1878068121400172563),(1478,4381495708741897957551517144743977),(1479,72846303856302561189494824),(1480,139653010940109),(1481,9408924968811891384480),(1482,30829748465705265861550086),(1483,175926223028256),(1484,1603343595321532489),(1485,591805464962424588981524570308),(1486,15237433991081979469849),(1487,1585320401457192977),(1488,3579060206902842753032),(1489,12886450351),(1490,12027736547755672788998),(1491,195720653889577),(1493,3800466176181677662233),(1494,175926223028253),(1495,1040449724912951449),(1496,229262670831657),(1497,77379554359468629978980392),(1498,1720444884026662999),(1499,29319919442341872734969864),(1500,77077913376038257987813548),(1501,1585320401323089945),(1502,3320765255821773938694),(1504,77380144799411771630887057),(1505,1148536115432972441),(1506,41409288413533699224158240),(1507,110510112833552),(1508,905303798645293096),(1509,486442092177580064),(1510,8892303533760947888168),(1511,8301904129062719357064),(1512,436889299720675353),(1513,77380144799411770892746909),(1514,8620303887134257368425459805012012),(1515,229255422484500),(1516,314473646385412920766806753312),(1517,1040455223679312073),(1518,14093884491596093415511),(1519,188022595969049),(1520,38386900045993434027507756),(1521,1261055728781828104),(1522,1585320401457225760),(1523,1008928926910300366),(1524,572007734573457440),(1525,14563328024),(1526,86321931657350),(1527,544759510679549845812714553484),(1528,3320765255821304053764),(1529,77380144655278989489971345),(1530,77077913200371483100315688),(1531,169328146456596),(1532,169328482000916),(1533,1333197993806274568),(1534,8744747577974843482260),(1535,3542193746400837730332),(1536,1783478785128718412),(1537,4169428084752130842649),(1538,2398346975799809384470),(1539,120959769190533),(1540,56830176127253200250016389260233613334),(1541,1396163717401862169),(1542,1540300897388216345),(1543,162730942472200),(1544,30830929165428868883472390),(1545,968374536339922984),(1546,7969822190145161552008),(1547,1396172513494884393),(1548,1261021641035620360),(1549,8301904129062719234088),(1550,3579091739246187544608),(1551,118753497489429),(1552,8892344074404938391697),(1553,270246217433554952),(1554,15237433991081509568537),(1555,130857454854183),(1556,828762946817548328),(1557,11364455384790216130565),(1558,968375085223272584),(1559,65289927183388373549121576),(1561,72846303856306410151280680),(1562,6490650876937184922515829558607897),(1563,2398355985747843350569),(1564,8486502191785355886792),(1565,1387141673934725125),(1566,1585320401323024457),(1567,229252201373737),(1568,10920801280799883427865),(1570,38085258954455229361668140),(1572,62129319632937),(1573,572019281995767863),(1574,15237474523479968129046),(1575,1153061707440677054),(1576,8892344059559316529305),(1577,12987079838376689066064),(1578,106390158108042179981795401),(1579,7969862735736215904406),(1580,33615797781398367097581240456854417107166079189008),(1581,210565000470620),(1582,126457260597391),(1585,217707664891948),(1586,14093884496543895789647),(1587,11953832472922518921237),(1588,9408924972110090608680),(1589,572019281995948105),(1590,122113313990051685778923552),(1591,12101424440460393652249),(1592,10920981420936351916049),(1593,17531453724441157293981700),(1594,7969822190145430036616),(1595,25502253115),(1596,940871306263837854014535991342),(1597,1720444884228038750),(1598,1441205211435089945),(1599,30829748429675369062522886),(1600,1022606481648295318176236380185),(1601,8276169015705756950008344626184265),(1602,8892402629996791210129),(1603,8227639708527095914504),(1604,15237582624166085640230),(1605,77380661380287484872859793),(1606,7969898772232433369169),(1607,12987016787982040137801),(1608,208915397050413),(1609,633902378027481710916028260392),(1610,881516675298155353379600252932),(1611,10920792269752002215943),(1612,1148524020133732502),(1613,1387144422109716500),(1614,279803768797938268057018507284),(1615,77077913376038258323415080),(1616,106115691372716),(1617,869295895434592406),(1618,6003845798770920023015486570676228),(1619,1657386792527716423),(1620,7969862735186661417107),(1621,1783487578738401321),(1622,15348082927576656674823),(1623,224853550481412),(1624,1153061707239137463),(1625,7464832944337904382840132212473897),(1626,17047404726),(1627,1157548813655220406),(1628,153937466597401),(1629,59243416400319521383055493),(1630,208914457788481),(1631,208927879733293),(1632,222105711386670),(1633,229254348898340),(1634,6936799510801379760661065411739652),(1635,195719982514212),(1636,1153061707239112815),(1637,463901000940593174),(1638,66497856775238581576958099),(1639,1153061708514443471),(1640,1148550411634614494),(1641,68009493773203469805756551),(1642,119996218102213589600485394),(1643,8301940157310250983464),(1644,8892344059559383851165),(1645,34155954870289456265691158),(1646,14906410425564845817888),(1647,4169401060404647960601),(1649,123709890871453),(1650,123709689569425),(1651,1148541615004688541),(1652,58337681405931762861875240),(1653,1022608294705032899583736995880),(1654,6936816844380297953593328400515076),(1655,1013416031312617512),(1656,1657386792527716400),(1657,1950106471769513992),(1658,140202833862860),(1659,77077913376017366998450333),(1660,972890232944042137),(1661,13208440776058034905161),(1662,65288783381669163635449896),(1663,968386633316671635),(1664,119860459266191),(1665,968384433085423656),(1666,9445818456959042035872),(1667,9663946777),(1668,172883715414952168080658009878034727141417),(1669,1261113454618681364),(1670,1787969185918369801),(1671,31133160660864922755940356),(1672,11806425167262682431505),(1673,1481746407194722384),(1674,127558852329583),(1675,11806425149670160703520),(1676,12214525975),(1677,28412966742131483441569812),(1678,1265563178176503830),(1679,5172564151739089073213100218425384),(1680,115459204999266211096936499),(1681,2213857002769248075796),(1682,999917878961537078),(1683,110511187443849),(1685,1067409738951794713),(1686,38386863053418398358962196),(1688,10330568516987066195975),(1689,169327206801427),(1690,169328146489385),(1691,1148538315932745878),(1692,122060220588185),(1693,1585336895406874641),(1694,1153045214363574432),(1695,210562315698231),(1696,123709689569481),(1697,10330469431197724491796),(1698,1387136175772475397),(1700,2213857004418515517460),(1701,391832960938221587),(1702,8117414157133615865989),(1703,222105442828317),(1704,4685896368825353576468),(1705,69825498456093),(1707,972890782699856005),(1708,77380144655275139320225945),(1709,8523368657781093736580),(1710,3468379739159299039239),(1711,8191345273908451582099),(1712,1540300897656692758),(1713,1261048029516054533),(1714,436884901674057752),(1715,4381456084685895995358423942504484),(1716,169328817659945),(1718,84122639843460),(1719,15237474527328594223145),(1720,1400676112652378141),(1721,101717106819096),(1722,436896996301971481),(1723,28412966764646182573752340),(1724,109960826658825),(1725,3578893552822956269590),(1726,42540184495349495172327110643641745561),(1727,47833118335008),(1728,1148550411634614491),(1729,10330568534581466963993),(1730,3468379732012473458708),(1731,3800421132487614603289),(1732,72845344589564887233036424),(1733,702645114888167556),(1734,77379554359467530467352616),(1735,8892235973168259457064),(1736,3210026233040562528273),(1737,5192928280801130175821904486834216),(1738,8560226109437798195345),(1739,5172603775493228650465056204685448),(1740,8117540284864102826116),(1741,762594036447008849771186241542),(1742,19647258425752038678954008),(1743,10268876934),(1744,4685981958111478079561),(1745,12214853719),(1746,9445881510652964077758),(1747,100615380787239),(1748,1148550411634352311),(1749,140202833797270),(1750,1153054010859249824),(1751,55617081730897292299370536),(1752,123709958054086),(1753,77077544409622790311977000),(1754,549492487161618457),(1755,1585329197751656465),(1756,230280424164576413541132713988),(1757,508960089106292765),(1758,1148541614937350334),(1759,1148536115969974429),(1760,1333105625030533145),(1761,1261030437330010129),(1762,569512871704852527901645709457),(1763,1148550411231936727),(1764,1261025489527685125),(1765,463918594066161671),(1766,14611532724818262999084),(1767,72845197002109745213046920),(1768,968374535534575763),(1769,8523620417),(1770,31133418915284153847521318),(1771,9408852909568317464733),(1772,175926223028272),(1773,279805582297442755326731616278),(1774,9408924972110761763009),(1775,572010481406156825),(1777,1035942826683719814),(1778,532369833236489066562816639009),(1779,7583637533),(1780,69823436044559764602273924),(1781,4685981958111477899312),(1782,292768064330792982),(1783,520012603719168189491677058108938988765228),(1784,4523509718098126907673836854157446),(1785,1013430327178879111),(1786,114860570922775532060327958),(1787,17046364215),(1789,968378385838825604),(1790,14508622630536774728990728),(1791,1720444883154165807),(1792,1585320400316342304),(1794,62569032400989367489888392),(1795,229262670397481),(1796,31133049917338539434254358),(1797,1441214007528112169),(1800,208915733028956),(1801,508963386768523284),(1802,62129319673892),(1803,252558810625198520023753211908),(1804,14832746653),(1806,869295895434592422),(1807,6936696433976968110220),(1808,169327206834201),(1811,72846377778403339872559238),(1812,1148550411634589889),(1813,572019281392009271),(1815,1040450275608289415),(1819,12987079838376689000521),(1820,968375087236694163),(1821,3579060207452598640665),(1824,72845455346594921403482248),(1825,8892344072205176938656),(1826,1585320400450560032),(1828,508967236401659964),(1829,123708816695429),(1831,2398360480549699772420),(1832,218254736023556),(1833,213859374194732),(1834,9445746397715199402129),(1835,6490650869682707586535383799840777),(1836,77076142290422408846508185),(1837,1441187617638162449),(1838,77379554463065167384551569),(1839,210015244501039),(1840,15101305038),(1842,1148548761561579675),(1843,1148541614736023735),(1844,12986944724889437282336),(1845,7342241041083630362646),(1847,1540282755446259737),(1848,8302034751047790207121),(1850,77077323026178108227592345),(1851,3320765255824928448533),(1852,65288783485255803557019793),(1853,111527576246996398353072132),(1856,10537312390),(1857,169327542378521),(1859,1148538315999994006),(1860,77077323035185307482333337),(1861,15906472125),(1862,169329153204244),(1863,215425748045417224110983938055),(1866,69823350890525),(1867,436900847008841760),(1868,436884902143827988),(1870,77077507516136843392909465),(1871,121510666289309)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2298062,get4 s2298062 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2298062 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdcc1cd864f0ce5 0x13b40f383970b16 0x144401587d10546 0x4cc4d884d686e7) (w 0xb7a1d2c13f1ae6 0x2845d183630182 0x37cc0ba846104e6 0x162424f8ce516ca)) (q (w 0x274403a84ed03ce 0xd8e0848dec85bf 0x72453a80eb02ba 0x1d41a882df0f7e) (w 0xdcc1b887d913a2 0xe5c26283a50f8e 0x144415184ed03ce 0xa8e01587d10736))) (q (q (w 0x14cc2ad8d510fb1 0x1f0c3e080f1069e 0x1c1c0848a8a85bf 0x24dc1a78b5d09be) (w 0x1f4416f87c101e2 0xdce15187c30056 0x154c4738caf0841 0x18402b849b06f2)) (q (w 0x371c3e587d906e6 0xd3c28b851f0042 0x1f0c3e080f1126e 0xac3e882a305be) (w 0xe5e01587d109ca 0x1cbc47382f71a19 0x12bc2a983790f96 0x162c2c3849b03ee)))) (q (q (q (w 0x19cc28b851f06e6 0x3c449b834f0736 0xa8c16f87c30f82 0x193c288802b0fa2) (w 0xac3e884e5072e 0x4c02b873683ef 0xb0415b8145120e 0x23e435487ad0de2)) (q (w 0x17240598b1b0c8e 0x846d587cb0212 0xe5c3eb81f70fb2 0x1f443e0893701e2) (w 0xa8c3e1834f0056 0x7de0f88cfc8027 0xd432b84631b71 0x1c0c35d881d0366))) (q (q (w 0x2eb407780f502fe 0x14cc0df83791a5a 0x147c009813f069e 0x1efa01ac2a30f86) (w 0x6e40ea85890966 0xd469c87c7114e 0x1f4400984ed0a22 0xd615187c30056)) (q (w 0xd3c299837908e5 0x6e4453417f8fae 0x5fc69c858b0f8e 0x144432780350ce6) (w 0x13b415187c30736 0xd601587d10026 0x129c2148d810c1d 0xb7e5b0879f095a))))) (q (q (q (q (w 0x6fc1b88345172d 0x34e458087c70206 0x156c16f87d71b56 0x4c27680350fb2) (w 0x1f4415187c3069e 0xda009c5110056 0x1b544838767100e 0x1d8c3ac80f301da)) (q (w 0x2b1c54a802b9526 0xd6c1844035891e 0x256413486b68547 0xf745de42698ba2) (w 0x2f5435642f787ae 0xc266a481490692 0xc0a1a2c6fd1689 0x1bd45a788770302))) (q (q (w 0xbcc5a28113070a 0x32243e9418181e2 0x2f22181c2170462 0x8c40988e39010a) (w 0x31dc4ec888a86e7 0x201c11889590b92 0x34ec5ec87590fa6 0xb643df81c70926)) (q (w 0x151453c87c7064a 0x144c28c80130f92 0x1f5c31b851d0f86 0xf762a287d0872f) (w 0x1cba231ca790f81 0x2a4c4898e510bce 0x29043e5848d13da 0x1efc0f48d4d130e)))) (q (q (q (w 0x1d543e988c10682 0x71c4b185c9040e 0x14441ee84630f8e 0x144c28c80130f92) (w 0xe5c3eb851d0f86 0x1f443e0864f0ce2 0x11f441c8c64872f 0x1efc6bc8bb687bb)) (q (w 0x7a453d44638f96 0xf4c62e8de308c6 0xbdc4c6449b800a 0x1efc6bc8463158e) (w 0x18643e244c58f96 0x1f44c580dd0456 0x7a416c8d4d0142 0x116a115c32505d6))) (q (q (w 0x18dc2c9837f0d4a 0x9321bfc81d110e 0x16e41188c330046 0x2b1c3ab837f0fa6) (w 0xc94175822b0f7e 0x261c614800a88b7 0x1f1c19287cb08b6 0x363c005445b94f2)) (q (w 0x1f1c22d84e71656 0x16a222dc7d114f2 0xffc17a83e30bda 0x12fc389820d0e56) (w 0x108436c872f0d0a 0x1d7c0d988a108b2 0x1ee408886c10eea 0x282c3dd87b30f6a)))))) (q (q (q (q (q (w 0xd9c3e985930fc6 0x85c118816704ca 0x38e46e88ca3063e 0x116c06f80fd026a) (w 0x29e43e38325038e 0x15143e886370996 0x146400987c90a22 0x1f4428e87c30a26)) (q (w 0x4d62738b2a81bf 0x77401a41b38f96 0xbbc57d403580ca 0x10c23188bb03d2) (w 0xf4c3e5806b0092 0x11ec1d986228087 0x126c45d85f91946 0x262c1fe84e307a6))) (q (q (w 0xaec12341dd86c2 0x21dc3b388070da2 0x42449c86a90d5a 0x20442128e8b03ba) (w 0x7a41778d4d0142 0x144403580350f7e 0x71c30380130f92 0x1f0c0828007040e)) (q (w 0x1f0c28881b30a3a 0x340406d41dd8a3a 0x11ec07e81731102 0x2c04981e905de) (w 0x10c03584631176 0x287c27187cb07a6 0x4c3e481dd130e 0x37c2a2851d0f86)))) (q (q (q (w 0x29e43e381c7072e 0x15ba021c7d10f82 0x21dc40e82210546 0x27c40a786a90d4e) (w 0x71c31b83dd0842 0x2d2c0ca41dd80d6 0x7a46a680a106be 0x6ca0cac105000e)) (q (w 0x6ce0ca87bf006a 0x24c40a78a091705 0x1b4c3af8e4486bf 0x3b44f88ca50842) (w 0x1f4c11b835f01e6 0x1f1c0e3802d03ba 0x776035820714f2 0x5cc2b2847708d1))) (q (q (w 0x774005809301fa 0xd43df81e905de 0x1f1c4c3864f07fa 0xd63e887c114f2) (w 0x21540b9c1731531 0x139c2708a550f62 0x6cc4c380350f96 0x29e43e380431722)) (q (w 0x146400987c90a22 0x193c28e87c30a26 0x1f041cb80df0a8a 0x32c6a640358fa2) (w 0x15c6bc89f103d2 0x209427183d3122e 0x10e1fe87c10f8e 0x2d4c356878b0f45))))) (q (q (q (q (w 0xba40508d1e8197 0xe3c06587bf03d2 0x1f5c2e487c10086 0x150c210872f1ca2) (w 0x1f2c246800d0a66 0x1f040e387d7026a 0xb2c06184628197 0x1a2443686e3194e)) (q (w 0x31dc544828d146a 0x1d743b388070f16 0x32c489857b0eb2 0x1f0400987c9038e) (w 0xd43ec85130a32 0x1f2c3eb848d0b92 0x1f4428e87c3026a 0xe3c6fd40cb8a22))) (q (q (w 0xa3455840df864a 0x32fc63b8a890c12 0x21dc403878b0ec6 0x123435486ad0d62) (w 0x31dc0b741358b92 0x2d43608807035e 0x2af44a887630eb2 0x108435a84510a86)) (q (w 0x3b417489f10006 0x5243df805100ae 0xccc09a8b53029a 0x1f5c3e183fd0b92) (w 0x44c17987d1038e 0x104c23d83088007 0x1f4c5e480eb0a16 0x110467f889f0792)))) (q (q (q (w 0x36fc53385270852 0x146400187cb09ce 0x44c0e387d70a26 0x32c3e080df0f8e) (w 0x14743e180350fb2 0xe00987c90fa2 0xd847288c930085 0x150c53184210e5e)) (q (w 0x144c28c85330ad6 0x1f2c3e081c70cd6 0x1f4428e87c3015e 0x1f640018c690a22) (w 0x3400987c9006a 0x324c1fc8bee8087 0x298c12f8361015a 0x14003866b18d2))) (q (q (w 0x1f1c08984c4800b 0x6543b8898b1926 0x14640828043000a 0x1f040e3866b0a26) (w 0x1f4428e87c3015e 0xc63487d30a22 0x4c3e480350fb2 0xd241c0886c800b)) (q (w 0x10844f88d491006 0x2e1c69b40078226 0x37145f984970852 0x19c6bc81e91102) (w 0x11f41eb891700a2 0x44c08b800708a2 0xd8464987c705e6 0x1f2c175866b04ca))))))) (q (q (q (q (q (q (w 0x10e0e38c690fa6 0x1c4f8835b1a91 0x35e2003c1130842 0x245a033c0511102) (w 0x45c00383d708fa 0x2b60e382f30226 0x1f1c19289870f19 0x298c0c28067015a)) (q (w 0x144c28c80050086 0x1f0c05787cb0f82 0x1f4c28887d10a3a 0xd43ec800318d2) (w 0x53a001c0130f92 0x150c358842113e2 0x245c45d87290222 0x71c246806b120a))) (q (q (w 0x42409a8938800b 0x10e0e387d709c6 0x14cc2bd802b1939 0x71c00283d30086) (w 0x227a002c7d7091a 0x1aa40e38109125a 0x149c5d884e10852 0x1f2c2738dbf14ce)) (q (w 0x144c28c87d7000a 0x1f1a002c51d0f86 0x19ac3e08bd11962 0xec2015c0af0f96) (w 0x22ec3b1811105ee 0x71c035857b1526 0x2f4454a80ed01e6 0x1ac2898519040e)))) (q (q (q (w 0x71c28880af0f96 0x24a021c51d0f86 0x220405480d9007a 0x1efc0f482ef032a) (w 0x614021847b091e 0x4c3e4802b0a66 0xc00280af0f96 0x1f6428e87c30f82)) (q (w 0xe28887d1006a 0x26ac3d686b11645 0x18dc3e089bd0212 0x1600187c306ba) (w 0x20741818d21104d 0x26ac3d687a1120e 0x6ec0c087c7064a 0x1f241ae86370a66))) (q (q (w 0x1f0c3e080050026 0x31dc12d40058fae 0x1e1c4838807197e 0x179c3a886090f22) (w 0xae2e48bff0a42 0x378c22482351315 0x29446d88b49020a 0x13942c48021064a)) (q (w 0x30c62c403583da 0x10ac25b8cbf18ee 0xfcc43b88070f16 0x1f4c37a86f90056) (w 0x1bdc4e78b4509fa 0x172401a87c710d2 0x15a4288858908f6 0x7b40be87d70c6e))))) (q (q (q (q (w 0x1f2c27280130f92 0x8c46f4402b8042 0x13841e9896d0fa6 0x1bdc3e38325130e) (w 0x14cc2ac8555079e 0x1f5c31b84e50056 0x1f0400280130f92 0x3662002c0030fb2)) (q (w 0x26242c388251b16 0x144401084e51b56 0x4c3e4866d0ab6 0x7b45ac402b8006) (w 0xae2ad866d0056 0x4c3e48511000a 0x379c3e140058006 0x10e3eb8005007b))) (q (q (w 0x24e36887250489 0x1bd40828b451a49 0xff42728bb10892 0x1d541a081ed0a22) (w 0x2b600987c90fae 0x16243df847b10e5 0x2b43e584eb14d6 0x1f242e481ed0a22)) (q (w 0x2b610387d70026 0x13947178e810891 0x1f1c0f6851107fa 0x2d600987c90dee) (w 0x1f4c05a80210f95 0xd04056853312c6 0x1f043ec80430eaa 0xac00287d70006)))) (q (q (q (w 0xc00987c90a22 0xe2419283b6800b 0x39c0bb818d0272 0x10a44de8b490a1e) (w 0x36b42c3879d094e 0xc337851109ca 0x1400987c905d6 0x10e1928cd88057)) (q (w 0xac056c1ed1b59 0x4c3e480030cde 0xa94302402b800a 0x1e8432385c70c46) (w 0xc941ae863706fe 0xbac33781810f8e 0x129c21585590a66 0x1f043e181bb0a2e))) (q (q (w 0xac07287d30fb2 0x4c3e480050006 0xc941188e1c816b 0x32c0c087c68197) (w 0x2d42dc86270bae 0x19bc3e087c30376 0x1f6400987c905d6 0xac07284a70a66)) (q (w 0x19bc0568003000a 0xc00987c9000a 0x2d62ad8dc68057 0xae00280030056) (w 0x170c1038d2b0c39 0x1f043e98c390b06 0x1e7416f8dad0f86 0x1aa2065c66f09ca)))))) (q (q (q (q (q (w 0x26f4084814512ce 0x1f0c07887cb00d6 0x7a072c4e50f82 0x4446528097078a) (w 0x1b3437681450216 0x81c4b38e210d52 0x167c07285330302 0x6e43ec87bf0196)) (q (w 0x13946d682df1842 0x14443e180f106ba 0x1f2c015806b0cde 0x4c3e480050042) (w 0x19bc05687c10006 0xc00987c9000a 0x267416e8ca08007 0x7e2a28af2800b))) (q (q (w 0x2ce426f850d0851 0x32e09680748057 0x4c419816502be 0x6143ea40e58006) (w 0xfdc67c8c0714e2 0xd043e987b30892 0x1f1c3aa8c491762 0x4040f280e50a22)) (q (w 0x132c09f8beb00c6 0xc3e8851d0f86 0x5c2082c0130f92 0x42e51e88cf0c86) (w 0x4d66038b011481 0x259c3b887b313d5 0x4d422483411316 0x4143eb810b0fa6)))) (q (q (q (w 0x13243e383c101ca 0x2fac08081e500c6 0x132c3e8851d0f86 0x1f24001813f0a22) (w 0x306c6b641058026 0x20cc07284ed13aa 0xc08281f309da 0x1f1a072c0130f92)) (q (w 0x1f4c23687d90022 0x13b40818d5b06ee 0x841ae80e503e6 0x41400987c90006) (w 0x42e3378dac8023 0x1bb43b5859d0fae 0xf04179890b040e 0x4456c84c90f8e))) (q (q (w 0x7cc276851106ba 0x39400987c90006 0x19bc12e4011820a 0x81c59b413589da) (w 0x11241e083411216 0x144408080211576 0x1f1c17980e503e6 0x4d43eb84ed00c6)) (q (w 0x1f2408280110f86 0x1f2a001c0030026 0x21b2008c3730e5a 0x1e2c57885e51536) (w 0x18e431d85d1110e 0x236c3ab875d0c52 0x12344748b17118a 0x5b435140138f96))))) (q (q (q (q (w 0x10e41e3871110fa 0x1d7c3d78187141a 0x1e9c3d586b90ed2 0x384c5af820d0f5a) (w 0x1f4c00983fd0b92 0xd7407881d30006 0x1eb42e48b5e81cb 0xd740788b55120e)) (q (w 0x1f1c1928010820b 0x74c1ae80e5020a 0x1f443e080030f86 0x29e43e840118fae) (w 0x2a444bb40e58f82 0x30e3e580c316a6 0x1bf41b782230d39 0x1f7c3b180f301da))) (q (q (w 0x1234474834906b6 0x44c17987cb0026 0x2f2464687de82df 0x227c1e4887f01d6) (w 0x36fc2938d570852 0x44c0b784e713fe 0x1f4c0e387d70006 0x1f643e087d10022)) (q (w 0xa440d6416f81ca 0x1acc36d83810626 0x9bc0a687151a1a 0x1bf435886c1100e) (w 0x1f7c3b1875901da 0x44c179848d11d2 0x149c20a818482e3 0x1f2c2738a710b76)))) (q (q (q (w 0x5f43eb800302e2 0x5bc0e387d90f82 0x1f4400887c101ca 0x18dc2a28aaa81cb) (w 0x30c2b08df082df 0x22dc3df8a3b0782 0x1d8c3ad8ce90d62 0x1f2c00988e90682)) (q (w 0x1f641c78137064a 0x1f5c0e387d302de 0x149c1e740138006 0x37c00984e714ce) (w 0x1f5c001816f0fb2 0x202a009c7d3038e 0x1f6431b85450b92 0x71c00189bb0fae))) (q (q (w 0x4407287c70026 0x21ea008c7d10f82 0x3c40e9835d0226 0x35a009c2f30f86) (w 0x61456984ab014a 0x261c03e8cb1014b 0xe3c16d81f9063e 0x25543ec866b17ea)) (q (w 0x4c3e3832505d6 0x443e087c30fa2 0x1f644c8b548027 0x30e44082490885) (w 0x1efc6bc848f1235 0xd6c36d40df8f96 0x6ac2ba40e58692 0x1f2c6bc848f01a2)))))))) (q (q (q (q (q (q (q (w 0x3a7a09bc7bf038e 0x139c0578a670a4e 0x1b8c1668137015f 0x1a7c3b18bf30d12) (w 0x1ab435883670702 0x200c1a0834906b6 0xe6c0018d490292 0x19ac08981c70c0e)) (q (w 0x231a0b7ca790fb2 0xe04166826701ca 0x1a7c3b18a07026e 0x1ab435888770ffe) (w 0x1efc5a986a90d4e 0x61209bc7cb0226 0x262c59285fd0186 0x19ac1758bf3077a))) (q (q (w 0x387c27140c383d2 0x371452e817b030a 0x30c1c58361014e 0x19f4372813703d2) (w 0x2bc3e581170cf6 0x5bc07580f301da 0xbac303839b0006 0x31a43e981c705e6)) (q (w 0x1f443e08a790fb2 0xc7a061c0130022 0xd9c4fc4117864a 0x51c0848117026f) (w 0x15142bd87630d62 0x31a46c94117838e 0x45a0b7c3250cd6 0x1f643df8d79091e)))) (q (q (q (w 0x33a208bc7cb02de 0x1f642a28325026e 0x29dc310413782de 0x2aa42b785df09f6) (w 0xdcc40687d318ca 0xd6c1a4832505d6 0x18dc40585c714fe 0x5c62de85450006)) (q (w 0x2d5c3ab881d022e 0x1f6453f8341026e 0x45e00181c702de 0x39400b80b90199) (w 0x123c5a98e510d32 0x1efc0e387cb1af2 0x4dc08b817101e6 0x1d5c35886a1103a))) (q (q (w 0x2d5c40583410ec6 0x15140e3800314fe 0x5e0b787d90c6e 0x108c5c88d5714a1) (w 0x109c1f38ae2822f 0x4de6ab8085079a 0x4c06180170f8d 0x463e887c10022)) (q (w 0x4e3eb81050f81 0x26e43b186fd1571 0x1f443e487d70f96 0x11043e940178006) (w 0x149c3d684290162 0x17243ec8cbd14ce 0xc27383511276 0x1f243eb87c103be))))) (q (q (q (q (w 0x1f0c00b87d10022 0x1f4400887c10026 0xbc030899e8027 0x77c3ef8b71029e) (w 0x26e43b1870d0d62 0x1f243e587d7091a 0x219200bc0030fa2 0xbe02b814d0072)) (q (w 0xdd46318cc11a2d 0xbc341867d19ba 0x77c00b80f301da 0x26e43b1870d0d62) (w 0x1f443e487cb0fae 0x2a8c3ec40178006 0x15dc138853304ae 0x124c386875f178e))) (q (q (w 0x236c3d687ab0912 0x19d41a885c9197a 0x1f5c0ef800309ce 0x1f1c00b87d10f92) (w 0x4e3e080110026 0x205a00bc6030d51 0x11542be402f8006 0x201c38587630aee)) (q (w 0xe635486af0d62 0x1d6463e81a90aed 0xd4434581490e0a 0x2c600181df0072) (w 0x27c39781a919a9 0x15dc7008c3d065a 0x53204fc1df0072 0x288c1ba82cf1c9e)))) (q (q (q (w 0x1c344038c7d074e 0x3b404f87630eb2 0xd4401c80b101e6 0x1f443e481df0006) (w 0x4400987cb0c0e 0x128c0c240b18f82 0x53c0848051143e 0x354c3ec80171a86)) (q (w 0x3c43e481df09ce 0xbc3e440c38b7a 0x3f467f8172805f 0x29544c3800b09c2) (w 0x1f6409b802f0f8e 0x30c3e180af09ce 0x1f443e080130162 0x23fc3e540118022))) (q (q (w 0x1f5c01e80108027 0x201c01b8938805f 0x1ac436a89070ece 0x3cc07687630eb2) (w 0x1f2c001801311d2 0x443e887c1038e 0x71c2bc40138fae 0x29c42ce85331456)) (q (w 0x1bc43e9876901e6 0x132c70885a10f4e 0xde2e483fd0006 0xf24252828b0271) (w 0x355c214898719fe 0x36fc2938a6709c2 0x39438780370fb2 0x1d643c387bf0526)))))) (q (q (q (q (q (w 0x2ec43aa88c10d9a 0x4c27382070b92 0x443e887c1005e 0x5c0a740138fae) (w 0x74c00887cb00d6 0x5e3e080f10fa2 0x68c39784830af1 0x19404b81451ca2)) (q (w 0x144123402f83a6 0x1efc25882ef01ae 0x1f243b880c1005e 0x1c5a017c0950c0e) (w 0x292c34d809d00be 0xbc74c8e5b12d2 0x2d7c324843d0c72 0x1eb40c3818b0696))) (q (q (w 0x1a445338a570ed6 0x1d643ec86ed120e 0x251c38286a90d9a 0xd743018ddf1c42) (w 0x74c0788017040e 0x1f443e080030f86 0x17c200bc0130022 0x1d8c15182211c02)) (q (w 0x1ab435888770da2 0x53c29b85410d52 0xcba017c06b0d2a 0xd841df8bf3071e) (w 0x14cc3ec8a630cd6 0x1a5401782ef03d2 0xc3e581c701be 0x4c00887d10f82)))) (q (q (q (w 0x344c3402f802e 0x233c21483c71672 0x39439d84fb0e1e 0xe1c2418aad10da) (w 0x191448e85790ba6 0x201c40e876317ee 0x1a9c35888770ece 0xd6c1a485450d52)) (q (w 0xc10386371136 0x1ec46e8800a806f 0x2ce401581b11aae 0x139c52a8117143e) (w 0x1efc01b81448057 0x1264209807f00a2 0x261c6ab83cd07ce 0x1f1c08b802b0212))) (q (q (w 0x2bc3ec81c714f2 0x1f2401783fd09ce 0x181c00887d10f82 0x53a017c0170026) (w 0x1f2c03580378072 0xc3202fc1df0006 0xbc02f809d815e 0x4c00887d10f82)) (q (w 0x397c072402f802e 0x1ac440e89391ca2 0x2d5c53f87630eae 0x17e0e380f30a8a) (w 0x298463983811001 0x201c13787630e2a 0x44c49c86a90d62 0x1ac07680f305e6))))) (q (q (q (q (w 0x80466140b1838e 0x34405c80e50dbe 0x44472886830562 0x1a8440389390e2a) (w 0x15f43b187590d62 0x1ac07680f3091e 0x322c3df40c3838e 0x2c43e3838f0186)) (q (w 0x1f2c02f87d90cd6 0x86a02fc7c90006 0x1b343d98243149a 0x1b2c35d81ae8163) (w 0x1cac12180b70a0a 0x174c10d8e77143a 0x172c15d88cf05f6 0x2c443b8767128a))) (q (q (w 0x1f4c3df85930d4a 0x2b8c2d5807f00a2 0x109c22883e70932 0x4244c38d57079a) (w 0x151453c87c70056 0x1f641038637038e 0x17c1fe84e7015e 0x3b407987d10006)) (q (w 0x11f4386836c80bf 0x236446288ed0f5a 0x31b2058c3510c6e 0x44438686831472) (w 0xd4404f89390ec6 0x77c00187cb0072 0x3cc076805f013a 0x1f443e08017005e)))) (q (q (q (w 0x342008c0130022 0x514728819f0562 0x4e0b58065012e 0x1ac407886551645) (w 0x20743d686b9120e 0x6ec1ae864d0f42 0x39846728590802f 0x7d42728e5d1a7a)) (q (w 0x172400b87c0805f 0x11c200bc0030fae 0x1f6433689bb071e 0x241c5aa87c7002e) (w 0xc2e4864d0f5a 0xd743e080f10fae 0x2d5200bc0110f86 0xe61ae80f1097a))) (q (q (w 0x1f0470883450f59 0x1f4a02fc0030fae 0x31ec1e78e3913f6 0x14cc2ac85550606) (w 0x13943eb8325006a 0x1f1a01ac81d0a56 0x38443d0803500be 0x5c00887d70006)) (q (w 0x1f642ad8dd6806b 0x5c00884e5006a 0x172455040178f92 0xd63eb8003040e) (w 0x14ac02fc96f0891 0x3ac07887c303da 0x13943eb87c1006a 0xd7444940358022))))))) (q (q (q (q (q (q (w 0x4243e181bb01e2 0x156c3368dab1682 0x1ac00180350fb2 0x4427287c10f96) (w 0x4401087c9002e 0xd605a87d8802f 0x4401a844f0f81 0x2b43e1409d802e)) (q (w 0x1f2400b866f013a 0xbc6bc409d8022 0x19bc0dd8655028a 0x1ac43e080f1002e) (w 0x20743d686b9120e 0xc31b86490f42 0x1f0c00887c906ba 0x5c04e87c70086))) (q (q (w 0x321204ec0110f92 0xa0c53980d908f2 0x26a41de8ca10502 0x27e33784b303ea) (w 0x5c008809d0069 0x4a04ec0110042 0x1a440c3818b018a 0x1bb4377869f0d5e)) (q (w 0x1ac10388ab1c42 0x1efc3e1835d01e2 0x36b401781b903da 0x5c33787c10006) (w 0x1f2c04e80110f92 0x1c5a009c0110042 0x61c483881300ae 0x1a4447b87ad056e)))) (q (q (q (w 0x2cc65e88f90d5e 0x3c41a785c9128e 0x4c00187c3126e 0x5e3eb87cb0f82) (w 0x184c5d1818f0661 0x11ec2248d5f16ca 0x14b47388e810852 0x127c339855b002a)) (q (w 0x76c3df81eb10ae 0x1eb43d4870d0f16 0x139429585c9197a 0xc3eb801706a2) (w 0x1f04009839b0022 0x24dc00188a8802b 0xd400987c3069e 0x2d7200bc0150022))) (q (q (w 0x1f6446c87ad0e1a 0xc272852b05be 0x4c1a887c10022 0x440108015002e) (w 0x1d40818d968023 0x14cc26f812d1602 0x1d7c30485790bbe 0x2d7c3d487ab0f16)) (q (w 0x379434087d90b92 0xc2658beb13aa 0x12343e18011027e 0x20cc3eb87d10f96) (w 0x1a02009c7c90022 0xf400940158382 0x9c58040138fae 0xba445180dd02ca))))) (q (q (q (q (w 0x11ec24987bf03de 0x1e1200bc08d09de 0x177c07140278b4e 0x1e1c2bc86090a66) (w 0x17242ca81650eb2 0x2754616800b0206 0x1f6400b808d09de 0x20cc00b81c1002a)) (q (w 0xd7400887c90006 0x1f5c3e18de70fae 0x2faa009c7d10026 0x56008813f0996) (w 0x47407a863b117d 0x29d447182250d2e 0x7641b8861b180a 0xc54f82f3069e))) (q (q (w 0x5e3e987c303b2 0xca40998c2915d9 0x4c00880170f8e 0x5e3e887d70f96) (w 0x14cc69c885d0f8d 0xe9c385875f0af2 0xc3e98017058a 0x1f0c1a781d90022)) (q (w 0x1f5c3e5848d0026 0x3ac2ca40178fa2 0x543ed8a750e0a 0x4c3e1834f03b2) (w 0x1f1a017c7d10fae 0x4401780358b5e 0x21243e34017802e 0x1d7c2bc85331a72)))) (q (q (q (w 0x5c16283a70e16 0x4400187cb091a 0x1f0c1a781d90fae 0x32f200bc7d10026) (w 0x17243ed802f905e 0x2761a787d70006 0x1f1a056c56109b9 0x4c00b809d1a06)) (q (w 0x1f5a009c0110f86 0x4e3e180131bce 0xd9c5a883850f8d 0x19243d0881d101e) (w 0x1f4c1bb87d90c6e 0x5e00884ed0006 0x1f942998c1b08c1 0x19243d0881d09da))) (q (q (w 0xc6d987d90c6e 0x1f1a04ec01106ba 0x20cc00b809d19de 0x443e4835d0fae) (w 0x2761c28240802f 0x1f5c1ae8755002d 0x2ce62587d6802f 0x2d66d581091809)) (q (w 0x1f6400b82f3069e 0x1f0c00980170166 0x9c30840b38fa6 0x36ac3ec40278bc2) (w 0x5c16487d3004e 0x4cc0fb87bf0922 0x1f2c00884ed0652 0x4c05987c70fae)))))) (q (q (q (q (q (w 0x6fc5f440278f86 0x1f62059c7c70006 0xbcc1a780b3016a 0x9c2d780170f8e) (w 0x9e3e180130022 0x1f1c1798371186d 0x5c01382c5069e 0x9e3eb87c30026)) (q (w 0x5c008817f1a71 0x5e01387c30026 0x9c0998dab0025 0x5c3ec40278022) (w 0xc9c4ca4017804e 0x4c0108016804f 0x227453787a08027 0x1f1c3e887c3002f))) (q (q (w 0x123c42588c68167 0x29412587bf03fe 0x4b4580853300ea 0xb6c577823b09b6) (w 0xc41982eb13aa 0x1f2433587c70f96 0xd74265813f17d6 0x1f6400881c10026)) (q (w 0x2963e187d10166 0x35c41e989db1265 0x2fac1ae80a5111a 0x1f0c008813f0996) (w 0x2963e387d30f96 0x1f0c63480170fb1 0x5e3e887c90026 0x25e04c809718e5)))) (q (q (q (w 0x188c0aa844b160d 0x2660f784ab01ba 0x25e0348097127d 0xefc31182830715) (w 0x7bc2558099077a 0x5a40b580970f7e 0x1b443d78187012a 0x35a437786910dda)) (q (w 0x22bc3ec866b06ba 0x25e0e082f3040e 0x3ac42082510715 0x2cfc1308429012e) (w 0x1f6433585f5148e 0x132c5f58207115e 0x1f0c008813f0006 0x5c17987d10026))) (q (q (w 0x1f243e587c7014a 0x2fac0378aec802f 0x25e008813f0996 0x26ca04cc8711239) (w 0x3ac5c681610362 0x241c40e8099060e 0x1f6444e87ad0f42 0x2ce403783270fa2)) (q (w 0x4cc265813f17d6 0xd740088d390a66 0x16bc3e182071786 0x1f2400b8011012e) (w 0x5c0f9810a802f 0x5e00980110f92 0x3d431d826f117d 0x48c08e82230e0a))))) (q (q (q (q (w 0x186c3ed8a7511c6 0xd3c0018371180a 0x25e3e181d905e6 0x165c3ec4099802e) (w 0x5c00987c31d2a 0x1f4c04c87d109da 0x12d400b40998022 0xb840558d88814b)) (q (w 0xca4617878d03f6 0x11f44bd40ab8266 0xdd40c3857906a6 0x3a64348875f0e0a) (w 0x7641a789470c06 0x196c32e88ee8167 0x1342e184ab072a 0x2cc0758adb03f6))) (q (q (w 0x1f640c2842b0156 0xfc0248533014a 0x2fac5768d3909c2 0x1f0c09f80030996) (w 0x5c1cd87cb0026 0x4404c87c70266 0x22a43ec403f8fa2 0x4409980031b56)) (q (w 0xca40fb87bf03aa 0x4cc3e18017069e 0xfc27680990f8e 0x309c30d40498022) (w 0x229c3ec85f5069e 0x4c3e187d103b2 0x16e401a803f002e 0xd601f80130022)))) (q (q (q (w 0x35a443b87050fb5 0x5c01a87c3069e 0x1f2c00180b0807f 0x5c01a87c303b2) (w 0x369c02c404d8fa2 0x3bc07a83a11472 0x251405987050d9a 0x34e429981850856)) (q (w 0x7641a787cb0006 0x1f1c09980350f86 0x1f4400b8011007e 0x1f0a01ac04d0fb2) (w 0x16bc3e380171d2a 0x12459e87d90022 0x22a201fc013006a 0xc6d587d9037e))) (q (q (w 0x5c01a87c3069e 0x1263e380110266 0x8fc024404d8132 0x5c01f80130c0e) (w 0x1f6200bc04d0b3e 0xd40268017167a 0x2cec3ec40178026 0x4400b8d03006b)) (q (w 0xb6c52b823a807f 0x234129803f0b1e 0x4fc42885bd05d6 0x1f2400880170026) (w 0x35c41c28c16807f 0x1f4c3ec87c70f86 0x2a024c7d1007e 0x13bc0378b850542))))))))) (q (q (q (q (q (q (q (w 0x5c02483270266 0x1f4401f87c90022 0xdec3b9867e8093 0x175460b821d129e) (w 0x28f46b8835d0ba6 0xbcc00b83fd0f86 0xfc0248bc30f8e 0x1f4c3e880110f92)) (q (w 0x12625a87d8807f 0x3a1c02380ab0851 0x1f1c0998c13015a 0xff4009808d012e) (w 0x1f4c008801709de 0x1f4401f80490736 0x14cc1038c1c8093 0xd3c00880031a72))) (q (q (w 0x25c3e387c303b2 0x1f443e9803f0092 0x2ebc01a87d0807f 0x2b040088017007e) (w 0x5c009803f07da 0x592009c0170042 0x5408089b70196 0x2144008801303ca)) (q (w 0x5e3e48011027e 0x58c0af80f900e9 0x2c0403a88ac806b 0x1f4a01fc035025a) (w 0x4c03187c71892 0x1f2400b80150022 0x4fc4c840498fae 0x734009817d0022)))) (q (q (q (w 0x2c7c3e88049009b 0xfa024c7d70092 0xfe008801303ca 0x22f202cc66b1501) (w 0x1f4c03187c7043e 0x5403187c705e6 0x5c3e480130022 0x2c040c98a6280df)) (q (w 0xa6c56d8185025a 0x1f6400a81e50202 0x4c00887c900de 0x1ba04bc30d00df) (w 0xf0433c404d809a 0x14bc3df84c90586 0x34e456d818503c6 0x35940e687c70266))) (q (q (w 0x4409f810106a2 0x25c037801302fa 0x1f44024804d002a 0x4fc428803e8093) (w 0x7c01fc7c90022 0x4c3e480630f8e 0x1f5c3ec801109de 0xfbc62587c6803f)) (q (w 0x37aa026c0130022 0x1f6400f804d058a 0x1a1200fc7d70fa2 0x3440678421001e) (w 0x89408e81a70a72 0x254c187887d0af2 0x1c2c3ff869f0ebe 0x344424987030e12))))) (q (q (q (q (w 0xdc40e682f30592 0x1efc5ba84e0801f 0x3a1c214842b001e 0xfc1fe8003015a) (w 0x4c1f787c709de 0x7341b883630022 0x4c1f7803f0f8e 0x3e3eb801109de)) (q (w 0x18c3e38c490fad 0x4427780130f92 0x12400f87d1001e 0x7c0078b1f0fa6) (w 0x1243e887d30fae 0x1f4445e87d8801f 0x18c3e3821f05e6 0x13bc01f80130f92))) (q (q (w 0x2bc3e980110092 0x7e00780490026 0x136091811d0cf9 0x134403826f1b99) (w 0x239c00c82230e0a 0x23944a08ded172e 0xbcc0e6837106a2 0x4400183ef0f8e)) (q (w 0x6a00cc7d10026 0x21dc3b386d10eee 0x87c45286f50df2 0x4cc015401b85e6) (w 0x4c3ec801b0f8e 0x1f4c02480190022 0x12400780af003e 0x312c01f400f8026)))) (q (q (q (w 0x79c27683a50f8e 0x1f5c0098011001e 0x14b43df40198fa6 0x29d41fa84290392) (w 0x1f1c01f80eb17da 0x440f384ed074a 0xab46ec401b8026 0x10a43df8703017e)) (q (w 0xc3c59881c90ffe 0x5740848b011bda 0x1d41a883710036 0x1f6474e89d10ab6) (w 0x1f1c01f82f30032 0x3c0f384ed074a 0x4a00cc0130022 0x27745808011110a))) (q (q (w 0x2fa40e487bf010e 0xfc1d287c70006 0x4c00884ed03ce 0x6c6e387d88037) (w 0x13b401f801906d6 0x660088013001e 0x1f1c3eb85e10139 0xddc03181350fb2)) (q (w 0x44009800f09da 0x6200dc7d30032 0x6600d87c90986 0x1f2400c852b06d1) (w 0x44009800f0036 0x98a007c00f0042 0x7346ce40198c02 0x4c0be813f06a2)))))) (q (q (q (q (q (w 0x1f1c3e8801705e6 0x5e00780110b5e 0x1f6459f8e1900bd 0x7e2a28e2a8037) (w 0x18c3e381010036 0xc3e481e5002a 0x1f4400780130022 0x24a00ac7d7002e)) (q (w 0x5200dc75d0bbe 0x91a00ac0170986 0xc3c15d810916c6 0x1b544838767100e) (w 0x123c3dd87b30dfa 0x81c3438805070a 0x984214402185e6 0x17d43358b3f0536))) (q (q (w 0x843ec402b89d2 0x13a403187c70056 0x181c00780030202 0x1f24008801303ca) (w 0x1f2c3e88017002a 0x1c143668322802b 0xd440f08e070f7e 0x44001810109d2)) (q (w 0x543e887cb0026 0x40402f4015802e 0x4c0f384ed0a56 0x3a3200bc0150022) (w 0xc3c483812301c2 0x193446486f50f5a 0x17242ca82f306e2 0xd4400b83a50f8e)))) (q (q (q (w 0x5f409f80030202 0x1f5c00981e709da 0xfa010c011002a 0x4400a84ed002e) (w 0x338a00bc0210fae 0x4d43e4836907e6 0x4400a84ed002e 0x350200ac00f0026)) (q (w 0x1f646e987d117b6 0x23443a803f082e 0xfb400884ef0b76 0x1f6200bc00f002a) (w 0x1f443eb8003003e 0x4c0f280270f8e 0x10a200fc011002a 0x286c010cabf19f2))) (q (q (w 0x442778013003e 0x7e007801507da 0x1b6c36786c50451 0x80c1a685e90e0e) (w 0x7342848ab3116a 0x1f642a282070686 0x1f5c162800f0b3e 0x1f4400f87c9002e)) (q (w 0x286c1f68020803f 0x13bc009800f003e 0x167200fc0150022 0x18dc4ab820705e2) (w 0x1f5c001840b0fb2 0x350403b83c1002e 0x44007801f17b6 0x19cc2374003802a))))) (q (q (q (q (w 0x4400f801303ce 0xf2a001c003002a 0x2f6c6a080030ab6 0x540078011003e) (w 0x1bf45b984e08007 0xe141f688050f76 0x1f645d787c705e6 0x4400a800f09de)) (q (w 0x18fc00540138fa2 0x28c40098bdb0e6a 0x213c1f680030b6e 0x44007801509de) (w 0x7b400282d28007 0x460018aa4801f 0x178444389c91595 0x2854136401387b2))) (q (q (w 0x1e143db89ab18ee 0x15343bb87a10eca 0x33ec2c9801309fa 0x4e2e4863708ca) (w 0x32543a387b9135d 0x33ac35387651ac6 0x1f2c3e681150aa2 0x1f5c3ec87c10006)) (q (w 0x51a00ac231064a 0x1efc6bc8017839e 0x4c00a87d2803f 0x1f5c00887c7064a) (w 0x1f2c3e487cd0fb2 0x344c20140138006 0x43200ac43b085e 0x1c7c483880718ee)))) (q (q (q (w 0x10bc63787290e42 0x2010c43b086a 0x256463b86db0aa2 0x201c3fc878f0c1a) (w 0x1c8438f87270daa 0x10d421784090e52 0x18dc00187cd0876 0x22245d340278fb2)) (q (w 0x1464684402b99f6 0xfe31b853d0a26 0x252c64182171a29 0x1d1c36a878b0f72) (w 0x1b8460687490e8a 0x2ffc2a384ff12ca 0xac3e9803f004e 0x1d546f3834906b6))) (q (q (w 0x2c342e281410b92 0x1f2c009806b0c6e 0x1f343ec87d70f82 0x2dec34240138006) (w 0x27bc35887671716 0x1eec3d983e10ae2 0x25e44b685931612 0x144c29e86370fa6)) (q (w 0x172400187cd0fb2 0x1d5c4818bc6804f 0x14f41928ceb0262 0xae00187cd0fb2) (w 0x9c0158a790f8d 0x21b2013c7d70fb2 0x1eb4483822104d2 0xa24411404998f2))))))) (q (q (q (q (q (q (w 0x3c41ae804910b6 0x17242f0863717fe 0x10d421787ec8093 0x17242c98049009b) (w 0x25b2024c7d90bc2 0x17e31b83df0a9a 0x1ecc3b382f90e55 0x151c27f8bdd166a)) (q (w 0x17242c9805f0092 0x1f6431b80030f9a 0x2f1c08480168093 0x1ac4098832100a2) (w 0x1f1c3d683250462 0x3c41ae86eb141e 0x1f6200bc5c90c6e 0x10342d840638aa2))) (q (q (w 0x4c403c87b10992 0x18c37b87c7064a 0x144400187cd09e2 0x1f0c2dd87d10fb2) (w 0x39c3f3824c80df 0xc8465083af0276 0x2145e48079063a 0xc94118800f0262)) (q (w 0x3e0f685bb0006 0x1f4c3ec801700dd 0x4c3e480270092 0x31e2013c7c10fae) (w 0x2a9c026899b0566 0x164c02f820709fa 0x1f4c2f08b110b92 0x18dc3eb80030f9a)))) (q (q (q (w 0x15464b40498fb2 0x39bc3e6404d87ca 0x1c64299804d0006 0xa4c3df868d140a) (w 0x1b343a0878718e2 0x81c1fe84f11762 0xfc3e88de70f86 0x17243aa834906b6)) (q (w 0x13600187cd0fb2 0x1d9c5eb8c670e61 0x2ab434487b30e22 0x106c2f3854d12ca) (w 0x1d541a4835b009a 0x9c024859f0b92 0x1f0400983fd0c6e 0xc3e687d90fae))) (q (q (w 0x3c449488268027 0x2162013c35103a2 0xc3e6804986a2 0x1f64009804d8f82) (w 0x2c0c08a8d628027 0x1fe43d686b10aa2 0x4c32487a108be 0x1f343e087d90c6e)) (q (w 0x17e3eb87cb0006 0x1f0402f8b991819 0x1e9c3b487a10ff2 0x4c3ec86370c92) (w 0xc3e687cb0fae 0x1be2a887cc80bf 0x207422f878b1bdd 0x17244ab87a10f52))))) (q (q (q (q (w 0x18dc3eb80130f9a 0xd2400187cb0fb2 0x285a03bc05f06b6 0x270450a89c30e62) (w 0x22dc3b4878b0786 0x1e843d387a9103a 0x1dc2e784870c8a 0x1f6431b87d70026)) (q (w 0xd6c1a487c10f96 0x2f8437b405f80be 0x302c463837d0416 0x18dc00187cd119a) (w 0x3c01587d080ef 0x1f0c03b87c7001f 0x1bf43d087c1002e 0x18dc4ab87ad120e))) (q (q (w 0x1f02015c7550fb2 0x1c3c072400f801e 0x1cc414980f3078e 0x2d143e3800f0e02) (w 0x1e2c015835d0f86 0x1bf436a89070ed2 0x255c3d687a70f52 0x1f6431b87c10b92)) (q (w 0x1f4c3eb801307fa 0x1f1c03186f68057 0x1f3400b87c3001e 0x1f5c3ec87c10006) (w 0x5e3eb8755001f 0x3cc3178cad0cf9 0x1c042cc8d331956 0xd240078207085a)))) (q (q (q (w 0xc3e687c1002e 0x1eb448388070fa6 0x1ea43c587a70ed2 0x17c01585cf0c8a) (w 0x1f6431b87d70f92 0x1fe45ef400f8026 0x384400187cd0f42 0x1f643eb80130f82)) (q (w 0x31ac3e6400f801e 0x190200bc7cb0006 0x28345898a69003a 0x18dc2e4859315a2) (w 0x1da463d854d07fa 0x1f343d087a7103a 0x3c00b8e110006 0x5e3eb87d90026))) (q (q (w 0x3c00b8c5b17b9 0x1f6400980030f9a 0x1f64009829d0fae 0x3a3a007c0030f9a) (w 0x108407689f11a1a 0x15b45828c010b36 0x1f2c3eb811b091a 0x1f42009c0030f9a)) (q (w 0x302c1b380131b7a 0x14cc00187cd0f8e 0x5e2a78bfe8027 0x5c2b68cd51801) (w 0x1abc5aa882701da 0x4c37a86fb10ee 0x1f1c08d82f30f96 0x3062009c0030f9a)))))) (q (q (q (q (q (w 0x1abc05387bf1af2 0xd8437d80eb033a 0xd9c1c58c0b107e 0x1f0c6de81ed003b) (w 0x4c28c851f0fa2 0x1f1c08d85110a66 0x3022009c0030f9a 0x30943c586af1442)) (q (w 0x1bb437787ff0ff2 0x46c5aa883f0dce 0x4a43fd89088057 0x50c3fe405f87b6) (w 0x17c4f88421160a 0xac07584c90782 0x15a427c848d0236 0x1f1c28887cb0fae))) (q (q (w 0x17e00187cd0f82 0x46c031c0f11a45 0x1de00187cd0f8e 0x134c01589e313e1) (w 0x14841ea847f0ea6 0x1f1c08d807717fe 0x17c015c0030f9a 0x1d543e087cb0fae)) (q (w 0x1d1c570405f8fae 0x302c3d086fb0c8e 0x19b46d28367173a 0x10ac21d85190fa2) (w 0x1f24007801300be 0x1f043e3811b0fa6 0x3162009c0030f9a 0x2a5c3048613051a)))) (q (q (q (w 0x302c37c878b00bf 0x5c331843506ce 0xc3e6811b0fae 0x19b40f68b5b08f6) (w 0x14cc3e187c90fa2 0x1dc010801680ef 0x1f2c00787cd0a7e 0xd2400187c70f82)) (q (w 0x4c1ae864306b6 0x1d1c6158cec802f 0x1bd437d88770d5e 0x357471d8c7e80ef) (w 0xc446058381038e 0xbcc246851900ee 0x1e61ad83490236 0x1d3c60583810d11))) (q (q (w 0x46c179852100ee 0x2e743c2805e80ef 0x10bc0108da506ce 0x19b403b842b086a) (w 0x190c00b80790fa2 0x4c1ae834906b6 0x1f5c3e687c70236 0xc3e587c9001e)) (q (w 0x2602009c7d30f82 0x38ec4dd40178006 0x1f0400187cd091a 0x8600787cb0fae) (w 0x3c3eb87551375 0x273203cc7c900ef 0x2ffc67883d508fe 0xeec215806b055a))))) (q (q (q (w 0x19b46d2829f03da 0x190c3e180210fa2 0xe3c03c834106ba 0x1f243eb87cd0026) (w 0x1f4c3e080030f96 0x311457f4013801e 0xd041a486430776 0x25641b3828f1356)) (q (w 0x1bf4403878b1816 0x133c3a487410e8a 0x1f1c179811b11aa 0x193c3eb80030f9a) (w 0x3102010c1ed0cda 0x1ac436a814b05fe 0x177c330409380d6 0x45404987910c16))) (q (w 0xd0432183bb055a 0x841c78079053e 0x1f443e1866d03da 0x145c31c84fd09fe) (w 0x1f34009841f0a26 0xc3e587c90fae 0x4e00787d30f82 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8052963453100858569074884066328617),(1,215),(2,633883637832396105710568710184),(3,27203708975708465518551046),(7,17047617688),(8,2080823),(9,8855337958875788451904),(10,4169459607749828091974),(11,794719),(12,1148549312122667180),(13,874055487297098731382727057416),(14,2843644494530159749011511276873539854419566614),(15,84632186719187816987934740),(18,62871669792371028689821838),(19,6247261959577301962236243935993881),(20,1540284404982276118),(21,247744340411227746126833554962774789259289),(23,176478864769089),(26,65288783381671362860073000),(27,29319845619315889687134216),(28,2029285979240723038216),(30,10469908521),(31,21103786612795120489359891019447238697),(32,534847527736942039470343078020),(33,8892344059559316529192),(35,13825794191),(36,69824827367449),(38,10201587777),(44,77077913200367633534492712),(46,1878041178734206981),(47,18480480277786824135277301894806076545305525113485103917637654),(49,270246216158355478),(51,72845344697677667574685705),(54,21762140573662811898560516),(55,14362337375),(56,68010120926458884320796712),(57,9408920465210988494996),(58,84122438541352),(59,8855477593009661607996),(62,549489736101060628),(63,7969930299079226695813),(64,84121834528808),(65,72846082630497610763542661),(66,110510113595432),(67,84122371432488),(69,7047048082313670008857),(70,110511187370024),(72,7379346223155702169641),(73,130868913472664338056814614),(77,4169450571959780933649),(79,72846082535910472508899473),(81,869289846107152517),(93,86442881931259165788028945),(100,11806281034482084618249),(123,1033125766064871882756),(127,4868332968512300235693847414374533),(131,85772108734599),(134,1022631562947896697000917540889),(135,3468379716618840866835),(140,12618036868861837647879),(144,1540282755446136851),(148,12617996332615961337863),(151,9408708772935536533544),(157,963853893275656326),(204,71636972226331059244212378),(218,534850852282945979700842012808),(219,47525620721578902731620965680362438670),(226,10201079841),(235,486442091438907409),(254,240187571256539000200591908889),(260,1603327101975732229),(263,95118829854760),(264,11544076329),(265,11074043945),(269,31131979875570177766735876),(270,1396146124410396679),(275,767611684168060962188527058950),(277,596753596976899554611077095464),(278,127005338427432),(279,100616522227752),(280,127005875298344),(281,127004801294376),(282,1040437629144195247),(284,633902378027481710916028268727),(286,105565532897321),(293,6789194543930004275240),(294,8560118009300832780328),(295,8560081975006121230376),(297,8560118009300832550952),(298,8560118009300698333224),(309,14020966714974589665325),(313,8117414155484079988869),(316,8744801627218558124072),(329,1657487398176940073),(330,33854018585804027585839148),(332,633883637795502617563149607062),(335,77077876451004021784944680),(340,12618536826695666352150),(349,20670013476),(350,4650206324042094278847692664151046946476597273),(360,33852284393686771224117264),(362,65289115526649130328948868),(363,8892371076208741384232),(364,9445602261634724896913),(365,9408924951217289158812),(366,106114751766568),(368,132503030833192),(372,106114751537192),(373,132504104607784),(374,132503030603816),(390,17046446145),(402,106115288719400),(404,101717107744808),(405,58337681405927364815429672),(407,101717040627753),(409,328790262736429061),(411,15385134030717192724506),(413,1030000267533357903715126943764),(415,8080543201829485658269),(426,414366902866223136),(427,130869171668525777130995720),(439,51509674068472335329081600336944316420),(453,140200686117036),(454,871606505301537087466731175977),(457,9408924972107942797352),(460,139650796011693),(465,34155548897790901409284113),(500,1085494517682479270),(501,121508518396059),(504,55616491367525793297137798),(512,77077913344508114605678737),(513,1477231810236194886),(519,8117540284860613075076),(526,12396716470724299653136),(528,224306412503116),(536,14021110830164813267021),(539,15237433991081509568534),(550,1941645),(559,15237582624165011775561),(563,240182432915918712263783161878),(569,572019281391763516),(586,277323052425788736680382013444),(590,9445818456959444590745),(592,633902378027459192917488508968),(605,1540282755445891091),(609,16106659881),(616,7047048082313669976084),(641,2555860939761960315924824438521864),(643,129661795582611912733114394),(657,1153061707440529568),(658,9408924968811823866001),(664,123160135065756),(695,7748194936498224836867085530775596),(714,1878119801802334268),(717,3210003715041821663252),(721,229255422312453),(722,31133049903827740552118294),(729,9408924972660920205478),(732,132506789404712),(733,128108608430120),(734,132506789158952),(736,131957033582633),(742,4169455102501000265774),(748,72543076295233322559504524),(749,47833118335005),(757,4685936919365754150934),(758,38387490413869084560539692),(763,132506789404744),(767,1148544913472348350),(794,1544801748974714930),(798,70126184003803229971349637),(800,3320765255824928448516),(805,1878060424416092181),(808,945896811412547764048678862926),(809,23891558445),(827,13209409044479287418887),(829,216055712751622),(830,218254266122244),(831,13208332659427186671657),(833,222652312633348),(837,229254348898324),(838,216057927548972),(839,31133308234815862091358230),(840,3514653),(841,1445717610041311280),(848,3547409),(855,3514649),(856,3547417),(860,3547421),(863,3514655),(864,3547423),(867,56826565858343750252757496089574432772),(868,77380661164109204261380241),(871,3449129),(872,3481897),(874,3547433),(875,216060075294796),(877,217707194990636),(878,222657145061452),(879,222105241501740),(880,224854020571180),(884,12618144960200697258009),(889,16624574865262901811396616),(894,3547447),(895,124826092304153396034289690),(902,3547457),(906,25502122043),(909,391848905400516637),(913,3023177),(914,3481929),(918,4169401060404647919648),(919,217709342736460),(926,93092269001467617394106388),(927,15237582613719651172374),(929,3449175),(931,3514711),(933,1013420430030463129),(934,100615582834820),(938,7583793193),(943,3514721),(944,4169401057655868891191),(947,3416421),(948,3449189),(952,140203907358895),(955,3481959),(956,2941239),(959,8523538487),(964,77380144655277889710121120),(965,3481969),(966,1148519072331563158),(969,1657386790178791441),(970,119998505593084561550655492),(971,222657480679500),(972,170430141308983),(973,12685009052),(978,708130115032182807599855616017),(983,85837312131222542831747084),(990,85771571437601),(999,12987651859851130929184),(1006,12618036868861838114889),(1008,9445818464106941120677),(1009,210015244501054),(1012,8376949636931804880066891426742276),(1013,9408852908468268966041),(1015,28412966809682178847457300),(1016,28412966809682178847457288),(1017,436896997308571656),(1018,1540284404713701401),(1019,106389641527148872808505361),(1020,3383639),(1023,3383607),(1025,2287643980713353723924),(1026,210015244525623),(1027,3416445),(1028,3121505),(1029,4501491996077509541920),(1030,549492487162011680),(1034,232759024547822918320613670929),(1036,1540282755446104086),(1037,170430141284407),(1038,3383679),(1039,572019280922026044),(1040,572007736049909820),(1043,169328146358297),(1044,3984933619668491968572),(1046,14563876936),(1048,33854018585810625662386222),(1049,101715093749800),(1050,3579082729298825060374),(1051,3137889),(1053,77077323035185857238147225),(1054,3800452665382795526166),(1055,3210012724991398977556),(1056,1153061708514517182),(1057,29319919527919614859722784),(1058,29319919527907518755242016),(1059,279803768797938281253037219872),(1062,15348127970173423058976),(1065,15237582622516415488022),(1071,19647332235245232410853396),(1072,1153061708514468047),(1073,123708817088660),(1075,77380144799410671112659097),(1077,30238516125718),(1078,3320765255823988736044),(1080,101167351906367),(1083,3416373),(1084,557138305318050595106783150129),(1085,2213834486420378664980),(1086,12987016787981905813536),(1088,8892253987565024190600),(1089,572004985794273297),(1090,1013396238090027144),(1091,3383655),(1093,172882219708903692861479512153239513825312),(1096,227057674674231),(1098,391848905736118297),(1101,549489736100904980),(1102,208915732897821),(1105,65289410719603500095029393),(1112,3137879),(1113,14648255077280830267396),(1115,3449161),(1116,2693449837284629331988),(1121,436900847009005628),(1122,4501442453731889610784),(1123,169328817659940),(1125,1022608598670481767612419940439),(1127,195719982514217),(1128,38387896215219308503482400),(1129,3121495),(1131,61147043669523283903170201133261373481),(1134,77380144655275690619568285),(1135,436896996973330461),(1136,9445602257235134111805),(1141,633898146676441616215547707565),(1142,4501442454832206544928),(1144,29319919527919614054105110),(1145,69824827408439),(1146,1148550411701723343),(1147,4501491978483175751712),(1148,549498532529569824),(1149,3468379737511575207961),(1150,8117414155484147056661),(1152,7707949547534311202693076124139580),(1155,3547445),(1157,169328817618985),(1158,508960090045915161),(1159,229255422705724),(1160,71282143441296294335518267652475895826),(1161,34156213174251582665654304),(1162,34156213124710336557350944),(1163,24181209932196912868540424),(1164,1153045214564819145),(1167,2433305),(1168,1585320401456832537),(1169,3800421130838347137049),(1170,9445881516150924779703),(1171,1148524020133732499),(1173,18777171050467883472543393971406290964),(1175,225195925965029384),(1177,1396172513025007638),(1178,15237402456538739040278),(1179,85772108046369),(1180,10330505466592283009046),(1183,162730472685576),(1185,62870636653085369849487502),(1187,235301662851092),(1188,29319919505397767626555414),(1190,1878170383900614716),(1191,15384926870631891673094),(1192,39881383643390443759082513017571754120),(1194,8523620381),(1195,208915397484636),(1197,12986944728738600427593),(1198,66498004403236016451911820),(1199,96718234826099057001496593),(1200,11806353092076122742801),(1203,1878122005388558377),(1205,15237582618667453587521),(1208,77380661164109754017226905),(1209,15237506057473788264470),(1210,77380661164111953577377937),(1211,12101964911451361034265),(1213,2878034374362090676251),(1214,170430141259831),(1215,66497856833787026402869393),(1216,14362091615),(1217,77077323008157661598851232),(1218,15033163863),(1221,106115557081245),(1223,77379554359465331444269213),(1225,15237474527328594370598),(1227,7969822193993922060423),(1228,210015244443703),(1230,77378373727311667630702749),(1232,77379554359468629979152541),(1235,65289410679057909577621637),(1237,208915397484604),(1238,130857386434599),(1241,990910675546087557),(1242,1148519072331563174),(1245,1148544911525994536),(1247,127558852092039),(1250,292756517713813512),(1251,1040432681274491015),(1253,572007736049934396),(1257,117659959222405),(1259,4685864843627962171424),(1263,1612345297286537254),(1264,53198639728292135961665617),(1266,210015244443713),(1267,140754602934335),(1268,229255422902308),(1271,1837530776884428881),(1272,224851805773830),(1273,8892235975917911089192),(1274,15090697708021584494617),(1275,103373488217656165558485017),(1276,4685909895569302077472),(1278,4827787959666002072814074915397640),(1281,62871559003799854209179781),(1284,3137817),(1285,38387896201690913408499734),(1286,195720653889604),(1287,208915733028924),(1288,594278925824170941534547869856),(1292,33853243727977340482420752),(1298,7708107958821392034380084798783520),(1299,84628017435285879810891796),(1300,9408924968812025708745),(1302,77077913376038258994585776),(1303,195720318345284),(1305,10367642179909597126688),(1307,633893310309008281562007019652),(1308,175926223003680),(1313,1783487579208278065),(1315,1148550411634352305),(1316,1148550411634417830),(1318,210015244525627),(1319,1445725307562344510),(1324,572004985794428960),(1325,38387896201692564689485856),(1326,7564011834922329342097),(1329,1148550411030372524),(1330,24181209923189713613799432),(1334,9408924972109419585729),(1337,7674638256168252833927),(1340,69825498374169),(1342,4685909894469454888992),(1344,77380661164105354695614504),(1345,77380144655277889709908113),(1346,28412966823211121684848665),(1347,6161541305933924343830),(1348,202317723467824),(1350,1585320401457127453),(1358,82473305399323),(1359,508957339790188576),(1364,38387896273767753061204000),(1366,210015244632158),(1367,8117490733720444018833),(1370,3579082723800595562513),(1371,195719647043657),(1373,123708212748441),(1377,210565000470588),(1378,119859250946199),(1380,106389051217826614702506001),(1382,7969822202790015082632),(1383,436900846472011805),(1386,1035950524204638342),(1387,995365342476222524),(1390,255044968012293734397047472136),(1391,14056855885013754445856),(1392,1540298698834763798),(1394,1860038328989442086),(1395,3579091736497408417814),(1396,12618536826695666352153),(1402,7969822190145161560199),(1403,37178048044889095121666070),(1404,29319919527919613383016470),(1406,1585320400987488321),(1409,6936816844380297962602180143947780),(1410,3579060206902842753046),(1413,1153061707239055532),(1414,4685981949314176983048),(1415,77380144848956865694474416),(1417,195720318345252),(1418,436899197472735254),(1419,4169401052158310711328),(1420,77380144799411770624311449),(1421,229255422681108),(1422,77380144799410672119259281),(1423,7583834153),(1424,1585320400517308441),(1427,1585329197751713809),(1428,38387490413872933992087596),(1430,1085491218744877213),(1431,1153061708514517214),(1433,9445881510652964102334),(1437,100066028150881),(1440,9445746397715736567965),(1442,170432825581593),(1443,77077323035185856701276317),(1446,1391717843812425748),(1447,28412044404934395033763862),(1450,169328817659924),(1453,9445746397715199426717),(1455,208914457829405),(1459,1153061706366836926),(1460,77380661380308377942892584),(1461,9445746397715199697049),(1462,11437553318590417354774),(1463,2695489),(1467,72845344589573134576918664),(1468,77380661380308926490812592),(1470,11806353092076257116189),(1472,1148541612991111321),(1476,38386715538020300621299756),(1479,72846303856302561189494824),(1481,9408924968811891384480),(1482,30829748465705265861550086),(1485,591805464962424588981524570308),(1486,15237433991081979469849),(1487,1585320401457192977),(1488,3579060206902842753032),(1489,12886450351),(1490,12027736547755672788998),(1491,195720653889577),(1493,3800466176181677662233),(1494,175926223028253),(1496,229262670831657),(1497,77379554359468629978980392),(1498,1720444884026662999),(1500,77077913376038257987813548),(1501,1585320401323089945),(1504,77380144799411771630887057),(1506,41409288413533699224158240),(1508,905303798645293096),(1509,486442092177580064),(1510,8892303533760947888168),(1511,8301904129062719357064),(1513,77380144799411770892746909),(1519,188022595969049),(1521,1261055728781828104),(1522,1585320401457225760),(1523,1008928926910300366),(1526,86321931657350),(1528,3320765255821304053764),(1529,77380144655278989489971345),(1530,77077913200371483100315688),(1532,169328482000916),(1533,1333197993806274568),(1534,8744747577974843482260),(1535,3542193746400837730332),(1537,4169428084752130842649),(1539,120959769190533),(1541,1396163717401862169),(1543,162730942472200),(1544,30830929165428868883472390),(1546,7969822190145161552008),(1548,1261021641035620360),(1549,8301904129062719234088),(1550,3579091739246187544608),(1551,118753497489429),(1553,270246217433554952),(1554,15237433991081509568537),(1556,828762946817548328),(1561,72846303856306410151280680),(1562,6490650876937184922515829558607897),(1563,2398355985747843350569),(1565,1387141673934725125),(1567,229252201373737),(1570,38085258954455229361668140),(1572,62129319632937),(1574,15237474523479968129046),(1575,1153061707440677054),(1576,8892344059559316529305),(1577,12987079838376689066064),(1578,106390158108042179981795401),(1579,7969862735736215904406),(1585,217707664891948),(1594,7969822190145430036616),(1600,1022606481648295318176236380185),(1603,8227639708527095914504),(1607,12987016787982040137801),(1608,208915397050413),(1610,881516675298155353379600252932),(1612,1148524020133732502),(1613,1387144422109716500),(1615,77077913376038258323415080),(1616,106115691372716),(1617,869295895434592406),(1618,6003845798770920023015486570676228),(1620,7969862735186661417107),(1624,1153061707239137463),(1625,7464832944337904382840132212473897),(1626,17047404726),(1627,1157548813655220406),(1628,153937466597401),(1629,59243416400319521383055493),(1633,229254348898340),(1634,6936799510801379760661065411739652),(1635,195719982514212),(1636,1153061707239112815),(1637,463901000940593174),(1638,66497856775238581576958099),(1639,1153061708514443471),(1640,1148550411634614494),(1641,68009493773203469805756551),(1643,8301940157310250983464),(1645,34155954870289456265691158),(1647,4169401060404647960601),(1650,123709689569425),(1651,1148541615004688541),(1652,58337681405931762861875240),(1653,1022608294705032899583736995880),(1655,1013416031312617512),(1657,1950106471769513992),(1658,140202833862860),(1659,77077913376017366998450333),(1660,972890232944042137),(1666,9445818456959042035872),(1667,9663946777),(1669,1261113454618681364),(1670,1787969185918369801),(1671,31133160660864922755940356),(1676,12214525975),(1677,28412966742131483441569812),(1678,1265563178176503830),(1683,110511187443849),(1688,10330568516987066195975),(1690,169328146489385),(1693,1585336895406874641),(1695,210562315698231),(1696,123709689569481),(1698,1387136175772475397),(1700,2213857004418515517460),(1701,391832960938221587),(1703,222105442828317),(1708,77380144655275139320225945),(1710,3468379739159299039239),(1712,1540300897656692758),(1713,1261048029516054533),(1715,4381456084685895995358423942504484),(1716,169328817659945),(1719,15237474527328594223145),(1722,436896996301971481),(1723,28412966764646182573752340),(1724,109960826658825),(1725,3578893552822956269590),(1726,42540184495349495172327110643641745561),(1727,47833118335008),(1728,1148550411634614491),(1729,10330568534581466963993),(1730,3468379732012473458708),(1731,3800421132487614603289),(1734,77379554359467530467352616),(1735,8892235973168259457064),(1736,3210026233040562528273),(1738,8560226109437798195345),(1741,762594036447008849771186241542),(1743,10268876934),(1744,4685981958111478079561),(1745,12214853719),(1746,9445881510652964077758),(1748,1148550411634352311),(1751,55617081730897292299370536),(1754,549492487161618457),(1755,1585329197751656465),(1757,508960089106292765),(1758,1148541614937350334),(1760,1333105625030533145),(1761,1261030437330010129),(1764,1261025489527685125),(1765,463918594066161671),(1767,72845197002109745213046920),(1770,31133418915284153847521318),(1773,279805582297442755326731616278),(1774,9408924972110761763009),(1779,7583637533),(1786,114860570922775532060327958),(1787,17046364215),(1790,14508622630536774728990728),(1791,1720444883154165807),(1792,1585320400316342304),(1794,62569032400989367489888392),(1795,229262670397481),(1796,31133049917338539434254358),(1797,1441214007528112169),(1802,62129319673892),(1803,252558810625198520023753211908),(1804,14832746653),(1811,72846377778403339872559238),(1812,1148550411634589889),(1819,12987079838376689000521),(1821,3579060207452598640665),(1824,72845455346594921403482248),(1825,8892344072205176938656),(1828,508967236401659964),(1829,123708816695429),(1833,213859374194732),(1834,9445746397715199402129),(1835,6490650869682707586535383799840777),(1836,77076142290422408846508185),(1837,1441187617638162449),(1839,210015244501039),(1840,15101305038),(1842,1148548761561579675),(1843,1148541614736023735),(1844,12986944724889437282336),(1845,7342241041083630362646),(1847,1540282755446259737),(1848,8302034751047790207121),(1850,77077323026178108227592345),(1851,3320765255824928448533),(1852,65288783485255803557019793),(1853,111527576246996398353072132),(1857,169327542378521),(1860,77077323035185307482333337),(1861,15906472125),(1867,436900847008841760)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2298062 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd9c2c68c4f19c9 0x352441f8d790372 0x46c17980f1125e 0x72010c0030f9a) (w 0x7600187cd0236 0x843e181ed1b7a 0x53448f8ca48043 0x2be203cc06b1aba)) (q (w 0x4c3e88017038e 0x1f343e087c70236 0x22c3e140978006 0x1f34730852b1666) (w 0x1d04570408b8006 0x1f608d868b00fa 0x1e9c3fc87691929 0x172432680998f42))) (q (q (w 0x84299807d01e6 0x1f5c04b866d0116 0x1f4c3e587c9001e 0x1f043e3811b0026) (w 0x1f32010c0030f9a 0x176203ec003130a 0xc1425480a703fe 0x1bd40e188770f7e)) (q (w 0xe2c605880305ba 0x46c1798dbd06ce 0x2d1c00187cd0f8e 0x21dc086408b8a56) (w 0x22c51386a90d4e 0x22e3e380030f9a 0x1efc6bc86af1831 0xe2c60580a70df6)))) (q (q (q (w 0x6742228da506ce 0x7b45a3808b01d6 0x14cc03e866d0a56 0x46c3e587c9001e) (w 0xc3e687c10f8e 0xd743e183490682 0x358c08686c6812f 0x241c3fc8b9d184a)) (q (w 0x46c3b187570d62 0xf54003409d8692 0x20546ae8c870972 0x1f2c3df8d790386) (w 0xc3e687c70236 0x1c2052ccf50856 0x297407e832f05d2 0x155c67a80a512ea))) (q (q (w 0x7b4007866d0f82 0x29c6838b4e80e3 0x11146d283670716 0x3ac0cb819d02ce) (w 0x7b4038808b168e 0x323c3e8866d0a56 0x3c3eb8097013a 0x4c3e987cb0f92)) (q (w 0x1f043e3811b05e6 0xd241a080030f9a 0x86010835d0f86 0x1f4038c66d1961) (w 0x26ea03ec533001e 0x1b5445b878b057a 0x1d8c3ac875b0eba 0x1f343e8848d0ae6))))) (q (q (q (q (w 0x1f2c007864f0fae 0x22e18587c10006 0x1e204bc8b90f95 0x3b417f8a5d1a0e) (w 0x206404b80eb01e6 0xab408a80930e92 0x369414f81ed0776 0xd743e1808b0cda)) (q (w 0x1f3403e80770682 0x1f4c3e080030f96 0x84007838f0616 0x37d2009c0130f92) (w 0x332400a40218e8e 0x1f0c5ff81ed003a 0x1f3408d87cb00c6 0x14443e8866d0006))) (q (q (w 0x100c391805e802b 0x190c5ff8435085e 0x541ae834906b6 0xf643e484fd0a9e) (w 0x1f343e58d870236 0x1f1c00b85330006 0x1f043eb800f0026 0x1c542e6864c802b)) (q (w 0x19942ef89730f42 0x1f0c29581ed003a 0x46c2a4854f00c6 0x1f341ec89230446) (w 0x19b429987cb0006 0x4c3e380170fa2 0x1f2400787c10fae 0xba425b401d802a)))) (q (q (q (w 0x8202fcb670776 0x302c49a86fb0f42 0x1734215805f06ce 0x2d6c2a4854f0f2e) (w 0xd6c3e186df03da 0x741a0835d0692 0x5c3e8866d002a 0x46c3e4800f0a66)) (q (w 0xf6449182231b0e 0x1f5c3e080030f9a 0x563e380130f96 0x7608d81c71bb5) (w 0x191c20185010055 0xeec1a085c90c9a 0x7a400e87d10cda 0x25dc1b387c305d2))) (q (q (w 0x201c3928c0b104e 0x1d043a286fd120e 0x3c00a82a90e92 0x46c17983d90f92) (w 0x1f1c00187cd1b0e 0x1f2c3eb80130f82 0x1f3460187d0802b 0x1f2c3eb87c10006)) (q (w 0x7403887c8803b 0x7600a800f0026 0x2e9c10b83250639 0x1d143b3877713be) (w 0x742998ae90e82 0x4c00187cd0f82 0x541c787cb0fae 0x1bca009c7c9001e)))))) (q (q (q (q (q (w 0x5660880330076 0x7622e84811225 0x71c08d82f3002a 0xc42408006802b) (w 0x5447d87f31292 0xff42898519038e 0xc3e687c70236 0x5447840218b92)) (q (w 0x840e3890d162a 0xff43eb85c9002e 0xc3e687c70236 0x36941ae84d0802b) (w 0x2d0448c80eb0f86 0x4c3e0807309e2 0x3c33680030f9a 0x16ec20c40218f92))) (q (q (w 0x1efc01c805100ca 0x6e40f681f50f86 0x46c29184f10792 0x350433680030f9a) (w 0x1f44010855719ea 0x3c3e087c7002a 0x563e980130f92 0x21b402a82b31bf9)) (q (w 0x27ba00ec01d1822 0x25243f7805513e2 0x4540e3801d0fe6 0x1f041fe85130a32) (w 0xd2410380170b92 0x544dd875506b6 0x1f5c00787c90026 0x7600187cd0fa6)))) (q (q (q (w 0x744f487591775 0x1f042e489bb040e 0x543e987c9001e 0x763eb80030f9a) (w 0x3ac3df85c90135 0x148c03989bb03ea 0x1f4c00987d70f82 0x743e8866d002a)) (q (w 0x1a00ac7c9001e 0x7608d81c719b6 0x72010caf71015 0x46c0e3890d162a) (w 0x7600187cd1b96 0x3ac2cd835d0f85 0x148c03981b903da 0x1f5c00e87d10cda))) (q (q (w 0xc3e680150f92 0x763e0800f0026 0x1d9c2d186411419 0x336c2e481490d52) (w 0x1b343c382928057 0x24443b68a2e8067 0x172401580ed1cee 0x4540e3853f19b6)) (q (w 0xff43e685130a32 0x1f0400980150fae 0xd746bb402b8006 0x4543e185330073) (w 0x6e40f680eb0b0e 0x148c03984f11a82 0xac3e8866d1cce 0x1f1c28887c90f9a))))) (q (q (q (q (w 0x1f040078013003a 0x1704192402b8006 0x2b5418f83c90822 0x71c010403b99ea) (w 0x1f5c00187cd0b92 0x5c00187cd022a 0x1c2010c7c10056 0x7b4083813b0076)) (q (w 0x148c03984f11a82 0x843e8866d1cce 0x542cf80130006 0x743e387c9071e) (w 0x27c46bb4013801e 0x566ae8b050842 0x1f34289853f022a 0xd443eb8b170006))) (q (q (w 0x1f5c3e58cdf03be 0x30d200ec7c10026 0x77c73b890f0e0a 0x117448940218b92) (w 0x77c01084811292 0x2f2c1fe8d770b92 0x1f341a881df0b92 0x260408a87d70006)) (q (w 0xc3e687c10a32 0x1724414801d0026 0xc3e687d706a2 0x10ec013401d8026) (w 0x2c6c34585490a9e 0x3c419d8d7710ee 0x173c58d402186a2 0x9e1a8833b1256)))) (q (q (q (w 0x19346868cf30f59 0x395a015cbff0e5e 0xf0c4878a650e0a 0x3b42e4802b090e) (w 0x742a4854f004e 0xd443e581c50042 0x1f343e087d70026 0x234c73740278006)) (q (w 0x108429083d50c9a 0xadc1d3403b8ea6 0x243c72487050be6 0x172420d84870786) (w 0x23e452188f680ab 0x172402a803b0c72 0x1a0c4f8867d0f02 0x35dc6ae80f301da))) (q (q (w 0x1f340e28021004e 0x1f04007864f0fae 0x4c1a8801d0006 0x1f043e681150f96) (w 0x1aa468540278006 0x1cc07585c91636 0x1f5c3e680270077 0x4c1cd87c1001e)) (q (w 0x9e00e87d10006 0x15635386331899 0xd441cd8d0b10f6 0x17e00187cd022a) (w 0x23da031c693074d 0xadc63186db0c76 0x245c68680630582 0x12e431a8bde80c7))))))) (q (q (q (q (q (q (w 0x121c23f802b0c72 0x172470a806305fa 0x8402f80ed0b26 0x4541a887cb07b2) (w 0x71401d80030f9a 0x3c3eb87cd004e 0xc009839b0f82 0x2d52007c01d0fa2)) (q (w 0x1a9c43b893511c2 0x24ba009c14b0d52 0x1f346bc801f00aa 0x7607880030f96) (w 0x1ac49780550295 0x74177809f064a 0x1f2c00787cd01e2 0x98a00ec7c10006))) (q (q (w 0x11f45f84021867e 0x15d40b681690866 0xd7428e81870316 0x3c40a3805700c2) (w 0x14fc3e081c7022a 0x231a013c0030f9a 0xae1b7835b0416 0x5246b1822301da)) (q (w 0x454179897d11f6 0xf6429f87c1038e 0x101201dc0030f9a 0x123c0a38575183e) (w 0x1563e587bf1af2 0x2ca402bc35b1921 0x1f3c5568637149a 0x1f1c0f48bf50fb2)))) (q (q (q (w 0xbac01387c30076 0x1f040e387c9001e 0x2eac00187cd0a7e 0x1c943ab87b900aa) (w 0x1ac448386b9100e 0x1d143fc87470dfa 0xf6457487490e82 0x1f040e381150fa6)) (q (w 0x13e43e587cd0a7e 0x385a013c0030ad2 0x4544018d1b021e 0x1a01dc53f038e) (w 0x2f7c2ba83d50a32 0x1bec3a3875f0fea 0xec33d86c3044e 0x1f64516847b0666))) (q (q (w 0x1f1c1798a791aba 0x14fc3e081c7022a 0xc3e6859f0f96 0x3c2dc87c905d6) (w 0x22c4328403b804e 0x1cbc07987810f2a 0x1d5c21881470dba 0x2c1458a87a10d4e)) (q (w 0x1f6402886371196 0xc9411889bb1866 0x181c17585b90076 0x71c08a87c9001e) (w 0x167c3e5853f0f82 0xee00187cd004e 0x1f642fa8a870b69 0x1fe440c8d450fd2))))) (q (q (q (q (w 0x1aa435383d310ee 0xec03589390fe6 0x181c3e580270b3e 0x1f040e38115001e) (w 0x9e00187cd0a7e 0xdbc2e980f30b45 0x88c32983df000e 0x1fd433b8bdf0976)) (q (w 0x1fe44438ae512fa 0x1aa435387670ffe 0x164c179853f038e 0x192c245884c800f) (w 0x133c28c85d300da 0x1fe444389f70cee 0x3b46e4814d0a7e 0x71c08a80070292))) (q (q (w 0x1464564806c8077 0x53429f89f70232 0x1560e381151b92 0x25f460583810055) (w 0x1d5c02a87490dfa 0x3724076803b0dce 0x45417980070292 0x9c1fe87c1038e)) (q (w 0x1e00187cd0fa6 0xd041db838f0fb1 0x8342ef8307176a 0x2f9423d8d0f0c4a) (w 0xae00187cd0af6 0xc1c526835b0add 0xf7c015866b0fb2 0x14fc5f28d0f041a)))) (q (q (q (w 0x343c07980030f9a 0x20645ef84bb17ca 0x1fe440e87630fea 0x1aa435386b110ee) (w 0x14fc3e081c7022a 0x1f343e982eb0b7a 0x1c3e387c9064a 0xae001800f004e)) (q (w 0x14fc3e08db50f85 0x373a01dc0030f9a 0x1efc10a81e904fa 0x51c028805b04aa) (w 0x2034687800d01e6 0x12ec267862b0076 0x71c08a87f517be 0xbac2de853f0f82))) (q (q (w 0x1f2419287cd0fa6 0xac00180070f8e 0x1f0a015c00f004e 0x1f3429f87c11242) (w 0x15c2f6403b8006 0x15631b8bb5149a 0x1f643358cf70471 0xec58a8be500aa)) (q (w 0x1d1c40387570f72 0x45401587410ff2 0x16f429f87c1038e 0xc943e687d305d6) (w 0x9c00387c70f92 0x200a003c003001e 0x38a41b3850d11fa 0x187c70c82851082)))))) (q (q (q (q (q (w 0x2de45dc8cf70852 0x1f0c3358a6d0bea 0x1f1c53c8d750fb2 0x16f43e081c7022a) (w 0x3c3e482eb004e 0xae00187cd000e 0x3284073827d0335 0xc8407e8e191316)) (q (w 0x25543e18235063a 0x9343ec80851792 0x8c46d48c3307d2 0xbac003802b064a) (w 0x9c3e4800f0b7a 0x35ec68e8cb8800f 0x366a015c53f022a 0x2c4c08c88190ba6))) (q (q (w 0x21dc3b387f9119e 0xee10386a90d4e 0x2fcc31182ab1315 0x2034210405585de) (w 0x2c543ec86370bd6 0x113465080550cd6 0x7a406e80db014e 0x1443df84b105de)) (q (w 0xec0a68dc313ea 0x1f1c6a5802b0f86 0x1f4c6658593040e 0x71c08a87c9001e) (w 0xc3e6853f0f82 0xae003802707fa 0x1efc1b3806513f9 0x17d467b8a83076e)))) (q (q (q (w 0x1f643e1866b148e 0x1f1c1978a791aea 0x1c3e081c70f92 0x3c01383fd0bee) (w 0xee00187cd0056 0x20744298dff1061 0x8202ac6a71466 0x29c22686210bf2)) (q (w 0x220422880dd0852 0x108425882ef03d2 0x370c4fa80510f7e 0x1f0c4068055029a) (w 0x1f6431b8955162a 0x167c2fb803b1b52 0x9c1fe80070056 0x3c30381c70a7e))) (q (q (w 0xc3e681150f92 0x35e428140078f82 0x3c29586070802 0x1f2c1ec88f30fb2) (w 0x1f3408a886b0f86 0x1c3e887c10006 0x33d40338c868043 0x23cc3ec800f0042)) (q (w 0x21ac3e187cb07b2 0x1f4400187cd022a 0x863e087c9000e 0x3b4329897d06dd) (w 0x164c37e876701e6 0x1d243a082230026 0x33d457488fb00ce 0xbcc3378b5b0a66))))) (q (q (q (q (w 0x1f2c1ec88f30fb2 0x45443587c303da 0x12cc3e480030f9a 0x1f0401081c30f7e) (w 0x4e00780070fa2 0xaa43ec85331961 0x7c35387f90dd2 0x10c04f87c301e2)) (q (w 0x1f4c00987c7064a 0x1f0400187cd022a 0x1f2c00387d10cde 0x4e00787c905d6) (w 0x17bc12c8297036d 0x196445986b30efa 0x1eec6b18bdf0976 0x1bf435386bf0e8e))) (q (q (w 0x2d141ea8b9d0df6 0x454479886b070a 0x23a00fc5510c6e 0x27c1268023137e) (w 0x1f1c19282311866 0x2da42dc87d9003e 0x1f3417580130b3e 0x19bc30387c10006)) (q (w 0x1f2400387d1001e 0xe444c740138f96 0x1f0c3ec8841148e 0x361c435801f0fa6) (w 0x45430387c7065e 0x19bc3e080030f9a 0x1f2400387d1001e 0x86a00fc0130f96)))) (q (q (q (w 0x81c41e86530576 0x358c0a580ed0b26 0x1d0435889070ece 0x1ac2a886e90e92) (w 0x1f3408a80130f96 0x2682010c7c10006 0x843ec838f0ee2 0x743e1800f0cde)) (q (w 0x1f3408a801f0fa6 0x1f443e487c10006 0x1a9c6e1401d800e 0xbbc17287bf1902) (w 0x1f2400787d3003a 0x1f0400187cd022a 0x4c3e580070fa2 0x2c0c3178ab6803b))) (q (q (w 0x2f7c2678d450043 0x21dc3b387f91032 0x1fc435486a707aa 0x4c0358115029a) (w 0x1f642a887c10f96 0x2e52011c0030f9a 0x24fc6e083db1a6a 0x1b4415d84d31032)) (q (w 0x1a9c35688770ff2 0x9e103806b0d52 0x1fe45ef8021099d 0x329436686cb0ece) (w 0x1ac08a83d507b6 0x34d431886528043 0x370460782bb05a2 0x1d0436a89070ece)))))))) (q (q (q (q (q (q (q (w 0x3b40108e6f0e92 0x81c0138d630296 0x1f642a880230386 0x1f3408a800f0c0e) (w 0x1f2c009806b0006 0x167c00f830b0f82 0x3c3378925003a 0x1f443e4801f003a)) (q (w 0x2cb43e14013800e 0x454007886b003b 0x1f443e080030f9a 0x7e00987c9000e) (w 0xd9c0a38a090cb1 0x3a2c13c83b700a2 0x13c45cd83c90bba 0x1f3408a86370aa2))) (q (q (w 0x177c58783250006 0x4c25685bd0c4a 0x6ec07882eb0cde 0x1f1c00780430f86) (w 0x1c3e887c9003e 0x160420840218f82 0x10a4141844714c6 0x2de45fa823907f6)) (q (w 0x2c3c01087d91cce 0x16f417583251b1e 0x12b43e4866f0006 0x3c00387d10026) (w 0x3a0a00fc01f0f8e 0x1f3465c86a910ee 0x7400f87c10006 0x1f2400387d1001e)))) (q (q (q (w 0x6ec01c401f8026 0x1f04010c11501e2 0x1f346ee87d90aa2 0x1f44009801f0006) (w 0x7400787c9000e 0x1c3e8800f0f92 0x2f9400a40078026 0x1fe43ab8351162a)) (q (w 0xf6408a853f0fea 0xc3e587cd0fa6 0x1f0400387d103be 0x2be428c80148027) (w 0x1f2c3e687c70236 0x1c1a881df1d2e 0x16ca00ec7c10006 0x5411885191cd6))) (q (q (w 0x296474b801d0fb2 0x16e41a881150a7e 0x1f2c00787cd0026 0x1c3e881df0006) (w 0x147401b40138f82 0x7f200ac1df01e2 0x119c74b84850572 0xd4408a853f1c76)) (q (w 0x1f343e881df0026 0x1f0400187cb000e 0x1f6466887d28027 0x24dc0788a5900be) (w 0x1f2c00787cd0f86 0xd4400987c10006 0x140a00ec533000e 0x23ac2d9401f8c0e))))) (q (q (q (q (w 0x16e411885f51b02 0x2c2c170801f0fa6 0x1a9c3ff87990f8e 0x19a408a87cb17c6) (w 0xd443e08a590fb2 0x3c00187cd000e 0x12cc72a401f8026 0x1f64334801f1af2)) (q (w 0x1f3400e81c514b2 0x4c3e0800f0006 0x76299800706a2 0x1f2c00e806b1389) (w 0x303a00fc0070f82 0x14ac20087bf0586 0x1ab4368801f0f86 0x71452c8d830fb2))) (q (q (w 0x1f34299801d00d6 0x1f0400187cb001e 0x7600383510026 0x1e642dc8c9f0f8d) (w 0xf4c1ec87ff0fa6 0x2f8c3f887d90d4e 0x1f340e2811514b2 0x1f0400187cb001e)) (q (w 0x7e00e800706a2 0x9a011c04d000d 0x360c54287f107b2 0x1f3400f81c5022a) (w 0x1f0400187cb000e 0x843e1401f803a 0x1f0400e80030f9a 0x2ddc67a8b5a803b)))) (q (q (q (w 0x1f64334801d03d6 0x1ac25982ed0046 0x4c00f80511af2 0x4e00787c10f96) (w 0x286200ec00300dd 0x1ebc59080c90866 0x1a2c348875f0e0a 0x14ec28e8015128e)) (q (w 0x56078834f0a6a 0x39844e285bd11e9 0x4c003800f1452 0xc5c331401f8f82) (w 0x2c3c13f8279049e 0x19a458585bd05c2 0x8c5a68c9a8047 0x166c3e3801f00a2))) (q (q (w 0x4c1cd80030f9a 0x1f040788007069e 0x1f6400a87d1001e 0x1f343e18937003a) (w 0x1c00786070006 0x14cc00983fd0f82 0x108428c8ab4802b 0x28a200fc05313e2)) (q (w 0x5c3e880238a56 0x14cc00a801d0fb2 0x1f3200ac013001e 0x543e080030042) (w 0x7146c2401d8f86 0x543e080030f9a 0x7a010c00706a2 0x1f6200fc9490906)))))) (q (q (q (q (q (w 0xc3e680070092 0x8c452440278f82 0x3a5c00f87f08057 0x343c28c8af8803f) (w 0x3a5c1e98c9f0fa6 0x1f4c2c985a8806f 0x115c01887770056 0x1b43a285191432)) (q (w 0x134c41a8949003e 0x181c2de80370fe2 0x9c07680f307fa 0x840ef80151d2e) (w 0x1f1c08a800f0026 0x1c1a887c1112a 0x242a00fc0030f9a 0xae43b87f91032))) (q (q (w 0x1d62018c6a90d4e 0x253c3a04037929e 0xe422987f48073 0x27d421080370af6) (w 0x307428c80311a62 0x3a5c08a801f040e 0xff400187cd03be 0xd4400987c1002a)) (q (w 0x33d40114007800e 0x9c00387d110c6 0x4c00e802101d6 0x1d340ad4007801e) (w 0xbcc10f85a4801f 0x560f28b3a8027 0x360068099141d 0x147444e8809191d)))) (q (q (q (w 0x14f41c28472803b 0x2e7a00fc0030f9a 0x1414c4021906e 0x7c0f287c70e9a) (w 0x19c4006801d0f86 0x1f34003864f0a7a 0x1f5c3e585690006 0x16fc10a8254801b)) (q (w 0x7e003832b06c2 0x8e1d5897f0715 0x1efc01180ff003d 0x2a2415680c71502) (w 0x144428e87c30202 0x1d5c203857300a2 0x1d143fc87250f16 0x376c1ec82a90372))) (q (q (w 0x343ec80070fa6 0x1f5c3e5848d0ad2 0x192200fc0030f9a 0x1d5c40387f915c2) (w 0x26aa013cc8f0eb2 0x201c3fc84cf0c56 0xc65cf87590eae 0x8b46d740378fae)) (q (w 0xba4674898b06c2 0xde01b87be8073 0x9c28e87c30072 0xe600187cd0fae) (w 0x262c0ce80a7006d 0x274c01c83910716 0x794080851102b6 0x26ec013851d0f86))))) (q (q (q (q (w 0x1c00187cd0fae 0x21c01887be804f 0x1f5c003801f004e 0x1f6400187cd0f96) (w 0x20cc3e48017001a 0x124c56f400d800e 0x1f0c3df851d16be 0x1c0dc81e503de)) (q (w 0x11ec06a87be803f 0x1ebc2bc87f7012a 0x1eb43d586b90ebe 0x11428e81c116be) (w 0x3ac080813d0f86 0x5945668163182a 0x13d42e4853f003e 0x23400187cd000e))) (q (q (w 0x20cc3e487d7001a 0x256c418400d800e 0x134c6b08e5f08ba 0x2074429875f0552) (w 0x22743d087ab0ff2 0x1f6429e87cb0a3a 0x95200fc0030f9a 0xbac2dc85f50fc2)) (q (w 0xa041c540278cd6 0x7bc4ba8e41077a 0x15d423d848f0f7e 0x1f4c15487f90eae) (w 0x19ac3e582eb004e 0x16e42fa8900804f 0xaa426787d30c56 0x1d643ab88070ff2)))) (q (q (q (w 0x21c3df848f0aea 0x70400f866b004e 0xbac30380070a3a 0xc3e6853f0f96) (w 0x1f1c115874c804f 0x1ee45cf88050f7e 0xc63fc87470eae 0x262c1198ccd0015)) (q (w 0x30cc16b825313a6 0xc415487d30b72 0x56c29f87cb05d6 0xc63e681e50202) (w 0x1efc19581911c09 0x29f441081cb06ce 0xbac01885111c32 0xbac02c40318f9a))) (q (q (w 0x214c72f8830806f 0x1d5c28c83d9103a 0x230c4628b051292 0x14fc24781cb173e) (w 0x21c01840398c6e 0xdc3ec80390f7e 0x1f343e580270f86 0x9e30380070006)) (q (w 0xc63ec89550f85 0x79401dc4f518e9 0x1c013808d0062 0x2ee413c861e8063) (w 0x10e33582eb0bea 0x5844f984c70a1d 0x24025804f02ee 0xedc1c7865d0476))))))) (q (q (q (q (q (q (w 0x97c13c827b0c3e 0x10a4021863d042a 0x94c00184f5179a 0xbac5bc808d04aa) (w 0xdc16d866b0b7a 0x340138031000e 0x263e480071066 0x72c593801b1229)) (q (w 0x362468069058e 0x6e1c583a912fd 0x9e00487550fad 0xc64168c570f85) (w 0x1fe421b89ad09a5 0x1f4c2fa890b0dce 0xc3e682f31c12 0x14fc6fb80438f96))) (q (q (w 0x1f3400383270f8e 0x11c18e40458006 0x28c0698e051942 0xbbc0ad874d0142) (w 0x1f1c3df81e50202 0x7c3bf80390f86 0x1f2c30380070fb2 0x12600187cd008a)) (q (w 0x1efc026c2ef0d91 0x1fe43e38757173e 0x1c1ec82a90026 0x1f3429f80138f96) (w 0x1f0a027c66b0006 0x1f4c523897115ce 0x1c024866b009e 0xc3e6853f008a)))) (q (q (q (w 0xc00987cc8093 0x14656b819c8027 0xc7c1b080a706ce 0x40403d874d1946) (w 0x1f0c3e387bf03ca 0x1f6400f877f0072 0xc3e687cb000e 0x1f4c6d487c6803f)) (q (w 0x14fc00f804f0086 0x11400187cd0c0e 0x30fc37a401f8092 0xc9c3e389330073) (w 0x1f0a021c7d3000e 0xeb45f3850d0332 0x2cbc0eb838b0752 0x12c42e387bf1082))) (q (q (w 0x2de430f842908f6 0x17d45238a6d145a 0x17dc3bf87d90cd6 0x1f3419380430f8e) (w 0xff42b480070006 0x1d3462b4043803e 0x1f1c3e181e5134e 0x1f643bf8955105a)) (q (w 0xff400380030f9a 0x35bc3738d68808b 0x1efa024c0030f9a 0x12c42e387c303ae) (w 0x28b430f897108f6 0x1c2fb85f5148e 0x2372027c66b07fa 0x2be428e87c303ca))))) (q (q (q (q (w 0x1f1c02687bf0396 0x19ac02787d30092 0xc3e68043008a 0x9c00b801f000e) (w 0x1f32004c7c90012 0x9e001801f824e 0x3462021c1e507e1 0x2400387c9064e)) (q (w 0x22022c0030f9a 0x14200fc003003e 0xd844ce836704ee 0x328c0f281010532) (w 0x19c429e801d0f86 0x1f342b480070fb2 0x32643e587d70006 0x1f24003801f0f8e))) (q (q (w 0x7602280090212 0x29c3f180210f7d 0xd841da819d06ce 0x7940808ca305ca) (w 0x14f4288851d0f86 0x1f2401387c70fb2 0x42402287cb003a 0xc3e680070012)) (q (w 0x99419a868c803f 0x328c25c85070ef6 0x85c4c988310bde 0x38dc1b384850636) (w 0x1f8c5568e5f18a6 0x1e843d5881d0ebe 0x14f431b801f0c92 0x1f343e581090fb2)))) (q (q (q (w 0x9c3e386070006 0x1f240048045003a 0x1c01387c71932 0x7600481090f92) (w 0x29f200fc51d0061 0x13d44518c570f7a 0x1c08483fd003e 0x1f2400187cd0fb2)) (q (w 0x7600e80450012 0x740938c990f8d 0xc3e680090212 0xfa004c7c9000e) (w 0x117c3ab401d8c86 0x146c28a857b0dba 0x123429e81831a9e 0x1c1938da2803f))) (q (q (w 0xc3e687d90f92 0x14541c1888a8043 0xd6400f81830a36 0x7e246853d068e) (w 0x2b14153842712a1 0x29c0ad833d04c6 0x79404382e919d2 0x1efc3ab8d3a804f)) (q (w 0xe1401381270e7e 0x794080819d032e 0x1c288801f0f86 0x15a400483410f92) (w 0x1f343eb80210a7a 0x7e3e587d90006 0x7c62a88910ead 0x1f6400187cd0fae)))))) (q (q (q (q (q (w 0x21c5c7401f8f96 0xaa43df82170fa6 0x1d7c0938b9f062a 0x1ed43dc86fd0e86) (w 0xed41b387e30f76 0xbcc00f82eb002a 0xd043e480070616 0x1f6429e87cb0012)) (q (w 0x5601080030f9a 0x1f0c33880050771 0x31542bd81b90306 0x36843e98ceb0eae) (w 0x1f2c1a087d7091a 0x1f343ec853d0ad2 0x21c051800e800b 0x1d7c5cf81010f7e))) (q (q (w 0xd9c65087e30f72 0xd743e181e50656 0x543e3800505d6 0x241a087c9000e) (w 0x1f343ec853d0f96 0x2342002c0210006 0x72c1b38b0d003a 0x7943df83b900d2)) (q (w 0xd6c33887c305b2 0x1f5c31b835d0692 0x241a087c9000e 0x1f6429e85690f96) (w 0x1401080030f9a 0xed200ac0110f8e 0x7617780a71942 0x14f45828b891415)))) (q (q (q (w 0x3340d287e2803f 0x1d5c00f86a1103a 0x123c0e58b9f0ec6 0x25400e87bf00d2) (w 0x4040cb819d02ce 0x1f2c28885130a32 0x7e0f286370a7a 0x14f458282951415)) (q (w 0x1a840d280cc8063 0x2aa43b1803113f2 0x123c0e58b9f15ba 0x25400e87bf00d2) (w 0x4040cb819d02ce 0x18dc303853d0f96 0xd743e1801f03ca 0x1f1c00a834906b6))) (q (q (w 0x1f6401080050022 0x1c3e480090682 0x27e2018c0030f9a 0x72c56e8aa9052a) (w 0x18dc29e8069091e 0x171c1098286807f 0x1f8c3d988070c8a 0x38141b38ca100f6)) (q (w 0x1efc177801d076a 0xc470c8451007e 0xd6c3e181e5003e 0x181c31b835d0692) (w 0x1400887c7002a 0x1c3ec853d0042 0x1f2c00483410f92 0x6ba002c0030f9a))))) (q (q (q (q (w 0x1d8c43686c10172 0x1efc0e58db7160a 0x65c0ce8167004e 0x144428985190202) (w 0x1f5c0f285690f96 0x18ac4ab40158a7e 0x1d5c40387f9099e 0x49c00a8c8f0eb2)) (q (w 0x1f2c1a087c90f8e 0xd743e1835b0692 0x14fc00388330012 0x5600187cd0fae) (w 0x1efc08481cb1bb5 0x1d467480430fa6 0x249c1c7812f1376 0x1c419853f002a))) (q (q (w 0x143e583410f92 0x1f5c004835d0f86 0x303a00ac0030f9a 0x1f5a00ec069058e) (w 0x49c34787d3001a 0x1c3e483270f8e 0x1f2c00187cd0a7e 0x64333400d802a)) (q (w 0x662ff842902ea 0x8646598ae50f09 0x114436b886d0ef6 0x29c00c850d0852) (w 0x2abc00d8197033a 0x144c28c86430202 0x79432783410a22 0x1f4c29f83270f8e)))) (q (q (q (w 0xf542e688d68037 0x1e2c01484d30432 0x1d5c3ae87f915ca 0x1efc00d801f991e) (w 0x14fc093868f001a 0x1f2400383270f8e 0xd6c1a480050c9e 0x1f34004835d0f86)) (q (w 0x1f2c00a848d0006 0x1b5400e400d8fae 0x2b9200dcdb70ec6 0x11443c2886d0432) (w 0xab428685630c26 0x8c05383b50032 0x4045578197033a 0x144428985190c86))) (q (q (w 0x7944ba87cd0ad2 0x6c3df801f0682 0x1c093868f0fa6 0xd24002864f0f92) (w 0x241ae87c306b6 0x5424680030f9a 0x5c00687d70f96 0x311414b83568033)) (q (w 0x2e8456e89150ec6 0x193c03481cb1b6e 0x1f5c3e5848d0f9a 0x13041088cba8037) (w 0x2fb4139807b1cf2 0x26d4651804b0e9a 0xab400d87bf05c6 0x5c00c87c71cb2))))))))) (q (q (q (q (q (q (q (w 0xd040018015001a 0x7941ad8349000a 0x1f24004835d0f86 0x82407b400d800e) (w 0x2fe40908129099e 0x1bec43b87670e8e 0xeec1b3830f0dea 0x49c00987d3148e)) (q (w 0x35643e382f30a7e 0x794006866b006e 0x1f2c002835d0f86 0x1c09f80030f9a) (w 0x1600483410f92 0x36419808d0075 0x15e428881010339 0x1f8c13b87b90ebe))) (q (q (w 0xd9c65084930396 0x284416c83b90f7e 0x19c43bf87c7064e 0x1f5c1a085690fb2) (w 0x79400b80030f9a 0x1f24004835d0f86 0x340024013800e 0x241ae87c303ca)) (q (w 0x65a006c0070f92 0x114470c84291cca 0x193c3048cb30bbe 0x2e9425c84d4802b) (w 0x1c743c1801513de 0x87440d86e106ce 0x1bd43a087870066 0x33e42e48c491762)))) (q (q (q (w 0xff41a084f50202 0xd2400b87d7000a 0xd743e181e506b6 0x4c00387c90012) (w 0xc3e6812705e6 0x269c020400d801a 0xc9c493838f09ea 0x794009800d0f8e)) (q (w 0x1f24003835d0f86 0x24ca006c0050012 0x2012009c67f0ef2 0xc3e683851a7e) (w 0x349c56640158fb2 0x6619384f51952 0x79400280150f8e 0x1f24004835d0f86))) (q (q (w 0x38645fe4015800e 0x291c5dc861f16f2 0x4c3e985f70bea 0xff43e68101024e) (w 0x19ac6ac87c7006e 0x54001800703ca 0xd741a4835b0f86 0x1f240048005001a)) (q (w 0x18dc5278e0a800b 0x3618680048013 0x143e58dbb0fad 0x147456788428027) (w 0xe4c3e983d903b2 0x1f2c00680070026 0x142ed87c70a7e 0x3312009c0030f9a))))) (q (q (q (q (w 0x47c15c82050ff2 0x2be44228c1d0eae 0x14745678a8d11be 0x4c29f834f03b2) (w 0xc3e687cb000a 0x1f2c3b087c68027 0x1400187cd0fae 0x21c07f800e802b)) (q (w 0x1444080832903c6 0x1e2c3c9872d0f7e 0xd440e68afd0eba 0x1f340028007002a) (w 0x4c3e185690006 0x3e3e587d7091a 0x7343e5853f108d 0x143eb800f06a2))) (q (q (w 0x1f32007c0030f9a 0x1f1c00280031afe 0x375200ac005039a 0x331a00dc24b042e) (w 0x7fc18380f7078a 0x6a00ec007027e 0xb84319801d178a 0x1d9c3fc878d099a)) (q (w 0x42408f8125120e 0x25243b187590eae 0x141a8848f173e 0xe4c3e983d90652) (w 0x14fc3e5800d001e 0x1f3400380150026 0x27844a4401b8006 0xbb40ad81090e9a)))) (q (q (q (w 0x6c3df81e3010e 0xca43e983d90a7e 0x1f343e5800d0726 0x40400a800f0006) (w 0x3e00380130f86 0x34d463182051165 0x241c3fc83a10602 0xd443b187570e1a)) (q (w 0x21dc61d88b28027 0x1c0c382872f0ff2 0x4c1c68e011cd2 0x4e1a8853f1d2e) (w 0x1fe436787dd0001 0x39a438187070e5e 0xd4429f8e97071a 0xae41ea886c8003))) (q (q (w 0x1fe41d384cd055e 0x43b187570e1a 0x18cc17a88ed0a32 0x14fc74b80130c5a) (w 0x1f2c0028351001e 0x5418580030f9a 0x1bfa000c005039a 0x27bc4bd86390972)) (q (w 0x15e41ba86e10912 0x1d7c5d68a3910fa 0x1eb43d087ab0e1a 0x3e28e8b5f153e) (w 0x301c1d38511005d 0x5843df874d0592 0x3c3e1810103c6 0x6e400b80030f9a)))))) (q (q (q (q (q (w 0x23427a8329159a 0x1400a85c906a2 0x2c7c00087d7000e 0x367a007c7d7000a) (w 0x1d34009c1611852 0xe4c19485bd0c7a 0x3400a8003011a 0x1c00084f5001e)) (q (w 0x68422984d4801b 0x18ac3d68187144a 0x251c44d89070d22 0x330c3a087051936) (w 0x365200bc34f040e 0xf3403f85311c4e 0x6e25884f5180e 0x12543d686b90311))) (q (q (w 0x760d780bd144a 0x2c00e874d1539 0x19f401681250036 0x5c07580ef01ea) (w 0x394c2bc8739083a 0x2df43df853f18c6 0x1c1435e87591cb6 0xd3c28e83551986)) (q (w 0x1f342b487c303b2 0x1c30383fd0006 0x40068207000a 0x3200bc015001e) (w 0x13d400283511c0e 0x57200dc001000e 0x2242588a030e9a 0xe9c3df82ad03c6)))) (q (q (q (w 0x73400d870512c2 0x3400b83510202 0x4002800709ea 0x2662000c00f002a) (w 0x1f343ec80059586 0x265c125400d8006 0x3e07d8d9f00ea 0x398400ac46b0cbd)) (q (w 0x13cc299883b16d6 0x1c0018cb7001a 0x1f2400087d106ba 0x9ec1c540178f8e) (w 0x7cc5d98d8d001e 0x17473d400f89e6 0xab42e486130f0e 0x10fc3df84c9001e))) (q (q (w 0x39d423d8cf519ca 0xc3e685910b16 0x1f243eb81f31066 0x1c00087d109e6) (w 0x157400a8982801f 0x5c0078e610a52 0x7cc3e58cb7001a 0x13cc3e4835d0fae)) (q (w 0x1c00081270fa2 0x3600187cd0f8e 0x1f64007c66d0a45 0xc3e6800d000a) (w 0x1f5c00381f30f8e 0x43e887c906ba 0x32dc2c840058f86 0x306c0808bcf081e))))) (q (q (q (q (w 0x7cc41984f30a56 0x14006c7d10f92 0x1600380010006 0x43e884f3000d) (w 0xce41cc8364802b 0x19bc1758d8d1766 0x43e88007000a 0x1433784a10f92)) (q (w 0x1f2400087d1000e 0x40038003001a 0xc2ed87cc800b 0x5e0018cb4801b) (w 0x162c2c8843f19e9 0x21dc1a8894c8037 0x1f3427987990dea 0xc00287d70f8e))) (q (q (w 0x7600380010fa2 0x363e3800d0009 0x27943ec86690035 0x2aec3cc86fd0f76) (w 0x343e181e70a56 0x1c00187cd09e6 0x143e380010fa2 0x8bc18d4005803a)) (q (w 0x257c6cf815106ce 0x1e443c3870d0b2a 0x2b340f887bf0f26 0x13cc3e587d70652) (w 0x1f243e181bf069e 0x1f44002800719de 0x10941e8400d8002 0x97c1f581790992)))) (q (q (q (w 0x3a44eb87d90f1a 0x20407d812b10f2 0xd3c0df800d00ea 0xc2c00187cd0f86) (w 0x1f2427987d70652 0x43e8800519de 0x4ac03a400d800e 0x340f38035159a)) (q (w 0xca400087d109e6 0x4a006c007000a 0xe8a00ec329011a 0x33d4288858513ce) (w 0x743a68e4b180e 0xd3c3df881f0fb2 0x2b343e481b903e2 0xca400187cd19de))) (q (q (w 0x1f0c04684f70fae 0x43e8800d19ae 0x1a006c007000a 0x1400087d119de) (w 0x13cc1948012803b 0x1c00087d1000a 0xafc36087a48027 0x272c4eb87bb0a3e)) (q (w 0x7e1bc89e50aa2 0x83c12583190cc5 0x19a467a8b0b05c2 0x1d34725801f0fb2) (w 0x1f0c1a780130212 0x6e40f881e70f7e 0xca400187cd159a 0x13cc00e87c9001a))))))) (q (q (q (q (q (q (w 0x1c00087d1000a 0x2ec19b886c8027 0x147c15a82bf0d82 0x275c3dd87b30a2e) (w 0xde44f289cb0c6e 0x161a00fc3510392 0x5e41f58557081e 0x1f64334878d04be)) (q (w 0x59c0f387c3003e 0x4ac3df80e902be 0x1d4040808701f6 0xc3e684f30026) (w 0x1419480010fa2 0x743e4800d000e 0xc3bf87cc800b 0x12a43f5400d8f8e))) (q (q (w 0x6c55d40138a52 0x763e1801b8a56 0x1efc03482c71845 0x1f2c3eb835d000a) (w 0x33d47448ce4803f 0x13cc0f980131306 0x4c00f801c8027 0x19b400381f309e6)) (q (w 0x343ec80010fa2 0x130c3e4400d8f8e 0x36002800d0027 0xd741c280391035) (w 0x1f0c00280030f9a 0x7c46c887be803b 0x1f4400380030f9a 0x1f1a00fc0050002)))) (q (q (q (w 0x19bc51b4021803a 0x4044d9815f047a 0x840f388850a56 0x43e884f3000a) (w 0x274c1e84023800e 0x2aec0f384f31c86 0x2db470386f4804f 0x7401387c906a2)) (q (w 0xc00280230212 0x13cc00687c705e6 0x7600380010fa2 0x7cc7218cf50939) (w 0x1efa011c66909e6 0x34141618cf51782 0xc3e6801f0e36 0x1f2433484f3000a))) (q (q (w 0x1c00087d10046 0x1f0c0f3801a803f 0x743ec8669003e 0x43e8800709e6) (w 0x12006c00d0f8e 0x1544004401b9bce 0x1f343ec800506f2 0x1f5a00ec7c90006)) (q (w 0x26cc005401b8036 0xc9c6548bcf15ea 0x40429581e709e6 0x1c00d87c3003a) (w 0x1f5c00680010fa2 0x2c5c080128017 0x3400087d1000e 0x29cc060400b800a))))) (q (q (q (q (w 0x2e8c13a80a71286 0x1c0a009c19d12ba 0xde4161839d12d6 0x7c43e487bf069e) (w 0xc3e681b903e6 0x43e88005000e 0x1ecc28889668037 0x35f41b387e31042)) (q (w 0x12743c485330f36 0x5400683270cde 0xc3e6800506ba 0x1f0c3e9801b0016) (w 0x1c00087d10f96 0x381c382401b8fb2 0x6c00ec7c91cb6 0x143e1801506ba))) (q (q (w 0xbbc04f401b8f7e 0x6fc52c401f864e 0xc3e6835d004f 0x7c3e487c30fb2) (w 0x1f44006800b0036 0x24200dc0070002 0x2b344d9874d138e 0x3400281f3064e)) (q (w 0xa600087d1000e 0x1b3436581090055 0x188c1568bfb1ace 0x15fc23a8e8b040e) (w 0x12747218e610a66 0x1e2400280030f9a 0x34193800b0cde 0x43e8800703e6)))) (q (q (q (w 0x1a41ae80150052 0x743e580050f7e 0xd7400a80050f7e 0x7c01387c8803b) (w 0x6c1ae801d003f 0x1c00187cd0fb2 0x2c00680010fa2 0x8c003401b8f86)) (q (w 0x7600087d10016 0xd3c60789670d99 0xb0c3e580690f86 0x6c00e87c9000a) (w 0x21847304015802a 0x5400d800b0cd2 0x2f0200ac0010fa2 0x19a42798d0519ea))) (q (q (w 0x5400ec7bf03e2 0x6c00087d1000e 0x220c3e640158016 0x31443e480050006) (w 0x43e8800b002a 0x6e3ec8007001a 0x79c21184770049 0x8e55d84f31ce2)) (q (w 0x4c21280a107a1 0x2aec08080230ace 0x3462884f31ce2 0xc003801503ce) (w 0x2c00087d10966 0x272a00dc01b0f7e 0xd443e6801b0a22 0x5462887c90006)))))) (q (q (q (q (w 0x3400087d10016 0xe7200dc7d9000e 0xf641b3840716de 0x10a46c087d30cc6) (w 0x19a42c68bd308f6 0x13cc2c840239726 0x7240118cf5094e 0x143e680690586)) (q (w 0x1f2400183510f96 0x2c006866918a2 0x1f4400a81e70036 0x26d2011c0070002) (w 0x29cc06a82e7008e 0x4c5f6815902ae 0x149458e84290152 0x2e4c01187bf0966))) (q (q (w 0x19a400381e718a2 0x3400580150036 0x5429580010fa2 0x1d2c005c0010fa2) (w 0x3600087d1000e 0xde452d862d186d 0x6f400687c9069e 0x1f6400887c70aa2)) (q (w 0x1f5c16380030f9a 0x363e180050f7e 0x334c4d38bed05a9 0x5c44187c9064e) (w 0xc3e6800d03ce 0x1c00584f7000a 0x1efc3ec80010fa2 0x7cc00c8020801b)))) (q (q (q (w 0x2c00288830f92 0x1f6400087d1000e 0x4e3df80030f9a 0x4c4418b2d0f91) (w 0x1f4400287bf001a 0x1f343ec800b0002 0xf4002400d8006 0xde400440138fae)) (q (w 0x1f1c0da83270f92 0x1f5c00985510efe 0x1f343ec84f7000a 0x7c400580890006) (w 0x1c00087d1001a 0x7c01087d88013 0x243e687c306ba 0x1c00087d1001a))) (q (q (w 0x2fb200ac7d90006 0x1d340ae80eb0e7a 0x9ac15682af1406 0x1c344838807073e) (w 0x27941bc87bb0f66 0x1f1c62887c906a2 0x2431b80150022 0x34257808903e2)) (w 0x1400187cd0fb2 0x1f44003800b09ee 0x98002 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,97),(1,215),(2,40),(3,152),(4,254),(5,200),(7,1148541613528064160),(9,1966236),(14,1148550411231371280),(65,72846082630497610763542661),(657,1153061707440529568),(909,391848905400516637),(934,100615582834820),(1071,19647332235245232410853396),(1073,123708817088660),(1075,77380144799410671112659097),(1080,101167351906367),(1420,77380144799411770624311449),(1423,7583834153),(1639,1153061708514443471),(1651,1148541615004688541),(1658,140202833862860),(1840,15101305038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2298062 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (w 0x1c6c3e481f3001d 0x1c00187cd0f8e 0x2400580010fa2 0x4658f87c8801b) (w 0x2400881e7001d 0x1f4400280130fae 0x3e00580070002 0x19a42c38ccf1cc1)) (q (w 0x13dc0078009095a 0x43e880070016 0x54c438885e8023 0x6f4103886301d6) (w 0x33d4041874d069e 0xb0c00680030022 0x3c00281f30f92 0x43e8800b0012))) (q (q (w 0x19a429180070f86 0x1f440058009001e 0x3c003801d0002 0xe00087d10012) (w 0x79c4338ce71631 0x2400786690006 0x1c00087d10016 0x0)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h52 h58 h59 h64 h79 h106 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3978 u60 60) u79 79) u124 124)
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u26 := (R (R (R Z4047 u60 60) u90 90) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u50 := (R (R (R Z4145 u60 60) u114 114) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have u62 := (R (R (R Z4165 u60 60) u124 124) u126 126)
  have good : Claims4 f s2298062 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u26 Z894 26),Z1822,Z2850⟩,⟨Z181,(R u85 Z1110 85),Z2019,Z3323⟩,⟨(R u106 Z498 106),(R (R (R u26 Z1310 26) u28 28) u58 58),(R u37 Z2284 37),Z3613⟩,⟨Z681,(R u15 Z1570 15),Z2468,Z3824⟩⟩,⟨⟨(R u65 Z63 65),Z946,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2908⟩,⟨Z284,(R u85 Z1166 85),Z2048,Z3399⟩,⟨Z528,(R (R Z1391 u89 89) u123 123),(R Z2351 u42 42),Z3653⟩,⟨(R u15 Z736 15),(R (R Z1629 u28 28) u64 64),(R (R Z2615 u52 52) u59 59),Z3873⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1011 u28 28) u52 52),(R u101 Z1933 101),(R u57 Z3124 57)⟩,⟨(R (R Z352 u69 69) u79 79),Z1197,(R u106 Z2154 106),Z3467⟩,⟨Z566,Z1500,Z2390,Z3718⟩,⟨(R u15 Z781 15),Z1712,(R (R Z2695 u114 114) u124 124),(R (R Z3937 u60 60) u124 124)⟩⟩,⟨⟨Z156,(R u85 Z1066 85),(R u37 Z1972 37),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u1 Z408 1),Z1221,(R (R Z2220 u105 105) u123 123),Z3525⟩,⟨Z615,Z1540,Z2425,Z3763⟩,⟨Z797,Z1785,Z2811,Z797⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u50 Z899 50),(R (R Z1844 u44 44) u52 52),(R (R Z2880 u52 52) u64 64)⟩,⟨Z185,(R u21 Z1130 21),Z2025,Z3330⟩,⟨Z512,(R (R (R u26 Z1314 26) u28 28) u58 58),(R u101 Z2304 101),Z3617⟩,⟨Z695,Z1580,Z2483,Z3828⟩⟩,⟨⟨(R u65 Z68 65),(R Z962 u17 17),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2923 57)⟩,⟨Z288,(R u85 Z1170 85),Z2052,Z3433⟩,⟨Z532,Z1428,(R u106 Z2366 106),Z3660⟩,⟨(R u15 Z743 15),Z1633,(R Z2620 u59 59),Z3877⟩⟩,⟨⟨(R u65 Z127 65),Z1035,(R u101 Z1938 101),(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩,⟨Z371,Z1202,(R u106 (R Z2165 u105 105) 106),Z3506⟩,⟨(R (R Z588 u28 28) u44 44),(R u62 (R u26 Z1507 26) 62),(R u15 Z2395 15),Z3724⟩,⟨(R u15 Z785 15),(R u106 Z1749 106),(R u62 (R u50 Z2764 50) 62),(R (R Z4076 u60 60) u124 124)⟩⟩,⟨⟨Z160,(R u21 Z1078 21),(R u101 Z1986 101),Z3298⟩,⟨(R (R Z455 u89 89) u105 105),Z1225,(R u106 Z2253 106),Z3564⟩,⟨(R u15 Z619 15),Z1554,Z2435,Z3778⟩,⟨Z817,Z1797,Z2815,Z817⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z931 u81 81) u90 90) u114 114),Z1865,(R (R Z2884 u52 52) u64 64)⟩,⟨Z190,(R u21 Z1141 21),Z2030,Z3337⟩,⟨(R u15 Z517 15),(R (R Z1365 u28 28) u59 59),Z2329,Z3632⟩,⟨Z717,Z1588,Z2487,Z3832⟩⟩,⟨⟨(R u1 Z91 1),Z971,(R u37 Z1908 37),(R u57 Z2927 57)⟩,⟨Z293,Z1188,Z2056,Z3439⟩,⟨Z547,(R (R Z1446 u90 90) u124 124),(R Z2379 u126 126),Z3666⟩,⟨(R u15 Z747 15),Z1642,(R (R Z2644 u113 113) u123 123),Z3881⟩⟩,⟨⟨Z141,Z1039,Z1958,(R (R Z3232 u59 59) u64 64)⟩,⟨Z378,Z1206,(R (R Z2194 u44 44) u59 59),Z3512⟩,⟨Z592,(R u62 (R u26 Z1513 26) 62),(R u15 Z2401 15),Z3746⟩,⟨Z789,(R (R Z1761 u97 97) u114 114),(R u62 Z2768 62),(R (R Z4138 u60 60) u124 124)⟩⟩,⟨⟨Z173,(R u21 Z1085 21),(R u101 Z1996 101),(R (R Z3311 u124 124) u126 126)⟩,⟨(R u26 Z471 26),Z1231,(R u106 Z2260 106),Z3570⟩,⟨Z650,(R u15 Z1559 15),Z2450,Z3784⟩,⟨Z821,Z1801,(R Z2830 u53 53),Z821⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z941,Z1870,Z2902⟩,⟨Z261,(R u85 Z1156 85),Z2043,Z3375⟩,⟨Z521,Z1384,(R u62 Z2343 62),Z3644⟩,⟨Z721,(R Z1605 u79 79),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3854⟩⟩,⟨⟨(R u1 Z103 1),(R Z985 u81 81),(R u37 Z1912 37),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u15 Z308 15),Z1193,(R u57 Z2076 57),Z3458⟩,⟨(R Z559 u79 79),(R u85 Z1475 85),(R u15 Z2386 15),Z3689⟩,⟨Z777,Z1655,Z2680,Z3885⟩⟩,⟨⟨Z151,(R u21 Z1050 21),(R u37 Z1962 37),(R Z3237 u59 59)⟩,⟨Z403,Z1216,Z2214,Z3519⟩,⟨Z607,(R u26 Z1517 26),Z2413,Z3759⟩,⟨Z793,Z1773,(R (R (R Z2800 u114 114) u117 117) u126 126),(R (R Z4166 u60 60) u124 124)⟩⟩,⟨⟨Z177,(R u85 Z1106 85),(R u101 Z2000 101),Z3318⟩,⟨Z486,(R u26 Z1293 26),(R Z2274 u124 124),Z3577⟩,⟨(R (R Z668 u69 69) u79 79),(R u15 Z1563 15),(R Z2459 u64 64),Z3792⟩,⟨(R Z825 u79 79),(R Z1814 u97 97),Z2839,(R Z825 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u50 Z896 50),(R (R Z1839 u44 44) u52 52),(R Z2855 u117 117)⟩,⟨Z182,(R u85 Z1111 85),Z2020,Z3325⟩,⟨(R u106 Z500 106),(R (R (R u26 Z1311 26) u28 28) u58 58),(R u37 Z2287 37),Z3614⟩,⟨Z687,Z1571,Z2470,Z3825⟩⟩,⟨⟨(R u65 Z64 65),Z954,(R u101 Z1889 101),Z2909⟩,⟨Z285,(R u85 Z1167 85),Z2049,Z3401⟩,⟨(R u15 Z529 15),(R (R Z1393 u89 89) u123 123),(R u106 Z2356 106),Z3654⟩,⟨(R u15 Z737 15),(R Z1630 u64 64),(R (R Z2616 u52 52) u59 59),Z3874⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1013 u28 28) u52 52),(R u101 Z1934 101),(R u62 Z3178 62)⟩,⟨Z353,Z1199,(R u122 (R u106 Z2157 106) 122),Z3500⟩,⟨Z576,(R u26 Z1501 26),(R u15 Z2391 15),Z3719⟩,⟨(R u15 Z782 15),(R u50 Z1724 50),(R (R Z2697 u114 114) u124 124),(R (R Z3958 u60 60) u124 124)⟩⟩,⟨⟨Z157,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1974 37),(R (R Z3260 u123 123) u125 125)⟩,⟨Z429,Z1222,(R (R Z2222 u105 105) u123 123),Z3545⟩,⟨Z616,(R (R Z1548 u90 90) u126 126),(R Z2430 u79 79),Z3764⟩,⟨Z814,(R Z1787 u33 33),Z2812,Z814⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u50 (R u26 Z901 26) 50),Z1845,(R (R Z2881 u52 52) u64 64)⟩,⟨Z186,(R u21 Z1131 21),Z2026,Z3331⟩,⟨(R u15 Z513 15),Z1341,(R u101 Z2311 101),Z3618⟩,⟨Z697,Z1583,Z2484,Z3829⟩⟩,⟨⟨Z87,Z967,Z1905,(R u57 Z2924 57)⟩,⟨Z289,(R u85 Z1171 85),Z2053,Z3434⟩,⟨Z541,Z1437,(R u106 Z2368 106),Z3661⟩,⟨(R u15 Z744 15),Z1636,(R (R Z2641 u113 113) u123 123),Z3878⟩⟩,⟨⟨(R u65 Z128 65),Z1036,(R u101 Z1939 101),(R u62 (R Z3183 u58 58) 62)⟩,⟨Z372,Z1203,Z2170,Z3508⟩,⟨(R (R Z589 u28 28) u44 44),(R u62 Z1510 62),(R u15 Z2398 15),Z3733⟩,⟨(R u15 Z786 15),Z1751,(R u50 Z2765 50),(R (R Z4111 u60 60) u124 124)⟩⟩,⟨⟨Z161,(R u21 Z1080 21),(R u101 Z1987 101),Z3299⟩,⟨Z459,Z1226,Z2254,Z3566⟩,⟨(R u15 Z621 15),(R u15 Z1556 15),Z2437,Z3780⟩,⟨Z818,Z1798,Z2823,Z818⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z933 u81 81) u90 90) u114 114),Z1866,(R (R Z2885 u52 52) u64 64)⟩,⟨Z191,(R u21 Z1142 21),Z2031,Z3339⟩,⟨(R u15 Z518 15),(R (R Z1366 u28 28) u59 59),(R u62 Z2332 62),Z3635⟩,⟨Z718,Z1592,(R u57 (R u50 Z2490 50) 57),Z3835⟩⟩,⟨⟨(R u1 Z92 1),Z972,(R u37 Z1909 37),(R u57 Z2928 57)⟩,⟨(R Z298 u69 69),Z1189,Z2057,Z3445⟩,⟨Z548,(R u21 Z1449 21),Z2382,Z3668⟩,⟨(R u15 Z748 15),Z1645,(R Z2645 u123 123),Z3882⟩⟩,⟨⟨Z146,Z1040,(R u37 Z1959 37),(R (R Z3233 u59 59) u64 64)⟩,⟨Z400,Z1213,(R (R Z2195 u44 44) u59 59),Z3514⟩,⟨Z603,Z1514,(R u15 Z2402 15),Z3749⟩,⟨Z790,Z1765,(R u62 (R u50 Z2770 50) 62),(R (R Z4151 u60 60) u124 124)⟩⟩,⟨⟨Z174,(R u21 Z1086 21),(R u101 Z1997 101),(R (R Z3312 u124 124) u126 126)⟩,⟨(R u26 Z473 26),(R u57 (R u26 Z1239 26) 57),(R u106 Z2262 106),Z3572⟩,⟨Z651,Z1560,(R (R Z2456 u44 44) u64 64),Z3786⟩,⟨Z822,Z1808,(R Z2832 u53 53),Z822⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z943,(R u37 Z1873 37),Z2903⟩,⟨Z262,(R u85 Z1157 85),Z2044,Z3378⟩,⟨Z522,(R Z1388 u89 89),Z2344,Z3645⟩,⟨Z722,Z1606,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3861⟩⟩,⟨⟨(R u1 Z104 1),(R Z988 u81 81),(R u37 Z1913 37),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u15 Z309 15),Z1194,(R u57 Z2080 57),Z3460⟩,⟨(R Z560 u79 79),(R u85 Z1481 85),Z2387,Z3696⟩,⟨(R u15 Z778 15),Z1656,Z2683,Z3886⟩⟩,⟨⟨Z152,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1969 37),Z3247⟩,⟨Z404,Z1217,(R (R Z2217 u105 105) u123 123),Z3521⟩,⟨Z612,(R u62 (R u26 Z1518 26) 62),Z2414,Z3760⟩,⟨Z794,Z1774,(R (R (R Z2801 u114 114) u117 117) u126 126),Z794⟩⟩,⟨⟨Z178,(R u85 Z1107 85),Z2011,Z3319⟩,⟨(R u106 Z489 106),(R u26 Z1294 26),Z2276,Z3578⟩,⟨(R (R Z670 u69 69) u79 79),(R u15 Z1565 15),(R (R Z2460 u44 44) u64 64),Z3820⟩,⟨(R Z827 u79 79),(R Z1817 u97 97),Z2840,(R Z827 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u26 Z897 26),(R Z1840 u44 44),(R Z2858 u117 117)⟩,⟨Z183,(R u85 Z1112 85),Z2022,Z3327⟩,⟨(R u106 Z503 106),(R (R (R u26 Z1312 26) u28 28) u58 58),(R u37 Z2294 37),Z3615⟩,⟨Z688,(R u15 Z1572 15),Z2477,Z3826⟩⟩,⟨⟨(R u65 Z65 65),Z956,(R u101 Z1891 101),Z2910⟩,⟨Z286,(R u85 Z1168 85),Z2050,Z3412⟩,⟨(R u15 Z530 15),Z1425,Z2359,Z3656⟩,⟨(R u15 Z741 15),(R (R Z1631 u28 28) u64 64),(R (R Z2618 u52 52) u59 59),Z3875⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1014 u28 28) u52 52),(R u101 Z1935 101),(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,⟨Z369,Z1200,(R u122 (R u106 Z2159 106) 122),Z3501⟩,⟨(R Z586 u28 28),(R u62 Z1504 62),(R u15 Z2392 15),Z3721⟩,⟨(R u15 Z783 15),(R u50 Z1728 50),(R (R Z2699 u114 114) u124 124),(R (R Z4031 u60 60) u124 124)⟩⟩,⟨⟨Z158,Z1076,Z1983,(R Z3261 u125 125)⟩,⟨(R u65 Z434 65),Z1223,(R u106 Z2250 106),Z3546⟩,⟨Z617,(R (R Z1551 u90 90) u126 126),(R Z2432 u79 79),Z3775⟩,⟨Z815,(R Z1788 u33 33),Z2813,Z815⟩⟩⟩,⟨⟨⟨Z35,(R u50 (R u26 Z903 26) 50),Z1848,(R Z2882 u52 52)⟩,⟨Z187,(R u21 Z1133 21),Z2028,Z3334⟩,⟨Z515,(R (R Z1363 u28 28) u59 59),(R u101 Z2317 101),Z3619⟩,⟨Z700,Z1584,Z2485,Z3830⟩⟩,⟨⟨Z88,Z969,(R u37 Z1906 37),(R u57 Z2925 57)⟩,⟨Z290,Z1182,Z2054,Z3436⟩,⟨Z542,(R (R Z1442 u90 90) u124 124),Z2370,Z3663⟩,⟨(R u15 Z745 15),Z1638,(R (R Z2642 u113 113) u123 123),Z3879⟩⟩,⟨⟨(R u65 Z129 65),Z1037,(R u101 Z1941 101),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨Z375,Z1204,(R (R Z2191 u44 44) u59 59),Z3509⟩,⟨(R (R Z590 u28 28) u44 44),(R u26 Z1511 26),Z2399,Z3739⟩,⟨(R u15 Z787 15),(R u106 Z1753 106),(R u50 Z2766 50),(R (R Z4130 u60 60) u124 124)⟩⟩,⟨⟨Z164,(R u21 Z1081 21),(R u101 Z1988 101),Z3300⟩,⟨(R u26 Z462 26),Z1227,Z2256,Z3568⟩,⟨(R u15 Z622 15),Z1557,Z2439,Z3782⟩,⟨Z819,Z1799,Z2824,Z819⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z934 u81 81) u90 90) u114 114),Z1868,Z2887⟩,⟨Z247,(R u21 Z1144 21),Z2034,Z3341⟩,⟨(R u15 Z519 15),(R Z1367 u59 59),Z2333,Z3639⟩,⟨Z719,Z1597,(R u50 Z2560 50),Z3840⟩⟩,⟨⟨(R u1 Z99 1),Z980,(R u37 Z1910 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z300,Z1190,Z2058,Z3446⟩,⟨Z554,(R u21 Z1461 21),Z2383,Z3670⟩,⟨(R u15 Z749 15),Z1653,(R (R Z2646 u113 113) u123 123),Z3883⟩⟩,⟨⟨Z149,Z1041,(R u37 Z1960 37),(R (R Z3234 u59 59) u64 64)⟩,⟨Z401,Z1214,(R Z2196 u59 59),Z3515⟩,⟨Z605,(R u62 Z1515 62),Z2409,Z3756⟩,⟨Z791,Z1770,(R u62 (R u50 Z2771 50) 62),Z4153⟩⟩,⟨⟨Z175,(R u85 Z1104 85),(R u101 Z1998 101),(R (R Z3316 u124 124) u126 126)⟩,⟨(R u26 Z476 26),(R u57 (R u26 Z1242 26) 57),(R u106 Z2264 106),Z3574⟩,⟨Z654,(R u15 Z1561 15),(R Z2457 u44 44),Z3787⟩,⟨Z823,Z1809,Z2837,Z823⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z944,(R u37 Z1875 37),Z2906⟩,⟨(R Z270 u5 5),(R u85 Z1158 85),Z2045,Z3380⟩,⟨(R u15 Z524 15),(R (R Z1389 u89 89) u123 123),(R u62 Z2345 62),Z3651⟩,⟨Z723,(R Z1627 u28 28),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3866⟩⟩,⟨⟨(R u65 Z115 65),Z989,(R u37 Z1915 37),(R u57 Z3117 57)⟩,⟨(R u15 Z318 15),Z1195,(R u57 Z2083 57),Z3462⟩,⟨(R Z564 u79 79),(R u85 Z1487 85),Z2388,Z3703⟩,⟨(R u15 Z779 15),Z1657,Z2692,Z3896⟩⟩,⟨⟨Z154,(R u85 Z1060 85),(R u37 Z1970 37),Z3257⟩,⟨Z405,Z1219,(R Z2218 u105 105),Z3522⟩,⟨Z613,(R u62 (R u26 Z1519 26) 62),Z2416,Z3761⟩,⟨Z795,Z1775,(R (R (R Z2804 u114 114) u117 117) u126 126),Z795⟩⟩,⟨⟨Z179,(R u85 Z1108 85),Z2016,Z3321⟩,⟨(R u106 Z492 106),(R u26 Z1296 26),(R u37 Z2278 37),Z3579⟩,⟨Z671,Z1566,(R (R Z2461 u44 44) u64 64),Z3821⟩,⟨(R Z828 u79 79),Z1818,Z2841,(R Z828 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u50 (R u26 Z898 26) 50),(R (R Z1843 u44 44) u52 52),Z2859⟩,⟨Z184,Z1128,Z2023,Z3328⟩,⟨(R Z506 u90 90),(R (R u26 Z1313 26) u58 58),Z2299,Z3616⟩,⟨Z694,(R u15 Z1573 15),Z2482,Z3827⟩⟩,⟨⟨(R u65 Z66 65),(R Z959 u17 17),(R u101 Z1895 101),Z2911⟩,⟨Z287,(R u85 Z1169 85),Z2051,Z3432⟩,⟨(R u15 Z531 15),Z1426,(R u106 Z2362 106),Z3658⟩,⟨(R u15 Z742 15),(R (R Z1632 u28 28) u64 64),(R (R Z2619 u52 52) u59 59),Z3876⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1015 u28 28) u52 52),(R u101 Z1937 101),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨Z370,Z1201,(R u106 Z2161 106),Z3505⟩,⟨(R Z587 u44 44),(R u26 Z1506 26),Z2394,Z3722⟩,⟨(R u15 Z784 15),(R (R Z1734 u33 33) u42 42),Z2753,(R (R Z4062 u60 60) u124 124)⟩⟩,⟨⟨Z159,(R u21 Z1077 21),(R u101 Z1985 101),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u65 Z443 65),Z1224,(R u106 Z2251 106),Z3563⟩,⟨Z618,Z1553,(R Z2434 u79 79),Z3776⟩,⟨Z816,Z1796,Z2814,Z816⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z921,Z1857,(R Z2883 u64 64)⟩,⟨Z189,(R u21 Z1140 21),Z2029,Z3335⟩,⟨Z516,(R (R Z1364 u28 28) u59 59),(R (R Z2325 u105 105) u125 125),Z3620⟩,⟨Z705,Z1586,Z2486,Z3831⟩⟩,⟨⟨(R u1 Z90 1),Z970,(R u37 Z1907 37),(R u57 Z2926 57)⟩,⟨Z291,Z1187,Z2055,Z3437⟩,⟨Z546,(R (R Z1444 u90 90) u124 124),(R u106 Z2373 106),Z3665⟩,⟨(R u15 Z746 15),Z1641,(R Z2643 u113 113),Z3880⟩⟩,⟨⟨(R u65 Z130 65),Z1038,Z1957,Z3211⟩,⟨Z377,Z1205,(R (R Z2193 u44 44) u59 59),Z3510⟩,⟨(R (R Z591 u28 28) u44 44),(R u26 Z1512 26),(R u15 Z2400 15),Z3742⟩,⟨Z788,(R u106 Z1756 106),(R u62 Z2767 62),Z4132⟩⟩,⟨⟨Z172,(R u21 Z1083 21),(R u101 Z1995 101),Z3310⟩,⟨(R u26 Z465 26),Z1228,Z2258,Z3569⟩,⟨(R Z643 u5 5),Z1558,Z2444,Z3783⟩,⟨Z820,Z1800,(R Z2829 u53 53),Z820⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z936,Z1869,Z2893⟩,⟨Z258,(R u21 Z1145 21),Z2042,Z3351⟩,⟨Z520,Z1372,(R u62 Z2339 62),Z3641⟩,⟨Z720,(R Z1600 u79 79),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3841⟩⟩,⟨⟨(R u1 Z102 1),Z982,(R u37 Z1911 37),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u15 Z305 15),Z1191,Z2060,Z3456⟩,⟨Z558,Z1470,Z2385,Z3680⟩,⟨(R u15 Z750 15),Z1654,Z2679,Z3884⟩⟩,⟨⟨Z150,(R u21 Z1044 21),(R u37 Z1961 37),(R (R Z3236 u59 59) u64 64)⟩,⟨Z402,Z1215,Z2203,Z3517⟩,⟨Z606,(R u62 Z1516 62),Z2411,Z3758⟩,⟨Z792,Z1771,Z2795,(R (R Z4162 u60 60) u124 124)⟩⟩,⟨⟨Z176,(R u85 Z1105 85),(R u101 Z1999 101),Z3317⟩,⟨(R Z481 u42 42),(R u57 (R u26 Z1245 26) 57),Z2267,Z3575⟩,⟨(R (R Z665 u69 69) u79 79),Z1562,(R (R Z2458 u44 44) u64 64),Z3789⟩,⟨(R Z824 u79 79),Z1811,Z2838,(R Z824 u79 79)⟩⟩⟩,⟨⟨⟨Z61,Z945,(R u37 Z1879 37),Z2907⟩,⟨(R Z272 u5 5),(R u85 Z1159 85),Z2046,Z3395⟩,⟨(R u15 Z525 15),(R (R Z1390 u89 89) u123 123),(R u62 Z2349 62),Z3652⟩,⟨(R u15 Z735 15),(R (R Z1628 u28 28) u64 64),Z2594,Z3868⟩⟩,⟨⟨(R u65 Z116 65),Z990,(R u101 Z1932 101),(R u57 Z3118 57)⟩,⟨Z333,Z1196,(R (R Z2086 u33 33) u42 42),Z3465⟩,⟨Z565,(R (R Z1496 u89 89) u125 125),(R u15 Z2389 15),Z3716⟩,⟨(R u15 Z780 15),Z1658,(R (R Z2694 u114 114) u124 124),(R (R Z3915 u60 60) u124 124)⟩⟩,⟨⟨Z155,(R u85 Z1062 85),(R u37 Z1971 37),(R (R Z3258 u123 123) u125 125)⟩,⟨Z406,Z1220,(R (R Z2219 u105 105) u123 123),Z3524⟩,⟨Z614,Z1529,Z2420,Z3762⟩,⟨Z796,Z1782,Z2806,Z796⟩⟩,⟨⟨Z180,(R u85 Z1109 85),Z2017,Z3322⟩,⟨Z496,(R u26 Z1305 26),(R u37 Z2281 37),Z3591⟩,⟨Z678,(R u15 Z1569 15),Z2463,Z3823⟩,⟨Z883,Z1819,Z2849,Z883⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
