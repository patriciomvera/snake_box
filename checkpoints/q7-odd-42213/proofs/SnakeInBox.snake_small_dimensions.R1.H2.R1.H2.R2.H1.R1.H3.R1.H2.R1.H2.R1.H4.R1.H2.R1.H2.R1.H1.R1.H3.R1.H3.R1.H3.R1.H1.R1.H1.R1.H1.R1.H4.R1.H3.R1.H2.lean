import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2722931 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16107724912) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449468967) (lf 188022327394326) (lf 3178789)) (node (lf 927837191354310790) (lf 864791196094234776) (lf 9298167940976811278492) (lf 3506533)) (node (lf 118208171532435) (lf 35738356260913) (lf 1117024664285675688) (lf 105563585773596)) (node (lf 53330676293657) (lf 6241787981) (lf 68726792364093) (lf 15033761888))) (node (node (node (lf 2483200005) (lf 126458065109076) (lf 2483200005) (lf 2483200005)) (lf 97318524493969) (lf 123709622493337) (lf 3506485)) (node (lf 12013707411) (lf 35738222026805) (lf 1008926177661403294) (lf 3473785)) (node (lf 10805780629) (lf 55530505183301) (lf 110016824868412175078228012) (lf 13087522846)) (node (lf 319523) (lf 5436465167) (lf 1958079) (lf 125356405981236))) (node (node (node (lf 10134560903) (lf 15033262176) (lf 10134560903) (lf 10134560903)) (lf 1387141674136010772) (lf 16846119067) (lf 3342663)) (node (lf 83418980732527781374738436) (lf 139100906021045) (lf 195719848296484) (lf 98965710602256)) (node (lf 103914654638229) (lf 47834058006599) (lf 16040911023) (lf 12214255651)) (node (lf 127005875314855) (lf 62128917192777) (lf 3195139) (lf 12214689846))) (node (node (node (lf 110512261111943) (lf 16644923512) (lf 110512261111943) (lf 110512261111943)) (lf 16711606453) (lf 123709890977949) (lf 3539285)) (node (lf 1237015) (lf 35738356211759) (lf 16712081639) (lf 13087473688)) (node (lf 10671579287) (lf 1477220814650114056) (lf 137454121795762) (lf 15436374118)) (node (lf 3288703013) (lf 14295916691) (lf 3326223) (lf 136352327729216)))) (node (node (node (node (lf 1597573) (lf 116561655005256) (lf 1597573) (lf 1597573)) (lf 16040468655) (lf 118211661586583) (lf 3211559)) (node (lf 88520417992841) (lf 4228358203) (lf 1843415) (lf 3244399)) (node (lf 118209782210711) (lf 1441187618913386528) (lf 1958123) (lf 117658213859356)) (node (lf 123705863954589) (lf 14832771277) (lf 1711436585126035516) (lf 1925288))) (node (node (node (lf 11074117765) (lf 136353669906516) (lf 11074117765) (lf 11074117765)) (lf 132503030800529) (lf 136904298930329) (lf 3277117)) (node (lf 15944596496403) (lf 35738221977645) (lf 1585320401323032608) (lf 3219847)) (node (lf 50029859676187) (lf 55531042021381) (lf 139104127590573) (lf 123155906297886)) (node (lf 1859747) (lf 1695943) (lf 17249050849) (lf 131953475846196))) (node (node (node (lf 13356032135) (lf 138553498501216) (lf 13356032135) (lf 13356032135)) (lf 12148056213) (lf 53332555816989) (lf 3490121)) (node (lf 117108525670547) (lf 139101174472877) (lf 15369543845) (lf 15771762704)) (node (lf 8117414157133615890572) (lf 118211393167559) (lf 62129722499121) (lf 548899)) (node (lf 127005875298439) (lf 123709085573321) (lf 3293443) (lf 138550679928886))) (node (node (node (lf 110511187370117) (lf 138554572243056) (lf 110511187370117) (lf 110511187370117)) (lf 12282306713) (lf 123709890928845) (lf 3293533)) (node (lf 17044108140551) (lf 11732412989545260630046) (lf 16711999657) (lf 123155503644696)) (node (lf 53328528793629) (lf 13490512009) (lf 843863) (lf 16643981347)) (node (lf 4094009357) (lf 1744981) (lf 3375385) (lf 14227767363)))) (node (node (node (node (lf 1335443) (lf 13422649416) (lf 1335443) (lf 1335443)) (lf 8781505959783715618958) (lf 136903762043093) (lf 3244331)) (node (lf 7674638247921714299016) (lf 12685107379) (lf 1843359) (lf 3441009)) (node (lf 18143619768341) (lf 1597507) (lf 68727060930661) (lf 136349911810076)) (node (lf 106113677893785) (lf 15906480325) (lf 1153060609606910140) (lf 100067638165556))) (node (node (node (lf 7231862348606289805445) (lf 126458199326806) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12148170899) (lf 9150593986187843141784) (lf 3408193)) (node (lf 15944596496389) (lf 68723839311917) (lf 15101272225) (lf 3506557)) (node (lf 981886983952629915) (lf 117111478853765) (lf 9298240007368015970476) (lf 15771877406)) (node (lf 55528894275589) (lf 1712209) (lf 17248952513) (lf 12214362166))) (node (node (node (lf 40133852209157) (lf 15435915366) (lf 40133852209157) (lf 40133852209157)) (lf 12819292339) (lf 53332555767837) (lf 3260747)) (node (lf 117108525703317) (lf 139100905971869) (lf 16040911047) (lf 86871619387416)) (node (lf 86440483642843358226989070) (lf 127008023109831) (lf 1657386792527724592) (lf 14227767331)) (node (lf 10994736881380318609442) (lf 114912724066449) (lf 3449251) (lf 116561118134336))) (node (node (lf 86321394720901) (lf 16711688373) (lf 123709890863261) (lf 3408225)) (node (lf 47830433718279) (lf 105015911309471) (lf 16711983273) (lf 136349643374616)) (node (lf 35736342749201) (lf 1695949) (lf 3080313) (lf 12080971828)) (node (lf 15906218125) (lf 186922681532436) (lf 3490073) (lf 15033172035)))) (node (node (node (node (lf 872488965) (lf 138551887888456) (lf 872488965) (lf 872488965)) (lf 62126769446957) (lf 119311441666201) (lf 3178801)) (node (lf 1543675923) (lf 12550824091) (lf 1761487) (lf 3252619)) (node (lf 1261021641035644936) (lf 1630403) (lf 68727060930605) (lf 98966650126366)) (node (lf 123708011454621) (lf 15906480269) (lf 2105583) (lf 109963242962996))) (node (node (node (lf 2617368583) (lf 136353804124246) (lf 2617368583) (lf 2617368583)) (lf 1482805) (lf 1810651) (lf 3522881)) (node (lf 46730922074117) (lf 95509714816837451367415836) (lf 1876069) (lf 85771570872336)) (node (lf 51131384569883) (lf 125908377182341) (lf 13503516619794991923246) (lf 1376291)) (node (lf 125906229436549) (lf 53331750412305) (lf 141304224555201) (lf 117659958689846))) (node (node (node (lf 92918464454791) (lf 138553901154406) (lf 92918464454791) (lf 92918464454791)) (lf 855784546461073558) (lf 68725718556701) (lf 3391829)) (node (lf 117108525670533) (lf 9298023808194401632412) (lf 16175128805) (lf 98966247473176)) (node (lf 10551816850933027094542) (lf 1646665) (lf 2056371) (lf 15033720928)) (node (lf 1925295) (lf 132506252353737) (lf 3178761) (lf 126456722931776))) (node (node (lf 9961593105863934074886) (lf 12953395353) (lf 139103053717661) (lf 3514795)) (node (lf 118208171548823) (lf 12819292319) (lf 16174882985) (lf 10940022812)) (node (lf 53328528777241) (lf 1925327) (lf 16980598971) (lf 1597608)) (node (lf 3288719375) (lf 972894631594852500) (lf 3440925) (lf 15436636262))))) (node (node (node (node (node (lf 1106053) (lf 16643981379) (lf 1106053) (lf 1106053)) (lf 7449600047) (lf 14564384967) (lf 3227941)) (node (lf 1187857) (lf 1116998272919437480) (lf 15101288663) (lf 3539301)) (node (lf 118209782145171) (lf 1441187619047702576) (lf 893035) (lf 13087506460)) (node (lf 53330676293649) (lf 6241755205) (lf 208915598770268) (lf 15302197348))) (node (node (node (lf 4630683653) (lf 14227955796) (lf 4630683653) (lf 4630683653)) (lf 132503030849705) (lf 136903762026649) (lf 3522869)) (node (lf 14161191059) (lf 35738222026781) (lf 1843297) (lf 3506553)) (node (lf 10268876937) (lf 55531042054213) (lf 139104396091621) (lf 109961766567966)) (node (lf 1351843) (lf 7449731143) (lf 140754267521214) (lf 126455917625396))) (node (node (node (lf 13355786375) (lf 15772418144) (lf 13355786375) (lf 13355786375)) (lf 1387141674136010772) (lf 1810525) (lf 3408201)) (node (lf 86321931657363) (lf 139100906021021) (lf 1603340847750348836) (lf 13087408144)) (node (lf 8117288054694580748428) (lf 56630151028807) (lf 131407143362735) (lf 12215148598)) (node (lf 127004935774343) (lf 53331750363153) (lf 3227907) (lf 15772074038))) (node (node (node (lf 84122371432581) (lf 16912449643) (lf 84122371432581) (lf 84122371432581)) (lf 12953510057) (lf 139103053766869) (lf 3359063)) (node (lf 17044108140563) (lf 35738356211743) (lf 16175128777) (lf 109961363914776)) (node (lf 1318945) (lf 1477224663142154248) (lf 991335) (lf 1335403)) (node (lf 4094042157) (lf 14698602707) (lf 3522833) (lf 138551351017536)))) (node (node (node (node (lf 1204359) (lf 117661166649416) (lf 1204359) (lf 1204359)) (lf 16040452263) (lf 972895731106496662) (lf 3309863)) (node (lf 97317584773257) (lf 4094124059) (lf 15101255839) (lf 3285391)) (node (lf 118209782145159) (lf 12953575613) (lf 1925347) (lf 123155772080156)) (node (lf 123705863954585) (lf 15906513101) (lf 139105067180253) (lf 16107503728))) (node (node (node (lf 13221601413) (lf 138552693194836) (lf 13221601413) (lf 13221601413)) (lf 132504104607889) (lf 136903761928345) (lf 3277119)) (node (lf 29138736029715) (lf 35738221977629) (lf 193520556703776) (lf 3391869)) (node (lf 10404369013426366930962) (lf 97926681115943859833552900) (lf 130307497500845) (lf 125354929586206)) (node (lf 1351717) (lf 13893165199) (lf 17249050817) (lf 136351522422836))) (node (node (node (lf 7305658333200028598407) (lf 15772450916) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 846776247694688404) (lf 68725718605909) (lf 3539273)) (node (lf 117110136283283) (lf 139101174472861) (lf 1062975421309026468) (lf 131951059927056)) (node (lf 1302559) (lf 127008023060679) (lf 1657386792662171728) (lf 1335363)) (node (lf 1384615) (lf 114912858284177) (lf 3326211) (lf 12885450816))) (node (node (node (lf 92919001391241) (lf 138555109113976) (lf 92919001391241) (lf 92919001391241)) (lf 16711606441) (lf 139103322218709) (lf 3342685)) (node (lf 30238650343447) (lf 12953575611) (lf 15503794345) (lf 126454038577176)) (node (lf 18144022437905) (lf 7969930299079227113608) (lf 843831) (lf 16644333688)) (node (lf 11611185293) (lf 51132995510293) (lf 3408153) (lf 14228676692)))) (node (node (node (node (lf 1597587) (lf 15772221512) (lf 1597587) (lf 1597587)) (lf 1450033) (lf 119311441764505) (lf 3260715)) (node (lf 7674638256168252850316) (lf 12685107355) (lf 1794263) (lf 3457393)) (node (lf 13745439023113) (lf 565315) (lf 62129722662989) (lf 138548935098396)) (node (lf 123705863938201) (lf 13758931085) (lf 1153060609606779068) (lf 105565196386356))) (node (node (node (lf 1105927) (lf 14362173526) (lf 1105927) (lf 1105927)) (lf 12550856883) (lf 9150593986187708924056) (lf 3440961)) (node (lf 29139004497941) (lf 68723839311901) (lf 9445746396616225063072) (lf 3539325)) (node (lf 981886983952621714) (lf 125908377247941) (lf 1957999) (lf 131951999451166)) (node (lf 10773132750418740527108) (lf 53331750412361) (lf 17248821441) (lf 13087719478))) (node (node (node (lf 40133852274697) (lf 15772467302) (lf 40133852274697) (lf 40133852274697)) (lf 12282388631) (lf 68725987057741) (lf 3293515)) (node (lf 117108257235077) (lf 139100905906333) (lf 16040911015) (lf 10200834072)) (node (lf 10551681742394114621454) (lf 127008023044231) (lf 9445818464107209818288) (lf 14228414548)) (node (lf 1433773) (lf 132506252353741) (lf 3514795) (lf 117660629778496))) (node (node (lf 112709673787525) (lf 12148088985) (lf 139103322218653) (lf 3440993)) (node (lf 47832447000599) (lf 12819325111) (lf 15369576617) (lf 138548666662936)) (node (lf 53328528793617) (lf 1679555) (lf 2105593) (lf 12215189558)) (node (lf 1433647) (lf 1531274456545656852) (lf 3522841) (lf 15033983072)))) (node (node (node (node (lf 1409359877) (lf 117661971955796) (lf 1409359877) (lf 1409359877)) (lf 62126769446929) (lf 136903762043033) (lf 3326257)) (node (lf 1812111379) (lf 16845856923) (lf 14430101663) (lf 3408249)) (node (lf 1261025489527685128) (lf 1728707) (lf 68726792429645) (lf 100066161770526)) (node (lf 123708011454617) (lf 8707854109071898083468) (lf 2105535) (lf 116560312827956))) (node (node (node (lf 2617434119) (lf 138552827412566) (lf 2617434119) (lf 2617434119)) (lf 169328817643556) (lf 16846135515) (lf 3547567)) (node (lf 46732801155093) (lf 106115557187741) (lf 59930162274341) (lf 86871082516496)) (node (lf 85837127663781805736280084) (lf 7822338331541218279556) (lf 16175194343) (lf 1376419)) (node (lf 8412490009117514285188) (lf 53331750395977) (lf 9482761497348356702400) (lf 123157516910646))) (node (node (node (lf 110510650499207) (lf 16107044971) (lf 110510650499207) (lf 110510650499207)) (lf 12953510069) (lf 105181121517887267174711324) (lf 3424597)) (node (lf 117110136348821) (lf 1564735) (lf 16711999717) (lf 100065759117336)) (node (lf 10805829787) (lf 40136939708425) (lf 1859795) (lf 15301640227)) (node (lf 1532067) (lf 8855446076609906966728) (lf 3211529) (lf 12885778496))) (node (node (lf 87420906365063) (lf 16711688361) (lf 139103053652125) (lf 3539297)) (node (lf 118207768879239) (lf 12819226783) (lf 16711753897) (lf 11275567132)) (node (lf 53330676293661) (lf 1794243) (lf 2056411) (lf 13423149128)) (node (lf 7449485359) (lf 990909030104334484) (lf 3522845) (lf 876611))))) (node (node (node (node (node (lf 1204357) (lf 16644595832) (lf 1204357) (lf 1204357)) (lf 12819243183) (lf 14564384919) (lf 3309861)) (node (lf 82209907429036952849072136) (lf 1116998272919339160) (lf 1843419) (lf 3178861)) (node (lf 100615985488007) (lf 1441187619047702560) (lf 909419) (lf 109961632350236)) (node (lf 88521357631641) (lf 100344827939109294114897932) (lf 208915598770236) (lf 15436415078))) (node (node (node (lf 10000343173) (lf 15772319828) (lf 10000343173) (lf 10000343173)) (lf 132503030833321) (lf 136904298930377) (lf 3359031)) (node (lf 7748434236364146507923) (lf 68723839311931) (lf 193520556802128) (lf 3539321)) (node (lf 7969714099905612644488) (lf 55530236715013) (lf 139104396091597) (lf 116558836432926)) (node (lf 1368227) (lf 1712335) (lf 17249050873) (lf 12080472116))) (node (node (node (lf 13355835527) (lf 131956428636256) (lf 13355835527) (lf 13355835527)) (lf 12685058213) (lf 53332555817045) (lf 3424585)) (node (lf 117108257235091) (lf 139101174472885) (lf 15906676963) (lf 109960827043856)) (node (lf 8117414157133615939732) (lf 47833655336967) (lf 8855513644349823500462) (lf 12885426211)) (node (lf 127005875364007) (lf 62127843385361) (lf 3252619) (lf 131953610063926))) (node (node (node (lf 110510650499205) (lf 16913358972) (lf 110510650499205) (lf 110510650499205)) (lf 12953510041) (lf 121510733455517) (lf 3178845)) (node (lf 30238247673875) (lf 35738356146207) (lf 16175128745) (lf 116558433779736)) (node (lf 18144022470681) (lf 1477224663142137864) (lf 991319) (lf 1925283)) (node (lf 7315267629) (lf 14430134419) (lf 3178773) (lf 13422362691)))) (node (node (node (node (lf 1335431) (lf 123158724870216) (lf 1335431) (lf 1335431)) (lf 16040583343) (lf 123709622509781) (lf 3162411)) (node (lf 6493974569610265067656) (lf 4228341787) (lf 1843407) (lf 3342703)) (node (lf 6715326495144419672198) (lf 12953559201) (lf 2056427) (lf 126454307012636)) (node (lf 123705863954577) (lf 14027432077) (lf 139105067180221) (lf 16644374648))) (node (node (node (lf 13221666949) (lf 123159664394326) (lf 13221666949) (lf 13221666949)) (lf 8855301943827497320616) (lf 8265118743802991411352) (lf 3350935)) (node (lf 46730922074131) (lf 68723839311925) (lf 1585320401323032608) (lf 3416479)) (node (lf 87421711769747) (lf 117111747322053) (lf 139104127393965) (lf 126454441230366)) (node (lf 29140078338053) (lf 1958095) (lf 17249018081) (lf 138550545711156))) (node (node (node (lf 1122313) (lf 131956697071716) (lf 1122313) (lf 1122313)) (lf 1499191) (lf 53332555767885) (lf 3162443)) (node (lf 86321931657349) (lf 103915996946589) (lf 1892455) (lf 136349106503696)) (node (lf 34636696870935) (lf 118210990497927) (lf 1657386792662171696) (lf 1597603)) (node (lf 1450153) (lf 123709085556937) (lf 3350935) (lf 13087801408))) (node (node (lf 110512261177481) (lf 16711606425) (lf 123709890928797) (lf 3318163)) (node (lf 47830836387863) (lf 12953575607) (lf 16712081637) (lf 15771828248)) (node (lf 35736342749209) (lf 745551) (lf 712759) (lf 16912449571)) (node (lf 15906218149) (lf 186923151433796) (lf 3424537) (lf 14362001475)))) (node (node (node (node (lf 873787397950718084) (lf 131954818023496) (lf 873787397950718084) (lf 873787397950718084)) (lf 35737416622097) (lf 136904298930391) (lf 3309867)) (node (lf 7674638256168252850312) (lf 16845873339) (lf 14698602655) (lf 3482023)) (node (lf 10330320810210796666888) (lf 581699) (lf 62129722662957) (lf 10940039198)) (node (lf 106113677893777) (lf 15906611405) (lf 1139548160517701820) (lf 12080144436))) (node (node (node (lf 1543577607) (lf 15772336214) (lf 1543577607) (lf 1543577607)) (lf 12282388627) (lf 1794139) (lf 3473729)) (node (lf 46731190542357) (lf 68723570810925) (lf 15504023779) (lf 3383707)) (node (lf 1286173) (lf 117111747289221) (lf 62129856897103) (lf 136350046027806)) (node (lf 10773348923200854310916) (lf 62127843434569) (lf 141304224751841) (lf 109963377180726))) (node (node (node (lf 9739988966106397196292) (lf 131956831289446) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12819292311) (lf 53332555702301) (lf 3342667)) (node (lf 117110136316053) (lf 7084401006900703232156) (lf 15503777959) (lf 10939990040)) (node (lf 10551816850933027127318) (lf 8486430125394151096454) (lf 2056419) (lf 14362001443)) (node (lf 1532077) (lf 123709085556881) (lf 3547567) (lf 123158187999296))) (node (node (lf 112710479126669) (lf 16711590057) (lf 139103053717709) (lf 3473761)) (node (lf 84023517546408279781031942) (lf 105015642808479) (lf 16712081609) (lf 86871887822876)) (node (lf 53330676293663) (lf 1794253) (lf 2072827) (lf 12886278208)) (node (lf 3288719399) (lf 990910679573217476) (lf 3277083) (lf 15302418532)))) (node (node (node (node (lf 2483101701) (lf 123159530176596) (lf 2483101701) (lf 2483101701)) (lf 11215908654132681342992) (lf 123709622493385) (lf 3391797)) (node (lf 1812127763) (lf 9224227824150620029082) (lf 1761439) (lf 3424633)) (node (lf 1261025489527668744) (lf 1859779) (lf 68726792429613) (lf 105563719991326)) (node (lf 8265006124671624773784) (lf 1695823) (lf 2056431) (lf 117659824472116))) (node (node (node (lf 4764917767) (lf 125359358771296) (lf 4764917767) (lf 4764917767)) (lf 169328817643540) (lf 1794259) (lf 3227973)) (node (lf 46732801187861) (lf 139101174472891) (lf 195720318328900) (lf 10939924496)) (node (lf 85837127663781805736230924) (lf 8412634141899923931268) (lf 16175194287) (lf 12080021539)) (node (lf 10847144907794593103878) (lf 62127843418185) (lf 3162371) (lf 125356540198966))) (node (node (node (lf 92919001325703) (lf 16108052592) (lf 92919001325703) (lf 92919001325703)) (lf 12282405033) (lf 123709890978005) (lf 3473749)) (node (lf 117110136283269) (lf 35738356244535) (lf 15504023753) (lf 105563317338136)) (node (lf 10805829783) (lf 44535120453641) (lf 1859763) (lf 15302156388)) (node (lf 1053944579064430754) (lf 14430150867) (lf 3293449) (lf 15772155968))) (node (node (lf 96216999387271) (lf 16711688345) (lf 9298167940976811344076) (lf 3391845)) (node (lf 118209782161559) (lf 7084410014100092207262) (lf 1117024664420122824) (lf 98966515908636)) (node (lf 35736342700049) (lf 1053962173398220994) (lf 2056379) (lf 14228455508)) (node (lf 4228243495) (lf 990910679573102740) (lf 3359007) (lf 1597547))))) (node (node (node (node (node (lf 1335429) (lf 16913031292) (lf 1335429) (lf 1335429)) (lf 11879702671) (lf 14430134423) (lf 3326245)) (node (lf 82209907429036952849055752) (lf 1116998272785121432) (lf 15101255887) (lf 3309933)) (node (lf 118208171532423) (lf 1441187619047604256) (lf 1941739) (lf 116558702215196)) (node (lf 88521357631633) (lf 14027432133) (lf 208915598639164) (lf 1376363))) (node (node (node (lf 13221568645) (lf 131955623329876) (lf 13221568645) (lf 13221568645)) (lf 106114751733905) (lf 123709622395033) (lf 3522871)) (node (lf 1220629) (lf 68723570860085) (lf 193520556802080) (lf 3187075)) (node (lf 1269787) (lf 55531042086981) (lf 139104127590605) (lf 117658348077086)) (node (lf 1466531) (lf 14027448463) (lf 17249050865) (lf 15772057652))) (node (node (node (lf 13355901063) (lf 136354475212896) (lf 13355901063) (lf 13355901063)) (lf 12685058197) (lf 68725987057755) (lf 3457353)) (node (lf 99516339626131) (lf 106115557073053) (lf 15906676901) (lf 116557896908816)) (node (lf 8117414155484147122316) (lf 98531217821735768159698950) (lf 1974385) (lf 12886237248)) (node (lf 127005338427527) (lf 62128917192721) (lf 3260675) (lf 136351656640566))) (node (node (node (lf 92919001325701) (lf 136355548954736) (lf 92919001325701) (lf 92919001325701)) (lf 16711688375) (lf 139103053766813) (lf 3277149)) (node (lf 47830433718291) (lf 34638307647519) (lf 16711999689) (lf 117657945423896)) (node (lf 35736342749213) (lf 110514274869385) (lf 991287) (lf 16107462768)) (node (lf 7315234853) (lf 8043744303020015894674) (lf 3277079) (lf 13423370312)))) (node (node (node (node (lf 1597575) (lf 126457259802696) (lf 1597575) (lf 1597575)) (lf 16040452239) (lf 119311441764553) (lf 3195179)) (node (lf 7674566190327676371080) (lf 12819341499) (lf 15101190303) (lf 3408241)) (node (lf 1253401) (lf 9445602264933595480224) (lf 1941613) (lf 15771861020)) (node (lf 88521223381137) (lf 14832738501) (lf 1153060609606910172) (lf 16912810108))) (node (node (node (lf 13221798021) (lf 125358687682646) (lf 13221798021) (lf 13221798021)) (lf 12282405043) (lf 9150562459341049888920) (lf 3375425)) (node (lf 46732801122323) (lf 35738221912093) (lf 17248821465) (lf 3441021)) (node (lf 981871590655615122) (lf 125908377215173) (lf 8855504637150434525356) (lf 10604077086)) (node (lf 55528894341157) (lf 16040714383) (lf 17249018049) (lf 105565330604086))) (node (node (node (lf 40133852209159) (lf 136354743648356) (lf 40133852209159) (lf 40133852209159)) (lf 1396149973036613654) (lf 68725987057749) (lf 3244363)) (node (lf 99516339658901) (lf 139100905971885) (lf 15504007367) (lf 85772107743256)) (node (lf 34636696838159) (lf 127007083520135) (lf 1657386792661942320) (lf 13423108168)) (node (lf 483373) (lf 132505178579145) (lf 3416479) (lf 109964048269376))) (node (node (lf 110512261243017) (lf 12953493673) (lf 139103322218701) (lf 3375457)) (node (lf 30238247673863) (lf 12953575599) (lf 16711983305) (lf 131951596797976)) (node (lf 53328528793625) (lf 12175328519692063703106) (lf 2039929) (lf 16912769148)) (node (lf 15906349229) (lf 186923151433748) (lf 3473689) (lf 14362894422)))) (node (node (node (node (lf 1089541) (lf 136352864600136) (lf 1089541) (lf 1089541)) (lf 62126769446959) (lf 136903762043081) (lf 3326251)) (node (lf 7674638256168252833928) (lf 12819325107) (lf 1794207) (lf 3539313)) (node (lf 1261025489527685140) (lf 1614019) (lf 68727060930637) (lf 11275583518)) (node (lf 123705863938193) (lf 14832738445) (lf 1153060608667254972) (lf 13087703092))) (node (node (node (lf 4764803079) (lf 131955757547606) (lf 4764803079) (lf 4764803079)) (lf 6863008549520194945170) (lf 6241869851) (lf 3506497)) (node (lf 29138736029701) (lf 68723570810909) (lf 8634112179769926238370) (lf 83572547584016)) (node (lf 15944730714125) (lf 125907840311429) (lf 62129856897071) (lf 138549069316126)) (node (lf 125906229502117) (lf 62128917192783) (lf 141304224686305) (lf 116560447045686))) (node (node (node (lf 9740205138888510980100) (lf 136354877866086) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12282290327) (lf 68725987057693) (lf 3391821)) (node (lf 99516339626117) (lf 9298023808194401697964) (lf 1071983720075411622) (lf 11275534360)) (node (lf 10551816850933027127310) (lf 8486466157489704943750) (lf 2056403) (lf 14362632278)) (node (lf 1532079) (lf 132505178579089) (lf 3383707) (lf 125357211287616))) (node (node (lf 1171471) (lf 16711590041) (lf 121510330736797) (lf 3490145)) (node (lf 118207768879251) (lf 12819292335) (lf 16712081577) (lf 10469269532)) (node (lf 35736342732825) (lf 1695939) (lf 16980599003) (lf 1376323)) (node (lf 4228259887) (lf 990910679573217428) (lf 3293467) (lf 15435874371)))) (node (node (node (node (lf 4630585349) (lf 125358553464916) (lf 4630585349) (lf 4630585349)) (lf 11216124826914795126800) (lf 136904298930389) (lf 3424565)) (node (lf 10134659219) (lf 1548349) (lf 1695903) (lf 3449251)) (node (lf 10268893333) (lf 1613893) (lf 110016824881924623630434348) (lf 10603749406)) (node (lf 303139) (lf 5436465223) (lf 2056383) (lf 123157382692916))) (node (node (node (lf 9597689991) (lf 126458870415456) (lf 9597689991) (lf 9597689991)) (lf 169328347742228) (lf 1794203) (lf 3227975)) (node (lf 46732801122309) (lf 103916399665309) (lf 195720318328868) (lf 11275468816)) (node (lf 88521223348365) (lf 1630279) (lf 16040911055) (lf 12080930868)) (node (lf 100616656707719) (lf 62128917192781) (lf 3187075) (lf 126456051843126))) (node (node (node (lf 110511187370119) (lf 16643981419) (lf 110511187370119) (lf 110511187370119)) (lf 12282405017) (lf 139103322218715) (lf 3490133)) (node (lf 6641530511650192507012) (lf 35738356244511) (lf 15504023721) (lf 10201096216)) (node (lf 87421577519247) (lf 1477224663142154308) (lf 1728691) (lf 15435874339)) (node (lf 1417261) (lf 14698586323) (lf 3326217) (lf 131954281152576))) (node (node (lf 96217938911367) (lf 16711491737) (lf 8265136760400524181660) (lf 3457381)) (node (lf 100615985488019) (lf 1581121) (lf 1080990369708572840) (lf 100066027552796)) (node (lf 53328528744465) (lf 1679437) (lf 2072701) (lf 14362673238)) (node (lf 3154436111) (lf 1761367) (lf 3522847) (lf 16107044931))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21b60b382e30609 0xaac2ca84790e21 0x101c250486f853e 0x101e2af843d04b2) (w 0x10f62f6869f0ce5 0x17462e886af0b05 0xbae17582ef03b9 0x19f2177c5b30965)) (q (w 0x198c20045b38d5a 0x175e08d85e90bae 0x198a438c0bb0479 0x1ad431248738d6a) (w 0x1aaa43ac5e90c4b 0x21e633888778d5a 0x6d243dc4a70b06 0x42de85bf0c02))) (q (q (w 0x3ce079811690fb 0xfdc291802d0679 0xf7c2bb858f07ea 0x524149813290ff) (w 0x155c1fb48818286 0x15d42c748838b1e 0x37419883f8910b 0x2226059823c910f)) (q (w 0x9fc3ba488b8556 0x1694442488d8fc2 0x22463d587ad111f 0x10ae21584291019) (w 0x10ac4238427102d 0x1b8c21286e88857 0x164a215c42b0de2 0x17e2449c5750b56)))) (q (q (q (w 0x18c22fcc61f0d3e 0x9f444648958d5a 0x16bc2d287e2912f 0x225c13c878c8b5f) (w 0x15d42c9488d911a 0xb161628892912f 0x1e32337c6b50cdd 0x187a44cc27304ee)) (q (w 0x127438c461f8d3e 0x19dc255489b8f3a 0x227631b85d38ba6 0x16bc43585ab0fc1) (w 0x227e35686588b5f 0x9a43d748a18ce2 0x9e43b948a38eea 0x1b72451c8a304ca))) (q (q (w 0x228c36d86d704c6 0x198e3378662914b 0x19be2e786710959 0x19e433b48a78cb2) (w 0x1872455c6371153 0x22a425448ad912a 0x22be1a5840a8953 0xfd2458c6ad0ce1)) (q (w 0x9fc3d548b3865a 0x164244cc8990ee2 0x70c02548b58aea 0x22de2d488968387) (w 0x1c1a14ec5790539 0xff245cc6fd01aa 0xf6425948bb865a 0x1df406a8770917b))))) (q (q (q (q (w 0x18543368652917f 0x52460c1d106de 0x173430b48c3869a 0xf741fb461783a2) (w 0x231e1688592918b 0x22e406780d10f35 0x232623c83f69173 0x1e42465c1850e2d)) (q (w 0x1dca466c77104d2 0x2336466827304be 0x52467c6ad0c39 0x1f1a402c76b100a) (w 0x165a468c26904fe 0x1882469c47b0a4a 0x235e32f88d58cf2 0xff246cc34d0815))) (q (q (w 0x236e19684770192 0xfc246ec2f303b9 0xfca46fc5cf0cb2 0x19e432f48e1914e) (w 0x230e18c88c291c7 0x2396416819b0fa5 0x18cc34ec69f0d39 0x185630a81d091cf)) (q (w 0x52474c46b116d 0x1aba390c7150e42 0x23ae11e861f8c3e 0x115c15b88ed8b0e) (w 0x187c2c348ef8166 0x23c622b85868c3f 0x1aaa479c4771175 0x1aaa337c5890cde)))) (q (q (q (w 0x23d61828895912a 0x1b6c47bc26b0dad 0x23ee2b686da91f3 0x5d436848f791ee) (w 0x23fe34f864491fb 0x240e1b189018ce6 0xb3c0ee49058956 0x21e42c342c18582)) (q (w 0x1612484c4ad120f 0x12f2485c5cf0d56 0x77233ec5cf0cfa 0x172a486c2c305a6) (w 0x8c405245cb8b9a 0x15ee2bd85608b9b 0x243e2e7865907d9 0xfba488c5770ac1))) (q (q (w 0x1872489c451017a 0x22ac18248b19162 0x22842534915894e 0x22c6458823c922f) (w 0x1eba48cc27b0efd 0x23d42c3491b8ada 0x8f4456830491eb 0x247605d83ee915b)) (q (w 0x1e4248fc3c10959 0x241c25349218ada 0x249624e87249247 0x1612493c56d0f6d) (w 0xab41848929912a 0x192633c86489257 0x12aa2f9c5d50be5 0x20404a492d878e)))))) (q (q (q (q (q (w 0x24c619183ec925f 0x21c2499c0b50df9 0xfba30fc2ad0c3e 0xab42c386b111c6) (w 0x2471c0bb089e 0x1e822e1c5c50b86 0x1dc22e2c7990646 0x38408b461f8c3e)) (q (w 0x1ef419187b4926b 0x24e61098306926f 0x8fa313c5d50c4d 0x1754311493b8176) (w 0x24f613387748c47 0x1dd249fc27b0ee1 0x19641f7461f8c3e 0x196625686710b9e))) (q (q (w 0x1962308c61103a1 0x174432d46598782 0x193e327836e8ba3 0x196e16682bf03b9) (w 0x1a4a4a0c8950b11 0x250e33a86938d2a 0xd7a4a2c49d0e39 0x252625689479202)) (q (w 0xd7a4a5c3c10646 0x1564125494d8646 0x254619183f0929f 0x254e30e86ad0bd5) (w 0x18e42a885d50d2d 0x191e34a86468bab 0x1b12499c0bb1265 0x522362c3c1078e)))) (q (q (q (w 0x18cc183495580e2 0x256602986be92af 0x4744adc43d0959 0x257e18f83f092bb) (w 0x25860c081790e01 0xfc44b1c89f0bd5 0x16fc2de800092cb 0x16fe2b687c88b7b)) (q (w 0x168a4b3c451094d 0x19c4253496985da 0x45a355c6ab0b9e 0x17b24b5c3ef12c6) (w 0x25b631985ed8d3e 0x25c6183896f822e 0x168a4b9c56d0ee5 0x187411e49758aea))) (q (q (w 0x22c425545cf8b9e 0x15b43bf461d8782 0x7bc14a82d892ef 0xb661e08908852b) (w 0x16124bcc0b70239 0x235411e497b855a 0x45c4bec5f111ab 0x100433184aa92ff)) (q (w 0x260605581168cc7 0xff24c1c8ef0df5 0x4b405249858672 0x9ac3b849878192) (w 0x262e310823c9313 0x19de33c8677094d 0x23404a807507b5 0x22ac256498d831e))))) (q (q (q (q (w 0x26462b78898931f 0x254046838d07b5 0x264e4538912871b 0x2f4476499588a2) (w 0x15b440d4997856e 0x266e05383ee9333 0x15824cec5110b05 0x161214cc29b0532)) (q (w 0xb5a14dc519056a 0x235432f42938526 0xab4475858485af 0x1eea32fc5110176) (w 0x25bc18448d58ada 0x26861ee83f8933f 0x268e15981770611 0xfb24cbc459132d))) (q (q (w 0xfb628883230ba2 0x16122e8c2750f01 0x11641f749a58a22 0x26a62a081dc934f) (w 0x40c4d5c3e50815 0x26be0818804935b 0xaee15d82c703b9 0x12ca163c69f0d21)) (q (w 0x19fa348c46f079a 0xb1c322467f8d2a 0x191606a83f8858f 0x191234ac3c506c9) (w 0xe2c259464587ba 0x172e2e580008d3f 0x2524d8c5651069 0xbdc46e49b380f6)))) (q (q (q (w 0x18e631d863891bb 0x7724dac3c50aa1 0xfe24dbc2c9057a 0x18ec2ff4027804e) (w 0xa40f581ba8bff 0x69c11b40298346 0x7ae18c8356834f 0xd5211bc5090a89)) (q (w 0xc7425b43558632 0xf9e18d83e686af 0xcf219dc3170675 0x141c297433d862e) (w 0x14be2838530896f 0xa520d1c1a30375 0x104c32241bb8b1a 0x14862818520852b))) (q (q (w 0x6f228fc5030a3d 0xc4c19541a18342 0xcae18a8346837b 0x14e20d9c19f0365) (w 0x67c0da43478a0a 0x14c61bd887e836b 0x229cc19f10f9 0x170400045458b92)) (q (w 0x62e380008b1b 0x7422e0c60d03a1 0x184c0e845c78c1e 0x1726326836e83a3) (w 0xdba306c65106dd 0x19541b7460f8ca6 0xe1632b838486df 0xe122fec6b50bf9))))))) (q (q (q (q (q (q (w 0x19e42f843858d5a 0x17ee31d85fa8be3 0x17022f1c63b0bc5 0x1a9c2e445c18d4e) (w 0x1636354858c8b93 0x180a2e3c6a90b8d 0x1a6431e46038d32 0x18ee34c863e8c27)) (q (w 0x742000c68b0001 0x1a2c30641d18d16 0x177633685dc8c1b 0x19a22fbc66d0bed) (w 0x19b42a2463d8cda 0x183e336860e8a8b 0x181a2f0c62d0bc1 0x18b42ef46078c5a))) (q (q (w 0x186e316861a8bbf 0x521bbc3770029 0xc5c00a431b8636 0x18b63fe8014862f) (w 0x52188c3110029 0xc7400a43198632 0xdce1b98014863b 0x521bdc37b0029)) (q (w 0x1fd400a463f8ef2 0x19363f380148c8b 0x52328c7eb0029 0x201c00a46538f9a) (w 0x195e40080148cab 0x52334c7ef0029 0x1fe400a466d8f66 0x1a2e37080148cf3)))) (q (q (q (w 0x5234cc7f30029 0x1b0c00a46a78f2e 0x5638180148d53 0xdf2009c01306f9) (w 0x241be46ad8e9a 0x3e007837c8013 0xd5a1bec7650d59 0x1d8c31643578352)) (q (w 0xc463a583108c5b 0x18fa0d4c1a90639 0x1d74322431d8e76 0x19163a7864c8c7f) (w 0x194a326c7530ca1 0x1dbc32a46518e8e 0x19563b386568ca7 0x19b232bc7570cd1))) (q (q (w 0x1d8433c46698e86 0x19e636a868a8cdb 0x1a9a345c7590d31 0x1af435446998e7e) (w 0x5637c80148d4f 0xc6a298c3750a61 0xfdc1fe83e10662 0x4c40246a988d6)) (q (w 0x1ab64308009001e 0x12dc35ac1ef0b25 0x1b0e1c885570d7b 0x1b8644183f707fa) (w 0x239c182470388d6 0x314069831c8e97 0x86c28889b48e9b 0xab415986fc8ea7))))) (q (q (q (q (w 0x1af635e858e8ebb 0x1d8e39182e30f69 0x1d961fa83910d79 0x1de623588850aea) (w 0x247a3cbc8771349 0x16cc25f47b38302 0x1f9e1e083648f9b 0x1fae22880b511c1)) (q (w 0x170a3f7c96307e5 0xefc1b747f381ca 0x40405247f5876e 0x31c096823107ca) (w 0x3d400085e6825b 0x183c343852081eb 0x148622284a68463 0x179e05680e3022d))) (q (q (w 0x25aa343c4930d59 0x74431447f981d6 0xe542c942b98572 0x1ff623a88b28c53) (w 0xfda163c2c706c9 0x4c328480181ba 0x25a328c009001e 0x26ca032c07100ca)) (q (w 0xefc256480780b6 0x1fce07787f2877f 0x1c36382834b0e19 0x12b243ec5ff02a9) (w 0x14443e6487f889e 0xe4c015833c8f9b 0x25ae06d814907f6 0x26ce06d840f07ed)))) (q (q (q (w 0x19603288071009 0x472403c10b135d 0x8bc14249af814e 0x1a1428f42858496) (w 0x186228fc5030b92 0x186c1b745c98b82 0x1a1628185828c37 0x243a4dac1e30b11)) (q (w 0xa942c34327864e 0x26ee2f986a49373 0x116a4dec49d0e6d 0x170c33380ad0152) (w 0x164a4dfc64f0c1a 0x5624e0c24b0ab2 0x15c20fcc1f703f2 0xf741fd49c39376))) (q (q (w 0x271e24e871a938b 0x16124e4c29f0609 0x26ca28ec51d03c6 0xecc1b149b387ba) (w 0xa9416f83049397 0x273e1e18364939b 0x24009800f0c7d 0x26d60f289b48c7f)) (q (w 0x27461ee840f115d 0x1a8a4e9c5f1022d 0x15c41b289d58c92 0x27660e4825893af) (w 0x276e1ee80db07f5 0xc24473c8e70ae1 0x277e084825893bb 0x130a328c7dd0ca1)))))) (q (q (q (q (q (w 0xb9418349e18356 0xfe41c7848093c7 0x225e2d3889693cb 0x195a4f3c0130631) (w 0x20d40098009001e 0x27ae040809093d3 0x2406255890106c9 0xba2032c18700c9)) (q (w 0x42c20542e98c56 0xcb41b5462b869a 0x124c02086ad079e 0xd341ee84990816) (w 0x240e48184ac93db 0xc7c2f989af1389 0x26be25589010cf6 0x27be2f686330609))) (q (q (w 0x1ab24b6c96d0239 0xd924f8c47b08ce 0xd82323c5ef0c8e 0x1fe439a49f3864a) (w 0xfe41c7833c93eb 0x1406589f787ee 0x27ee004833c93f3 0x27f61fb83f9071e)) (q (w 0x23d622b82b311e9 0x93a4ffc9290609 0x10441fb487590ea 0x12743914a0187ba) (w 0x1c7e24e871e9407 0x243a45ac5a51169 0x28162ba85930886 0x1fe2503c5110aa1)))) (q (q (q (w 0x113c2534a09816a 0x28262288a089417 0x283608e843d0955 0x102a507c44f0f91) (w 0x113c4874a1186a6 0xd241a689e69427 0x2856065831893cf 0xc22443c3dd110d)) (q (w 0x146615885191282 0xd5a4a0c5ed12ad 0x32c1fc43578a16 0x18a631488b492af) (w 0x221250bc04106d5 0x168a50cc52508ea 0xcaa50dc53d05f6 0x186c10f4a1d8c82))) (q (q (w 0x273e02989ce8c37 0x278a50fc3b30955 0x146c25e4215842a 0xe4419e451b8642) (w 0xd7c027832a93c7 0xb8c0ac4a2186ca 0x172410f4a2381d6 0x28960f381b28b93)) (q (w 0x19cc513c69d0ae1 0x3ac171824e9453 0x28b645486a29457 0x28be0bf83c30955) (w 0x7aa518c56b0ee5 0x159c3b941eb8752 0x28d62b2877e9467 0x1d4a51bc5650f19))))) (q (q (q (q (w 0x1e12163c3c5058e 0x15a43bf47538ad2 0x28ee02183549473 0x28f622b82b71245) (w 0x25d251fca2d0955 0x227c4894a418b56 0x15ac3c24a438ce2 0x291e1d48354948b)) (q (w 0x158c3c24a498816 0x148430387f49497 0x181e19481b3095a 0x68a526c5670f19) (w 0x1bea017c02f0992 0x13843a944c98596 0x243e191890e949f 0x12aa4cac17b1329))) (q (q (w 0xf742054a5182ea 0x2956063831c94a7 0xc7252bc4170ef5 0x1afa52cc0dd0196) (w 0xf042a84a5b832a 0x297e24e871694bb 0x298616584791125 0x2312531c3dd07e9)) (q (w 0x14c34a48c5881a 0x299623585968d2b 0xfca533c10b14a5 0x35c52a4a698646) (w 0x5740b0814294ab 0x247c43c858882bb 0xc220b0c4530a2e 0xfda43cc2b1136a)))) (q (q (q (w 0x45a4dac3f5005a 0x2d40bc84510fde 0x29ae05981168fdf 0xc1a536c181022d) (w 0x5cc4964a6f85c6 0x36419883fc925b 0x29ce2b3880294e3 0x165a53ac0bd0479)) (q (w 0x27542b84a778596 0x29ee23c859494f3 0x14a42ba82c90b21 0x15d42d285928b23) (w 0x22da53fc29f14fb 0xea42054a8188e6 0x8f42fc813a8753 0x2a0e23a8a008bf3))) (q (q (w 0x2a161fb838f07f1 0x129a4f2c9e507ed 0x5bc2534a8782ea 0x1fdc2b587b09513) (w 0xc1a545c77709d2 0xfc2546c2e302ea 0x46a547c3130176 0xaac11e4a9180a6)) (q (w 0xf7420787fc9527 0x104c06888c8952b 0x143c53d4a9787ba 0xb8c0b683049533) (w 0xc4c4b281169537 0x259619783fc8627 0x154a54ec3e107ed 0x7c42974205840a)))))))) (q (q (q (q (q (q (q (w 0x2a8616b83f0953f 0xfd4551c5570b1d 0x153a552c3870716 0x14ba553c21b078a) (w 0xab411d452f83de 0x22be1f288ae9553 0x17263fd87490b91 0x298a3a4c17b0609)) (q (w 0x2a2c539432f865e 0x9a43bb47b18f62 0x148c2d3858e8ff7 0x11ac1fa45238aea) (w 0x11ac2d4888494c7 0x2a2e34d857094e7 0x9623fdc7fb0f61 0xab41824aab85f2))) (q (q (w 0x24009864c955b 0x70a557c825001e 0x23f20e1c35300f6 0x2fc2e548fd8302) (w 0x32c2e64ab1815e 0x23744ba45cd87c2 0x7bc14781dc9567 0x29aa55ac5930b1e)) (q (w 0x5cc255416582ca 0x14ac2654a6b8786 0x22ce23488b2956f 0x8da55cc1e70b11) (w 0x8ea107c20f075e 0x21dc46782b51572 0x2ae613a8738875f 0x1002554c19f1551)))) (q (q (q (w 0x27bc08b4401867e 0x240e1e0890293df 0x25604a813f0121 0x1d7a09fc40f110d) (w 0xc8c26048878ac6 0x2af62b887689577 0x1ce20b3c1670609 0x159c3a04abf84ba)) (q (w 0x2b0e2b387689583 0x2b0a29dc53b12e9 0x2ae655f87411572 0x70a55fc29f0b29) (w 0x2aa439e41c380b2 0x98c39c4aa99572 0x2b1613587389587 0x8ea45ec4271179))) (q (q (w 0x7c425b4ac78c46 0x11341df4ac98732 0x2b2e2398592877f 0x12ca566c53d136d) (w 0x10742594acf874a 0xec425543d987b2 0x1d04562876895a3 0xfe2562c56d0aca)) (q (w 0x15ac3a04ad3814e 0x1ce4274875f04d6 0x23b622788ec8ebf 0x2af2457c0f7115d) (w 0x188c3528abd8ebe 0x1cf40cf823f15ab 0x9a439c4ad79572 0x2b063af87691582))))) (q (q (q (q (w 0x1ce426084df0eb5 0xc7c55e869b0b66 0x1bdc3a88479138a 0x2b0436980b30176) (w 0x1d540cf8ad7014e 0x221c55c873d158a 0x67e3b6875f0ed2 0x2a2a369c0d313c9)) (q (w 0x2b0c3a246f7919e 0x159c3a08ad51552 0x67e3af8769033e 0x2a7a36fc7fb0dbd) (w 0x2a3c36f47398732 0x16462d585908e7b 0xcba29dc5a70a75 0x1064457432f881e))) (q (q (w 0x1d161c48aa48e83 0x14c20e1c1070385 0x1074354453188c6 0x1d460b68a228d53) (w 0x852314c5750c51 0x16a43bc417182e2 0x8c62818230842b 0x27b23aac17b11e9)) (q (w 0xc4c36f475b881e 0x1d7e0bc87ea8627 0x281228cc2190a31 0xf844fc47698b4a) (w 0x18a62d286288edb 0x1de63c6806d0d99 0x1fae3c680611009 0xdba3fdc09f1355)))) (q (q (q (w 0x12da443c445089a 0x2b240a448af8732 0x8fa4d5c59711eb 0x62409949ed8362) (w 0x68c0a38149000a 0x119c46341a38052 0xe442cb49f98aee 0xfc45588886940b)) (q (w 0x19ba511c19f1262 0x215a545c3c10a22 0x2a7e2b28a8f8ad2 0x158231fc84b0c7d) (w 0x37450a484b8aea 0x2a962b5883e942b 0x1f22554c5670f85 0x159c3dc4ab18ace))) (q (q (w 0x15b441c4ab98aca 0x211a55ecab90f8e 0x15944164ac18aca 0x135c28489a89587) (w 0xf1c1e188149353 0x2b262398594958b 0x3b456ac16d0235 0x12ac1c084a695af)) (q (w 0x16f60cf85bc95b3 0x1632000c19f0001 0x67c2e5458d833e 0x170e0cf85c28b97) (w 0x18522a2c19f0a89 0x67c30b4615833e 0x18460cf86108c2f 0x171a2e0c19f0b81)))))) (q (q (q (q (q (w 0x67c0e845c7833e 0x3d60cf80f483a3 0xae2460c19f1181 0x67c4df42b9833e) (w 0x67e0cf87f2937f 0x20e23f9c3b31181 0x1b9a56dc6f10826 0x2b6e56d84110846)) (q (w 0x2b7606180cd1009 0x182e2a2860b0341 0x1852306c60d0ccd 0x26c0aa46678a8a) (w 0x9ac3be40998132 0x1ee4135877e95bf 0x2b8e05d88ac95c3 0x2b96135827f0db5))) (q (q (w 0x219a468c8d10f19 0x1762573c8170782 0x153a2ecc0570b7a 0x3c3454ae98782) (w 0x1a2e42180130012 0xd7a575c5cb06dd 0xc3a576c3b30682 0x159c36d4aef832a)) (q (w 0x522579c6f115e3 0x28120adc14702b6 0x2b34520438f871e 0x2b361c4836a940b) (w 0xcb454289b5004a 0x2ec059870695eb 0x7c40f7814895ef 0x8f4010853883e3)))) (q (q (q (w 0x75c16a45398476 0xaac53a41d783a6 0xff4012836a95f3 0x69c2b04afb8662) (w 0x1f0e2b587c295fb 0x158257fc56310c1 0x8bc285850d07ba 0x33406183188a17)) (q (w 0x1e22580c18f024a 0x159443041cd839a 0x214c13587c29607 0xa8415486168f87) (w 0x2c1e15888c0960b 0x1a32584c181060d 0x14dc460468d8c2e 0x129450986708a6f))) (q (q (w 0x19c43d94b0b8646 0x25b64b68308961b 0x1f0e3c484e90f85 0x2542022c04506a9) (w 0x14344b443558176 0xa7c11e49698a12 0x2c460728116961f 0x12f2589c9d506c5)) (q (w 0x2bfa512c4c1144a 0x13943c44aff8f86 0x217642e8aff10a6 0xf8411a80ff130d) (w 0x159424e8834930f 0x2184505816f0e62 0x111c3fa4b158f86 0x172a58bc4a70956))))) (q (q (q (q (w 0x161258cc0e701e2 0x1f0c5814b1b854e 0x2c0c24488349607 0x86418148359086) (w 0x214a581c2b11087 0xf0440984eb15fe 0x29043ee81810956 0x14242b886a31152)) (q (w 0x218441a885d0f12 0x219416d86ed0f86 0x25a62d5896890a7 0x129c1828443157d) (w 0x20d4283850d0302 0x18e442988650dda 0x141e35188a90d4a 0x141c3ee896910c9))) (q (q (w 0x2aa43e188610ae2 0x2182283c7c310c2 0x24ba429c7c31362 0x103c03681950c56) (w 0xf1c38788130d92 0x12ac51e83b10782 0x1cc43d386c982de 0x214c24e83dd0a16)) (q (w 0x2c542d188250b76 0x764284850d05b6 0x1e242a381cd06f2 0x22a4283857f0946) (w 0x20d437685710d46 0x142642e87c310c2 0x1cc2286c1811559 0x14343ee849d0d92)))) (q (q (q (w 0x20941ee850b0f4e 0x7642848853162a 0x141c3c481cd06f2 0x1a8c45486a50c72) (w 0x218441a86ed0ae2 0x2184554885d0f86 0x113425641cd8f86 0x6842e3860883b3)) (q (w 0x16e42398a768343 0x141e06c898486f3 0x2aa40e682690f11 0x15c20e6c7c310c2) (w 0xee446045098e96 0x110c25643b982e2 0x171e3118af88a17 0x221a02bc5df00ad))) (q (q (w 0x152c42d45df9632 0x1b2616287c88c13 0x1bb615481af0485 0x152a387c2a50b09) (w 0x12a398c39f0746 0xb94308404b80f6 0x1b243c8474b85be 0xbae0e682ea8d93)) (q (w 0x24320eec1cd03b9 0x73432d4789839a 0xaee0e682ba8cb7 0x26da3d3c1cd11b9) (w 0x73416047c3839a 0x260e680088583 0x4a007c1cd001d 0x7344fe4013839a))))))) (q (q (q (q (q (q (w 0x204e0e689fa8fbb 0x2ad2412c1cd13cd 0x7345594835839a 0x7360e68a0490a7) (w 0x185242ec0090d31 0x7c425b486185c2 0x52444b85950732 0xdaa432c2d10aea)) (q (w 0x3c42e489780da 0x4c18e485d8026 0x2ec36d48dd8012 0xab42c4490d8f22) (w 0xa841548614925f 0x261615986fa92d3 0x26c637780bb0f51 0x24cc36780bd0db1))) (q (q (w 0x232e46586fa9267 0x57c3c482210119 0x57e03881430292 0x7724dbc2e51181) (w 0x1282178c2f505e2 0x5217ac975075a 0x279e0048013001e 0x1b3c06380d70cf1)) (q (w 0x27f611a869893f7 0x1a4446ec00f11b9 0x29de275866c940b 0x2aa605680b90b95) (w 0xd7a53bca770c89 0x3fc40243818702 0x15a43d14ab3820a 0xbde17b8834956b)))) (q (q (q (w 0xb1a2a7c9430a9d 0x2b2a163c32300a6 0x9743d54abf8b6a 0x3ca565c56504d6) (w 0x229a079c3f112c6 0x2af2453c9310782 0x2bfe565896387fe 0x229e228817b114d)) (q (w 0x22d234bc6390d2d 0x24c225bc629096e 0x5dc07948a19142 0x15b43df40f3816a) (w 0xcc2a24b158ad2 0x1a5e34b8306963b 0xfc257fc27515fd 0xb341254b1f803e))) (q (q (w 0x2c8e10b83069643 0x2c9624b849f0d59 0x2482323c6470235 0x1f1a565cacb15fe) (w 0x13c08c4aff8ada 0x3b40b6897e964f 0x2baa594c4910e6a 0x9ac36d4aeb868a)) (q (w 0x9ac3e44b2b8ada 0x98c55e4b2d8ada 0x245a598c3ff165f 0x244e489845102f2) (w 0x15b413d826b0f5d 0x159413486f0922f 0x170c3a5496392c6 0x14c10d896c9667))))) (q (q (q (q (w 0x124439a496d82fa 0x211a59bc0ed166b 0x2ec43582ad1652 0x2b2c2b287e112c6) (w 0x2b2c3f0896311c6 0x2ca6598856510d6 0x2ca2598c4850d59 0x9fc5954b3984d6)) (q (w 0x5b408b4b2b9652 0x2a861918aa09677 0x1884076816d13a5 0xab42b6823d0e36) (w 0x2cac59c891b0176 0x25fa4e9cacb0922 0x274c5964b2b81da 0x9fc59449d39652))) (q (q (w 0x9fc37948fb91f6 0x23ec47188d4967b 0x246c59c89d31596 0x2ce42df48d59672) (w 0x16fe594827b11aa 0x15942df85a9108d 0x25341a28a2291ab 0x86c18348fb95da)) (q (w 0x1754181491b8306 0x60c44e891a8607 0x15fc2d745d5878e 0xfbc19485de929b) (w 0x85c2a8432987e2 0x288e10c830893a7 0x19c44f685df094d 0xca4330889f0c46)))) (q (q (q (w 0x219a194c1810176 0x177e2b285bf0b4e 0xc8c330c4eb102d 0x2a7c2f5889f07e2) (w 0x274c30a4aed822e 0xfc42a282a10976 0x1bb44f6823d1276 0x19d4311889f0d26)) (q (w 0xedc255867b0ce2 0x39c0c080bb0652 0x177c576832981e2 0x2ec2b288030302) (w 0x25344b188d51596 0x2a7a25dc5650b7e 0x1f822efc84f09be 0x12ec2ef48d584c6))) (q (q (w 0x11bc35644bb8aca 0x10ac348445f88be 0x2182237c847102e 0xbec4ba486185ba) (w 0x1e2445b42fb8a82 0x1244423493b88e6 0x22da4e9c565129b 0x17ac467823d053e)) (q (w 0x1cd4076816d022e 0x2ec2df847313a6 0x15944238acb12c6 0x3b44be8164953f) (w 0x1c4415589d30e6a 0x258c05d8565153e 0x60457641659596 0x1494194886693a7)))))) (q (q (q (q (q (w 0x2c9423d89d3110a 0x2ec25d88030b7e 0x15940b28acb12c6 0xca448987108653) (w 0x258c2b281651596 0x1cd40768aec8653 0x2ec0b281810652 0x177c2b28acb12c6)) (q (w 0x159446a81658aca 0xd8a194c3ff157a 0x3b459d44bb8786 0x9ac27487be8b7f) (w 0x164a194c3290ad2 0x250c25545df8f12 0x15b419448d58a96 0x16462c882ea8653))) (q (q (w 0x168a489c2cb1125 0x1dca1d6c575075a 0x250e48b856d04ce 0x1dd2014c029129d) (w 0x290248bc9171286 0x2cbc3c649438a82 0x250a4a7c91707fe 0x1f0e3e182c905d6)) (q (w 0x4c004800f0c89 0x253e2b2894e9287 0x245c4a785650fc1 0xb4c29e8852922f) (w 0x293c3c6494f8f12 0x214c2a0878892c7 0x293e2a0885293a7 0x25d24e9c2d313a5)))) (q (q (q (w 0x1a7c35e4237846e 0x139c3a9469f8b1e 0x81c1164a9f8ef6 0x163a576c097011e) (w 0x1e22594c52708f6 0x110c38b859305f6 0x15d439d84a514a2 0xf0419188fa965f)) (q (w 0x19cc47f8671113e 0x2ce626d878291f7 0x1ddc3c38b2f11f6 0x245c1e089950df6) (w 0x1af247dc78b0ea6 0xf9c57e4b2f8716 0x2b3c26284850026 0x163c214826d0326))) (q (q (w 0x2ca455f82c308e6 0xeb411b43e78aea 0xa3e14782d4846f 0x74c2a0885312e5) (w 0x1e0a262c73b1276 0x1bec15584db1542 0x1d4c3c08917098a 0x2cbc2c74aa191f6)) (q (w 0x11cc1f3869e95fb 0x1b5c37d84290326 0x15d455080bb017a 0xffc1f488fb0f02) (w 0xf9e10b89688327 0x2a7c3b885a50325 0x14d429b419392c6 0x60c44e83088853))))) (q (q (q (q (w 0x23ee06689548a6f 0x10a24a7c5a7129d 0x1c0af44298a0a 0x9840c9415f830e) (w 0x229e45386fa8327 0xca20c9c19312e5 0x64c2b6826b0f82 0x5f4029811c8327)) (q (w 0x62c2478a048653 0xaac55f86fa8317 0x217c0b2448f853e 0x9620b2c193122e) (w 0x64c3c645598ab2 0x245e0bb81168327 0xd1a0b2c1650325 0x2b3c59841938d1a))) (q (q (w 0x1a34246845e8d1b 0x117e42385a908de 0x246a237c0b50df5 0x1a360c183c7131e) (w 0x27042bc81ed0345 0x1b5a0d1c9f90b2e 0x68c46341ed88de 0x2b220d1c2d108e6)) (q (w 0x11cc47a81490052 0xa60d185b705a2 0x185a0d1c56b10ad 0x231e10c846f842e) (w 0x59247ac48511b9 0x26ec08b41658aca 0x73c150853892ab 0x14e6270878c839f)))) (q (q (q (w 0x152c23a850f1109 0xeb424b853311ba 0x16fc38b82f90b46 0x19ec33a85f30d26) (w 0x12ac2ba81650efa 0x139c3bd83c10b4a 0x258e0c0878d0f16 0xc01289eb0d7d)) (q (w 0xdc43a28399045a 0x75c0f780df12da 0x131424786bd07c2 0x12445398215116e) (w 0x11ac3bd87030aea 0x1e2c273841f0b6a 0x5943c6877d0f02 0x14e43b8896305fe))) (q (q (w 0x8562bb86bc83df 0x7be3b981ef0dad 0x8b6231847511b9 0x7bc247c4db0f19) (w 0x13162a784aa83df 0x14e606483e11191 0xd3c082805b0095 0xbb41d6404b8392)) (q (w 0x41621e811680b7 0x24f43b9434f8956 0x1f0c44941ef83de 0x7be0f7878c8a9f) (w 0x10f62df843d1511 0x22122bbc9c30239 0x7722dfc5750d6a 0xf9c18346b5838a))))))))) (q (q (q (q (q (q (q (q (w 0x15940f743e7860a 0x149c19984ca83df 0x59413588289127 0x258e5498710916f) (w 0x25b623c826b0fc2 0x2c924b9c52d1649 0x15140d8884f1126 0x25cc0ee81f312d2)) (q (w 0x165411f823d0356 0x9642ac855d0466 0x1f843b5880310be 0x39c078873505f2) (w 0x6ae0e080e101da 0x1dac4b984011351 0x7ce12c82330aba 0x8fe27284eb15cd))) (q (q (w 0x16540f9873514a2 0x17a443981c10ab2 0x60408b85f30cf6 0x10dc3fa41f38fc2) (w 0x10f452881550c2e 0xbe44338735042e 0x2c2415482a109ca 0x200c42f82db13de)) (q (w 0x17c431b85e90bfa 0x60408b85f30cf6 0x205c036815e85f3 0x12ac1e383c10d9a) (w 0x2acc272886701b2 0x7460e882e882bf 0x17cc33d815f12c5 0x19820afc181022e)))) (q (q (q (w 0x57c39a8a510782 0xbe40f984e510ce 0x6ac08b85f30cf6 0x25b413587e10302) (w 0x57e58781ef116e 0x1f840c0823f0955 0x57c31088a904d6 0x9ac423415f83de)) (q (w 0x1eaa0afc1ef02be 0x57e0f7815f04d6 0x57c0d5c4e90f8d 0x9ac59b415f83de) (w 0x594474882883e7 0x8fc14f897e847f 0x1f840f98b3502da 0x57c0d5826b0f56))) (q (q (w 0x9ec3e3415f83de 0x57e0f7815f04c6 0x6ae23584730e0d 0x16a449d85bf149d) (w 0xabc30a41f388d6 0xe1c19e423f8546 0xbe600f84c085d3 0x1bc20afc56502bd)) (q (w 0x7bc0af856515ca 0x32434c415f8ada 0x1006064880483df 0xaa412181e10611) (w 0x10de235854e8487 0x259221ec4790bbd 0x1b0c44144c1883a 0x156623c88c907fa))))) (q (q (q (q (w 0xc5a2efc0b30df5 0xccc1be800f0026 0xc6c1fd46618672 0x3c00488130026) (w 0x60428446c386fa 0xd8c1908aea90e7 0xd142eb432186ca 0x13744d545d7809e)) (q (w 0x2abc567842f09c6 0x5140a4843f0732 0xb2c0d5819906f2 0xf0451f41998e0e) (w 0x15943d543798ae2 0x3c607885d6887f 0x16d420f84db0e05 0x220e0be8a908baf))) (q (q (w 0x2cd22ebc4e10bad 0x159438848938aca 0x441cc8880916f 0x29cc0f984850d7a) (w 0x11e4449814b0aea 0x137c2ac84b109be 0x52c39d81f28297 0x15641ef86608297)) (q (w 0x1e9c1d688c907fa 0x52c3ac84310b7e 0x52e23c835907fe 0x2a621ccc2190e95) (w 0x16a456044b18f12 0x2cc05388b70296 0xb6c284414b82be 0x150438d85a302da)))) (q (q (q (w 0x24ec24885a9053e 0x1bfc3dd85751502 0x2cc0a587430f8e 0x1d1c0f9414b82be) (w 0x52c3d787d50e02 0x1c2a0a5c15f0166 0x10de53086f9086e 0x1be655581c1050d)) (q (w 0x57c05984370295 0xf54557414b8ada 0x65c56784b3090a 0x1f4456b80530d8e) (w 0x1a940cc87250be6 0x15c42d481ab0922 0x20a4383881d085e 0x5941ff83590296))) (q (q (w 0x52e0af80b3014e 0x11ac20e84c10e05 0x66638587050b52 0x11e420e84c10ab1) (w 0x1ed43a781f28357 0x57c05385a90356 0x15d417d843c8357 0x16fc527843c885f)) (q (w 0x2b0221bc57508f2 0x2cc0a581990356 0x52e2b6815f014e 0x52c0ccc5651051) (w 0x12144f3414b82ca 0x1c2c539848d0a4a 0x1b0c1be86a88357 0x148c2928485001e)))))) (q (q (q (q (q (w 0x11e45608a73091a 0x57c05980a70356 0x253c469414b8296 0x5940a581988357) (w 0x10f605988b68297 0xff4559802b02b9 0x12c425e402b8df2 0x137c26b884f0a82)) (q (w 0xcfc2d9878d0382 0x3b452886630ce2 0xf040c0802b0e6a 0x15943b588670fc2) (w 0x156c2af8a610aea 0x10c41fe831f1192 0x29c25183ff06b2 0x57c0a5843d08f2))) (q (q (w 0x1e32015c3ff157a 0xac0a5c81709d6 0xae0b281990aca 0x1c442d3843715fd) (w 0x57c05985650ed6 0xae0b281990056 0x9ac2ef873b086d 0x15b437f415d8b4a)) (q (w 0x1cea218c0b30333 0x10c4217843d89d2 0x1282218c15d0b4a 0xa02250c37106ea) (w 0x138435e44b189d2 0x66423c84a109b6 0x15d42d2815d0862 0x2cc05383ff0bae)))) (q (q (q (w 0xaa0aec02b02be 0x249c0ae816515be 0x1eca015c16502ba 0x21720aec571145a) (w 0x125c24f819988ea 0x169c29d8a1b106a 0x10fa218c5750e7e 0x14cc46a443f8056)) (q (w 0x224441a850f12ea 0xf042ba873f0afe 0x66623181988943 0x1ea437e81790942) (w 0x127c21882fb085e 0x139c3cc856f0e7e 0x26243c842fb8b4a 0x1e4c14f8a9b085f))) (q (q (w 0x15d439f854f0b26 0xe12218c6390b4a 0xc84327835b0a26 0x5543d081370252) (w 0x2c416d84db0b86 0x118c37e82f50152 0x23fc218844308f2 0x19ec33886730bfe)) (q (w 0x198c25583450682 0x1e543d283ff0782 0x3b42d284e70f32 0x1e7c17d871902de) (w 0x5943cd843f0bae 0x4a6015815f014e 0x10fc09484e10f51 0x179406041298056))))) (q (q (q (q (w 0x2302060c6df0b7a 0x1594378413788aa 0x4a609488f70252 0x23320afc21b0d7d) (w 0x1ec04742fb849a 0xc6c18b8a6280f7 0x3c004801306fa 0x12cc567853107a6)) (q (w 0x16dc210846b117a 0xd6e19e8a62868b 0x205a1c2c23504b1 0x732210c6cd00a6) (w 0x19a20e6c2c905d6 0x75417e42c98ada 0xa3c25b42fd83a6 0xc6c06f83fa8863))) (q (q (w 0xdf40098009001e 0x69a21fc5270cc2 0x11562b083fb0142 0x163c4da89e307e9) (w 0x2cc4be8a6c8943 0x9843b944c18556 0x4c06f45138ada 0xd160cd83448a47)) (q (w 0xf4c36180090a45 0xf642598acf0a62 0xd1423582cb061a 0x11ac4da835a868b) (w 0x27e04f80de86b7 0x9b4218849f05f9 0x1a7a1e9c3ad04ee 0x1c0c23581210aea)))) (q (q (q (w 0x155c1ad43d9883e 0xd1453285930a4a 0xc34259434588d6 0x14c62c98afd0a47) (w 0xfd43a28523071d 0xd14298855706b6 0x155c531434588d6 0x374532859313c6)) (q (w 0x298a1adc46b048e 0x11ac330843f1546 0x3c1be831a887f 0x14e428385571652) (w 0x11ac330843f14c6 0xc1410c8860887f 0x183422d45078612 0xf441e588dc8a47))) (q (q (w 0x140c28286088797 0xd7c00f81bc8a63 0x2ac2e541bd86c6 0x6c417c4363816e) (w 0x7c26141b192f2 0xaac0b3401d803a 0xbe606e867882cf 0xb52261c05113e5)) (q (w 0xce426541db83b6 0x84c4cf42d58372 0x14ee13e87748a73 0x15d42d185330989) (w 0x144e2898128898b 0x15063a984e1146d 0x144e3a98513146d 0x155e0bd81830d71))))))) (q (q (q (q (q (q (w 0x1e2c1e0815f0989 0xbd403d85570ef6 0x484091831b0862 0xdd406280d301a2) (w 0x2bf437084a1115e 0xffc44285bf0d7a 0x108c13b854105fe 0x1ee3c08575146e)) (q (w 0xbfc23c83d30459 0x1ec06881da8243 0x4842df85930dc2 0x9dc2a082ff0aea) (w 0x16942898a370846 0x9c43ba407b946e 0x1d4c51b807b0252 0x1ee03d8a370a76))) (q (q (w 0x13841ad83d90251 0x1d4c2da841f0bae 0x1ee2b2878d00f6 0x1e1a090c3231425) (w 0x2042091c85109ca 0x14c43c383c109d6 0x1a84349812310b6 0x2102091c8510ae2)) (q (w 0x48e41981230912 0x1f040edc26b0f0d 0x217a091c12310be 0x48c3e081db0ac6) (w 0x1e944bd87da8247 0xbd605d811683b7 0x12aa1adc2e30ea9 0x115c54541838306)))) (q (q (q (w 0xf662b1883087a7 0x1dfa262c5650fa5 0x14c655c851384c6 0x254229dc5670f6d) (w 0x12412c454191ae 0x1e6c0b2879c8093 0x144e24485128aaf 0x99c2acc2630f19)) (q (w 0xd5a289c5130aca 0xc8c25e44cf899e 0x16de0b2877e8b53 0x12d426b81a50d69) (w 0x175e4ac877a834b 0x2aba2dbc5b70ef9 0x29322efc9e902ca 0x1796289877304fa))) (q (q (w 0x1792304c1a30f8d 0xc08645e584f2 0x47400f83f28c1b 0x227c33d85f30172) (w 0x40c18b401f8ce2 0xadc44443f38216 0x46c00d81168d3f 0x21e44dc86108037)) (q (w 0x1ad62b187d88d53 0x20fa35cc5630f45 0x15d42ca46c38ac6 0x1b862af8a848d8f) (w 0x29237cc0db1189 0x2961f282350206 0xc72381c27b0639 0x276c00a470784fe))))) (q (q (q (q (w 0x110c22784570c9a 0x1d0e1e189048e4b 0x2172214c4290a95 0x1e723e0c4990926) (w 0x4438347db8aca 0xc72383c00d000e 0x13c418e484189d2 0x216e288892890a3)) (q (w 0x1c1e3b587070da9 0x3400380110639 0x224e2b386689113 0xe02457c6610679) (w 0x15240de43818706 0x5d428441bd8a22 0x15260ba83788707 0x4439d82691125))) (q (q (w 0xc7245bc00d000e 0x3f452448bd89d6 0x132a462c41307ba 0x12641be48d78a4e) (w 0xb8c456437d8926 0x1b5445b870691ef 0x1a5e34b8ae88dab 0x1b54383c18106f1)) (q (w 0x440038805116f 0x9ac18e4927801a 0x24ee2b586691253 0x3400380111251) (w 0x24c6221893092c7 0x195c1be89c90c51 0x18e421e866d0ad2 0x1c00884ab0cf6)))) (q (q (q (w 0x1b540c083c1001a 0xc721bec8b70ed6 0x34003801104ea 0x19ec31c850d0e7e) (w 0x1dbc45b876b0daa 0xf04255437d86fa 0x1b540c0837d087b 0xb8c24e871486fb)) (q (w 0x21043b047158cd2 0x249c00680070022 0x258c38a476f8ad2 0x44003876f0cae) (w 0xdf61be8927001a 0x1c00882630639 0x19a41be8747001a 0x1c5600680070022))) (q (q (w 0x1c523b7c44f1615 0x9ec39d47158ace 0x1c543b5837d0e8e 0x1c561e0876e86fb) (w 0x1d823a3c5651009 0xdf43a78563117a 0x340088007100a 0x1dbe22385828ec3)) (q (w 0x15c22c2c50f0b09 0x233c4f648b792aa 0x1d8427d873a917b 0x1d621bec37d0e9e) (w 0xb223a7c37d0912 0x1d5c44482c984d6 0x3400380110e9e 0x3400880070e8e)))))) (q (q (q (q (q (w 0x86c0be83088e9f 0x1d8612e86688eaf 0x195a37cc46d0df1 0x44003874f0912) (w 0xdf61be8759001a 0x1a2c0ba849d0e41 0xdcc1bb837b0912 0xac4430465786fa)) (q (w 0x9ac086474f8a0e 0x9d40d347598816 0x14cc2d1826b052e 0x1ecc33a86930a96) (w 0x158428785930886 0xde435688b50b4a 0x15d432b831b0352 0xddc244868b0782))) (q (q (w 0x22261be837b06e6 0x22d613f83791009 0xa7c45a88890cf1 0x1a2c32b831d060a) (w 0xdec1b983770912 0x2b441b5488986fa 0x159c3b08698916b 0x15c435285f305ea)) (q (w 0xa8412e86988ec3 0x111407588c10cd2 0x12ac2538721076e 0x106433c8761093a) (w 0x1a8c45483bf116a 0x1b427d88050ae2 0xc4431688891286 0x1a9c1828319062e)))) (q (q (q (w 0xc7410b82191236 0x12243458657060e 0xdf41bd837306ee 0x18b61bc86448623) (w 0xc5c1fa8761881e 0x225a444c37d0636 0x12b44a183b1081e 0xc5c44484430f66)) (q (w 0x1a8c45486570632 0xddc244868b0ae2 0x22261be837b06e6 0xa5400a82ab0d31) (w 0x12743ac4015952e 0x19e444486ad0822 0xc5c188864d002a 0x1a9c182831b0632))) (q (q (w 0x1a2c32b831d1236 0xdec1b983770912 0x10f4322401586fa 0x12243458657082e) (w 0xdf41bd837306ee 0x12da188c6371152 0x754148866d09b6 0x19a413b81a70ad6)) (q (w 0x102c24e8253021a 0x6a42a385610622 0x15d41be831b0632 0x15c440241a9802a) (w 0x18cc34e81a90623 0x1d842054015802a 0x6a61be831b0632 0x3f420584190c59))))) (q (q (q (q (w 0x10f61be831b0632 0x1432316c25d0639 0x1a2c00a865311ce 0xdec1b983770912) (w 0x18b434c469d86fa 0x195c21e86790d3a 0xdcc1bb84890d16 0x10f6449837d06f6)) (q (w 0x1d542c3844f0181 0x22b401c80210132 0x434127823b021e 0x21dc46786250cd2) (w 0x18bc2fe81590c62 0x38439082ad060a 0x63c09381448133 0x279c23e8155019e))) (q (q (w 0xa7c15982950bfe 0x2454390810d0cf6 0x102c24e80e1094e 0x306329868b0e4a) (w 0x19c409088510c7d 0x1044322864d123e 0xdcc1bb8657082e 0xdf418b872506f6)) (q (w 0x98406041278ca6 0x1c9434686a7024e 0x195c18d8319062e 0x5432984890d16) (w 0xdec1bb843d0d5a 0x262060c37d06e6 0x193204cc40b093a 0x106c208867911c6)))) (q (q (q (w 0x27bc569864c824f 0x3f42538679089e 0x49c205809901c2 0xab418286371152) (w 0xc6418b80c10d32 0x122434586570636 0x10f435680150ca6 0xdf41b9837b06ee)) (q (w 0x26605d88b6802b 0xde42b18a770639 0xddc244868b0cae 0x3061be837b06e6) (w 0x19a406089290d59 0xddc24e872105c6 0x541be837b06e6 0x2b405c8544802b))) (q (q (w 0x49e20883f88183 0x19420a2c44f0949 0xdec1bb80150e06 0xc7214ac37d06e6) (w 0xddc00a865104f2 0x105e1be837b06e6 0x22a408d804d1169 0x1a9435180e10be6)) (q (w 0xc5c2b881a9081e 0x5bc1bc89430632 0x105c33c849d0e42 0x12243458295100a) (w 0xdf41b9837706f6 0xa5614a83108353 0x194c221891313cd 0x22a450584a712ce)))))))) (q (q (q (q (q (q (q (w 0x6a432682950d46 0x1c8420b867902de 0x1944244849d0d16 0xdcc1bd8377002a) (w 0xb244f441a986fa 0xdec1b983770352 0x4a214ac31d06fa 0x70428042c984fe)) (q (w 0xa543a3431189ae 0xddc1b981a913d2 0x4a14ac37d06f6 0x12d41a885610882) (w 0x9140dd84ca86ef 0x17341f082988377 0xa6605d897e848b 0x12b21bdc0bb1655))) (q (q (w 0x23220bc3bb08a6 0x198a046c097074e 0x2b1c34143a78766 0x24ba21ec511097e) (w 0x49a23ec5110d66 0x174c340412787ba 0x13c01d811a894b 0x11dc23280088077)) (q (w 0x174e1f089568a03 0x50e0a182930291 0xd12149c169094d 0x32c1fb43458b72) (w 0x171c33d462d87c2 0x20941a480088b8f 0xe941c4885c8693 0x13c43b843a58872)))) (q (q (q (w 0x191606681248c7f 0xc0a326cacb0ee1 0x3dc34c430385c6 0x1bc3b8465181f6) (w 0xb24273807a80df 0x1eb425c85690f46 0x1e8426d8ab48593 0x126442e42c98592)) (q (w 0x18a42c9865388c6 0x127454b82fd051e 0x1eb42d2857504da 0xea408081a68caf) (w 0x10c442e829705fa 0x11e423a84630ac2 0x13dc27484a106ae 0x16942ba828109f6))) (q (q (w 0x18fc1ee84110f5a 0x133c20541018cae 0x94612882550ac2 0xc2c2df86290ca5) (w 0x1cfc128810105d6 0x10443d685a50aea 0x1282080c63f07ba 0x124c42e8a9508ea)) (q (w 0xf7431f8101075a 0x1eb42d285750822 0x404164879c8203 0x946244879e8203) (w 0x1eb408084890aad 0x110c3b48b0c852f 0x16942ba88350f12 0xa7c44e83048593))))) (q (q (q (q (w 0x1bf416481d3096e 0x13dc3d483c10ebe 0x17143cc82db0e7e 0x60427d863f0f36) (w 0x1b6414b879f0f26 0x1dc43d6810104fe 0x3ac21741d3927e 0x18fc3d083230fde)) (q (w 0x12243cf849d0e32 0x4043cd87ad0aae 0x13d42738236852f 0xa5c36c42c98b4a) (w 0x1f0431487890dfa 0x74c16487990e7e 0x22643d681010aae 0x12942d442978ade))) (q (q (w 0x13ec3b842c98782 0x224428782c90f32 0x14f40eb87a908f6 0x24fc3c98175052e) (w 0x1f0438c879f0c52 0x74c4ba849d0912 0x1e6c2ab863f0f42 0x1eb42b785a50202)) (q (w 0xf0c4ad83288203 0xa5e00180de83a7 0xbae08581030d31 0x5ae1e2816b0c8d) (w 0x299a17ec8a1094d 0x24fc3d5430b86a6 0x484338891e885f 0x286050857a8243)))) (q (q (q (w 0x170a218c5670f21 0x12b2250c051009e 0x21dc4ce44a59452 0x133e1358920896f) (w 0xeb62d585910759 0x1dc22abc05f06d5 0x189c515459189d6 0x1eac2c886b88c7f)) (q (w 0x2bba2c8c57f0202 0x12243ed46538456 0x195e2bf81010f56 0x2212334c2e30705) (w 0x1f6c3e085a70a4a 0x19e62bf81010f56 0x11ec37e816905f9 0x1e6424e87c10e32))) (q (q (w 0x1eac22187db0b22 0x6643cd857f0202 0x1e8432b879f0cf2 0x159c131879085fb) (w 0x103c46c4657885e 0xe941fa467987ba 0x1043e0832d06d6 0x1e64207834d0cf2)) (q (w 0x34c01343a587ba 0x19440338770804f 0x1be03787988ca3 0x1e4c0ba875d1245) (w 0x21743d6826508ee 0x26b41a884390332 0x104c2218431118a 0xd820ccc06f06b2)))))) (q (q (q (q (q (w 0xc7c205833f14f2 0x1a64062819907fa 0x1bc026841307ba 0xf74021840a8333) (w 0x2412340c4130cf3 0xf0c0b9840b067e 0x1a040cc80630d82 0x13420983dd00de)) (q (w 0x18e1ff889b04a2 0x2a1421c8367115d 0x1a640628a01024e 0x9c20583a90086) (w 0x104c1ee80630f56 0x159c44c40278ca2 0x1ea2021c0fd0f22 0x115c1e087ad05fa))) (q (q (w 0x1bf40b484a70956 0x1e6453586c11602 0x158c3d1834b06a6 0x226c013873f0972) (w 0x1e7c1d4840b07fe 0x10c1ee84130912 0xa4a013c6a31152 0xfe41fa88b90886)) (q (w 0x22a401387a10cc2 0xfa41ff889b0d46 0x124c244879f0752 0x15c402183dd0826) (w 0x3640f740279132 0x2e00582968087 0x2712031c17f1521 0x195c3b8406f8672)))) (q (q (q (w 0xcb402183fc824f 0x10e3cc83a5081e 0x7fc0ccc3a11181 0x19ec3a88a2b0956) (w 0x17a42f985fd0c4a 0x27bc53682b1054a 0x4045008447014e 0x1e943ca85670f56)) (q (w 0x6043e0837f0886 0x1b6407584890f3e 0x1c643c882e3004e 0x7be0938793093a) (w 0x164437e84570f59 0x1f0422187990086 0x7ba021c4890f3e 0x13943b841ef9312))) (q (q (w 0xc241728b068527 0xa5e0c089cd1612 0x10c1bc82930f51 0x1e4c244879f0302) (w 0x1b6409381ef0f56 0x7bc3d586b9004e 0x10e2d38a18804f 0xfda093c4a10c9d)) (q (w 0xfcc4e841ef95b6 0x227c4a842938662 0xbf659e878e8563 0xea420583691475) (w 0x4662eb81188663 0xce637380b30e11 0x1ce19a80730735 0xd2e07180e91665))))) (q (q (q (q (w 0xd9e07180e90b85 0xda617282df0b81 0x19521cdc20d04b1 0xdf43b34295852a) (w 0xe8629587a686fb 0x1e2a052c2490149 0x2442124c4d909be 0xcdc46b43a587c6)) (q (w 0x212a1fcc1b90012 0xe941fc81a907ca 0xd441a9822f096a 0x2c4c2b845918492) (w 0x1dec1e286d712b2 0x35c01845d78f1a 0x13742eb86be8063 0x175e19f84df09b6))) (q (q (w 0x9643d381b71641 0xdf41178103018e 0x22c108465189b2 0x1e9c4ef88810112) (w 0x132c166865b072a 0xcdc06b80310496 0x1d432883190372 0xdf411784b50bae)) (q (w 0xd4c26a84d109b2 0x242c379403186ea 0x58c2b888b70d36 0xacc4fd40898a1e) (w 0x22408b86f30dba 0x1b5a044c0a702c6 0x17cc0448aed0232 0x943c685710d4a)))) (q (q (q (w 0x14ac1c5824b014e 0xcdc26581bb0e72 0x102418c85610372 0x96412d80e10206) (w 0x136c26e822f096a 0x135426c837d09be 0x9242c8803106a6 0x13641be83a0804b)) (q (w 0xcdc2654031804a 0x167c2b040898372 0xc404481a907ca 0x9241a9822f096a) (w 0xf8c2bd4025804a 0xd4411784b50012 0x2942654031804a 0x6a419d83e506ee))) (q (q (w 0x137411784b50062 0xc6012824906a6 0x1e3c37d84590b05 0x1e342b8869b10ee) (w 0x222045c0c70113 0x92c045831901ae 0xc428784c70a5e 0x137c26d822f004a)) (q (w 0x16441a984d906fa 0x9626f825f0efa 0x137c51a84df091d 0xc62012c0250063) (w 0xbc412c804701fe 0x22611781b9036e 0xb5421d83950011 0x224098408b80de))))))) (q (q (q (q (q (q (w 0xe841fd84cb08ee 0x9641bb84410666 0xc6408185cd048a 0xf7450a85610116) (w 0x94018835306a2 0xdf411784b509aa 0x1274098402589b2 0xf7419983fb08ee)) (q (w 0x126400940318882 0x173412284410062 0x8bc1ee85610206 0x6a432a4031896a) (w 0x162c1ca852e8113 0x1bc0dc82d50496 0x7242ce84d68117 0x22e06e808a814b))) (q (q (w 0x22c04480cb0061 0x12d41ee8561014a 0xc601284d9045e 0x7740d281c50735) (w 0x9426c837d045e 0x22e26f87748113 0x1e3401884df1469 0x2ada018c4df09b6)) (q (w 0x122421940a5836e 0xb3404440dd935a 0x97c06e40ff857e 0xc401284db09ba) (w 0x168c24485ba81bb 0x1e9c2be825909a6 0xdf426d822f0112 0x269a08cc25b09b2)))) (q (q (q (w 0x137c07f86fb03da 0x92c0db811881ff 0x97c3c7822f01fe 0x3fe2b284df0efe) (w 0x128418483990609 0x92c08d85e7053e 0xa5438b81b902da 0x3fc070810b0212)) (q (w 0x227c06e825f0dae 0x1a9434d86390be6 0x1ddc3bd877f0ae2 0x8bc12685650246) (w 0x137c12484d909ba 0x37626f80310efa 0x14fc46e895f0149 0x72426b84930232))) (q (q (w 0x227c4d386fb14aa 0x15942b8877f0d36 0x9425a877d0f1e 0x37405384df0062) (w 0x5b4084871681ff 0x1b5c2b288b70efe 0x29c12f80ff01c2 0x22a06ec4df01ba)) (q (w 0x35c14a408b84b6 0x37404540c7818e 0x22e26f84db0f1a 0x132c294829d03b9) (w 0x31c0168255025e 0x135c2a182c10496 0xa540dc83f904ae 0x12d41d2810b0212))))) (q (q (q (q (w 0x9426c837d045e 0xc426f85b70116 0x40c2db402d8116 0x22c01884df005a) (w 0xb3c1c780a4805b 0x12bc24380890026 0x26b42b084330af2 0x97c2db83a507ca)) (q (w 0x137c0128031005a 0x8bc04584dd09b6 0x168412c4089896a 0xfe414a81c909ae) (w 0xb42db83a50932 0x136426f80250062 0x22425a822f0116 0x20a40b28838804b))) (q (q (w 0xfd423b800a805b 0xbe2018c55f0dc2 0x111c3f940898196 0x22e56c84a70956) (w 0x13c30280c112a1 0x16e2d5805a814b 0x23ea044c0d50111 0x107445940c7831e)) (q (w 0x35e215845e8197 0x62a06ec341074d 0x5fc0e940ff884e 0x466029816a8213) (w 0x237a097c6850d51 0x32445d41318176 0x23c103808082c7 0x7c40a14081812e)))) (q (q (q (w 0x140c0ed408f8e72 0x5ae00482948287 0x47408d80ef1551 0x6961dd81d88317) (w 0x13c2e58aa91621 0x2a720d4c18b00a2 0x1e2453d41b78192 0x6ee13b81008373)) (q (w 0x71605d854110e1 0x1e3c2448b2d1075 0x1a603486448393 0x1e3a0e9c56510d5) (w 0x21620e9c1d3165a 0x11e44ed41d98ac6 0x7c65548a1c83b7 0x1e6a103c04d0fcd))) (q (q (w 0x272a108c44f004e 0xcd41fe422f8682 0x1934244879c848b 0x4bc3a78b2284ab) (w 0x2b402784a10a8a 0x17cc43b8a6d0236 0x247c33d86710c72 0x1e7c1088100815b)) (q (w 0x26c333421184aa 0x29b400d803b03fe 0x27343a881551606 0x1c6417180eb1456) (w 0x17fc27b849d0f52 0x19ec31c86270be6 0x9fc36c8181094e 0x1e4c08087950f4a)))))) (q (q (q (q (q (w 0x1e64108856f085e 0x1e4412a879f09f6 0x1e72080c77104d6 0x4063b88101099e) (w 0x5560bd82b307a5 0x184410b82e11611 0x146400f80ad033e 0x21dc4dc867b0c72)) (q (w 0x7e0c0891f0ce2 0x2b61d983431291 0x8462b889bb1105 0x94212ac7b30f3d) (w 0x53c0e8425195d2 0xc1c101828903d2 0x2a9c3ab8087010a 0x844029821b02fa))) (q (q (w 0x1a942f18639078a 0x14e2b886a10d26 0xd1c28a83b50aa1 0xc1c344874b05ca) (w 0x127438c816d06ce 0x18e426687950f4a 0x15c435086930d4a 0x1e4c12688cd0db2)) (q (w 0x1e6408087ab04c6 0x1a84349825109d6 0x1e6408087ab0ae2 0x110c363408589d6) (w 0x1a6c53d879b121e 0x1e6408087ab0ae2 0x12fa043c57509d6 0x8fc37e80870a1e)))) (q (q (q (w 0x14240d987ad053e 0x18443a58601139a 0x38c1b385bd0a8a 0x18e43ca816d01d2) (w 0x15c434d85b30d4a 0x1eac12688cd0db2 0x85c10c87a50202 0x1e4c3d08017010a)) (q (w 0x127438c87a904c6 0x9c2448254810b 0x21e0528a24804f 0x46c013879b0b8a) (w 0x1e5424e871902da 0x16cc44f86a50be6 0x15c435188a90d36 0x98c3c984eb0f32))) (q (q (w 0x1eac12688cd0db2 0x1e843d480170202 0xe7c1954085810a 0x2aa41b083650c82) (w 0x46a052c0e90226 0xffc32480a5010e 0x17144a880b9099a 0x17cc34d889f0b66)) (q (w 0x9c3cd87950d4a 0x1e842b886a31152 0x1eac3d484eb0f32 0x98c3c9816d0202) (w 0x9e12688cd0db2 0x1c640e189fd1555 0x1b0404282eb004e 0x1eac3d287a900a6))))) (q (q (q (q (w 0x233436c81c10202 0x1e641318793049a 0x1d2a013c4e509d6 0x46c2f383070942) (w 0x137c013405382da 0x1dc408087ab0fb6 0x46c0748aa8804f 0xdbc32784a1023a)) (q (w 0x14840d28a1f0bce 0x1eac01386b8810b 0x26c0a940278202 0x5bc042408780f2) (w 0x26e0778b26810b 0x4043d580270861 0x1161d58044804f 0x1a44242848d0bbd))) (q (q (w 0xe2c24289e8814b 0x29cc20e84b3159e 0x9bc013410188d6 0x5f60388090829f) (w 0xa520d9c4990d0d 0x3ec50841c39422 0x80e13d878a83d3 0x9a108c1d31075)) (q (w 0x32414a423f84e2 0x2ec476425181b2 0x8462db821084ab 0x80a12bc16f0ff1) (w 0x9ec3bd420389ea 0x9ec101877a84b7 0x80c2b388668407 0x9be2b2883684bf)))) (q (q (q (w 0x2792144c4691175 0x158c42a429d8926 0x1f14131878a8583 0x40c14a425f84be) (w 0x15941ec41038216 0xb562b286e68217 0x203a144c41d0511 0xa8443842eb8ac6)) (q (w 0xbe620a878085e3 0x2c2218cc1c91091 0x604545433792de 0x190c3f3433b855a) (w 0x14419280b7117a 0xd0613a8026864b 0x12ac18f867d0ce1 0x24d21a3c3dd07ea))) (q (q (w 0x24dc1f843518be6 0xf542594365921a 0x41e0838a1086ef 0x9841c5c4e90ee5) (w 0xe2c13686d6871f 0x23ac4d2439589d2 0x1dd21cfc2ad0737 0x65c35f43a189d2)) (q (w 0x3b41c384b30232 0x139c38b88130ef6 0x107c2d68491091a 0x1dfc18f83df08da) (w 0x29c50083f707fa 0x1df420f846d073e 0xe2c49e87830cbe 0xe7e1ca84db09d2)))))))))) (q (q (q (q (w 0xe7c1d2c261004d 0xe6c3c1439f8716 0x136c37d82b70166 0x9c1cf839509d2) (w 0x12242db438f871e 0xe3c0e484e90737 0xe9e244877e873f 0x724273839f00f6)) (q (w 0x1e2c27484db071e 0x40c0e1438f89d2 0xe7e274878a8387 0x190a117c22f0641) (w 0x452190c2ad0f2e 0x8bc07380ab12fa 0xab41e081810642 0x45619d8447064a))) (q (q (w 0x2c6c2a8846f162d 0x17cc43b86930cf6 0x8be0c085eb0bde 0x44c25080dd0c9d) (w 0x22c458b41138156 0xab40c081171632 0x233c3764321864a 0x44c19085eb045e)) (q (w 0xcec0b08447022a 0xac3c782ad0a22 0x1dec3bf81810782 0x1ddc3c186d70eea) (w 0xe7c27484db0f0e 0x984013826704da 0x2372089c4e70716 0x164c23381158932)))) (q (q (q (w 0x16942ba89d30c52 0x44c1c584e906fa 0xe2c13383a0845f 0xc96273877a8643) (w 0x1bec22885c70f66 0x9c1cf84e90efa 0x9841ca822f0642 0x278c442422f8716)) (q (w 0x126411689b507ea 0x10441ee85a509ce 0x44c27484db045e 0x5560aa86fa845f) (w 0x70c14980c90ef6 0xdf450089b507ea 0xc92149c3dd0822 0x24bc35888a9123e))) (q (w 0x14443be82930886 0x1dd43c7818111c6 0xe7c27484db0f06 0xe540898261004e) (w 0x44e1c58267045e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(5,810733705035423879),(7,119860593524871),(9,119860593524883),(10,7932757550916841644097),(13,1261025489527685125),(14,1603340847749865477),(15,170159960956085299831520625130412318318617),(18,127008962437301),(19,1474612),(20,626466576951970530033482834068),(21,76473081297118850762317849),(22,1139547059529613432),(23,108313439436965),(24,534854479835226632475915780231),(29,10330505465492771381255),(33,139104395894989),(34,126457260597391),(36,7342659925882862485639),(37,8523301086194899755143),(41,3568500365629846283450435021127628558774247446),(43,15089760920264280948740),(45,139102114029751),(49,10330613570575056158737),(50,5030552625516973389041000359534712),(52,65289410570969868984828037),(55,8449599695888791535749),(57,71334740884036637108084869),(61,9335079439123485098071),(64,515045321926098099812703469702),(66,7140101458947501073167453675315225),(67,389327890784553192353805956583744954564614),(68,959366236432547864),(69,58488567378209362339718681320772436000),(70,7637744768020833730696),(71,5111761502976050173715964948095124),(74,62870636581021727692275848),(76,4464494900945243807766),(77,10330505474288394600455),(79,6641530511650326749316),(80,1017933926403055763),(82,633901772974213054394434920608),(86,31133418937801602228584480),(96,14942245541958624911366),(99,8117414155484079988869),(101,1013427028241260745),(107,76473708396327772757753880),(110,3579060206902842753046),(120,391853301903335431),(121,26297272829391227653955609),(122,212945636025492529259076435972),(127,633901772974222054443910946969),(128,633901772974204046644685832278),(129,1080982120351064196),(130,1589788262325731348),(131,8523368657784919023751),(132,29319845655362828647956497),(133,15436791929),(137,1121528264113528886),(138,119861197504680),(140,34154847935009854549311505),(144,309519165702428384635390599200),(145,7181353014),(147,2150158270771006149771421596925961),(148,1139537711398584407),(150,968373436358566035),(151,980563370873363775201135149088),(152,1878047778421514265),(155,17614238568165740544017971682778382365),(159,968391031363379333),(161,1711473423597674603),(162,1585335794821406800),(165,136354944974920),(167,12953395252),(170,415995005919047723621047410753),(173,8117414156583860076684),(174,36574175444402937182822425),(175,756683909819277361),(176,37783101264009320020279328),(177,66498890031623881197068435),(178,16979255381),(179,11806208975238309601309),(181,8855419053362740609158),(184,1441187618040832017),(190,62870636581019528467644549),(193,1585320400517603345),(197,1012719580079057849254460727304),(201,33551602663459632861003820),(204,2150158271677700482952799449350159),(207,14647012062339038109700),(208,32040297616812779986280454),(209,136354877866039),(210,12986944723789791436832),(211,837769598330101906),(212,1012719580079089380500709834777),(213,77380587593317786634698909),(216,107604728577275975467999237),(217,136353871921272),(218,1315106069726666756),(219,990910679572783251),(220,76473782525628771802038429),(221,136899466330164),(222,54504919637412299927791182603600052273),(225,594281042293027106009832898692),(226,3726625148993857298457),(228,138555177050236),(230,1139543209829441698),(231,762601289780547599211818008582),(232,32038858770779428822024222),(233,16912449623),(235,864795044384989340),(236,138553901154425),(237,9335020892328060952733),(238,102266259734690),(244,8523368657784918974599),(245,126458200121478),(246,756690509506453525),(247,66498779337617298539855896),(248,2069018730951779147328130038013958),(249,76473081499814375541981341),(252,10551758312384275669014),(257,136902150586440),(258,77380144857966262831538351),(259,12101681167631332745284),(263,131957436235919),(264,117661972627580),(266,77380587588826833874542796),(278,1139532216055480488),(280,307042076661112988414421516332),(283,9445872508401847091374),(287,16711688244),(289,96725429056282854917668884),(290,8117540287063461625989),(292,15504023664),(296,1080981019094589574),(298,4612122914324513988633),(299,29319845709400527020957716),(301,136902621012040),(303,131954348261448),(311,131955757621360),(322,614076294861681134167680811156),(324,1013427027905683604),(327,7084410015749225414812),(330,131951194325124),(331,3568289390562598732611920067987327424508715033),(332,3136216737647471829014),(333,1711436585461260333),(334,623989487615691908657435607188),(344,1878056575655550996),(348,307041168527758110209454997532),(349,869298643609600157),(352,131956831363184),(354,139102986444981),(355,309519165702374330993159118865),(356,34156139355750089831817248),(362,117657945710616),(363,187470759501844),(364,37783101264017566357487648),(372,1026935627428962436),(373,126457259958344),(375,8302025743848535761056),(376,11363577191111498047513),(378,10330559516384881221654),(379,77380587633858430155284642),(380,1121515618656649312),(381,12282175540),(382,138555176222744),(385,279807092827397355873266696223),(389,8523368657785120546951),(392,5030631864864080937448332884230327),(393,382842804113686548),(395,887298196832829572),(396,138555176222816),(397,950348591616016516),(398,92368775725188),(403,1878056576125411405),(404,10330505479785952739345),(405,12027736550504854511622),(407,1031445275377049801),(408,8486475169637499846793),(411,240180014953544966570481205268),(412,7895909108658213396501),(413,2535581005434293326926522182180889),(414,1026932878649892996),(416,16711491636),(418,626466576952128180762137075892),(419,4462664967887960381253161717465120),(420,8043748802220925706402),(421,2150098845719631791801134525636612),(423,3579028655863706599444),(424,1950141653927010324),(426,12544240880419003080729),(427,15436906723),(429,4612122903329061986333),(433,15089733919008555704326),(434,841868142865294004376612544566),(435,14647012049144898576388),(436,14352044306644888551455),(439,15053020595190753755202),(441,923326993851793540),(443,77379554481080115515359377),(444,544997683828957216),(445,26297272793355832021737497),(446,1966243),(448,1477231810236194886),(449,4464548950739855573023),(450,855784545655636115),(454,4868332964281059952614886513688712),(455,1121528264114577462),(460,119687825583426245512011807),(461,139103322144936),(463,136905305677936),(464,136904701378624),(466,16711606324),(467,15100870742),(468,972895731106570390),(470,1139536613699231906),(471,1878069770264682541),(476,3568263527607189246879915393821370851401130001),(479,12987016787981436035104),(485,981899631222128785),(499,1000352269977598010409617891360),(502,4612194980716792684617),(505,7932987261437885997188),(512,74961259836229473207877752),(515,67707631352264328339570846),(523,12987070831176427577376),(528,9150485859658302169097),(532,61146779985817524438604509915531132972),(539,77380587548286188407505053),(542,4612194980714644938788),(543,42540427881791579919349884147113296024),(554,5071162016309453935514758474547380),(574,130568600713360667660787765),(592,14647043593583743614985),(594,544988887400448032),(596,1932097572630560800),(600,9187518985786610843800),(603,1878069771674361948),(605,12101501001654192971784),(608,3578961113414436593686),(609,12101519016052702519301),(610,117660630065216),(612,1139516821281767452),(640,995412629462950021),(643,1000352269977598010409483690016),(644,544971293200973856),(645,1585388571379499040),(646,96718677692073663508422681),(649,15101075639),(652,4612194975767178092576),(653,1603350193599258697),(654,1711436584655921197),(655,307042983687519092713074475052),(656,1585320401255964704),(657,2515281262251981731506388558430236),(664,117660697174102),(667,3579028674007997480977),(668,53497365864910494728634388),(669,116560447348820),(674,1823994134176776196),(676,4464621025926817783839),(679,1139537714083274914),(683,65289669010057028514816135),(684,136352395354232),(699,544953148775759880),(706,208923115102268),(710,1769950938648330244),(724,1603340847750488137),(727,141295566651456),(729,3416421),(731,139102583947432),(735,140754468700333),(736,1751958533056086060),(737,1787965337157812228),(739,1589817402068475933),(740,33852395074151213481426960),(743,229252201357332),(744,136904231526496),(745,972894630655205523),(746,508960088569397265),(748,21763099804354644795244548),(750,3318025),(752,3350799),(754,15101075609),(755,10330559504839942021139),(758,3449113),(760,3514649),(761,3547417),(763,3318043),(764,27807507699133690547486740),(765,3547421),(766,3383583),(767,3547423),(769,3252517),(771,32154296157680088226234794372867031032733720944672),(772,136354878374008),(773,30830043577577798159613956),(774,6715326495144419672197),(775,14942340130748496445506),(776,1783483730447679532),(777,3252549),(778,1819512527466643500),(779,1842030525603495980),(781,18611342099259593226771535723690819600),(782,34155733401259335542374420),(783,58035080926042198874169369),(785,3547445),(786,3383607),(787,3547447),(788,139104932700348),(789,7969961829224622252167),(790,990910679572979859),(796,3547457),(797,3252551),(798,3318109),(799,15975173132047370936345),(803,24181209923189713613799432),(804,3514697),(807,14610298737421724516418),(809,77380144655278989489971345),(812,34155733486841473699938324),(813,851279847053607069),(816,1031444175731146949),(817,3579060207452397240342),(820,4464548950739721314335),(822,1035908187637710950),(823,37782916796576829731733536),(827,235851754471456),(828,7969961830870466764935),(830,229255422976068),(831,3481957),(838,4169401060404111065105),(841,3481969),(842,12101573059248096747537),(843,279807697917532493240246599712),(847,1387177408263856153),(853,209463475404832),(854,1117012568181407864),(858,126456723087424),(862,77380587633869427754893516),(865,126458870571104),(866,900799097895395409),(867,139104060407996),(868,8117436687224165285940),(873,5111721883152247919017174500581509),(874,1335320),(879,548888),(880,972894631259168916),(891,2531449),(892,1013428127954018461),(899,4464621025926817783833),(902,7932996253789706584092),(903,1711436585125814331),(906,4612194980717128228937),(911,14428954654),(920,1657386792527716423),(926,186922681524277),(928,1040449724912705683),(929,3578997151557505654792),(930,9445872495206566863053),(932,11806353092076257116189),(933,14610298723676822274079),(934,959359089875525766),(937,15436415063),(939,11806425149670160539665),(941,74962293115141568198664312),(943,3579051200253008257049),(945,7379517371482253041727),(946,42540427933789595742189732397735125202),(950,8412688192242479177875),(951,1711436585126076507),(956,1117003217701371920),(964,1139514621251829917),(984,1491011),(985,106389641527147772022104089),(993,1139537712271302818),(998,1878069771674361892),(1006,564566552341255224669725327508),(1011,12101573072442572177416),(1013,9150490364358582894712),(1018,123314603042287727034376258),(1021,972895730300788883),(1022,9335025395928628043977),(1024,8117540287063797440645),(1026,1116972980930379896),(1027,9150553435095270719608),(1033,8412697195593711812805),(1056,1121523310607253636),(1057,11806425149670295044141),(1065,9445872507299181199522),(1069,1445724207446794300),(1072,14905446628856175190060),(1074,76472970796814341418229908),(1078,11806208974138932191261),(1079,5132068674705623946038599567777845),(1080,1387155418501259289),(1081,4464548950739855573017),(1082,1265545583842869270),(1083,3416445),(1084,114859759342597481028755488),(1085,563009333559525408),(1086,15975159608603635302422),(1087,12987070831176964505632),(1088,544759509646406076895413289100),(1089,10330505479785952755729),(1090,140754468831452),(1091,123314344747336099095494722),(1093,1387144422915022873),(1094,10268639296),(1095,139104932954332),(1098,3121473),(1100,10268639284),(1103,3416405),(1105,10268180534),(1106,4295409688),(1107,415995005476271820456661164097),(1108,3514721),(1109,2892097),(1110,2398355985748044546068),(1112,194067829268500),(1115,544953148775776276),(1119,756688860037677108),(1120,262470492037476332793191841836),(1121,7933005284632488460420),(1123,15089945617330784911409),(1124,9335025395928627650708),(1125,756693258352181276),(1127,3416373),(1128,136349710483510),(1129,9445872508949925167261),(1130,4169459615997507534880),(1133,7969952819276588228755),(1134,119860593524904),(1135,229253879201812),(1136,29319845709414273399390228),(1137,4612122914324849532953),(1138,7895931627206777421888),(1140,139103322153148),(1141,209460992057364),(1143,563003283292266521),(1144,1711436584387575837),(1145,7969952819276588228756),(1146,123708884222120),(1147,19647258425753687946420244),(1148,136899398647832),(1150,711652310518341665),(1151,3449161),(1152,3579028678406580731912),(1153,34155733486834876428845064),(1155,194072191664188),(1156,4612122918174146920480),(1157,229256563884092),(1159,1878056576125411401),(1161,139102986444957),(1162,3579082717203660242976),(1163,10330469431197724491796),(1164,136903560536150),(1166,1531274456545533977),(1167,12987016787981905764384),(1169,563003285909766176),(1170,118211727753246),(1173,4612172442924828983328),(1174,1585329197751197713),(1175,14020088505352482988085),(1176,1531345376119529545),(1177,810733705034899477),(1179,8412616117598292582454),(1180,1441249191900200992),(1181,1121476580557750375),(1184,1265547233580154912),(1186,118210385412126),(1187,1589814653826416708),(1189,279804977834523939713378205728),(1190,136350113136736),(1191,9335137972723360481437),(1192,1531279404348022804),(1193,2531609),(1196,756683907134595081),(1198,29319845686869884097691656),(1200,864776896871931929),(1204,14905446628856040955950),(1205,4624934147632914851794182187778205),(1208,19647332181193240051105812),(1210,140754468847806),(1211,14362673207),(1212,10330415389651463372805),(1213,1711436585125814325),(1215,2213847997219260776468),(1216,10330415389651463487507),(1217,6198808639034265870361),(1218,756690507694350397),(1219,959367336615452819),(1221,235299515310100),(1222,39881383643390443131807643919503704200),(1224,16711360564),(1225,29319845709414272392757277),(1226,3579051200252807127069),(1227,68725181423645),(1228,117661971939383),(1229,186926976696405),(1231,19647258394216945212899348),(1232,972895731307806868),(1233,11806479192864883712025),(1234,1711436585461653564),(1236,69823804902881143901438114),(1238,972895730301067411),(1239,4462662491399139129944009624199176),(1240,8855247886883912065045),(1241,8117535783463566090397),(1242,990910679573217413),(1243,17614096554156082120668585983861948447),(1246,138552894521374),(1247,168797668150216573936684183442075429158916),(1250,990910129817288852),(1251,118209714241566),(1254,11806479192865621934111),(1255,12101501001654058819601),(1256,1040449725718405270),(1258,3088713),(1259,544979540276445192),(1260,8523251546600273789063),(1261,8117535783463230546077),(1262,544971293066657824),(1264,1603372184301772868),(1266,623989487689483388551901184148),(1270,1387164214124249093),(1271,19647332235236435579551764),(1272,9335169515514481582200),(1274,5030428807029197617490431284813844),(1275,68916741670855888258367620),(1276,1153060607526084765),(1279,4612172442925433061408),(1280,1121517267924459668),(1281,118210922348574),(1283,13577366650332836921392),(1284,29319587319862861882433561),(1285,1585335794821406752),(1286,3579028655863706583048),(1287,9297978721614351212598),(1288,8523368657784918950023),(1289,1878069770600489028),(1291,65289669010057028514799751),(1295,1585320400450560032),(1296,6653437517734143567478510691319833),(1297,11806425149670160703520),(1299,3448953),(1300,2891897),(1301,11437274089914821238809),(1303,1585320400047513617),(1304,12215189607),(1305,12215189625),(1306,14362673273),(1307,16644374615),(1308,14362673255),(1310,563003283292291101),(1312,139104194404542),(1313,1589824000480419869),(1314,15436415031),(1315,126457260597382),(1317,15436415097),(1318,16644374583),(1321,972895731307823254),(1323,1121515618656649288),(1324,959366237707739270),(1325,869287097865052176),(1326,13577312604388260913200),(1327,14429782046),(1328,139102516682909),(1332,12544240884268099248148),(1333,1585320400047562769),(1334,10330613566177009647636),(1335,11806208971389683367967),(1336,8117540287063193264261),(1338,1387155418501259293),(1341,9335178530960543547549),(1342,139104932823228),(1343,139104932823101),(1345,9335174015816044224660),(1346,972894631594926228),(1347,1585320401322909727),(1349,309519165702428384634585186336),(1350,11806353092075787255839),(1351,136354877866071),(1353,1387144422915022868),(1354,1139528917520589001),(1355,1139528917520195737),(1357,11806208974138932191257),(1362,126458870366263),(1366,11806479192865823432736),(1367,981901280825409620),(1368,138550679928953),(1372,14362787961),(1373,1603336998385950756),(1374,16644751542),(1377,123159664599136),(1378,1080973868241920017),(1382,66801121450496542247518344),(1383,9445746396616225054880),(1386,10330469432297236119560),(1388,193520556679200),(1389,977398225181523992),(1390,9150292209824074612856),(1392,136903559659574),(1393,25692072022796618007052313),(1398,4868293345967529398097962876371080),(1400,100065759666200),(1401,136351656902680),(1402,65289853518034010883276933),(1403,954848886466486293),(1404,1387155418836803613),(1405,66498890031625530464845957),(1409,11806479219254303899693),(1410,15089914069593136472110),(1412,11806353092076257017881),(1418,15436529751),(1421,1711436585125765173),(1422,1824032070549258244),(1423,1531270603892400133),(1428,9445872513899338244253),(1433,2150098845719631791801134055735300),(1436,136904701182052)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e02090c44f0241 0x44e274838f0226 0x2aba0a4c65b0291 0x202a117c46708f6) (w 0x44a149c8190252 0x14044da411389c2 0xc96130861e8643 0x4621c5c56d0225)) (q (w 0x10441fa438f81d6 0x1404122439587ba 0x86c29b42458012 0xf1624e86d08757) (w 0x44a1e9c4e90f01 0x13a436b43d592ee 0x44c2b683a687b3 0xc5a1e9c3d309d2))) (q (q (w 0xe544da80c503d2 0xe8218bc3dd1402 0xf8e27486d704fa 0xf521f2c4e90f05) (w 0x13a438b43f189d2 0xfe424e83f087f3 0x113c18b881e87f3 0x136c2c389a50886)) (q (w 0x18c443b83d90836 0x1b5401382ad060a 0x5d408982e307e2 0x9dc1e983e307f2) (w 0x13a43c584e90dae 0x136c1f243d989c2 0x846211821087cb 0xf641f8c4e90f1d)))) (q (q (q (w 0x102623d888e87f3 0x124c24c850f0012 0x5420fc3e5097a 0xf8c1fc80fb01ee) (w 0x26a2211c6310b66 0xb4c16181c7838e 0x3c2ad86290f12 0xb0e24983531422)) (q (w 0x223c2878a5d0ef5 0xb0c00a801308f6 0x1b541e984930932 0x1a4c1fc84e907c6) (w 0x16cc211841f0c6a 0xb8c0ba83070c62 0xfe408983e307a6 0x10ae23d8880883f))) (q (q (w 0x107e274841f0e2d 0x15422180371295 0x3dc18e8017018e 0x63c026812501f6) (w 0xa7c4b485dd1202 0x5e0ba83c10f0e 0x108c47f82070249 0x9c00b83050c66)) (q (w 0x1c5c13b82e302ea 0x86c0c7877b0efa 0xf4c20f815f042e 0xf9408984e907c6) (w 0x1dec191877c802f 0x5c27483e5018f 0x5e27084e90f16 0x5a103c4e1073d))))) (q (q (q (q (w 0x229c3be4017893a 0x5c10383e509d2 0x13a43bd83e307a6 0x118c24c8812802f) (w 0x5c4d083171506 0xfe41f284b90daa 0x3341618014802f 0x47c1f186d50186)) (q (w 0x265437d40158932 0x13a42b780151132 0x1df41e083e307a6 0x5c1fc84e90ef6) (w 0xa5200ac3d3040e 0xf7406980c503d2 0x562708017002a 0x12e400bc07b0efd))) (q (q (w 0xf9427480150b6e 0x106c108401587f2 0x1b5c1ec84e9002a 0xf5200ac4e709d2) (w 0x1dfa061c02704ea 0x26143c740d384ea 0x20041ee8976823f 0x18b442082750226)) (q (w 0x1e0c0aa878a840f 0x5563ba878f0ef6 0xcf431482118f02 0x27dc1fa824701b6) (w 0x1384103800304ea 0x71a123c27109b6 0x3432d82cd057e 0x7540ad8132838f)))) (q (q (q (w 0x71c0a3824b005e 0x36c1fe833d0726 0x552017c0030c5a 0xf742e8802f002e) (w 0x9c4123855f07be 0x136c270820704ea 0x163c1388210802f 0x36c19e83910ae6)) (q (w 0x15542ad89f707ea 0x9d427084db002e 0x25da00bc2070006 0x9d400b820706a6) (w 0x122406940178226 0x139c089856d002e 0x47c3ba4017804e 0x34e007816a805f))) (q (q (w 0x138426d876d091a 0x34a08fc46908ba 0x118c23a877f0932 0x47c3b6821100f6) (w 0x138426d827504e2 0x1ee01384e7002e 0xea44fb849b0c19 0x1db406983d507ba)) (q (w 0x119423b84e109b6 0x93400b807b01b6 0x9d400a810f0226 0x1e2a00bc4e7004e) (w 0x1df43c1878f0e2a 0xb44314407b8ef6 0x126424986fb11ba 0x31c03d83c10ebe)))))) (q (q (q (q (q (w 0x1e043bd877d0f16 0x5400b84e70f06 0x1ee26d802704ea 0x1e2c2db87150f1d) (w 0x1e043bd877d0f06 0x139c013827500f6 0x34a03dc4db002e 0x65c1bb40d38026)) (q (w 0x120c24380d2823f 0x31c46f4133823e 0x1df426d878309ce 0x51e00b802704ea) (w 0x1afc075818d0e2d 0x51c2f58329122e 0x44c08781ed0df6 0x1df43bd877500f6))) (q (q (w 0x9d42738017002a 0xe3c38b4155804e 0x5540cb81890d7e 0x543bd807b0226) (w 0x139c00b80c70f16 0x9c13a84db0f06 0xa4053814682ab 0xb1c34a83190c86)) (q (w 0x1dec3ba807b0946 0x31c3c580150efa 0x136c3c184e7002e 0x56e0aa802704ea) (w 0x12dc22185730265 0x51c05380290392 0x136c3c1878b00f6 0x9d40ad86bf02aa)))) (q (q (q (w 0x1cc41af4029804e 0x5563478643076a 0xef41b7844b07d9 0x190c28881551442) (w 0x11cc09941558c82 0x6a40aa83190b6a 0x56c35f80290bd6 0x44c12687b1099a)) (q (w 0x1dec3c3807b0946 0x31c3c580150efa 0x136c3c184e7002e 0xa61ff802704ea) (w 0x3ac099c48b0e2d 0x1bec0a385eb122e 0x44c087802903da 0x543be877500f6))) (q (q (w 0xa60138275002e 0x1ec014816d0265 0x9c13a80150eea 0x2b3c08f88f48053) (w 0x1afc22181970b5a 0x3cc16383ed0df6 0xa43bf85b70f1e 0x1df43c1878b018e)) (q (w 0x136c03d87750ef6 0x9d400a801709ce 0x7a00bc113004e 0x9c400b401f889e) (w 0x2b5200bc4e1004e 0xbe400b402981d6 0x1ee061802704ea 0x7a061cac50d95))))) (q (q (q (q (w 0x237200fc24d0f62 0x126416889f90c52 0x1df400f878f0b4a 0x1dfc3c3878b0822) (w 0x5403d8017004e 0x10b41ff87750226 0x1ec2518017021e 0x8fc00a834106b2)) (q (w 0x7c2088976803f 0x13840898341002e 0x227c5348b38803f 0x13843c5891f0ce2) (w 0x1ec228823f12c2 0x5400f86fb016a 0x5c1ea84110efa 0x295c3bf401f8682))) (q (q (w 0xe2c00f801700f7 0x34a00bc02704ea 0x10e4069401f8c52 0x15d42d286290b26) (w 0x3ce2e384a6816b 0x47e0fa82010d2d 0x34a099c4e90efd 0x1df20a3c46708f6)) (q (w 0x254c4f6415584f6 0x1cca0adc05112f2 0x1df20b5c49d09c2 0x2dc0ad418989d2) (w 0x44c12684b082b7 0x5c11c8015021e 0x65e15088ac831b 0x6a6231847501a5)))) (q (q (q (w 0x71e1be84990a9e 0xac13d877f09c2 0x5408780170472 0xae0c68155031a) (w 0x1f0c24c8493003d 0xdf4274818d0b6e 0x7e01583e909c2 0x5a015c3cd01a5)) (q (w 0x4ca0c6c01511de 0xadc4d241c98912 0xc6434f86230d66 0x75600a8017003e) (w 0x21140ea84db1079 0x20ea0e4c1c909c2 0x7560e4801f031a 0x1f8c26080eb1379))) (q (q (w 0x5c089878f04f6 0x75400a801f031a 0x126c086418d8392 0x1400183210752) (w 0x540878113049a 0xfc2001c3dd0822 0x238c4a24005803e 0x21fa086c017002a)) (q (w 0x5bc08641c9820a 0x1f3c1e080bb0392 0x139c00b801511c6 0x4340758944821b) (w 0x5c00a88e30226 0x43427087de821b 0x1400b801511c6 0x46c05584a0821b))))))) (q (q (q (q (q (q (w 0xcec221834683ab 0x104400b81810a22 0x1caa100c3c1002a 0x12743b14207893a) (w 0xb8c0b582070402 0x142738113049a 0x27dc001829c82d7 0xf740b588ad014e)) (q (w 0xab426d81890822 0x5408683a10302 0x1425184e7003e 0x13843c5410d802e) (w 0x5bc1a7416b84f6 0x3843bd83c10e2e 0x1bea083c1071422 0x29c08382950192))) (q (q (w 0x1044273801513ee 0xc37d410787ba 0x9ec270816b020e 0x5bc0e4410789b6) (w 0x12741e0871701d6 0x14089827b0f16 0x55400b80150176 0x43412d84e1020e)) (q (w 0x1e02002c18d09ce 0x52083c48904f6 0x20f4273880d038a 0x7c18c8017055a) (w 0x1ca40b688f6821b 0xc4fb849d014e 0x43440e841107ba 0x122438587d5055a)))) (q (q (q (w 0xc6427380150226 0x136c0838017003e 0xe099818d000a 0xa002c03b0c15) (w 0x15ac41840038716 0x15b40018489002b 0x122458a87b8802f 0x5e1358003002e)) (q (w 0x1d4a00fc56b0db5 0x5b43ba41078006 0x144c3ba410d8e2e 0x44e0b7816d0f02) (w 0x1b5c099c26d1461 0x1afc4ac84ba82ab 0x626116859282d7 0x23720c6c0031489))) (q (q (w 0x6343b941c58926 0x8061338a308393 0x8520f5c1eb15f5 0x8043c2420786ea) (w 0x13242cb42018006 0x81a108c44308a2 0x19841ca420788c6 0x41425642158352)) (q (w 0xe241a68556820b 0xf744f283f50e9a 0x296c187422d865a 0x15342a58213078e) (w 0x91e06888f2847f 0x58e23b840f02c5 0x28da125c2011499 0xd9c4c0425b8402))))) (q (q (q (q (w 0xbfc0b788a484cf 0x14f42c2855284e3 0x1bec329829f0576 0x8ac2d8873b08ae) (w 0x16c0e681888457 0x1df4115878f0aea 0x16c413286d7010a 0xde4255878b0762)) (q (w 0x1ddc53586bf04e2 0x1a942f982ed0f0e 0x1a8c454869b10ee 0x1dec39d87730ae2) (w 0x28d2115c2010f1a 0x996100878d093a 0x16da115c22b0e2e 0x165c0c48525038a))) (q (q (w 0x15d42d5873b039a 0x1a84349823e8313 0x1bec28782cb0ae2 0x2a543be84510422) (w 0x8043c6849311ba 0x62451a878b0b56 0x1e3402d8a410a66 0x16e22182ed0402)) (q (w 0x58c0c4c4930691 0x18ac538831d135a 0x96c3bf83dd081e 0x115c22786fb0efa) (w 0x110c115805b0f1e 0x45202dc7730e76 0xbfc45241cd8926 0x11dc23281148423)))) (q (q (q (w 0x84408984a68457 0x1c5c2b886a31152 0x1dcc100878d04ca 0x28d202dc24b00b6) (w 0x8fe3c681138912 0x16e02d87810402 0x21a125c4890f01 0x12841b3811703f2)) (q (w 0xd9a043c051009e 0xd8408e811b0046 0x193c14b85e1010e 0x18e40c0852306de) (w 0xe0435285ff0be6 0x4d41f486a30c92 0x21e1bc878a8047 0x96e24c80430389))) (q (q (w 0x2ac05b81e11665 0x984013823d0476 0x15a0f0c3010066 0xc7202bc7f5078e) (w 0xf745428af50ff6 0xfd40208acc84cb 0x2374529832d04ca 0x124c1ee840f0932)) (q (w 0x9c637c802684cb 0x9a0c6c18d1499 0xbc156827581b6 0x168a14ec7750afe) (w 0x552102c53d040a 0x1dd4001878511c6 0x282a0aac77d0402 0x28aa15dc1810ce2)))))) (q (q (q (q (q (w 0x4bc43c805303ea 0x19ec25086390c4e 0x21407585e70052 0x1e1c3bb849d0e2e) (w 0xaec43b8181089e 0x17cc33d8a0a8053 0x60413087730052 0x55401382770dae)) (q (w 0x1dd43be84f50ef6 0x22c454340298402 0x14340f0830880a7 0x4be0ba86390c46) (w 0x193c04a83670a71 0x19ec50f84c302d6 0xcfc022812f0c96 0x6dc5298331063a))) (q (q (w 0xe5437d82e907e6 0x110c2238457136a 0x9b401386d700a6 0x6340ba877304c2) (w 0x1e0c053829d0e2e 0x13b4542877b093a 0xa420883dd09ea 0xc39d87870eee)) (q (w 0x1e3c1bf82010eea 0x80422783248053 0x1df400187851462 0xb8c48a40538f1e) (w 0x4be1368772812b 0xb8c22781751229 0x26420aac2010eea 0x8043ba8155055a)))) (q (q (q (w 0x1df409786d70f1e 0x14e0298a5f0dae 0x1dec4c583c10951 0x1bec116845702f6) (w 0x128c3ba88bf01a2 0xfa4014878b06ea 0xf74542829d014e 0x1e3c02982010822)) (q (w 0x60430e877a82ab 0x260a0b5c2010eea 0x5ac196839508ee 0xf74542829d014e) (w 0x297a0b5c2010822 0x1dd413087731536 0xd34132418d8402 0x18dc454891f0ef6))) (q (q (w 0x296437d8457031a 0x6040b5802701b6 0x2a1414e81550dae 0x1e2c029841107ba) (w 0x8043ba878f0052 0xa600187851472 0x9a029c4a112f1 0x7343bf40cf819e)) (q (w 0x7320aac029020e 0x4cc3c240298052 0xf044a341338006 0x63624d88dc82d7) (w 0x5220dbc4471245 0x158c41040db81b6 0x7364b088b68293 0x3bc07280190a89))))) (q (q (q (q (w 0x141c08b811d027a 0x5dc31c85f30bf6 0x3be279878c8033 0x85c146814d03a1) (w 0x644d18305122e 0x4ec2f986390a32 0x6615981770bf6 0x9a09dc239034d)) (q (w 0x8e406f40d581aa 0x4f6139802681bf 0xa1a0a6c25d004d 0x8e414041a78472) (w 0x7d611c828283c3 0x9a116c2d1004d 0x4b4013425d859e 0x9864ed8026825b))) (q (q (w 0x9a139c285004d 0xb14013427792d6 0xa0e4d980268503 0x75a09fc13f004d) (w 0x8e449941d78472 0xa1e11c89b0850b 0x1152146c865004d 0x8e4147429d8472)) (q (w 0xace11c8344851f 0x4a215dc239087d 0x8e404f41298472 0xafe2e98026813f) (w 0xc20a1c2390285 0x22401340318472 0x2e11c800a8113 0x23a012c025004d)))) (q (q (q (w 0x76c013408f8472 0xb0e11c836483b7 0x9a11cc2390525 0xc410402781b6) (w 0x11dc06940db9052 0xc00a429388ca 0x1bc400b86d6802b 0xb1e00b839a858b)) (q (w 0x1df2015c3c90055 0xbc38b877f06f6 0x1244244810d0afe 0x10f2086c017074a) (w 0x10020d7c2b5035e 0x3241b942cb94e2 0x285c52942cd94e2 0x170c56c864e859f))) (q (q (w 0x74a088c0b70222 0x159c45241d382ca 0xba62ac87c685a3 0x17c20c80fb0249) (w 0xbb600a883880bf 0x20e217cc2ad1211 0xe2424043019232 0xc5e277878c861f)) (q (w 0x4da18cc2b70b9d 0x18c443641378892 0x11e02380488643 0x24ba024c5650f71) (w 0x53c02d43258d56 0x15d42cd82f6829f 0x96012878485ef 0x1e020c1c3c30305)))))))) (q (q (q (q (q (q (q (w 0x1dd4156811311e2 0x2a1446e433b80b6 0x104c06884990926 0xcf62b2877f07ba) (w 0xab418481e512f5 0x1bec19e81a683cb 0x69e2b7805b0676 0x28ca0c6c4950319)) (q (w 0x1dfa17dc1a705f6 0x1afa0c6c565031a 0x84c3248093139e 0x15c44ee807f0d46) (w 0x9dc18e8027053e 0xccc19a8393070e 0xa0c130877b063e 0xf7439d818d08ee))) (q (q (w 0x1b5c02d87750302 0x4b4089878105f6 0x9e2b2877f034e 0xc7c4ac83c313ad) (w 0x11dc14182610ef6 0x44c3c085650efe 0x27544e7407f8d7e 0x9843bd831f0ae2)) (q (w 0x1dfc08987810506 0x1fc0c642778aca 0x1b5c0d38027030e 0x158c195402785f6) (w 0xd7431d811b01d2 0x12ac22380230c9e 0x22a450f84a715b2 0x15c435286a30be6)))) (q (q (q (w 0x9c38b81810aca 0xbec36b805b0eea 0x1e1c3bb81130f02 0x1292011c0830ef6) (w 0x9dc08987810886 0x1dec01186bf0786 0x16c3ba8181034e 0x44c3c082fb0dae)) (q (w 0x8c11582828047 0x8e0d385650efe 0x8c37d802f11e1 0x15fc089878100b6) (w 0x9e51386ae8047 0x1c1c3c540238046 0x1dec530825b0eea 0x2a5c36b81130f02))) (q (q (w 0x15943bf80230f1e 0x1dfc12d808680ff 0x1dec011878f0aca 0x1bec089878102f6) (w 0x16c3ba407f80fe 0x99203fc07f010f 0x1e3c3fe873b0312 0xf7403f840f0046)) (q (w 0x852011c5650efe 0x96c24984ff0932 0x1fe011878d0006 0x16941a484ef040d) (w 0x1ff427a873b04ca 0xf74011878d0822 0xa4125407f80fe 0x28e4011878d00fe))))) (q (q (q (q (w 0x8c3c680030f0a 0xa7c438822c8047 0x124c29388dc8053 0x5542db888f0932) (w 0x1fe01185630f1a 0x92a089c0230735 0x41c3c6407f80fe 0x1fc51c41078aca)) (q (w 0x1e142a3824880ff 0xf040a2418980fe 0x15c435188a90496 0x28d43be877b0f16) (w 0x1e14001878d0312 0x1e3a0a2c02300fe 0x297a089c1450226 0x44c3c0837902ea))) (q (q (w 0x28d43bd878b0eea 0x1e14001878d0312 0x1e1426e805b00fe 0xed42a5407f80fe) (w 0x15b41d287728227 0x1df43bf81d3132e 0x8fc24486fb0046 0x41c243877e828b)) (q (w 0x514238846111ba 0x9c2c3414580fe 0x15fc0aa878d055a 0x1fc22181450f02) (w 0x1dca0c4c05b0eea 0x962b38563004a 0x15fc0aa878d0312 0x4520c4c1450f02)))) (q (q (q (w 0x1fc08ac46708f6 0x6240e9877f0f1e 0x2bb20c6c0230efa 0x974026849d033a) (w 0xe5c1c48629023a 0x124c33d847f0be6 0x1bec0bd85470f66 0x1df40f681090d7e)) (q (w 0x264436b84430046 0x42602d87750f02 0x1fc08484ed0f15 0x1dfc3c781450ef6) (w 0x8c3be818903a6 0x943c64109831a 0x5ec07940258212 0x16c3ba80230efa))) (q (q (w 0x3cc08a86fa81e7 0x1e0403f8443004a 0x74c3bf878f028a 0x96011877d0312) (w 0x33c096805f0639 0x3e40c2841900d2 0x9426e8a4a80ff 0x181a012c025062e)) (q (w 0x284c3e68519125e 0x5d443b8511089e 0xa3407e81f481e7 0x1a620c80cd00d2) (w 0x157c0fa82f713b1 0x3ec02f8a11019e 0x3cc3c78069063a 0x16c24e87750e2e)))))) (q (q (q (q (q (w 0x15c434d86a31152 0x1ddc39d87870f16 0x1e3420c80250f06 0x8c3be84890f02) (w 0x1e3452584e30e82 0x1a6102878880bf 0x23741e7852511a6 0x17e099805e819b)) (q (w 0x143c14f83030ee5 0xf1c4478a7d04da 0x55427a878b02be 0x22a449640cf8d7e) (w 0x3ce3c585710d46 0x3cc084c4e31495 0x1dd435f80cf0f1a 0x17c0c8818f1196))) (q (q (w 0x17e2448781026a 0x33e08484f50f19 0x1e040aa8499028d 0x1a8a084c05f0912) (w 0x1e3408ac5710cee 0x12243c081750212 0x24ba084c05f0886 0x554288878d004e)) (q (w 0x1fc24d81470f1e 0x943c181090e2e 0x17c22184890f02 0x9e06780870f16) (w 0x12642d385750199 0x28a4505405f8e76 0x13d43c6807f8302 0x8c3be805b0eea)))) (q (q (q (w 0x1e3c249805e819b 0x92c01386d7019a 0xa7c314815480bf 0x18e407987570f1a) (w 0x23741e5867b0d7e 0x127424984ab0e2e 0x17c3c583b10932 0x1e0402d87750302)) (q (w 0x33601386d70912 0xc7435f833102f9 0x18ac1e3823504a6 0x82420388d50ac2) (w 0x143c299820f0416 0x223c0f08853041a 0x51c11682d30f12 0x1cec24c849d016a))) (q (q (w 0x1dd40c0805f0f16 0x33401386d700b6 0x9400183570b4a 0xd641ff807b0aea) (w 0x1ee244878102aa 0x15c435286230051 0x111402b84aa8053 0x15dc1f7803500af)) (q (w 0x1e1c05d82f50362 0xd6401287830eee 0x16cc44f86a50be6 0x15c435188a90d36) (w 0x3360c080230efa 0xfbc01a801d00ad 0x16cc44f88b70aee 0x15c435188a90d36))))) (q (q (q (q (w 0xfac4f08272803b 0x1654287801d014e 0xa424c84a7028e 0x33403f878f0aea) (w 0x1a6c35185b31152 0x60403d878d0ae2 0x16c3ba84890f02 0x943c187770f0e)) (q (w 0x1b5c1ac80230efa 0x7602f878b004e 0x1df411689310b29 0x943c1877b0046) (w 0x60c02a4027913e 0xa6057858d0bb6 0xd7c01b82b10176 0x2fc4f640558782))) (q (q (w 0x1e0402ac7e700aa 0x1e3c2ba80270912 0x31c3bb850f0a22 0x192434d86a50c46) (w 0x1df42b886a31152 0x1e0c00e877b0046 0x9e02d8775004a 0x1f9c1af80370051)) (q (w 0x9c25e40298782 0x31c2b8869b0b66 0x943c1801d0046 0x1e3400184fe804f) (w 0x9400e8547004e 0x23742928408804f 0x1e2c0aa84990926 0x19a438b4037804e)))) (q (q (q (w 0xa7c4a78773093a 0x1e3402d87750e76 0x15e013878b006e 0x126402b88d30389) (w 0x9e013878b0b4e 0x1a6c0138a130f1d 0x31c01b878d0ae2 0x1df400e80250f06)) (q (w 0x1dfa00ec24b0046 0x29d200ec01d020e 0x162435989910c46 0x1e0c3c7802f0a22) (w 0x1bec011877d004a 0xc82013c201003a 0xaac53a8717119e 0x16d424181bb01fe))) (q (q (w 0x1bec011877d0afe 0x1dfc1008775003a 0x1164013402f820e 0x8c3be802f0f1e) (w 0x1e2c097801d0df6 0x74011810c804f 0x9e01386d70402 0x8c01382c70f1d)) (q (w 0x25438b40278392 0x126405a849d053e 0x11440aa81070efe 0x1e040bd80230efa) (w 0x7437d82010eea 0xe92017c0270ee6 0x1df422884a70b8e 0x8043ba817b0046))))))) (q (q (q (q (q (q (w 0x1e04017801d0df6 0x2f44c84027804e 0x1bec011877d03da 0x9c27f402f803a) (w 0xe9a013c003004a 0x148428f4037820e 0x19c42d48abb03ce 0x197444f83bb0cfe)) (q (w 0x2b40178a6911c2 0x554228817b0afe 0x1dec06380370f02 0x1bec011877d0eee) (w 0x1e141008775003a 0x151c01287830006 0x9601384f5004e 0x1df4228817b0229))) (q (q (w 0x1e3400e86fb0046 0x41c3bf824b004a 0xc34177401d810e 0xac3be846b11d2) (w 0x80c2128547090a 0xc6a00bc359002e 0x32c00583e103d6 0x123435687450512)) (q (w 0x2984140854f090a 0xb43b5846b083a 0x59448c40238b72 0x5e0878023002e) (w 0x5a011c1650a61 0x29200bc4890ace 0x16e437284270336 0x1b9c4728100804b)))) (q (q (q (w 0x128c01180250aca 0xb14012c5b905fe 0x66c13e80d6804f 0x128c2448025004e) (w 0x7200bc01706b2 0x1594298402584f2 0xae13d801c804f 0xc04016c129151d)) (q (w 0xaca017c02b0ace 0xbc20684830576 0x5e24680170b72 0xbb2017c67d0bd5) (w 0x266424481650046 0x53c2f28489002e 0x8e29380d2802f 0x2af201bc3410039))) (q (q (w 0x56126856d002a 0x15d411b81d70b25 0x16e0a6801c80af 0x1b3a02fc1c10039) (w 0x283c3db407b88a2 0x1ae035801c80ff 0x2b82043c26b0039 0x144c3dc4015802a)) (q (w 0x143c46a4017802e 0x296272801c812b 0x72056c4f90039 0x13c400e405d80ba) (w 0x2d636280c2815f 0x227c2b383ef0f6d 0x3dc07d88048187 0x32e487884e818f))))) (q (q (q (q (w 0x72066c2630039 0x1d942c740cf84fe 0x3ce27d801c81af 0x3fe15b84570b11) (w 0x1ba2080c5630f7d 0x41e47e872902da 0x4260bd81750de9 0x43639a816d0de1)) (q (w 0x1bc208ac1bf0039 0x34a096c71102ee 0x12aa097c4930932 0x4ce0ba8b050fea) (w 0x2ec2b880c30d35 0x5743d787b7029e 0x1b2438387ae8187 0x137c00e41458f8e))) (q (q (w 0x1a6c44f82c3028f 0x158c3df81450ae2 0x113c08787c706b2 0x1edc3e380c30886) (w 0x5161ba842a8187 0x720a6c479045d 0x364122415589ee 0x57e282819282bb)) (q (w 0xc420b2c16d14dd 0x28c05041778006 0x28e18a81f08143 0x21ea0bec2ad0b9d) (w 0xf1c1d54183888e 0x47e0fe811e830b 0xcda0c4c5170379 0x2e458f418d8302)))) (q (q (q (w 0x646112801c8173 0x720c9c2270039 0x8a400e419b89d6 0x69e111801c833b) (w 0x720d8c2210039 0x19c00e406d80da 0x16602c801c80cf 0x72030c0610039)) (q (w 0x72c00e41bb84d2 0x7609e801c837b 0x128209ec447094d 0x29433641bf81c6) (w 0x19b20e0c2950ac6 0x70440280031276 0x71605282948383 0x72605986f71525))) (q (q (w 0x62e17089410315 0x6460c881a703b9 0x103c464862b0595 0x6620d3c3dd08f2) (w 0x14844b884ab03f2 0x169c0d5419982b2 0x6641db89b68357 0x14842f485fd0956)) (q (w 0x5bc08b85f30cf6 0xcd406c83fa8333 0x27c441481cb87ba 0xe403c41d786e2) (w 0x1e629a81128073 0xfe04b803f0125 0x702049c0210369 0xaa442140c98192)))))) (q (q (q (q (q (w 0x18ac06483fc8227 0x29c2064c3dd081e 0xac3ea41b58a02 0x79e2b587ba83c3) (w 0x1b0a0f5ca4714a5 0x203401588470336 0x106020867883db 0x6a424980231109)) (q (w 0xaf414e4023875a 0x1af444285930722 0x7020f8c5750502 0x26004800f0026) (w 0x702007c1910aa5 0x1b82003c007001a 0x1a006c23501be 0x19c0e040078022))) (q (q (w 0x1524396401180ba 0x20fc3ec8855101e 0x1b6a009c49d0ac6 0x1eec3da87c50186) (w 0x15141f3405d8ade 0x21439640678696 0x1fdc40788210dd6 0x1a8c2f988a90ac6)) (q (w 0x2620fac5710d4a 0x1f4436e871d02de 0x12740fa86c28133 0x4020fac3ff0246) (w 0x158c39641f98376 0x42c0fc81f483fb 0x806463836e83eb 0xfac0144203852e)))) (q (q (q (w 0x7d62b381f48053 0x816156844f1245 0x7e2103c14310c5 0x16c08041f98ace) (w 0x159c02d80488413 0x1bcc0e487128093 0x42c24481f48393 0x4062b3810083eb)) (q (w 0x82e24985250011 0x22a435285f30109 0x159c3da420d8d46 0x114c2c08428841f) (w 0xedc2554215888e 0x4cc10083088443 0x183c1f382e505be 0x1a9431c83bf0442))) (q (q (w 0x148434d889f0e7a 0x1852111c6a31152 0x2e42a285d902e2 0x179c2bb824301d2) (w 0x1bbc14382f105ea 0x188c2f986390446 0x1a6c44f873d0d4a 0x48c08381fd0ae2)) (q (w 0x7f61ff8359093a 0x15dc32780b906cd 0x5bc2908221077e 0x1a8c45480990e3a) (w 0x15c434d889f0e7a 0x1f7c24e86dd0176 0xffc09181f503fa 0x2204cc6c303f2))))) (q (q (q (q (w 0x6ae0d584990926 0x18420fec6db0de6 0x3a41b385d902e2 0x6ac39b41718bce) (w 0x90c05c81710e36 0x2ec17882f50aee 0xffc091800703fa 0x1a9431185f30c72)) (q (w 0x1a6c44f873d040a 0x2e40b841fd8ae2 0x15dc12182f102e3 0xa1436781cd0dea) (w 0xffc091810703fa 0x2be439e85f30c72 0x1a6c44f86a50c46 0x1ad41ac849d0ae2))) (q (q (w 0x7e40fa80990d86 0xbc439e81708133 0x2620b8c0bb0486 0x2660a484890ace) (w 0x42a0a4c1750445 0x2662b382090132 0x42e39b816f0de5 0x26608080cd0131)) (q (w 0x188c32488a900a9 0x15c4352869b0d46 0x1f143dd87bd126e 0x159c3d887b50f5e) (w 0xf1202ac099028e 0x15c40dd86ef0292 0x73612683ff0246 0x7340fac1bb0dd1)))) (q (q (q (w 0x73445186dc839b 0x2620e6c055049a 0x1c1c50141fd828e 0x9341ff81230292) (w 0xd5442641498ae2 0x1a6c44f8149102a 0x20f20a4c1fd0ae2 0x227c0a4880d12a2)) (q (w 0x2ec0fe85710d36 0x15c410689448293 0x5243e587cf0faa 0x9341ff8123039a) (w 0x6ec373414980aa 0x20da102c565039b 0x238c0e9823906f2 0x814561810f0302))) (q (q (w 0x26402a8149098a 0x15bc55e80558912 0xc8c09881cc8293 0x15c434d81fd105e) (w 0x15940a480551016 0x2af202ac0990336 0x152098c56f0376 0x1b6a02ac099014a)) (q (w 0x1ed40618055004a 0x154066856f0f8a 0x30c06687ba8187 0x2640cd856700aa) (w 0x9a061c099014a 0x9e02a80c30912 0x16c02e4055803a 0x2640cd802700aa))))))))) (q (q (q (q (q (q (q (q (w 0x1f3c38a87d680ab 0x264052805480bb 0x9c02440558ace 0x1260668abc804f) (w 0x9e013848900a9 0x20240dd87070dc9 0x14ec013881d104e 0x2640cd80270fa2)) (q (w 0x9c066853a80ab 0x15604c80a500aa 0x1542b284891035 0x26940494027804e) (w 0x1d2c301823b047a 0xab40b681e50a12 0x21dc35286230c72 0x1b7202ac5710d36))) (q (q (w 0x183a049c94502de 0x185429081a5143e 0xa9c2c3409985be 0x3040728a6c8187) (w 0x30612687b10a8a 0x80a0a4ca95025d 0xdaa0d2c9cd027a 0xc3c461829500c2)) (q (w 0x4fc1fa82bf0526 0xcb4207837d07ba 0x1a4c10a406181a6 0x6041bc82ea839b) (w 0x273410141d38582 0x280c0d2881883fb 0x2b641bc83b70fca 0x19a0d2c1810956)))) (q (q (q (w 0x90c45b806781c6 0x15c435286230c72 0x22dc08e80e900a2 0x80e2b886a50be6) (w 0x3262218a710191 0xab451e89230d9e 0x1b7437486f3020e 0x158c3864205881e)) (q (w 0x384477840b0413 0x29c16681170392 0x22a4253844307fa 0x15c435286a30be6) (w 0xf74207862b06b2 0x6ec08381bb065a 0x129c06487008393 0x7243f1809311de))) (q (q (w 0x103c2b886a31152 0xcb41be81bb040a 0x1264249806101a6 0x4040098149093a) (w 0xe32009c6c3004e 0x26940e74061832a 0x1bbc2a483c48193 0x22a069c6e90dba)) (q (w 0x236c1a441c983ca 0x103c0da84931186 0x7220dac0070932 0xb9431c88771152) (w 0x1a9434d86a305be 0x5d40e4c5710706 0x1ed43d7871b055a 0x1ba0e7c7b10246))))) (q (q (q (q (w 0x34c371406f81b2 0x36601180d681a7 0x816013841315e1 0x5d4106c3790f89) (w 0x1f244e387af0086 0x2424480270f76 0x8562b384990926 0x10c23a85ab01b1)) (q (w 0x2ac400383dd0aea 0x240138205042a 0x83206cc4990926 0x271c021820582de) (w 0x122401387bb0f92 0x83624c84930012 0x71c011835703e1 0xf7402184750b56))) (q (q (w 0x159c10641c7800e 0x152437740d981b2 0x7c637486d10dba 0x5dc4d485990b7d) (w 0x101412c855d0466 0x11d417b80430806 0x1c24c84930012 0x40c006825882ef)) (q (w 0xfdc4da830b04a2 0x4c02f814702ee 0x11d406682f70376 0x122401383dd0086) (w 0xd6424c84930012 0x19844e2400d800e 0x21a405281d8841b 0x21240dd810b06f2)))) (q (q (q (w 0x127424480d9001a 0x3402d80d8801b 0x159c0e787ba801b 0xffc1ac800d01b3) (w 0x159c1088489093a 0x1eec10289c68217 0x42c0e7c5670912 0x81605281008217)) (q (w 0x6ec069410b8216 0xd6408580cd0912 0x72615681c881a7 0x5bc1bc87ff0fbe) (w 0x25140d287328423 0x1a8c31c88a90422 0xd6424e85710d4a 0x934091800d0afe))) (q (q (w 0x33406983ff0216 0x3343ea41a58216 0x694394884500aa 0x3424e848901a6) (w 0xffc085824d0246 0x1b7408381c881a7 0x3424e84890376 0xffc085824d0246)) (q (w 0x6ec36841a58dbe 0x696085849d034a 0x27340f282e50b91 0xab40e4838313ba) (w 0x1a6c43b86a50c72 0xecc30d41c98ae2 0x79425581b703ee 0xab4083887313ba)))))) (q (q (q (q (q (w 0x1274244871f128a 0x1264249800906fe 0x42c1268123001a 0x43c069854707fe) (w 0x1a6c43b86a50c72 0x15c435188a9145e 0x3a408841b7834a 0x5bc08e811b0156)) (q (w 0x14413384a081d3 0x7243e5864f01d2 0x22a45178a1f027a 0x15c435286a30be6) (w 0x151c004837f02de 0x126424981a5036e 0x42c1268123001a 0x7d2088c0d307fe))) (q (q (w 0x2dc1b341a58912 0x186410f83291106 0xc240f2874b06d2 0xb9431c85f310ee) (w 0x15c428486a50d36 0x1f540d2816d055a 0x122408887f10e52 0x934091800d093a)) (q (w 0x34c2a383ff0216 0x2a12006c10b019a 0x34e1ee841301aa 0x122402d81cf03e1) (w 0x2400680d3093a 0x81401384990926 0x53a06ac00d00b6 0x24a006c0d5001a)))) (q (q (q (w 0x41c36e40d58302 0x1bcc54a86e28217 0x26d406281c48223 0x44420981e9150a) (w 0x1fd410f411187ba 0xb941b486170c32 0x7941dc89dd0a12 0x1a9431c82ad139a)) (q (w 0x22a409e869b10ee 0x91a0d2c5710d46 0x1c043e786dd081e 0x44451e8143034a) (w 0x22a425384ab0886 0x15c434d86a310ee 0xdfc24480270026 0x3424c84930012))) (q (q (w 0x66c0fc41118dbe 0x12740888a030da2 0x2b440c4111801a 0xf740688a848287) (w 0x104c24c84930012 0xffc0dd80d8836f 0x366056849d0912 0x50c06c80ad0dc5)) (q (w 0x2401381110086 0x36600684990926 0x36606c82ff05a1 0x42438081690e39) (w 0x280c0ba87ce8213 0x103c123810a8223 0xdaa085c1090222 0x1b3c03683d1036a))))) (q (q (q (q (w 0x5a4207832d0d6e 0x9436886e302e6 0x9c06c810b0012 0x124c004849d0912) (w 0xb3a012c00d0932 0x9d404488c3061e 0xcb454282bf07ea 0x1b8c207813f152a)) (q (w 0x9c1ee802501a6 0x126424980090912 0x5da012c007001a 0x10c0e9814700be) (w 0x12ac3da81a51032 0x15c435188a90ace 0x1264249800906fe 0x1f945018025004e))) (q (q (w 0x70a036c00d1022 0x26d402f83f3070a 0x10c0e982f707ea 0x1ed422181a51032) (w 0x22a42b384a70956 0xdfc1ee85710d46 0x9c24c84930012 0x20443f28a03004a)) (q (w 0x1f3c003806d001a 0x2b4009406d801a 0x29c45b80e113a2 0x22a4253844307fa) (w 0x122401285710d46 0x124c004832d081e 0x1b603680270932 0x202044c0cd038d)))) (q (q (q (w 0x65403a804d007e 0x23bc09e870501d2 0x8840c980891032 0x2424e825f016a) (w 0x280c03684990926 0x17cc00688110fca 0x22a425583b10d4a 0xfe01380250d46)) (q (w 0x15c401f80a505d5 0x23bc104403f801a 0x274420581b503b2 0xff405388b701c2) (w 0x1a8c45484a70886 0x9400683dd0ae2 0xfc1968a95081e 0x9c24c84930012))) (q (q (w 0xb341e882ce807f 0xcb423b81b511e6 0x280c37a86bb081e 0x12740bc817f02de) (w 0x1c24c84930012 0xfc02d820e80db 0x34013802500da 0x230c16781c08103)) (q (w 0xfd415f8275061e 0x4fc54a832d150a 0x1b401f8081081e 0x122401383dd004a) (w 0x3424c84930012 0x7b40094025800e 0x34012880d0336 0x138c36140138912))))))) (q (q (q (q (q (q (w 0x12240068025101a 0x27409540138026 0x9603b815902ae 0x1bc201fc07b0dc9) (w 0x662036c0870376 0x85c3088a0d037e 0x1ee0c083c1089a 0x18dc2f688a90109)) (q (w 0x44c03d40818c66 0x21c4018081060e 0x1ee05d8181032e 0x21c042c49d0e69) (w 0x2041218098816b 0x233c17281810176 0xc4c2f9867b0bd6 0x2660c080bb05ea))) (q (q (w 0x18e431182430695 0x21c33d80511006 0x1ec04c84ab141a 0x1b405d8181016a) (w 0x21c433407b8782 0x1ef203dc07b0133 0x271c59481750592 0x16942ba850f025e)) (q (w 0x1ec3e387c5111e 0x1ee1ff81230886 0x21ac069c0870f91 0x93403dc44f00f6) (w 0x227c0b882f481b3 0x19c431c85f30c46 0x2ec2558a0d0cf6 0x2e408e40e18302)))) (q (q (q (w 0x18cc1b3889f0bda 0x8041f3818d0c62 0x6040cb860f0c9e 0xedc07040e98176) (w 0x93409180b501d2 0x42e043880307fe 0xd9c46781ad0481 0x2c14184899f0c62)) (q (w 0x1fd432782011182 0x4460c080bb076e 0x2d416f82e501c2 0x48c22684450216) (w 0x21c40183ff049a 0x21c0dd86f101b2 0x29fc45640998132 0x90c43040b58302))) (q (q (w 0x18e42f986230182 0x283433d804f00a2 0x3660c080bb0956 0x42e05d80b50782) (w 0xb8c085849d0e5d 0xf9a05ac0bb016a 0x14431c85f30182 0x12ac506867b009e)) (q (w 0x217c0c080bb0782 0x364221807b016a 0xf0422180b510be 0x33c36840b580f6) (w 0x29fc18240c1893a 0x5d4255867b0c72 0x3661e084430182 0x30606c82e30181))))) (q (q (q (q (w 0x18dc47f88a90051 0x212014c0bf0c66 0x2fe05a807b0182 0x17dc4c685ff0049) (w 0x18541ce806b0cf6 0x85c10086cd0266 0x4d425182130436 0x96154817510be)) (q (w 0x154411089510461 0x18dc44f86931152 0x9454686310c6a 0xd640cb88ad0552) (w 0x9206cc1750782 0xa418383050542 0x15fc05f817501b2 0x304378844d088a))) (q (q (w 0x2643d8835900f6 0xb8c0424025816a 0x2d406080250053 0x15ac42a402580f6) (w 0x1f14433807b8006 0x9604c8025016b 0x2fe3e380f30f69 0x3060c08a7f15c5)) (q (w 0x30417180f31405 0x18e449c80968183 0x19ec0c383d100ea 0x175425587790d9a) (w 0x1d61ce83b70d5a 0x18c40cf889f0171 0x23041f3818d0316 0x221c307864f0402)))) (q (q (q (w 0x2ec0cb844d088a 0x2e60c08ae30552 0x1cd203ac49500e9 0x2e41db807501c2) (w 0xa440b885f0302 0x2fc3d884430182 0x3cc06786e28053 0x2e60cd81a280eb)) (q (w 0x2fc0148075102e 0x26405a80250132 0x1264105888e804b 0x18e431182428053) (w 0x1f1c05281a280eb 0x6ac22180250052 0x29b2012c007004a 0x10c0d9409990ea))) (q (q (w 0x10841e189ae8087 0x20a205ac8170d9a 0x288a05fc0250086 0xf9c1728369160a) (w 0x214110867b0c72 0x219c332866b0c7a 0x217c54b86f10302 0x15fc291845b1052)) (q (w 0x2fc401885f026a 0xdfc0d940c1804a 0x15ac3e340c18182 0x1f402c838c81b3) (w 0x6e412881410362 0x13f4293820d0d8e 0x5242ba84a306e2 0x2d40d980071052)))))) (q (q (q (q (q (w 0x2a5c37881810292 0x57c04a40e19052 0x44c150886f042e 0x18e42ba8305060e) (w 0x70a04ac4ab0cf6 0x157411a84d70806 0x17c081859904b2 0x40c0eb81b28207)) (q (w 0x1cd417187c7086e 0x133404a82db093a 0x1bc40c083dd01c2 0x52440b83c1152e) (w 0x10d400388671052 0x9422180c106da 0x110c0144095817e 0xc12060c095017f))) (q (q (w 0x19ec4ba863905b6 0xf0446a84ab0a66 0x3cc2d288271012 0x143c492829f02ea) (w 0x110c070c88f14fa 0x9601280950182 0xe540978391111d 0xf040b584aa8207)) (q (w 0x19ec1a88a528217 0xf0408584ab067e 0x30408180248217 0x45a012c443012a) (w 0x17cc03a81670696 0x1cd433d80510c72 0x217c24e84ab141a 0x256059817b1006)))) (q (q (q (w 0x30605982ab11ed 0x2b6a081c6231115 0xf0438883ff012a 0x10c4338149102e) (w 0xa440dd813a8227 0xe441ab86c70ac2 0x704356866103d2 0x31c06284930752)) (q (w 0xfd41fb89b50aea 0x25437840c587ba 0x205c1e08113018a 0x10c43387110292) (w 0x110c38884511052 0x14b41474095804a 0x29f42d2812f00ae 0x2fc02bc003111e))) (q (q (w 0x25401282ff0886 0x15e0148056804b 0x25600483570141 0x20a438881b70de1) (w 0x166c2d0800e8143 0x962007c00705e6 0x25fa05fc235037a 0x1432089c8ad0696)) (q (w 0x193c3a58a1f1156 0x77c08980ab0b86 0x1f411981dd02b6 0x16408a809104b2) (w 0x3c05f81c10066 0xe4c42780b5033a 0x27141068391070e 0x21ac156880310be))))) (q (q (q (q (w 0x124c0d988170302 0x49a007c0070932 0x17c4454811d143e 0x8f44bf862101c6) (w 0x10140e5800f014e 0xab4401885f0366 0x1cd440b818110d6 0xce0ea89ee801f)) (q (w 0xcc071805306cd 0x17b44548a1f0c9e 0xab428686330c6e 0x114c00740338302) (w 0x2843888829088e 0x94435844f08ae 0x2d2007c6090886 0x6441c983870122))) (q (q (w 0x10402382330062 0x201c52981eb008a 0x43c0d9849902ba 0xcc16d80070926) (w 0x182424e8735001e 0x114c401885f102e 0x6044148711088e 0x21ac22784570142)) (q (w 0x1ab2007c443004a 0x126424982cb11e6 0x3a018c40f0eb6 0x20a42218031014a) (w 0x21ac22b8711089e 0x3440f7400f804a 0xc61ee83ff0de2 0xd0c03c86130311)))) (q (q (q (w 0xc2410c82010e96 0x19d431c88ff0d26 0x215c16f867b0ce6 0x2c72020c80310be) (w 0x72c0e080210156 0x8611a823b047a 0x964403840502b9 0x200c0d984930042)) (q (w 0x18541ce804100be 0x188c18482190402 0x1f1c255867b0c72 0xb6c17182e505be) (w 0xab4401885f0066 0xc40c088670782 0x860428829102e 0x201c05388f70f8d))) (q (q (w 0x124c3568a5311e6 0x103c0ba8499036a 0x842078a71010a 0x111c4148711001e) (w 0x113c22b82ad08a6 0x3e012844310d6 0x21c3e2810b0f69 0x29c1ca831f0822)) (q (w 0x280406888f91402 0x1ccc08587228043 0xab420888f70da2 0x41c01084a3020e) (w 0x29c1ca831f0946 0x8624e8a0101a2 0x1bd447b80870dfd 0x8424e82ff0212)))))))) (q (q (q (q (q (q (w 0x861568a01014e 0x82019c32d025d 0x110c1ca803308ae 0xbf40c0810a8043) (w 0xcc010881910d2 0x1044500831f014e 0x1fa010c443072a 0x113c06d80870ad6)) (q (w 0x86012800f0042 0xc42c856b01a5 0x55400780250042 0x2ca4097400f801e) (w 0x169406b85750b4a 0x8620883dd0aea 0x3a417282df0221 0x21c0f34025876e))) (q (q (w 0x3c019c003107e 0xcb404a40418912 0x37c0f583a9065e 0x28044da800b013e) (w 0xc1ee83950822 0x3c24488468017 0x216c427400f8082 0x1f5422787e28083)) (q (w 0x3ac14c40458fa2 0xa7c3e880870f5e 0x29f401080d5128a 0x110c015802900ae) (w 0x2c01f4021801e 0x110c01086dd1226 0x1604017400b801e 0x1ebc075897f022e)))) (q (q (q (w 0x29c33087d7010e 0x25142498499063e 0x1141ca8a0101aa 0x17ba010c4430fc6) (w 0x25fc08b82a7039a 0x8601580208053 0x2c010802b0db9 0x2e00781e1001e)) (q (w 0x8601180890d79 0x110c2d785750086 0x15fc005800f0fc2 0x244c3884023800e) (w 0x20a422187e108a2 0x2c00788470046 0x12840cf811a8047 0x1b342108742805f))) (q (q (w 0x103c538403f902e 0x874041803e808b 0x170446086190e62 0x2c6c50381fb0a3a) (w 0x19c433a88770d26 0x1cd40b788d50956 0x200c42f800f093a 0x144422384530de2)) (q (w 0x205c43383c1109e 0x115c388806f008a 0x8c435844f1052 0xfe221800b108e) (w 0x29c4e283330365 0x12ac33d85f3022e 0x1cd4075816f1052 0x11642388670782))))) (q (q (q (q (w 0x281c2a581fb0115 0x1a4c33d829b1636 0x17ac2f785f310ee 0x4aa023c5110782) (w 0x17fc43b81531636 0x18433d867100ee 0xdbc2fa839d0442 0x2ac0c983630002)) (q (w 0x45c366804d009e 0x56c02380630236 0xd64022884f0a22 0x219c388880310be) (w 0x3ac423816f10d6 0xec401440018e6a 0x1fac05381af06d6 0x58c479832d10ae))) (q (q (w 0x124c42786ad0336 0x3bc20781b50932 0x200c2218001102e 0x5bc433844708a6) (w 0x1bc406687c701d6 0x1c4401f849d0e6a 0x21ac227882908ae 0x3c3f088470046)) (q (w 0x33406c40018016 0x4011c0a510ae 0x1224005800f0fc2 0x213a000c00f111a) (w 0x3fc40b8511065e 0x19c441486b3123e 0x1a7c18c82550c46 0x16bc2ba80208017)))) (q (q (q (w 0x1c2bf82ff1052 0x8624e89f4801f 0x2cc0bc8001001e 0x1c4442386f105d2) (w 0x5e4000800a801f 0x205a005c2b70166 0x2c433402985b2 0x1c44423800f10d6)) (q (w 0x12640d4400b8de2 0x5e40008020801f 0x3c41482e90166 0x2c38888470de2) (w 0x144447580fe8017 0x401480ef109e 0x21ac15b80b302f2 0x211c37887110016))) (q (q (w 0x95c39a400b90ce 0x2ec4238001093a 0x1bc40058a611052 0x5bc042400b85d2) (w 0xa63b784288043 0xb9c12781ff02b1 0x46c06184a10c22 0x17cc2ff8877075e)) (q (w 0x19ec33880ab0c4e 0x3ac1e0891f020a 0x424e87350296 0x1bc4433880310be) (w 0x21ac37881a30042 0x8c17488470016 0x11dc23280088017 0x10841e1895c8013)))))) (q (q (q (w 0xf9a010c8170d9a 0x394028854510c2 0x41403a811d0136 0x17cc31c83c10302) (w 0x12011c7b30cf6 0x594515856b042e 0x17cc05b80ab010a 0x1ecc33d86390c4e)) (q (w 0x219c40b80230302 0x217c40188470fc2 0x66c42b40058002 0x1bc405c8004807f) (w 0x19c39a40058016 0x47401a8051093a 0x17cc0c0810500ea 0xf043d9867b0c72))) (w 0x211c3f0881710ce 0x116000885f1006 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,118205553811509),(1,2040039),(2,614090803299835196613148991541),(3,163),(4,121510330744989),(5,74961665925832063669174325),(6,14429397065),(7,1139542661952889045),(8,10268852361),(9,1761401),(10,16711860310),(11,1139534415145738326),(12,71947000852865516886935463218454405140),(13,1261025489527685125),(14,1253428),(15,100065759518744),(16,5030532801247085578852962087936020),(17,153825244086829870207533310045100764766228),(18,1260136399559269761636000393099214843906613273),(19,1736825),(20,4237642504136405632160709616631115740392931372),(21,2040001),(22,9335169477575558488117),(23,8052809881137044397161287738605572),(24,74961518351890469444583448),(25,16711942240),(27,2039860),(28,9961593105865477586959),(29,10330505465492771381255),(31,136352931709030),(32,97025447636023993778970684),(33,9335169526510202298488),(34,41210936202299393203136802268477857812),(36,16644751553),(37,8523301086194899755143),(42,309521583996829989213860782105),(45,1499188),(46,564561111289226873199542313024),(50,5030552625516973389041000359534712),(52,5192923331761462150471320662720669),(53,10268844169),(54,12281905176),(57,71334740884036637108084869),(58,15975173130948329078804),(61,136905304703031),(64,794789545334485120562950823961),(66,136353871233054),(67,2039991),(69,58488567378209362339718681320772436000),(70,7637744768020833730696),(71,5111761502976050173704969630416949),(73,7932964726392956125217),(76,240180014953576495066407682068),(81,252565763055637102942576877574),(82,1974503),(86,1974473),(87,2040037),(96,19647073949294206656946201),(98,5132063714482248206510479817769013),(99,9150553418602596302968),(100,517280375533245178580447869423022504034310),(101,126039667306772343313571913),(102,1581239),(103,2039961),(106,7932964726392955871257),(107,5192923331761425220960975106777298),(108,136351656640615),(109,116556286443604),(110,3579060206902842753046),(112,5132066196407103449296211651756097),(119,136354811420792),(120,391853301903335431),(121,2040009),(122,212945636025492529259076435972),(128,15436529785),(129,1950094376336334873),(130,29319845686869884097708052),(134,9150296712871999447073),(140,34154847935009854549311505),(143,34155733401262083918848032),(144,37783101282034714451451936),(148,1139537709519003701),(150,9150287705672744706081),(152,14362550393),(155,2150175606465101724096830399414301),(162,626459623230327427493937692812),(163,1892581),(164,1139542661550219465),(166,1139532215585316948),(167,1581108),(170,2040049),(176,37783101264009320020279328),(178,11806208971389683359769),(184,254447438494006092497924071500942832394249528083144713),(190,1878069768452743188),(193,563009333559517216),(194,508960088569380881),(205,1892553),(208,32040297616812779986280454),(209,136354877866039),(211,626472621212277855036726550648),(217,136353871921272),(221,1499289),(232,32038858770779428822024222),(237,9335020892328060756020),(244,8523368657784918974599),(245,69521204589672051367919750),(249,76473081499814375541981341),(254,29231426697018210614844962595620083348570378592281),(256,2292174755704676234238833057022001),(257,164715443085290855435465145809584324288532),(259,1711506409751666741),(272,1585329197751590944),(278,139100905775156),(296,1080981019094589574),(304,8117535783463230349364),(311,131955757621360),(312,1013428127953821748),(321,8117535783463565893684),(329,1080985420899664029),(330,131951194325124),(348,307041168527758110209454997532),(362,117657945710616),(363,187470759501844),(364,37783101264017566357487648),(378,10330559516384881221654),(380,37782510945682611908288544),(402,37782916796576828725043232),(403,1878056576125411405),(412,7895909108658213396501),(421,2150098845719631791801134525636612),(429,4612122903329061986333),(433,15089733919008555704326),(439,15053020595190753755202),(460,119687825583426245512011807),(479,12987016787981436035104),(499,1000352269977598010409617891360),(523,12987070831176427577376),(574,130568600713360667660787765),(645,1585388571379499040),(646,96718677692073663508422681),(653,1603350193599258697),(656,1585320401255964704),(674,1823994134176776196),(729,3416421),(737,1787965337157812228),(752,3350799),(758,3449113),(761,3547417),(764,27807507699133690547486740),(766,3383583),(773,30830043577577798159613956),(776,1783483730447679532),(785,3547445),(786,3383607),(796,3547457),(799,15975173132047370936345),(803,24181209923189713613799432),(812,34155733486841473699938324),(817,3579060207452397240342),(823,37782916796576829731733536),(838,4169401060404111065105),(841,3481969),(854,1117012568181407864),(873,5111721883152247919017174500581509),(899,4464621025926817783833),(903,1711436585125814331),(932,11806353092076257116189),(933,14610298723676822274079),(951,1711436585126076507),(984,1491011),(985,106389641527147772022104089),(1006,564566552341255224669725327508),(1078,11806208974138932191261),(1083,3416445),(1086,15975159608603635302422),(1091,123314344747336099095494722),(1094,10268639296),(1098,3121473),(1103,3416405),(1108,3514721),(1128,136349710483510),(1129,9445872508949925167261),(1130,4169459615997507534880),(1136,29319845709414273399390228),(1137,4612122914324849532953),(1140,139103322153148),(1147,19647258425753687946420244),(1153,34155733486834876428845064),(1155,194072191664188),(1157,229256563884092),(1163,10330469431197724491796),(1166,1531274456545533977),(1167,12987016787981905764384),(1173,4612172442924828983328),(1175,14020088505352482988085),(1189,279804977834523939713378205728),(1190,136350113136736),(1204,14905446628856040955950),(1215,2213847997219260776468),(1219,959367336615452819),(1225,29319845709414272392757277),(1229,186926976696405),(1247,168797668150216573936684183442075429158916),(1279,4612172442925433061408),(1283,13577366650332836921392),(1284,29319587319862861882433561),(1295,1585320400450560032),(1297,11806425149670160703520),(1301,11437274089914821238809),(1313,1589824000480419869),(1341,9335178530960543547549),(1347,1585320401322909727),(1349,309519165702428384634585186336),(1350,11806353092075787255839),(1357,11806208974138932191257),(1362,126458870366263),(1366,11806479192865823432736),(1372,14362787961),(1374,16644751542),(1377,123159664599136),(1389,977398225181523992),(1390,9150292209824074612856),(1401,136351656902680),(1403,954848886466486293),(1409,11806479219254303899693),(1412,11806353092076257017881),(1418,15436529751)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x13c08d803d1205 0x1d2c4b48a22807b 0xf9c24e873505ca 0x2ac01e85450b86) (w 0x17cc0c08045016e 0x219c3d9867b0c72 0x200c42387e1102e 0x11f201ec00110be)) (q (w 0x213c0a4886b0032 0x200c42f800101de 0x6637880b310ce 0x6441482d71239) (w 0x1bc400082ab0166 0x213c28883248033 0x40d380ef10d6 0x211c3f088670302))) (q (q (w 0x12b42908024808b 0x472012c181077e 0x188c44f82f502e2 0x19ec33886390be6) (w 0x127439a8025804a 0x1c4402288290176 0x1f1c01e83590032 0x217c0008867000a)) (q (w 0x2c3f081811006 0x212002c8470de2 0x1c443f081810182 0x2742fc40198de2) (w 0x19ec253403d81ea 0xf2022c0010be6 0xf6401800107fe 0x18e403a834b0e91)))) (q (q (q (w 0x14401e84a70cf6 0x11448b811d006a 0x604401885f0002 0xd63f080b30556) (w 0xf60c08001094d 0x2c38880190069 0x6640b88470de2 0x21ac15689070079)) (q (w 0x211c3f080010086 0x234c1eb8068806b 0x15d424986ad0a4a 0x8443585a70932) (w 0xd441480bb11c6 0x211c3f081810002 0x2c0028019000e 0x122400280ad0de2))) (q (q (w 0x1e00381f2800b 0x35a005c88d0009 0x1b4c0634019801e 0x2b6c1ee81eb0926) (w 0x860a383ff021e 0x2b6c2568a431051 0x14087800107fe 0x140d188d0806b)) (q (w 0x20a400780c4807b 0x104436400f800a 0x21ac0f487350042 0x20a400783dd093a) (w 0x1400080351326 0x2c38882ab02f6 0x211c43388170782 0x3e00288d1007a))))) (q (q (q (q (w 0x14444368895125d 0x52424e886b0e6a 0x219c00080ef109e 0x23dc04240218556) (w 0x5ec0108829017a 0x2c00788d10556 0x12240028711108e 0x12741ad8734801f)) (q (w 0xf4052800e8043 0x19c40a380ca801f 0x127439a8175095a 0x1401e84131052) (w 0x211c43383c10016 0x1f1a01ac001102e 0x19ec31c81bb151a 0x5d40028001095a))) (q (q (w 0x126414980308083 0x3c002810f1052 0x63c4cd81248063 0x19c4366889f00d6) (w 0xc402084ad0436 0xd424e873502ea 0xf0400780050002 0x211c005881710ce)) (q (w 0x2340a283da8063 0x2ab4109886b012e 0x18e40c78071151a 0x12b4346867b0d9a) (w 0x1f1c56e817505c6 0x3ec06387350022 0xc407c80f701fa 0x443383c10016)))) (q (q (q (w 0x211c40b800f000a 0x14052803c800b 0x1601e819b0912 0x21c3e880230f6d) (w 0x209c41187e90056 0x60401580928017 0x2e32c800a801f 0x1f12008c0050002)) (q (w 0x44018c07b010e 0x14208800f0023 0x38424c814c806b 0x1f4201ec02b0fa2) (w 0xf0405d802b05f2 0x60401587d08083 0x209c01e882b0082 0x401a8af70176))) (q (q (w 0x7a01ac0050822 0x1400186eb00da 0x1201ac035003f 0x15ac407402b8056) (w 0x127401287228087 0x4007802b0f9e 0x2ec40a88110fca 0x1b8c00284111012)) (q (w 0x10540194025806a 0x62012c005004a 0xf200cc57507ba 0x640088af70176) (w 0x142d2800f015e 0x5f43e4400f804a 0x1ecc33887b10046 0x6605780048023)))))) (q (q (q (q (q (w 0x21dc349851b0051 0x19d415382b50b66 0xf0448f8a8b0ce2 0x1f8c3eb80d50a22) (w 0x8e00187cb0fb2 0x1f72008c0870021 0x81c00880a70932 0x8c3d9867110ee)) (q (w 0x1f42008c49307ba 0x20aa011c7e300ba 0x60400580bb0082 0x6401580110046) (w 0x3c01280050002 0x600f80050062 0xc04380430f69 0x1eea000c001000a))) (q (q (w 0xc0438489154a 0x12000c001000a 0x140798001019e 0x40aa80048003) (w 0x1f82002cabd0003 0x20e2005c005019a 0x25fa007c0010ad2 0x3c406e836f06c6)) (q (w 0x86406481d08023 0x21dc286830903ee 0x3b407386390c46 0x12ac008867b0ce2) (w 0x217c401844701e2 0xf0412680011072 0x604156886702c2 0x604433881705b2)))) (q (q (q (w 0x4a443582ad000a 0x1bc400580011072 0x23c1e880728023 0x12c0c386ad052a) (w 0x6624b8987093e 0x604485863103f9 0xe8c46a401f8a22 0x60400f83b70cc6)) (q (w 0x29c00c87350a22 0x215c42f880312fe 0x3bc42785110306 0x1b340c088e31052) (w 0xbfc43582ad030a 0x7e43380011072 0x1cd402582510031 0x614366801f01da))) (q (q (w 0x110c22984570e22 0x20a415682ff000a 0x4a443586f111c6 0x219c00580011072) (w 0x19200cc8570022 0x2a1c1098735130e 0x40c45483090e22 0x1acc35886cd0c72)) (q (w 0x19bc2c483b1078e 0x3bc42785110032 0xab447188290022 0x219c42b812910d6) (w 0x2c0c080011072 0x4600780050de2 0x66000802d1071 0x27fa008c0111299))))) (q (q (q (q (w 0x213c288892b0732 0x2dc05585c3028e 0x1cd4086897f01e2 0x20e442f88030022) (w 0xab400086f110ce 0x215c005801910d6 0x4439a400b902e 0x1bc441c800b01da)) (q (w 0x3c42b819b0002 0x3e05288568017 0x441c800b0ad2 0x52002c0050376) (w 0x140018001162a 0x404380048003 0x40098ab88003 0x33438387d28007))) (q (q (w 0x400180130aca 0x160098abc8007 0x4009800304dd 0x40098ac28007) (w 0x400982d50006 0x20ec00b87d28007 0x80c00383388017 0x1c9c54d816d0f72)) (q (w 0x2c4748491053e 0x15c435286391076 0x400987ed1066 0x2e2488002800f) (w 0x15bc02a80490fa5 0x1c9c00080131066 0x1c00580010026 0x4c01380031062)))) (q (q (q (w 0x158c00040038002 0xe00085650006 0xc13780130001 0x4c16a40038002) (w 0x20c2001c0030002 0x4c3dc4007801a 0x405280068017 0x360098830800f)) (q (w 0x42b280070005 0x1e009882c8007 0xe00085630005 0x340cd80131015) (w 0x42b280010006 0x2001c0010ac6 0x400980030262 0x41168a7a8003))) (q (q (w 0x36000814e8007 0xda008c00100b5 0x159c0d140138002 0x343f04015828e) (w 0x19ec2858260801b 0x46c32385f3063e 0x5e00080eb02de 0x442b280150015)) (q (w 0x5402d87c68017 0x2e00980010016 0x56000801d15e5 0x88401c85e1110d) (w 0x17cc2fe867b02a2 0x60408b80990bd2 0x2a6a00cc2e301d6 0x415c401d8102))))))) (q (q (q (q (q (w 0x8e0008282803f 0x76a012c00104e1 0x1c42340018002 0x3642668100800f) (w 0x260048022804f 0x8e15282dd0609 0x22013c011004d 0x1400740098932)) (q (w 0x84388400f804e 0xc1c881b28043 0x1441c85750002 0x68431f867a8003) (w 0x59458182170116 0xe17181810046 0x281c20b8a1f0401 0x1a4c454870f0ede))) (q (q (w 0x18c431a863710ee 0x60400b804f0006 0x21ac04285110782 0x2400388170002) (w 0x213c42f87b1004a 0x5441c80270f8e 0x2c002800f10ce 0x14013803e8003)) (q (w 0xefc19386708007 0x21f433d4009889a 0x26fc00c40178442 0x3ac1718017088a) (w 0x28c47040198302 0xa2c00b80191296 0x1440278217003e 0x4643238b0903c6)))) (q (q (q (w 0x3ac171801d0102 0x241e083230242 0xc40b80850302 0x1f1c427885f0f62) (w 0x3c43380151072 0x1400080db026a 0x1a000c00b004e 0x20e400080038912)) (q (w 0x28240424001800a 0x52424480db000e 0x3c41c80270f8e 0x14000812d0e22) (w 0x5a004c015021e 0xba005c1370272 0x19ec05880a90be6 0x1844005891f020a))) (q (q (w 0x59415782a3042e 0xb8c07583c110da 0x47c054860a8017 0x28ac48b801b0076) (w 0x18bc31986250bda 0x1c04280eb0016 0x1f1c42f87b10912 0x4b43888867004e)) (q (w 0x205c007810f0002 0x20e400a886b0012 0x840014007800a 0x1f1c41c8001000e) (w 0x143e3856d000a 0x32000c0130022 0x4c0088001000a 0x0))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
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
  intro h20 h44 h58 h59 h64 h92 h111 h116 h122 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4096,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1142 21),(R (R (R Z2192 u41 41) u44 44) u47 47),Z3488⟩,⟨(R Z352 u69 69),(R u92 Z1441 92),Z2379,Z3782⟩,⟨Z551,Z1608,(R u116 Z2699 116),Z3946⟩,⟨Z796,(R u37 Z1907 37),Z3178,(R Z4025 u20 20)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4117,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1214,Z2262,Z3569⟩,⟨(R u65 Z440 65),Z1501,(R u111 Z2430 111),Z3862⟩,⟨(R u92 Z603 92),Z1724,Z2778,Z3968⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1962 37),(R u127 (R u111 Z3257 111) 127),Z4042⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4135,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1313 u25 25) u58 58),(R u101 Z2322 101),Z3651⟩,⟨Z481,Z1533,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3901⟩,⟨Z709,Z1770,(R u127 Z2850 127),Z3985⟩,⟨Z971,Z2028,Z3319,Z4059⟩⟩,⟨⟨⟨Z177,Z4157,Z177,Z177⟩,(R u92 Z1424 92),Z2359,Z3715⟩,⟨Z512,Z1558,(R u116 Z2678 116),Z3927⟩,⟨(R u111 Z763 111),(R (R Z1842 u44 44) u52 52),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4004⟩,⟨(R u21 Z1077 21),(R u121 Z2100 121),Z3390,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4103,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1159 85),Z2211,Z3500⟩,⟨Z384,(R u21 Z1449 21),(R u127 (R u111 Z2414 111) 127),Z3821⟩,⟨Z557,(R (R Z1632 u28 28) u64 64),(R u101 (R u85 Z2742 85) 101),Z3951⟩,⟨Z807,(R u101 Z1933 101),(R (R Z3184 u58 58) u64 64),(R Z4029 u20 20)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4121,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1227,Z2268,Z3602⟩,⟨Z460,Z1511,(R (R Z2459 u47 47) u64 64),Z3868⟩,⟨Z622,Z1732,Z2797,Z3972⟩,⟨(R u85 (R u65 Z875 65) 85),(R u111 (R u101 Z1995 101) 111),(R u127 Z3293 127),Z4046⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4139,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u92 Z1328 92),Z2333,Z3658⟩,⟨Z492,Z1541,(R u116 Z2583 116),Z3913⟩,⟨Z723,Z1796,Z2875,Z3989⟩,⟨Z982,Z2042,Z3325,Z4063⟩⟩,⟨⟨⟨Z182,Z4163,Z182,Z182⟩,(R u92 Z1428 92),Z2366,Z3747⟩,⟨Z517,(R Z1579 u63 63),(R u116 Z2682 116),Z3931⟩,⟨Z781,(R u116 Z1854 116),(R u59 (R u57 Z3013 57) 59),Z4011⟩,⟨(R u21 Z1084 21),Z2117,Z3432,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4108,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1180,Z2252,Z3521⟩,⟨Z402,(R u85 Z1478 85),(R u127 (R u111 Z2418 111) 127),Z3828⟩,⟨Z566,Z1659,Z2764,Z3958⟩,⟨Z815,(R u101 Z1937 101),(R Z3206 u122 122),Z4034⟩⟩,⟨⟨⟨Z87,Z4126,Z87,Z87⟩,(R u121 Z1271 121),Z2274,Z3615⟩,⟨Z470,Z1515,(R u111 Z2468 111),Z3878⟩,⟨(R Z668 u69 69),Z1753,Z2803,Z3976⟩,⟨Z903,Z2011,(R u127 Z3299 127),Z4051⟩⟩,⟨⟨⟨Z156,Z4148,Z156,Z156⟩,(R u92 Z1368 92),Z2342,Z3666⟩,⟨Z498,Z1545,(R u116 Z2626 116),Z3919⟩,⟨Z745,Z1808,(R (R Z2885 u52 52) u64 64),Z3995⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2050,Z3333,Z4068⟩⟩,⟨⟨Z284,(R u92 Z1433 92),Z2370,Z3759⟩,⟨Z521,Z1591,(R u116 Z2688 116),Z3937⟩,⟨Z785,(R u101 Z1889 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z4017 u20 20)⟩,⟨(R u85 Z1112 85),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3437,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4112,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1197,Z2258,Z3545⟩,⟨(R u1 Z408 1),(R u85 Z1490 85),(R u127 (R u111 Z2425 111) 127),Z3854⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 (R u65 Z1698 65) 101),Z2768,Z3964⟩,⟨Z819,(R u101 Z1941 101),(R u127 (R u111 Z3245 111) 127),Z4038⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4130,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1288,(R u111 (R u101 Z2304 101) 111),Z3619⟩,⟨Z474,Z1525,Z2541,Z3896⟩,⟨Z681,Z1758,(R Z2832 u63 63),(R Z3981 u20 20)⟩,⟨Z929,Z2020,Z3306,Z4055⟩⟩,⟨⟨⟨Z173,Z4152,Z173,Z173⟩,(R Z1393 u123 123),Z2348,Z3708⟩,⟨Z503,Z1550,(R u116 Z2674 116),Z3923⟩,⟨(R Z749 u47 47),Z1818,(R u121 Z2941 121),Z4000⟩,⟨(R u85 Z1068 85),Z2054,Z3351,Z4072⟩⟩,⟨⟨(R Z323 u5 5),(R u92 Z1437 92),Z2374,Z3763⟩,⟨Z545,(R u127 Z1598 127),(R u116 Z2692 116),Z3942⟩,⟨Z790,(R u101 Z1896 101),(R u121 Z3138 121),(R Z4021 u20 20)⟩,⟨(R u21 Z1132 21),(R Z2167 u122 122),Z3454,Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4097,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1144 21),(R u111 Z2201 111),Z3491⟩,⟨Z353,(R u92 Z1442 92),(R u111 Z2409 111),Z3783⟩,⟨Z554,(R (R Z1628 u28 28) u64 64),(R u37 (R u21 Z2710 21) 37),Z3948⟩,⟨Z797,(R u37 Z1910 37),(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z4026 u20 20)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4118,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1215,Z2265,Z3570⟩,⟨(R u65 Z441 65),Z1503,Z2435,Z3863⟩,⟨(R u92 Z605 92),Z1726,Z2790,Z3969⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1970 37),(R u127 (R Z3259 u123 123) 127),Z4043⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4136,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1314 u28 28) u58 58),Z2329,Z3653⟩,⟨Z486,Z1536,(R (R Z2567 u52 52) u58 58),Z3905⟩,⟨Z719,Z1771,Z2851,Z3986⟩,⟨Z972,Z2029,Z3321,Z4060⟩⟩,⟨⟨⟨Z178,Z4158,Z178,Z178⟩,(R u92 Z1425 92),Z2361,Z3716⟩,⟨Z513,Z1559,(R u116 Z2679 116),Z3928⟩,⟨Z777,(R (R Z1843 u44 44) u52 52),(R u59 (R u57 Z3001 57) 59),Z4007⟩,⟨(R u21 Z1078 21),(R u121 Z2102 121),Z3399,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4104,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1168 85),(R Z2220 u123 123),Z3505⟩,⟨Z396,(R u21 Z1455 21),(R u111 Z2415 111),Z3823⟩,⟨Z558,(R u92 Z1633 92),(R u101 (R u85 Z2745 85) 101),Z3952⟩,⟨Z810,(R u101 Z1934 101),Z3192,(R Z4030 u20 20)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4122,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1228,Z2269,Z3610⟩,⟨Z462,Z1512,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3874⟩,⟨(R Z643 u5 5),Z1737,Z2798,Z3973⟩,⟨Z883,(R u101 Z1997 101),(R u127 Z3294 127),Z4047⟩⟩,⟨⟨⟨Z139,Z4143,Z139,Z139⟩,(R Z1339 u122 122),Z2335,Z3660⟩,⟨Z495,Z1542,(R Z2592 u122 122),Z3914⟩,⟨Z724,Z1799,(R (R Z2880 u52 52) u64 64),Z3991⟩,⟨(R u116 (R u92 Z1024 92) 116),Z2044,Z3327,Z4065⟩⟩,⟨⟨⟨Z184,Z4165,Z184,Z184⟩,(R u92 Z1429 92),Z2367,Z3749⟩,⟨Z518,(R u127 Z1583 127),(R u116 Z2683 116),Z3933⟩,⟨Z782,Z1866,(R u59 (R u57 Z3014 57) 59),Z4012⟩,⟨(R u85 Z1108 85),Z2135,Z3433,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4109,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1182,Z2253,Z3522⟩,⟨Z403,(R u85 Z1481 85),(R u127 (R u111 Z2420 111) 127),Z3829⟩,⟨Z567,(R u37 (R u1 Z1666 1) 37),Z2765,Z3959⟩,⟨Z816,(R u101 Z1938 101),(R Z3207 u122 122),Z4035⟩⟩,⟨⟨⟨Z88,Z4127,Z88,Z88⟩,(R u121 Z1274 121),Z2275,Z3616⟩,⟨Z471,Z1516,Z2487,Z3879⟩,⟨(R Z670 u69 69),Z1755,Z2806,Z3977⟩,⟨(R Z904 u20 20),Z2016,(R u127 Z3300 127),Z4052⟩⟩,⟨⟨⟨Z159,Z4149,Z159,Z159⟩,(R u92 Z1370 92),Z2343,Z3668⟩,⟨Z500,Z1546,(R u116 Z2627 116),Z3920⟩,⟨(R Z746 u47 47),Z1811,Z2909,Z3996⟩,⟨(R u85 Z1060 85),Z2051,Z3337,Z4069⟩⟩,⟨⟨Z286,(R u92 Z1434 92),Z2371,Z3760⟩,⟨Z522,(R u127 Z1592 127),(R u116 Z2689 116),Z3938⟩,⟨Z786,(R u101 Z1890 101),(R u116 (R u92 Z3096 92) 116),(R Z4018 u20 20)⟩,⟨Z1129,(R (R Z2143 u44 44) u58 58),Z3439,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4114,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1202,Z2259,Z3551⟩,⟨(R u1 Z411 1),(R u85 Z1493 85),(R u111 Z2426 111),Z3859⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 (R u65 Z1703 65) 101),Z2770,Z3965⟩,⟨Z822,Z1957,(R u127 (R u111 Z3247 111) 127),Z4039⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4131,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),(R u101 Z2310 101),Z3620⟩,⟨Z475,Z1529,Z2560,Z3897⟩,⟨Z694,Z1760,(R u127 Z2837 127),(R Z3982 u20 20)⟩,⟨Z932,Z2022,Z3316,Z4056⟩⟩,⟨⟨⟨Z174,Z4154,Z174,Z174⟩,(R u92 Z1421 92),Z2354,Z3710⟩,⟨Z504,Z1553,(R u116 Z2675 116),Z3924⟩,⟨(R u111 Z754 111),Z1822,(R u121 Z2942 121),Z4001⟩,⟨(R u85 Z1069 85),Z2058,Z3352,Z4073⟩⟩,⟨⟨Z331,(R u92 Z1438 92),Z2375,Z3764⟩,⟨Z547,(R u127 Z1599 127),(R u116 Z2693 116),(R Z3943 u20 20)⟩,⟨Z793,(R u101 Z1898 101),(R u127 (R u121 Z3143 121) 127),(R Z4022 u20 20)⟩,⟨(R u21 Z1133 21),(R Z2168 u122 122),Z3458,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4098,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1157 85),(R u111 Z2203 111),Z3495⟩,⟨Z378,(R u92 Z1445 92),(R u127 (R u111 Z2411 111) 127),Z3810⟩,⟨Z555,(R (R Z1629 u28 28) u64 64),(R u37 (R u21 Z2716 21) 37),Z3949⟩,⟨Z804,Z1931,(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z4027 u20 20)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4119,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1221,Z2266,Z3572⟩,⟨Z455,Z1504,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3864⟩,⟨Z613,Z1728,Z2793,Z3970⟩,⟨(R u85 (R u65 Z868 65) 85),(R u111 (R u101 Z1986 101) 111),(R u127 Z3291 127),Z4044⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4137,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u92 Z1325 92),Z2330,Z3654⟩,⟨Z489,Z1539,(R u116 Z2568 116),Z3906⟩,⟨Z720,Z1774,Z2855,Z3987⟩,⟨Z980,Z2030,Z3322,Z4061⟩⟩,⟨⟨⟨Z180,Z4159,Z180,Z180⟩,(R u92 Z1426 92),Z2362,Z3742⟩,⟨Z515,Z1561,(R u116 Z2680 116),Z3929⟩,⟨Z778,(R (R Z1844 u44 44) u52 52),(R u59 (R u57 Z3002 57) 59),Z4008⟩,⟨(R u21 Z1080 21),(R u121 Z2106 121),Z3412,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4105,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1170 85),Z2250,Z3517⟩,⟨Z400,(R u21 Z1461 21),(R u127 (R u111 Z2416 111) 127),Z3825⟩,⟨Z559,(R u92 Z1644 92),(R u101 (R u85 Z2746 85) 101),Z3954⟩,⟨Z812,(R u101 Z1935 101),Z3193,(R Z4031 u20 20)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4124,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1230,Z2271,Z3613⟩,⟨Z463,Z1513,(R (R Z2461 u44 44) u64 64),Z3875⟩,⟨Z645,Z1749,Z2799,Z3974⟩,⟨Z900,(R u111 (R u101 Z1998 101) 111),(R u127 Z3296 127),Z4048⟩⟩,⟨⟨⟨Z141,Z4144,Z141,Z141⟩,Z1341,Z2340,Z3661⟩,⟨Z496,Z1543,Z2594,Z3915⟩,⟨Z736,Z1800,(R (R Z2881 u52 52) u64 64),Z3992⟩,⟨(R u116 (R u92 Z1033 92) 116),Z2048,Z3328,Z4066⟩⟩,⟨⟨Z186,(R u92 Z1430 92),Z2368,Z3756⟩,⟨Z519,(R u127 Z1586 127),(R u116 Z2684 116),Z3935⟩,⟨Z783,(R u37 Z1879 37),(R u59 (R u57 Z3015 57) 59),Z4013⟩,⟨(R u85 Z1109 85),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3434,Z4083⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4110,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1190,Z2255,Z3524⟩,⟨Z404,(R u85 Z1482 85),(R u111 Z2421 111),Z3830⟩,⟨(R Z586 u28 28),(R u37 (R u1 Z1672 1) 37),Z2766,Z3962⟩,⟨Z817,(R u101 Z1939 101),(R Z3209 u122 122),Z4036⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4128,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u121 Z1277 121),Z2276,Z3617⟩,⟨Z472,Z1518,(R u121 Z2516 121),Z3881⟩,⟨Z671,Z1756,Z2812,Z3978⟩,⟨(R Z906 u20 20),Z2017,Z3302,Z4053⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4150,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u92 Z1373 92),Z2344,Z3670⟩,⟨Z501,Z1547,(R u116 Z2630 116),Z3921⟩,⟨(R Z747 u47 47),Z1814,(R u121 Z2939 121),Z3997⟩,⟨(R u85 Z1062 85),Z2052,Z3339,Z4070⟩⟩,⟨⟨Z288,(R u92 Z1435 92),Z2372,Z3761⟩,⟨Z538,Z1596,(R u116 Z2690 116),Z3940⟩,⟨Z787,(R u101 Z1891 101),(R u127 (R u121 Z3132 121) 127),(R Z4019 u20 20)⟩,⟨(R u21 Z1130 21),(R Z2164 u122 122),Z3446,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4115,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1203 u20 20),Z2260,Z3564⟩,⟨(R u1 Z417 1),Z1496,(R u127 (R u111 Z2427 111) 127),Z3860⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 (R u65 Z1704 65) 101),Z2771,Z3966⟩,⟨Z826,Z1958,(R u127 (R u111 Z3251 111) 127),Z4040⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4133,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R u111 (R u101 Z2313 101) 111),Z3635⟩,⟨Z478,Z1530,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3899⟩,⟨Z697,Z1761,(R u127 Z2841 127),Z3983⟩,⟨(R Z959 u20 20),Z2023,Z3317,Z4057⟩⟩,⟨⟨⟨Z175,Z4155,Z175,Z175⟩,(R u92 Z1422 92),Z2356,Z3712⟩,⟨Z505,Z1554,(R u116 Z2676 116),Z3925⟩,⟨(R u111 Z757 111),Z1825,(R u121 Z2943 121),Z4002⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 Z2093 121),Z3357,Z4074⟩⟩,⟨⟨Z332,(R u92 Z1439 92),Z2376,Z3776⟩,⟨Z548,Z1600,(R u116 Z2694 116),Z3944⟩,⟨Z794,(R u101 (R Z1904 u69 69) 101),(R u127 (R u121 Z3144 121) 127),(R Z4023 u20 20)⟩,⟨(R u21 Z1140 21),(R Z2169 u122 122),Z3460,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4100,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1158 85),(R u111 Z2209 111),Z3496⟩,⟨Z379,(R u92 Z1446 92),(R u111 Z2413 111),Z3816⟩,⟨Z556,(R (R Z1631 u28 28) u64 64),(R u101 (R u85 Z2736 85) 101),Z3950⟩,⟨Z805,(R u101 Z1932 101),(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z4028 u20 20)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4120,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1225,Z2267,Z3579⟩,⟨Z459,Z1507,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3866⟩,⟨Z618,Z1729,Z2796,Z3971⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1988 101),(R u127 Z3292 127),Z4045⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4138,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u92 Z1326 92),Z2332,Z3656⟩,⟨Z491,Z1540,(R u116 Z2580 116),Z3907⟩,⟨Z722,Z1791,Z2859,Z3988⟩,⟨Z981,Z2031,Z3323,Z4062⟩⟩,⟨⟨⟨Z181,Z4162,Z181,Z181⟩,(R u92 Z1427 92),Z2365,Z3746⟩,⟨Z516,Z1570,(R u116 Z2681 116),Z3930⟩,⟨Z780,Z1848,(R u59 (R u57 Z3003 57) 59),Z4010⟩,⟨(R u21 Z1083 21),Z2112,Z3427,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4107,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1171 85),Z2251,Z3519⟩,⟨Z401,(R u85 Z1475 85),(R u111 Z2417 111),Z3827⟩,⟨Z565,Z1656,Z2753,Z3956⟩,⟨Z814,(R u101 Z1936 101),(R Z3205 u122 122),(R Z4032 u20 20)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4125,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u121 Z1265 121),Z2273,Z3614⟩,⟨Z469,Z1514,(R u111 Z2467 111),Z3876⟩,⟨(R Z666 u69 69),Z1752,Z2802,Z3975⟩,⟨Z901,(R u101 Z2000 101),(R u127 Z3297 127),Z4050⟩⟩,⟨⟨⟨Z150,Z4145,Z150,Z150⟩,(R (R Z1362 u25 25) u28 28),Z2341,Z3665⟩,⟨Z497,Z1544,(R u116 Z2623 116),Z3918⟩,⟨Z741,Z1801,(R (R Z2884 u52 52) u64 64),Z3994⟩,⟨(R u21 Z1046 21),Z2049,Z3331,Z4067⟩⟩,⟨⟨Z187,(R u92 Z1431 92),Z2369,Z3758⟩,⟨Z520,(R u127 Z1588 127),(R u116 Z2687 116),Z3936⟩,⟨Z784,(R u37 (R Z1888 u5 5) 37),Z3052,Z4014⟩,⟨(R u85 Z1111 85),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3436,Z4084⟩⟩⟩,⟨⟨⟨⟨Z35,Z4111,Z35,Z35⟩,Z1191,Z2257,Z3525⟩,⟨Z405,(R u85 Z1484 85),(R u127 (R u111 Z2424 111) 127),Z3832⟩,⟨(R (R Z588 u28 28) u44 44),(R u101 (R u65 Z1692 65) 101),Z2767,(R Z3963 u20 20)⟩,⟨Z818,(R u101 Z1940 101),(R Z3210 u122 122),Z4037⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4129,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1282,(R u37 Z2285 37),Z3618⟩,⟨Z473,Z1519,Z2537,Z3895⟩,⟨Z676,Z1757,Z2813,Z3979⟩,⟨Z927,Z2019,Z3304,Z4054⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4151,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u92 Z1375 92),Z2345,Z3672⟩,⟨Z502,Z1548,(R Z2646 u123 123),(R Z3922 u20 20)⟩,⟨(R Z748 u47 47),Z1817,(R u121 Z2940 121),Z3998⟩,⟨(R u85 Z1066 85),Z2053,Z3341,Z4071⟩⟩,⟨⟨Z300,(R u92 Z1436 92),Z2373,Z3762⟩,⟨Z542,(R u127 Z1597 127),(R u116 Z2691 116),Z3941⟩,⟨Z789,(R u101 Z1894 101),(R u121 Z3137 121),(R Z4020 u20 20)⟩,⟨(R u21 Z1131 21),(R Z2166 u122 122),Z3447,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4116,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1205 u20 20),Z2261,Z3566⟩,⟨(R u65 Z434 65),Z1500,(R u127 (R u111 Z2428 111) 127),Z3861⟩,⟨(R u92 Z594 92),Z1712,Z2777,Z3967⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1959 37),(R u127 (R u111 Z3253 111) 127),Z4041⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4134,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R u111 (R u101 Z2317 101) 111),Z3645⟩,⟨Z479,Z1532,(R (R (R Z2563 u49 49) u52 52) u58 58),(R Z3900 u20 20)⟩,⟨Z708,Z1765,(R u127 Z2849 127),Z3984⟩,⟨Z970,Z2025,Z3318,Z4058⟩⟩,⟨⟨⟨Z176,Z4156,Z176,Z176⟩,(R u92 Z1423 92),Z2358,Z3713⟩,⟨Z506,Z1556,(R u116 Z2677 116),Z3926⟩,⟨Z761,(R (R Z1839 u44 44) u52 52),(R u121 Z2944 121),Z4003⟩,⟨Z1076,(R u121 Z2096 121),Z3359,Z4075⟩⟩,⟨⟨Z343,(R u92 Z1440 92),Z2377,Z3780⟩,⟨Z550,Z1606,(R u116 Z2696 116),Z3945⟩,⟨Z795,Z1905,Z3158,(R Z4024 u20 20)⟩,⟨(R u21 Z1141 21),Z2170,Z3467,Z4095⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
