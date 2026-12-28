import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
import Mathlib
namespace Q7.Orbit123444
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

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
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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
private def s2474191 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260715) (lf 155653) (lf 155653)) (node (lf 127005338427555) (lf 12214403126) (lf 127005338427555) (lf 127005338427555)) (lf 98531217821735768159698950) (lf 123709622460577)) (node (node (lf 1433735) (lf 3539287) (lf 1433735) (lf 1433735)) (node (lf 11879702697) (lf 136354877866086) (lf 11879702697) (lf 11879702697)) (lf 8781650092566125297862) (lf 13355938164155175485482)) (node (node (lf 118209782145171) (lf 1089553) (lf 118209782145171) (lf 118209782145171)) (lf 12416639157) (lf 66526426882133) (lf 1085498367919390896)) (node (node (lf 4228112411) (lf 17046683655) (lf 4228112411) (lf 4228112411)) (lf 69823216672799) (lf 123709890977997) (lf 17249018081))) (node (node (node (lf 1597603) (lf 3506487) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 126456320278586) (lf 1400875) (lf 1400875)) (lf 58829979639883) (lf 811077)) (node (node (lf 3422724115) (lf 3457381) (lf 3422724115) (lf 3422724115)) (lf 3959840787) (lf 6107603027) (lf 8389501005)) (node (node (lf 84628054252200188107194376) (lf 14362001413) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12416524441) (lf 66526963769369) (lf 140754200232120)) (node (node (lf 53328528793625) (lf 16107315312) (lf 53328528793625) (lf 53328528793625)) (lf 12819341489) (lf 1826911) (lf 3482023))) (node (node (node (lf 1237127) (lf 3547567) (lf 1237127) (lf 1237127)) (node (lf 7315365933) (lf 117661971955796) (lf 7315365933) (lf 7315365933)) (lf 7315497029) (lf 130857387475110)) (node (node (lf 46732801187861) (lf 3473779) (lf 46732801187861) (lf 46732801187861)) (lf 101167217803412) (lf 12544182333624451366932) (lf 69826572574799)) (node (node (lf 120409073885339) (lf 17046683653) (lf 120409073885339) (lf 120409073885339)) (lf 11584834533905444192282) (lf 1117015867454570648) (lf 208915598639164)) (node (node (lf 3422871587) (lf 131951596797976) (lf 3422871587) (lf 3422871587)) (lf 1153025970829459632) (lf 140202833862871) (lf 3260687))) (node (node (node (lf 1286277) (lf 3178833) (lf 1286277) (lf 1286277)) (node (lf 7449600047) (lf 139652339056726) (lf 7449600047) (lf 7449600047)) (lf 7449747535) (lf 598057)) (node (node (lf 47830433718291) (lf 3441021) (lf 47830433718291) (lf 47830433718291)) (lf 101167352037526) (lf 103366625961301253300994070) (lf 140203773452495)) (node (node (lf 10805813403) (lf 14362001415) (lf 10805813403) (lf 10805813403)) (lf 16980091067) (lf 53332555817037) (lf 1153061708313116862)) (node (node (lf 99517413531813) (lf 138549740404776) (lf 99517413531813) (lf 99517413531813)) (lf 4899512387) (lf 53332689952801) (lf 3162395)))) (node (node (node (node (lf 548871) (lf 3457327) (lf 548871) (lf 548871)) (node (lf 8486285992611741450374) (lf 123157516910646) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 963883583311200390) (lf 9445746397716005126304)) (node (node (lf 1695919) (lf 3490139) (lf 1695919) (lf 1695919)) (node (lf 132503030833321) (lf 138554169589866) (lf 132503030833321) (lf 132503030833321)) (lf 53331750395977) (lf 1941613)) (node (node (lf 7896026202252887867526) (lf 11274616837) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12416639145) (lf 53332287348761) (lf 811091)) (node (node (lf 6375858207) (lf 12080021521) (lf 6375858207) (lf 6375858207)) (lf 12819325103) (lf 121510733455517) (lf 3187075))) (node (node (node (lf 172037) (lf 3359035) (lf 172037) (lf 172037)) (node (lf 58827831861283) (lf 138550948364346) (lf 58827831861283) (lf 58827831861283)) (lf 120410282221763) (lf 6644342821)) (node (node (lf 5570256915) (lf 3457383) (lf 5570256915) (lf 5570256915)) (lf 33538930286629) (lf 5839151171) (lf 132507057873069)) (node (node (lf 119307817394313) (lf 15033171973) (lf 119307817394313) (lf 119307817394313)) (lf 1531963) (lf 119311441764505) (lf 2072795)) (node (node (lf 10805829785) (lf 17046683665) (lf 10805829785) (lf 10805829785)) (lf 12819308705) (lf 69825498701911) (lf 3178761))) (node (node (node (lf 40134926082057) (lf 3227975) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879686309) (lf 128657088397396) (lf 11879686309) (lf 11879686309)) (lf 15906480331) (lf 843849)) (node (node (lf 117108257235091) (lf 3375481) (lf 117108257235091) (lf 117108257235091)) (lf 34638441930775) (lf 121510330671253) (lf 69826438324271)) (node (node (lf 837756402579759250) (lf 10201653272) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064504365) (lf 52233044189211) (lf 1153060608667254972)) (node (node (lf 11208532131) (lf 98967321215016) (lf 11208532131) (lf 11208532131)) (lf 1153024871049330848) (lf 122610245099727) (lf 3195157))) (node (node (node (lf 1679517) (lf 3162451) (lf 1679517) (lf 1679517)) (node (lf 12819243183) (lf 131956025983066) (lf 12819243183) (lf 12819243183)) (lf 6375989319) (lf 8120770601)) (node (node (lf 47832446984211) (lf 3359103) (lf 47832446984211) (lf 47832446984211)) (lf 31339772813353) (lf 12617996332616565440534) (lf 7584211053)) (node (node (lf 12684894365) (lf 15033171975) (lf 12684894365) (lf 12684894365)) (lf 12685058205) (lf 68725718605901) (lf 17249067257)) (node (node (lf 25841275035683) (lf 12080185396) (lf 25841275035683) (lf 25841275035683)) (lf 5167980613) (lf 12986944728738332016672) (lf 3178785)))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 1204357) (lf 1204357)) (node (lf 89462576903014139050622984) (lf 136351656640566) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 5973286983) (lf 876643)) (node (node (lf 401425) (lf 3375457) (lf 401425) (lf 401425)) (node (lf 3691421747) (lf 139654083887216) (lf 3691421747) (lf 3691421747)) (lf 101553901350691461298487312) (lf 7315742797)) (node (node (lf 31337759301653) (lf 12214255621) (lf 31337759301653) (lf 31337759301653)) (lf 136901614297257) (lf 53332287332425) (lf 2039929)) (node (node (lf 10671579287) (lf 1187912) (lf 10671579287) (lf 10671579287)) (lf 12819292319) (lf 139103322218701) (lf 3252619))) (node (node (node (lf 1220741) (lf 3522875) (lf 1220741) (lf 1220741)) (node (lf 1053937981860438178) (lf 14630469704) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1679437) (lf 7315431461)) (node (node (lf 84672462880915) (lf 3211631) (lf 84672462880915) (lf 84672462880915)) (lf 11363464596172608782356) (lf 102157552558725185994768402) (lf 139104396091565)) (node (node (lf 7969822190145161560200) (lf 15704342533) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33539064487979) (lf 136904298930389) (lf 2089147)) (node (node (lf 15100813469) (lf 102264782405656) (lf 15100813469) (lf 15100813469)) (lf 12685090977) (lf 69825364451415) (lf 3195149))) (node (node (node (lf 237585) (lf 3424585) (lf 237585) (lf 237585)) (node (lf 15906349229) (lf 139652204838996) (lf 15906349229) (lf 15906349229)) (lf 14832738501) (lf 8121016393)) (node (node (lf 117108525703317) (lf 3473785) (lf 117108525703317) (lf 117108525703317)) (lf 34638307581975) (lf 118761551593620) (lf 132507192090855)) (node (node (lf 2214830107) (lf 12080701492) (lf 2214830107) (lf 2214830107)) (lf 68723570860061) (lf 12765570287955625001034) (lf 210015244632126)) (node (node (lf 1351717) (lf 116559507521576) (lf 1351717) (lf 1351717)) (lf 5033746499) (lf 8265145767599913156766) (lf 3211543))) (node (node (node (lf 385041) (lf 3391829) (lf 385041) (lf 385041)) (node (lf 12819226791) (lf 126458870415456) (lf 12819226791) (lf 12819226791)) (lf 14027448519) (lf 61030211084331)) (node (node (lf 84023517546408279781031942) (lf 3473791) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 66524279136297) (lf 122060287959238) (lf 141303419363565)) (node (node (lf 14832607389) (lf 15704342535) (lf 14832607389) (lf 14832607389)) (lf 9298010295745849426076) (lf 53332555767837) (lf 141304224751857)) (node (node (lf 30239724199971) (lf 123157382692916) (lf 30239724199971) (lf 30239724199971)) (lf 112163408068740) (lf 123710025179345) (lf 3359011)))) (node (node (node (node (lf 1335431) (lf 3522869) (lf 1335431) (lf 1335431)) (node (lf 792726454291169416) (lf 116560715481146) (lf 792726454291169416) (lf 792726454291169416)) (lf 5973286921) (lf 6913024035)) (node (node (lf 1450129) (lf 3514795) (lf 1450129) (lf 1450129)) (lf 3959873587) (lf 1008921229322190992) (lf 8389533805)) (node (node (lf 48932092846101) (lf 589829) (lf 48932092846101) (lf 48932092846101)) (lf 16711622837) (lf 48933972287513) (lf 17181909208)) (node (node (lf 14966579351) (lf 14630469649) (lf 14966579351) (lf 14966579351)) (lf 105015911309471) (lf 8265136760400524181660) (lf 3326211))) (node (node (node (lf 188423) (lf 3211583) (lf 188423) (lf 188423)) (node (lf 3020251173) (lf 16107044936) (lf 3020251173) (lf 3020251173)) (lf 5436448837) (lf 131407143297191)) (node (node (lf 46732801122323) (lf 3482023) (lf 46732801122323) (lf 46732801122323)) (lf 103916265447573) (lf 51133264076821) (lf 1135037413930401964)) (node (node (lf 50031738707987) (lf 16643981317) (lf 50031738707987) (lf 50031738707987)) (lf 11584834534455804051498) (lf 1117015867454570708) (lf 1144052859522465978)) (node (node (lf 2617548835) (lf 119856968712216) (lf 2617548835) (lf 2617548835)) (lf 17248526497) (lf 123710025195735) (lf 3326221))) (node (node (node (lf 368669) (lf 3244363) (lf 368669) (lf 368669)) (node (lf 4228243499) (lf 128657222615126) (lf 4228243499) (lf 4228243499)) (lf 1695823) (lf 925769)) (node (node (lf 7822122132367603810436) (lf 3219847) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11437260579116744491030) (lf 52232775720983) (lf 132507192058031)) (node (node (lf 2214830101) (lf 589831) (lf 2214830101) (lf 2214830101)) (lf 11658900734477227884572) (lf 14967087323) (lf 1720444884026638398)) (node (node (lf 3020234789) (lf 126455112319016) (lf 3020234789) (lf 3020234789)) (lf 13356277955) (lf 1843297) (lf 3408153))) (node (node (node (lf 385055) (lf 3359063) (lf 385055) (lf 385055)) (node (lf 1450033) (lf 138553498501216) (lf 1450033) (lf 1450033)) (lf 16040714443) (lf 61030076801067)) (node (node (lf 100615985504407) (lf 1089543) (lf 100615985504407) (lf 100615985504407)) (lf 66524279119897) (lf 122060220711062) (lf 141303419347153)) (node (node (lf 2214846487) (lf 16643981319) (lf 2214846487) (lf 2214846487)) (lf 69823216705591) (lf 68725718556701) (lf 17249050865)) (node (node (lf 100617059377319) (lf 136351522422836) (lf 100617059377319) (lf 100617059377319)) (lf 47834058006599) (lf 123709890961617) (lf 3457321))))) (node (node (node (node (node (lf 548869) (lf 3309867) (lf 548869) (lf 548869)) (node (lf 127005875298467) (lf 116560447045686) (lf 127005875298467) (lf 127005875298467)) (lf 127007486173379) (lf 9445746397716005191888)) (node (node (lf 1695879) (lf 3359067) (lf 1695879) (lf 1695879)) (node (lf 132503030849705) (lf 138553901154406) (lf 132503030849705) (lf 132503030849705)) (lf 1712209) (lf 16040960235)) (node (node (lf 118209782210711) (lf 1187973) (lf 118209782210711) (lf 118209782210711)) (lf 101717107974313) (lf 48934106603545) (lf 9445818464107209818288)) (node (node (lf 6375596059) (lf 10200743953) (lf 6375596059) (lf 6375596059)) (lf 11732412989545260630046) (lf 139103322218715) (lf 17248952545))) (node (node (node (lf 873787397950718084) (lf 3522871) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 58827831877675) (lf 128655343566906) (lf 58827831877675) (lf 58827831877675)) (lf 58829979607107) (lf 811045)) (node (node (lf 5570207763) (lf 3506533) (lf 5570207763) (lf 5570207763)) (lf 1482805) (lf 5704933443) (lf 8389500973)) (node (node (lf 119309428007063) (lf 14362386518) (lf 119309428007063) (lf 119309428007063)) (lf 16711622825) (lf 66526426767385) (lf 140754200232120)) (node (node (lf 53328528777241) (lf 16643981329) (lf 53328528777241) (lf 53328528777241)) (lf 12819341473) (lf 53332690034775) (lf 3514795))) (node (node (node (lf 1368199) (lf 3457347) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307651620) (lf 119860995244116) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 7315628109) (lf 130857387475110)) (node (node (lf 83417800140907063963435012) (lf 3506547) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 103366241058964) (lf 12544200348022960848916) (lf 69826572574767)) (node (node (lf 120407194820755) (lf 17046741118) (lf 120407194820755) (lf 120407194820755)) (lf 12819341499) (lf 1117015867454554264) (lf 1711436585126035516)) (node (node (lf 6644097059) (lf 136349643374616) (lf 6644097059) (lf 6644097059)) (lf 1153025970829459616) (lf 123710025162911) (lf 3293455))) (node (node (node (lf 1417349) (lf 3211601) (lf 1417349) (lf 1417349)) (node (lf 91277957943850287122169894) (lf 123159932829786) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 5302214727) (lf 8121098313)) (node (node (lf 30238650343447) (lf 3473789) (lf 30238650343447) (lf 30238650343447)) (lf 855785096552431766) (lf 12617996333166656897046) (lf 140203773452463)) (node (node (lf 10537361557) (lf 14362402902) (lf 10537361557) (lf 10537361557)) (lf 103916399665325) (lf 68725987057755) (lf 17249067261)) (node (node (lf 774711505958748292) (lf 139649252048936) (lf 774711505958748292) (lf 774711505958748292)) (lf 46734412128323) (lf 12986944728738600517712) (lf 3195163)))) (node (node (node (node (lf 286739) (lf 3178801) (lf 286739) (lf 286739)) (node (lf 8486322024707295297670) (lf 126456051843126) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1035941177349128326) (lf 9445746397715736690848)) (node (node (lf 927837191354318982) (lf 3277149) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16174686381) (lf 139653681234026) (lf 16174686381) (lf 16174686381)) (lf 62128917192781) (lf 7584194667)) (node (node (lf 7896026205551422750854) (lf 11275378728) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12416639129) (lf 66526426882121) (lf 811059)) (node (node (lf 10805829787) (lf 12214255633) (lf 10805829787) (lf 10805829787)) (lf 12819325087) (lf 123709890928845) (lf 3195139))) (node (node (node (lf 303109) (lf 3391803) (lf 303109) (lf 303109)) (node (lf 10994736874783114616866) (lf 139650460008506) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 120410416439491) (lf 892997)) (node (node (lf 10134659219) (lf 3359083) (lf 10134659219) (lf 10134659219)) (lf 33538930286613) (lf 5839151123) (lf 139104127639757)) (node (node (lf 6789122479188201341064) (lf 15033475168) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 34638710399027) (lf 136904298930391) (lf 2072763)) (node (node (lf 123705863954585) (lf 92369177608216) (lf 123705863954585) (lf 123705863954585)) (lf 12819243169) (lf 53332690001951) (lf 3211529))) (node (node (node (lf 79791760533807327459983364) (lf 3342663) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12685025453) (lf 131955623329876) (lf 12685025453) (lf 12685025453)) (lf 14027432133) (lf 843817)) (node (node (lf 99516339626131) (lf 3408249) (lf 99516339626131) (lf 99516339626131)) (lf 31339772698647) (lf 120960776315076) (lf 69826438291535)) (node (node (lf 981871590655615122) (lf 11274616839) (lf 981871590655615122) (lf 981871590655615122)) (lf 33539064504349) (lf 51133398278219) (lf 2089087)) (node (node (lf 11476967587) (lf 100066832859176) (lf 11476967587) (lf 11476967587)) (lf 1597507) (lf 122610245099679) (lf 3227925))) (node (node (node (lf 1679533) (lf 3227987) (lf 1679533) (lf 1679533)) (node (lf 16040468655) (lf 136354072559706) (lf 16040468655) (lf 16040468655)) (lf 7449731143) (lf 1925227)) (node (node (lf 47832447049751) (lf 3383707) (lf 47832447049751) (lf 47832447049751)) (lf 31339772813337) (lf 122610110881991) (lf 62129856946257)) (node (node (lf 14832378013) (lf 15033491552) (lf 14832378013) (lf 14832378013)) (lf 16980091061) (lf 68725718605853) (lf 141304358904033)) (node (node (lf 30239321546787) (lf 116560312827956) (lf 30239321546787) (lf 30239321546787)) (lf 5704851525) (lf 12986944727638820388896) (lf 3211553)))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 1335429) (lf 1335429)) (node (lf 97318121824421) (lf 138550679928886) (lf 97318121824421) (lf 97318121824421)) (lf 5436416069) (lf 811075)) (node (node (lf 663569) (lf 3408225) (lf 663569) (lf 663569)) (node (lf 3959857203) (lf 138555109113976) (lf 3959857203) (lf 3959857203)) (lf 132505178595533) (lf 7315742765)) (node (node (lf 48929945346069) (lf 12214902838) (lf 48929945346069) (lf 48929945346069)) (lf 136901614297241) (lf 66526963769429) (lf 8120901689)) (node (node (lf 12819095707) (lf 14227767313) (lf 12819095707) (lf 12819095707)) (lf 17114325175) (lf 139103322218653) (lf 3260675))) (node (node (node (lf 1351813) (lf 3277117) (lf 1351813) (lf 1351813)) (node (lf 1053944578930204834) (lf 15033172040) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5436448843) (lf 1603340847549022244)) (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (lf 11363446580124630417428) (lf 1744981) (lf 1135039063399416012)) (node (node (lf 1269787) (lf 15704563818) (lf 1269787) (lf 1269787)) (lf 33539064487963) (lf 123709622493337) (lf 1925339)) (node (node (lf 15100813465) (lf 10201137176) (lf 15100813465) (lf 15100813465)) (lf 17248526521) (lf 69825364451407) (lf 3244301))) (node (node (node (lf 237573) (lf 3457353) (lf 237573) (lf 237573)) (node (lf 8707709976289488486564) (lf 119861129461846) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15906480325) (lf 8121016361)) (node (node (lf 117110136316053) (lf 3506553) (lf 117110136316053) (lf 117110136316053)) (lf 11437260579666835947558) (lf 120960574849172) (lf 132507192090831)) (node (node (lf 1946378261) (lf 12214255623) (lf 1946378261) (lf 1946378261)) (lf 68723570810925) (lf 12765570287955625000986) (lf 210015244501054)) (node (node (lf 29139809902627) (lf 117659019165736) (lf 29139809902627) (lf 29139809902627)) (lf 5570617411) (lf 9371954918371161129118) (lf 3227927))) (node (node (node (lf 253959) (lf 3424597) (lf 253959) (lf 253959)) (node (lf 16040452263) (lf 128657893703776) (lf 16040452263) (lf 16040452263)) (lf 14966989007) (lf 59930565173291)) (node (node (lf 87421443301523) (lf 3506559) (lf 87421443301523) (lf 87421443301523)) (lf 66524279136281) (lf 122060287959190) (lf 132507192107217)) (node (node (lf 8117414157133615939732) (lf 15704580202) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1564735) (lf 68725987057741) (lf 141304224751841)) (node (node (lf 56628540137507) (lf 126455917625396) (lf 56628540137507) (lf 56628540137507)) (lf 116561924366468) (lf 123710025179297) (lf 3424547)))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 1597575) (lf 1597575)) (node (lf 828755251310133384) (lf 117660227125306) (lf 828755251310133384) (lf 828755251310133384)) (lf 99135164195684672269221896) (lf 7181459523)) (node (node (lf 1712273) (lf 3375461) (lf 1712273) (lf 1712273)) (lf 3691405347) (lf 1080978823360118928) (lf 7584194605)) (node (node (lf 84628054252200188107210772) (lf 1089608) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 101716973658265) (lf 66526426865689) (lf 17181909176)) (node (node (lf 14966841503) (lf 15033171985) (lf 14966841503) (lf 14966841503)) (lf 140200551833775) (lf 9298167940976811278492) (lf 3350935))) (node (node (node (lf 319495) (lf 3277119) (lf 319495) (lf 319495)) (node (lf 7315234859) (lf 16643981384) (lf 7315234859) (lf 7315234859)) (lf 6241787981) (lf 15973802182)) (node (node (lf 29139004497941) (lf 3359091) (lf 29139004497941) (lf 29139004497941)) (lf 103915996881045) (lf 51132995510293) (lf 1957999)) (node (node (lf 10404224882845128286226) (lf 16644087928) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11584834534455804051482) (lf 1008925627905638552) (lf 2072701)) (node (node (lf 2885984291) (lf 123155503644696) (lf 2885984291) (lf 2885984291)) (lf 12416589985) (lf 123710025195727) (lf 3162383))) (node (node (node (lf 630813) (lf 3260747) (lf 630813) (lf 630813)) (node (lf 7449468971) (lf 131955757547606) (lf 7449468971) (lf 7449468971)) (lf 5436465227) (lf 925737)) (node (node (lf 7822230220957885309060) (lf 3375485) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 101717107859607) (lf 47834326425623) (lf 140203907735759)) (node (node (lf 4093911069) (lf 1105992) (lf 4093911069) (lf 4093911069)) (lf 12685107381) (lf 999920078253801626) (lf 17249067247)) (node (node (lf 3557105701) (lf 128654135607336) (lf 3557105701) (lf 3557105701)) (lf 13624729795) (lf 53332690051161) (lf 3424537))) (node (node (node (lf 647199) (lf 3408215) (lf 647199) (lf 647199)) (node (lf 26941189365801) (lf 139653010145376) (lf 26941189365801) (lf 26941189365801)) (lf 14966972615) (lf 13355938164705535475786)) (node (node (lf 118208171548823) (lf 1106053) (lf 118208171548823) (lf 118208171548823)) (lf 66524279021593) (lf 1777753) (lf 141303419347121)) (node (node (lf 4228128799) (lf 16644104312) (lf 4228128799) (lf 4228128799)) (lf 69823216705583) (lf 105180088500219139439820828) (lf 17249050849)) (node (node (lf 127005338443943) (lf 138550545711156) (lf 127005338443943) (lf 127005338443943)) (lf 56630687899719) (lf 141302345474265) (lf 3162411))))) (node (node (node (node (node (lf 155655) (lf 3457325) (lf 155655) (lf 155655)) (node (lf 127005875364007) (lf 117659958689846) (lf 127005875364007) (lf 127005875364007)) (lf 127008023044291) (lf 8302034753247350751392)) (node (node (lf 1433759) (lf 3391835) (lf 1433759) (lf 1433759)) (node (lf 16174686383) (lf 131957099724906) (lf 16174686383) (lf 16174686383)) (lf 53331750412361) (lf 131407546245291)) (node (node (lf 6715326495144419672198) (lf 10200743941) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107974297) (lf 53332287348809) (lf 1153054011731607728)) (node (node (lf 4228112407) (lf 11274616849) (lf 4228112407) (lf 4228112407)) (lf 11732696719070564040734) (lf 123709890977949) (lf 9482770506747171700960))) (node (node (node (lf 1089541) (lf 3178809) (lf 1089541) (lf 1089541)) (node (lf 58827026554915) (lf 131953878499386) (lf 58827026554915) (lf 58827026554915)) (lf 12175256455500821782594) (lf 7315677253)) (node (node (lf 1812127763) (lf 3408231) (lf 1812127763) (lf 1812127763)) (lf 33538661834773) (lf 5704933395) (lf 139104396091627)) (node (node (lf 88520954912905) (lf 14630469637) (lf 88520954912905) (lf 88520954912905)) (lf 16711622809) (lf 123709622509781) (lf 2089213)) (node (node (lf 10625473221738958618640) (lf 16644186232) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 17248542909) (lf 69825498701915) (lf 3547567))) (node (node (node (lf 1630343) (lf 3490115) (lf 1630343) (lf 1630343)) (node (lf 97318390292645) (lf 123159530176596) (lf 97318390292645) (lf 97318390292645)) (lf 100344827939109294114947140) (lf 925799)) (node (node (lf 83418980732527781374738436) (lf 3539315) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 846777897163456660) (lf 12544200349672429617172) (lf 69826438324327)) (node (node (lf 120409073901723) (lf 139271) (lf 120409073901723) (lf 120409073901723)) (lf 855787295844155546) (lf 1794139) (lf 17249050861)) (node (node (lf 6644129827) (lf 138548666662936) (lf 6644129827) (lf 6644129827)) (lf 1153025970829394080) (lf 140202833862863) (lf 3326223))) (node (node (node (lf 1679493) (lf 3260753) (lf 1679493) (lf 1679493)) (node (lf 11879702699) (lf 126458467762266) (lf 11879702699) (lf 11879702699)) (lf 6375989323) (lf 8121098281)) (node (node (lf 47830836387863) (lf 3506557) (lf 47830836387863) (lf 47830836387863)) (lf 104465886920854) (lf 12617969311018801217558) (lf 9372026984762365821102)) (node (node (lf 12684861595) (lf 14630469639) (lf 12684861595) (lf 12684861595)) (lf 103916399665309) (lf 53332555816989) (lf 141304358969585)) (node (node (lf 810742502000967812) (lf 100067638165556) (lf 810742502000967812) (lf 810742502000967812)) (lf 5704818755) (lf 12986944728738600517664) (lf 3244315)))) (node (node (node (node (lf 548899) (lf 3211569) (lf 548899) (lf 548899)) (node (lf 1384489) (lf 128655075131446) (lf 1384489) (lf 1384489)) (lf 4899528773) (lf 9445746396616225063072)) (node (node (lf 139273) (lf 3342685) (lf 139273) (lf 139273)) (node (lf 16174686377) (lf 136355548954736) (lf 16174686377) (lf 16174686377)) (lf 62128917192777) (lf 68727060930667)) (node (node (lf 1253401) (lf 12080021509) (lf 1253401) (lf 1253401)) (lf 16711622839) (lf 48934106505241) (lf 679987)) (node (node (lf 10805829783) (lf 12482723857) (lf 10805829783) (lf 10805829783)) (lf 17114325179) (lf 139103322218709) (lf 3219847))) (node (node (node (lf 565253) (lf 3440955) (lf 565253) (lf 565253)) (node (lf 102816082665643) (lf 14227767368) (lf 102816082665643) (lf 102816082665643)) (lf 1053955576194228418) (lf 892965)) (node (node (lf 10403094675) (lf 3391851) (lf 10403094675) (lf 10403094675)) (lf 31339638464533) (lf 6107586627) (lf 139104127639725)) (node (node (lf 7969822190145161576596) (lf 15435874309) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34638710399019) (lf 123709622509721) (lf 2089195)) (node (node (lf 15100813471) (lf 98966247473176) (lf 15100813471) (lf 15100813471)) (lf 17248542897) (lf 69825498701903) (lf 3227913))) (node (node (node (lf 684626317392527492) (lf 3375433) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12684992677) (lf 136353669906516) (lf 12684992677) (lf 12684992677)) (lf 14832771277) (lf 7584145481)) (node (node (lf 117110136283283) (lf 3424633) (lf 117110136283283) (lf 117110136283283)) (lf 34638307680279) (lf 990910679573102740) (lf 69826438291503)) (node (node (lf 981886983818403986) (lf 11275395112) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723570860085) (lf 51133398278171) (lf 69826438225983)) (node (node (lf 11476983971) (lf 102265856147496) (lf 11476983971) (lf 11476983971)) (lf 5033730115) (lf 140202699579599) (lf 3277077))) (node (node (node (lf 918828892453732484) (lf 3277139) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11745452199) (lf 138553095848026) (lf 11745452199) (lf 11745452199)) (lf 7449862223) (lf 61030211084387)) (node (node (lf 84022336846697872777953286) (lf 3408255) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 66524279136309) (lf 119311441649815) (lf 7584211025)) (node (node (lf 12684861589) (lf 15435874311) (lf 12684861589) (lf 12684861589)) (lf 16980091053) (lf 53332555767885) (lf 17249067249)) (node (node (lf 30239724216359) (lf 117659824472116) (lf 30239724216359) (lf 30239724216359)) (lf 5704884293) (lf 123710025212121) (lf 3277089)))) (node (node (node (node (lf 1597573) (lf 3473717) (lf 1597573) (lf 1597573)) (node (lf 6789194545579406164104) (lf 139650191573046) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5973286981) (lf 811043)) (node (node (lf 1187977) (lf 3440993) (lf 1187977) (lf 1187977)) (node (lf 3557187619) (lf 139654620758136) (lf 3557187619) (lf 3557187619)) (lf 132506252353743) (lf 68726792478797)) (node (node (lf 31338296188951) (lf 12482723845) (lf 31338296188951) (lf 31338296188951)) (lf 12416622761) (lf 53332287332377) (lf 206716306915384)) (node (node (lf 14966579355) (lf 14362001425) (lf 14966579355) (lf 14966579355)) (lf 17114325167) (lf 139103053717709) (lf 3285391))) (node (node (node (lf 1613957) (lf 3309885) (lf 1613957) (lf 1613957)) (node (lf 1053944579064422562) (lf 15435874376) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5167996997) (lf 1892455)) (node (node (lf 29138736029715) (lf 3309935) (lf 29138736029715) (lf 29138736029715)) (lf 11363464594523139899412) (lf 48933972369429) (lf 1135039063399415980)) (node (node (lf 50031738724379) (lf 16107044869) (lf 50031738724379) (lf 50031738724379)) (lf 34638576115739) (lf 136903762026649) (lf 1925307)) (node (node (lf 8264866511433774596240) (lf 116558433779736) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12685025441) (lf 69825364418639) (lf 3260685))) (node (node (node (lf 368645) (lf 3162443) (lf 368645) (lf 368645)) (node (lf 7449485359) (lf 123159664394326) (lf 7449485359) (lf 7449485359)) (lf 15906611405) (lf 6912811049)) (node (node (lf 117110136348821) (lf 3539321) (lf 117110136348821) (lf 117110136348821)) (lf 11437260579666835947542) (lf 990910679573102740) (lf 140203907735783)) (node (node (lf 4093878299) (lf 12214919222) (lf 4093878299) (lf 4093878299)) (lf 68723570810909) (lf 12765570287955624935450) (lf 1720444884026638398)) (node (node (lf 3557072931) (lf 119858042454056) (lf 3557072931) (lf 3557072931)) (lf 6644392003) (lf 9371954918370892693662) (lf 3277079))) (node (node (node (lf 385031) (lf 3490133) (lf 385031) (lf 385031)) (node (lf 16040583343) (lf 131956428636256) (lf 16040583343) (lf 16040583343)) (lf 16040730831) (lf 59930564976683)) (node (node (lf 100615582834835) (lf 57349) (lf 100615582834835) (lf 100615582834835)) (lf 31339638497305) (lf 118761685827734) (lf 132507192107185)) (node (node (lf 1302559) (lf 16107044871) (lf 1302559) (lf 1302559)) (lf 34638576148527) (lf 68725987057693) (lf 17249050873)) (node (node (lf 88859811120685952352403462) (lf 128654940913716) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1630279) (lf 141302345490641) (lf 3227943)))) (node (node (node (node (lf 1335443) (lf 3408183) (lf 1335443) (lf 1335443)) (node (lf 828759099802173576) (lf 119859250413626) (lf 828759099802173576) (lf 828759099802173576)) (lf 1663051) (lf 7181459491)) (node (node (lf 1543675923) (lf 3391845) (lf 1543675923) (lf 1543675923)) (lf 3691405331) (lf 1080987069898670224) (lf 68727060930637)) (node (node (lf 84628054252196339615170568) (lf 14227767301) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 136901614280873) (lf 66526963769417) (lf 140754200232120)) (node (node (lf 8191210140627843104918) (lf 15704342545) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9371806279240076607646) (lf 9298154428528259072156) (lf 3416479))) (node (node (node (lf 581639) (lf 3309887) (lf 581639) (lf 581639)) (node (lf 7315267629) (lf 16912449608) (lf 7315267629) (lf 7315267629)) (lf 7315529805) (lf 15973802150)) (node (node (lf 46731190542357) (lf 3391859) (lf 46731190542357) (lf 46731190542357)) (lf 103366442524836) (lf 12544200349672429731908) (lf 69826572574827)) (node (node (lf 10404368998033204142098) (lf 16912449541) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11584834534455803985946) (lf 9150593986187843240088) (lf 208915598770268)) (node (node (lf 6644080675) (lf 126454038577176) (lf 6644080675) (lf 6644080675)) (lf 17248428193) (lf 123710025195679) (lf 3211535))) (node (node (node (lf 630829) (lf 3342667) (lf 630829) (lf 630829)) (node (lf 4228243495) (lf 136353804124246) (lf 4228243495) (lf 4228243495)) (lf 5436465223) (lf 991305)) (node (node (lf 1237015) (lf 3391869) (lf 1237015) (lf 1237015)) (lf 104465954168998) (lf 52232641372183) (lf 140203907735727)) (node (node (lf 4093878293) (lf 14227767303) (lf 4093878293) (lf 4093878293)) (lf 12685107373) (lf 1810525) (lf 17114718431)) (node (node (lf 3557138469) (lf 131952670539816) (lf 3557138469) (lf 3557138469)) (lf 111063963566275) (lf 53332690051153) (lf 3490073))) (node (node (node (lf 9961593105864873607174) (lf 3424599) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 62125695672361) (lf 128658296356966) (lf 62125695672361) (lf 62125695672361)) (lf 16040714439) (lf 13355938164705535475754)) (node (node (lf 118209782161559) (lf 139269) (lf 118209782161559) (lf 118209782161559)) (lf 11511308765289750265880) (lf 53332287348821) (lf 1153054011731837136)) (node (node (lf 6375612447) (lf 16912449543) (lf 6375612447) (lf 6375612447)) (lf 69823216705567) (lf 105181121517887267174711324) (lf 141303956250849)) (node (node (lf 127005875314855) (lf 139650057355316) (lf 127005875314855) (lf 127005875314855)) (lf 56630687948871) (lf 123709890961569) (lf 3195179))))) (node (node (node (node (node (lf 286727) (lf 3440943) (lf 286727) (lf 286727)) (node (lf 6715398561535624495238) (lf 119858981978166) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 127008023109831) (lf 9445746397716005191840)) (node (node (lf 1695903) (lf 3440987) (lf 1695903) (lf 1695903)) (node (lf 11879686313) (lf 136355146301546) (lf 11879686313) (lf 11879686313)) (lf 62128917192783) (lf 1071986469458493610)) (node (node (lf 7895918115861830975622) (lf 10201636888) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 136901614297269) (lf 66526963769431) (lf 1153054011597390000)) (node (node (lf 6375596055) (lf 11275477032) (lf 6375596055) (lf 6375596055)) (lf 12819325111) (lf 121510733455565) (lf 3162371))) (node (node (node (lf 73733) (lf 3277113) (lf 73733) (lf 73733)) (node (lf 58827831894059) (lf 136351925076026) (lf 58827831894059) (lf 58827831894059)) (lf 12175328513094859710530) (lf 7315677221)) (node (node (lf 5570224147) (lf 3424615) (lf 5570224147) (lf 5570224147)) (lf 29140480991253) (lf 6107619411) (lf 132507057873101)) (node (node (lf 119307817394325) (lf 14630821978) (lf 119307817394325) (lf 119307817394325)) (lf 136901614182553) (lf 136903762043093) (lf 2072811)) (node (node (lf 10625756950164884652048) (lf 16912449553) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 12819308721) (lf 53332690001999) (lf 3383707))) (node (node (node (lf 1122313) (lf 3162439) (lf 1122313) (lf 1122313)) (node (lf 11611234469) (lf 126458065109076) (lf 11611234469) (lf 11611234469)) (lf 14027432139) (lf 991335)) (node (node (lf 99516071190675) (lf 3252619) (lf 99516071190675) (lf 99516071190675)) (lf 1499191) (lf 119311307415701) (lf 69826438324303)) (node (node (lf 120409073868947) (lf 10200743943) (lf 120409073868947) (lf 120409073868947)) (lf 1548349) (lf 52233044189259) (lf 16980353213)) (node (node (lf 87650737709102135901454371) (lf 139648178307096) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1153025970560958624) (lf 140202833862815) (lf 3178773))) (node (node (node (lf 1417373) (lf 3342673) (lf 1417373) (lf 1417373)) (node (lf 11879702695) (lf 128657491050586) (lf 11879702695) (lf 11879702695)) (lf 7449731147) (lf 7583899689)) (node (node (lf 47832447000599) (lf 3539325) (lf 47832447000599) (lf 47832447000599)) (lf 1515577) (lf 12617996333166656798742) (lf 1974385)) (node (node (lf 10805813397) (lf 14630838362) (lf 10805813397) (lf 10805813397)) (lf 12685058221) (lf 68725718605909) (lf 141304358969569)) (node (node (lf 1368103) (lf 102266661453876) (lf 1368103) (lf 1368103)) (lf 46734412161093) (lf 12986944728738600452128) (lf 3277083)))) (node (node (node (node (lf 9518817198302440767492) (lf 3375413) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3825541159) (lf 131953610063926) (lf 3825541159) (lf 3825541159)) (lf 5436416071) (lf 843875)) (node (node (lf 270353) (lf 3318163) (lf 270353) (lf 270353)) (node (lf 8855234388183685070992) (lf 138554572243056) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 101553901283135817486237712) (lf 8389501035)) (node (node (lf 18143619768341) (lf 12080685108) (lf 18143619768341) (lf 18143619768341)) (lf 101717107875993) (lf 66526426882073) (lf 203416228479026)) (node (node (lf 12819112095) (lf 589841) (lf 12819112095) (lf 12819112095)) (lf 12819292335) (lf 123709890928797) (lf 3227907))) (node (node (node (lf 1122437) (lf 3506491) (lf 1122437) (lf 1122437)) (node (lf 837765199746654370) (lf 14362001480) (lf 837765199746654370) (lf 837765199746654370)) (lf 1053962173263995074) (lf 565285)) (node (node (lf 10403111059) (lf 3441003) (lf 10403111059) (lf 10403111059)) (lf 11363464596172608782372) (lf 6107586579) (lf 139104396091597)) (node (node (lf 7969822190145161576584) (lf 15436128358) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 34638710399003) (lf 136903762043033) (lf 2089179)) (node (node (lf 10805813401) (lf 100065759117336) (lf 10805813401) (lf 10805813401)) (lf 12685090993) (lf 69825498701855) (lf 3178765))) (node (node (node (lf 756683911430455428) (lf 3408201) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 15906218149) (lf 138552693194836) (lf 15906218149) (lf 15906218149)) (lf 15906513101) (lf 7584145449)) (node (node (lf 99516339658901) (lf 3449251) (lf 99516339658901) (lf 99516339658901)) (lf 30239992635415) (lf 120960776315028) (lf 110620845065368920025317422)) (node (node (lf 1286173) (lf 12080021511) (lf 1286173) (lf 1286173)) (lf 68723570860077) (lf 52232909905995) (lf 210015244632158)) (node (node (lf 93469629776035) (lf 11274879016) (lf 93469629776035) (lf 93469629776035)) (lf 6644342851) (lf 140202699579551) (lf 3162391))) (node (node (node (lf 253969) (lf 3375445) (lf 253969) (lf 253969)) (node (lf 16040452267) (lf 139652607492186) (lf 16040452267) (lf 16040452267)) (lf 14027448523) (lf 61030211084363)) (node (node (lf 84023517438318590189256710) (lf 3441023) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 31339772715033) (lf 122609976533143) (lf 7584210993)) (node (node (lf 14832345237) (lf 15436144742) (lf 14832345237) (lf 14832345237)) (lf 16980091037) (lf 68725987057749) (lf 17249067233)) (node (node (lf 56628540153895) (lf 119858847760436) (lf 56628540153895) (lf 56628540153895)) (lf 117111747289283) (lf 123710025212065) (lf 3293473)))) (node (node (node (node (lf 1204359) (lf 3506485) (lf 1204359) (lf 1204359)) (node (lf 828759099802173604) (lf 12482838586) (lf 828759099802173604) (lf 828759099802173604)) (lf 5973352521) (lf 7181492323)) (node (node (lf 1319057) (lf 3490145) (lf 1319057) (lf 1319057)) (node (lf 3557187603) (lf 139654889193596) (lf 3557187603) (lf 3557187603)) (lf 132506252353741) (lf 68726792478765)) (node (node (lf 48930482233367) (lf 12483338298) (lf 48930482233367) (lf 48930482233367)) (lf 12416622745) (lf 66526426865737) (lf 141303956054201)) (node (node (lf 12819095703) (lf 14362484822) (lf 12819095703) (lf 12819095703)) (lf 17114325151) (lf 139103053717661) (lf 3293443))) (node (node (node (lf 73735) (lf 3162431) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 15704342600) (lf 1417261) (lf 1417261)) (lf 7315497035) (lf 13208364209366475784230)) (node (node (lf 46730922074131) (lf 3342703) (lf 46730922074131) (lf 46730922074131)) (lf 11363464596172608667668) (lf 51132995624981) (lf 1080994218401956012)) (node (node (lf 50031738740763) (lf 16107217008) (lf 50031738740763) (lf 50031738740763)) (lf 32439015923739) (lf 136904298930329) (lf 1794235)) (node (node (lf 1335331) (lf 117657945423896) (lf 1335331) (lf 1335331)) (lf 17248526513) (lf 69825364418591) (lf 3293453))) (node (node (node (lf 630789) (lf 3195211) (lf 630789) (lf 630789)) (node (lf 3154468903) (lf 126458199326806) (lf 3154468903) (lf 3154468903)) (lf 8707854109071898132676) (lf 991345)) (node (node (lf 6641530511650192507012) (lf 3187075) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11437233557518980268054) (lf 1761367) (lf 132507192058063)) (node (node (lf 6241361947) (lf 12482723847) (lf 6241361947) (lf 6241361947)) (lf 11658617006051033448476) (lf 12765570287405265141786) (lf 1720444884026638398)) (node (node (lf 29140078370853) (lf 123156577386536) (lf 29140078370853) (lf 29140078370853)) (lf 97322144410151951708749891) (lf 9371950412022486253726) (lf 3375385))) (node (node (node (lf 647175) (lf 3539285) (lf 647175) (lf 647175)) (node (lf 8781505959783715651750) (lf 136354475212896) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 13893198023) (lf 61030076801099)) (node (node (lf 118207768879251) (lf 1105925) (lf 118207768879251) (lf 118207768879251)) (lf 66524279119913) (lf 999917878962077846) (lf 132507191877809)) (node (node (lf 2214846491) (lf 16107233392) (lf 2214846491) (lf 2214846491)) (lf 34638576148511) (lf 68725718556749) (lf 141304224686305)) (node (node (lf 127004935774371) (lf 131953475846196) (lf 127004935774371) (lf 127004935774371)) (lf 47833655337027) (lf 123710025113761) (lf 3408169)))) (node (node (node (node (lf 1597587) (lf 3424567) (lf 1597587) (lf 1597587)) (node (lf 828759099802157192) (lf 123157785346106) (lf 828759099802157192) (lf 828759099802157192)) (lf 58829979623499) (lf 893027)) (node (node (lf 1812111379) (lf 3424613) (lf 1812111379) (lf 1812111379)) (lf 3959840803) (lf 5839167571) (lf 68727060930605)) (node (node (lf 84628054252200188107210760) (lf 14228168788) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136901614280857) (lf 53332287234073) (lf 16711876792)) (node (node (lf 1318945) (lf 16107044881) (lf 1318945) (lf 1318945)) (lf 12819341497) (lf 9298167940976408625308) (lf 3449251))) (node (node (node (lf 1122439) (lf 3350935) (lf 1122439) (lf 1122439)) (node (lf 7315234853) (lf 17046683720) (lf 7315234853) (lf 7315234853)) (lf 6241755205) (lf 15503769766)) (node (node (lf 46732801155093) (lf 3424627) (lf 46732801155093) (lf 46732801155093)) (lf 103366442524820) (lf 12544200349672429731860) (lf 69826572574823)) (node (node (lf 87421711769747) (lf 16912523388) (lf 87421711769747) (lf 87421711769747)) (lf 11584825526706189451290) (lf 1117012018962530456) (lf 208915598770236)) (node (node (lf 2886000675) (lf 128653061865496) (lf 2886000675) (lf 2886000675)) (lf 855787295642878112) (lf 123710025162959) (lf 3244303))) (node (node (node (lf 9887797121271134814212) (lf 3457357) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7449468967) (lf 138552827412566) (lf 7449468967) (lf 7449468967)) (lf 6376005711) (lf 991273)) (node (node (lf 30238247673875) (lf 3416479) (lf 30238247673875) (lf 30238247673875)) (lf 104465954168982) (lf 12617996333166656897094) (lf 131407411994799)) (node (node (lf 6241361941) (lf 14228185172) (lf 6241361941) (lf 6241361941)) (lf 12685107357) (lf 53332555817045) (lf 17114587327)) (node (node (lf 99517145063587) (lf 136350717116456) (lf 99517145063587) (lf 99517145063587)) (lf 1613893) (lf 53332690051105) (lf 3522841))) (node (node (node (lf 1302663) (lf 3490135) (lf 1302663) (lf 1302663)) (node (lf 11216124826914795126800) (lf 131956831289446) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 16040845519) (lf 13355929156955920744490)) (node (node (lf 118208171532435) (lf 1187845) (lf 118208171532435) (lf 118208171532435)) (lf 11511308765289616048152) (lf 48934106603593) (lf 1153054011731837104)) (node (node (lf 2080595991) (lf 16912539772) (lf 2080595991) (lf 2080595991)) (lf 69823216672815) (lf 123709890978005) (lf 17249018097)) (node (node (lf 100617059360931) (lf 102266795671606) (lf 100617059360931) (lf 100617059360931)) (lf 98531217785703672605851654) (lf 123709890896033) (lf 3244331))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x293452e84fd14ed 0x144c2808a549533 0x29042838a449537 0x28ca54cca991536) (w 0x28ba54dc5070a16 0x2a6e54d8a550a3a 0x13d254ec1df0581 0x1e7c4704a9f81fa)) (q (w 0x2a8e3de807c9543 0x1f43c588d90f79 0x10ac1ee4aa5801e 0x2a9e1bc87508857) (w 0x1aae35686ab00d9 0x1eba356c8eb1035 0x3c02f878711ae 0x1e1e3c3800e9553))) (q (q (w 0x2aae02f878d0f61 0x1e9c4374aad8f7a 0x29d43228a70955f 0x1e7440882b09563) (w 0x2ad655788789567 0x228255bc0e705a9 0x196451948a18f42 0x22a645c88a89573)) (q (w 0x1a0255dc8df1195 0x9d40454abd8c22 0x2b0647588aa957f 0x1a3c33d4ac391b6) (w 0x11f455f4ac58c22 0x2b1e29384f2957f 0x1e343c58613001d 0x2b2e1b3806c9593)))) (q (q (q (w 0x1c72566c0cd099d 0xaba567c7670a6e 0x2002568c293069a 0x1df438c48019166) (w 0xb8256ac52b15a7 0x2aec4084ad7860e 0x2b6625084c09577 0x1c6a424c8c71091)) (q (w 0x2b7618c8adb8efe 0x23ba56fc6611231 0x2432570c87d119e 0x1c72571c3190566) (w 0xa41594ae5861a 0x2ba61498ae78056 0xb8c1c8838f0115 0x2bae47f88f7061a))) (q (q (w 0xce4576c7a71051 0x2bc6574890c95df 0x1c6a571cae30e35 0x2bd63ba8af3861a) (w 0x1c623fac8c70fe9 0x158c3a04af78a62 0x2bee47588e895f3 0xc7438f4afd9192)) (q (w 0x2c0646f887095ff 0x21d4581c899102d 0x21d2583c2b3160b 0x2c2e2608b098f46) (w 0x1c52586c30305c1 0xdb40364b0f95fa 0x2c4e32e89189623 0x1e7458ac8cb0e29))))) (q (q (q (q (w 0x24b258cc871162f 0xa3410e4b1b8c8e 0x24d458fc323163b 0x9402689190cb2) (w 0x79c08688ff11ee 0x2b7c4848b131272 0x1e963d2881895bf 0x1c6a40cc6cd00f9)) (q (w 0x2c5c4084b218eea 0x2434592c2b31647 0x2ca635d863c964f 0x18e404583970ec1) (w 0x23fc47b84f9080e 0x17342e7808a9657 0x2cae47f88f71656 0x2062596c28d0791))) (q (q (w 0x23a43a9875108da 0x23d438a88c90f4e 0x197c4844b2f91fa 0x194e32989089663) (w 0x2cce29285c109e5 0x13ca59ac30105bd 0x1da438d4b378b42 0x203a59dc31d1673)) (q (w 0xacc1698b3d8d5a 0x2cfe01580290522 0x23843a886e90e79 0x21cc3d3879f11d2) (w 0x24f42b784c510de 0x24743bf8775126a 0x14ac29389411252 0xc7457f8b3b0e36)))) (q (q (q (w 0x2cfc486802d0052 0x2cee18c871a8dd3 0x1cc448a4b418ed2 0x246433389349687) (w 0x242418c871b0efe 0x1ba659f890d0dd2 0x247459fc5270e31 0x2d1e1c982de968b)) (q (w 0x1afc49a4b498622 0x2b625a5c77d0ea2 0x13d256cc02d0052 0x2474563852708f6) (w 0x23a43d3886f15b2 0x116403e86cd0eb2 0x2cd40fc83910116 0x23dc47e88f515ae))) (q (q (w 0x1b2c40c4b4d91fe 0x203c3d388e90eb2 0x2d3448682930566 0x2d244a081a70b4a) (w 0x23f4015802911ea 0x7f4170481980a6 0xc4440c892d1693 0x2d1e1868b469033)) (q (w 0x1c625a6c3070e3d 0x203c3d388e91696 0x2d3448682930566 0x2d2e01580290a56) (w 0x3645a6c5270e39 0xaf41608369074a 0x9c4104801d0392 0x23dc0128ad7166a)))))) (q (q (q (q (q (w 0x1b3413f4b4f861a 0x1fdc3ac82110d7e 0x20443d3879d11d2 0x243414982b3101e) (w 0x2d2c49485a5169e 0x9c31a8b471282 0x15447e802b0052 0x842366c909021a)) (q (w 0x23a43fb875904aa 0x21bc43887a70f3a 0x13d4293891d15b2 0x22c22c840700fa) (w 0x2b5c59a82050722 0x23f4015802711ea 0x2d1c4a088ff11ee 0x1bbc12a827e9697))) (q (q (w 0x23a43fb87590422 0x203c40887a70f3a 0x2d2c48682930566 0x69c5a389410b4a) (w 0x206448486cd125a 0x23f40158029004e 0x1c7a366c05500a6 0x1b3409e46ef8a4e)) (q (w 0x202c3f187bf0276 0x1e243c687910fd2 0x3c43e787d10fa6 0x447a86e91222) (w 0x4540bf80dd00a6 0x2c4c49c8adf022e 0x1e0438c46cd9242 0x22a40cc52b0dd3)))) (q (q (q (w 0x11640ce83c70502 0x250403e85c10ede 0x1f8409d837906ea 0x69c3f487890f76) (w 0x23f400088f51252 0x4cc47f88f700a6 0x1d02589c373033e 0x232c2b1879d11ba)) (q (w 0x1d8c5a5c715127a 0x2d4646f88dc969f 0xcbc5a14b539196 0x1cac14687849687) (w 0x24541ad83c3077e 0x2d2a5aac94106f2 0xc545a783c306d6 0xdcc39789251686))) (q (q (w 0xc5458985d916aa 0x2c9c49c8373033e 0x2cc449c802b0052 0x24e40bf80dd059a) (w 0x4ec19a8b249627 0x1f44486878d0fc6 0x2c4c48880f1166a 0xa400088f51272)) (q (w 0x5fc06e80530056 0xdcc4908117022a 0x72c1184b138d9a 0x1cd41228265164f) (w 0xd6c1df8345057a 0xc8c38d42458632 0x2d125a5c7691687 0x205c3d1887515b2))))) (q (q (q (q (w 0x24945a0890d0566 0xac01487690e5e 0x1d3c3608934968b 0x15bc2624b4f8efe) (w 0x2d5e333891896ab 0x2d0c484821104fe 0x16b447487f7169e 0x69c03e87a70f3a)) (q (w 0x202c3de880f1022 0x1e243c682b30fd2 0x9143f087e3121a 0xde41bf89150276) (w 0x23d41668b451282 0xac01480270002 0x4cc02a805311fa 0x45c08a819f02fe))) (q (q (w 0xb7a02ac37315be 0x1544888245861a 0xdcc49080dd1626 0xfbc26540558d9a) (w 0x203c47588ba8d9b 0x2bdc48e47f78e1e 0x2c4e3d087f895bf 0x13025a2c30705bd)) (q (w 0x1cac48a4b59893e 0x2d76183871a96b7 0x2d625afc29316b5 0x2b7c5acc02d0052) (w 0x2b7e40b87a310ea 0xf1a5b0c2111211 0xc041e14b63851a 0xa4c5924b6586d6)))) (q (q (q (w 0xa43bd8b65121a 0x1d4a5b3c9110056 0x2b425b4c7a711d2 0xac59a890d1646) (w 0x1d3a5b6c91116d7 0x24f25b7c4df08d6 0xada5b3cb6716da 0xf0c486834715be)) (q (w 0x24e41868781168a 0x2444015802916ce 0x72410981e296cf 0xf2415e82e10492) (w 0x1dec012836b0602 0x1c5457e875296db 0xe4c4a0837316e3 0xa4c56f82b296e7))) (q (q (w 0xac0148b6d121a 0x2b444864b6d8f02 0x24f40158adf16ba 0x2dcc49c878116da) (w 0x2d9c1c989410b62 0x1e243f0813b027a 0x42ec81a70fd2 0x24440cf805311fa)) (q (w 0xadc195813a95bf 0x1e3448687e30566 0x1b0403e87bd166a 0x20443a9874f04c2) (w 0x16a43d3879d11d2 0x250449a88c91196 0x23d43b187790e2a 0x23f401580290002))))))) (q (q (q (q (q (q (w 0xa4592432b80a6 0x2d944868b5f0056 0x2dac49e432b8656 0x1d3c130838296bf) (w 0x1cc44a085a90ea6 0x4ec3f1878d1072 0x14c0008b5f122a 0x1c5446487a711d2)) (q (w 0xcae48889290656 0x244419582451271 0x20e62d48b708657 0x2d7e1598b69101d) (w 0x2d9e0fe86451259 0x2b5c5b38b571211 0x24d40158ad1121a 0x2d5e1c389150efe))) (q (q (w 0x23a43d3880f0e36 0xc3457a893d0ea6 0x25042d488391272 0x24a419583730726) (w 0x39c488819f15be 0x37408a811700aa 0x1c5449c405582fe 0xcae46c87e2822f)) (q (w 0x20e603e813d0f7a 0x24e42608ac71239 0xb4c38a85a10e1a 0x1ca44924adf8ea6) (w 0x1d4c236875096cf 0x2474599892896d7 0x1c62599c51b0a42 0x1c6449c4b6d89f6)))) (q (q (q (w 0x2da2599c4fb1666 0x235c3f04b718b42 0x2dce3cf88cc8fc3 0x24925bac5231231) (w 0x147c48c4b778e6e 0x24a43c0893896f3 0x2dee48c851f0a46 0x23a443888d315bd)) (q (w 0x1e9c3ce87a31036 0x4843eb87d90fba 0x2b7e0168029004e 0x1cf25bec52715fd) (w 0x23843a885eb0dd6 0x1e743cf88e91126 0x21bc43888730f4e 0x2df448e856f098a))) (q (q (w 0x1dfc494893d126a 0x243449c87810eea 0xbbc17582f31212 0x1bae016802915be) (w 0x234c5bec8990fb9 0xbcc5bfc7150242 0x1bac4a087691272 0x374014802716f6)) (q (w 0xc8c38f46eb80aa 0x2e0e3c081169703 0x16b42d2825f1071 0x447a87530ea2) (w 0x45a5c2c05311fa 0x24a45c289410ed2 0x1e8c47488d31706 0x4843eb87dd0f4e))))) (q (q (q (q (w 0x9c37582cb16f6 0x1bae02a817f0052 0x24e25c1c6b100d9 0x13ec38c8b8596ea) (w 0x1cc44a04b878dd6 0xb4c14c891515be 0x4843eb87a71036 0x227240dc029004e)) (q (w 0x1c6c49c489d91be 0x2e1c40d82e705e6 0x206e375805501ba 0x1c7418c8b5f1219) (w 0xac0148ac70b42 0x247428c891895bf 0x2b7e5c284fb15be 0x2b7e56f8b331281))) (q (q (w 0x2b8a599c5b909e5 0x45c571c02b0052 0x1e743d1881111a6 0x2b7c09087d90fba) (w 0x1bac40d82cb059e 0x15406e8029004e 0x179c2b18b76822f 0x2d3c47487a71122)) (q (w 0x1ef403e85ad090e 0x245409d87e30f1a 0x250449a837f06f2 0x1da43bf8929127a) (w 0x447a87810eea 0x2042167c05311fa 0x234c38a448791be 0x2dfa375c7dd0f46)))) (q (q (q (w 0x9c167893916f6 0xc6438e42cf8052 0x1e744088ae29037 0x9c5b681210fb2) (w 0x11843a74adf8052 0x2d7e2d685e9169f 0x2b7c49c8b7516fd 0x45c16482cd059e)) (q (w 0x5fc01480271222 0x1c7208bc92100aa 0x2dec38e42cf860e 0x24e408b84fb061a) (w 0x16942b185e495bf 0x1dd44a08929127a 0x13125bbc3930f02 0x149c494891d0abe))) (q (q (w 0x2d145bb82cf0a56 0x21c444a8ae9121a 0x1f6c3ce879f1022 0xa401381210fb2) (w 0x2abc47442cf805a 0x1b04361807c955f 0x1e9c47487550d87 0x16942b185e51122)) (q (w 0x24a449e8941126a 0x1e043ba87690efe 0x22523aac8fd11ea 0x21cc2f58b778f3e) (w 0x1c6a5bdc4c5091a 0x9c40454b8785ce 0xb3c3aa8b869713 0x248402a80dd15be)))))) (q (q (q (q (q (w 0x4ec3e987910f7e 0x1f443c687e3027a 0x23d408b82c701e2 0x24e4029817f0002) (w 0x1d5624387d8859f 0xa40138121056e 0x2bec44847918056 0xb9c16f4b8b8e9e)) (q (w 0x2d144868adf0f22 0x24e41678373065e 0x1f8c09d805501ba 0xb1c07887d10f1a) (w 0x5fc00088f5022e 0x1e365ba82cf80a6 0x2dfa3f1c1fd1619 0x2c6a56fc029004e))) (q (q (w 0x24345868b1b83fa 0x2c3617d82f91212 0x15406e8adf95be 0x45e3c682cf022e) (w 0x1c12167c41b1231 0x1ba4494478d88fa 0x13ec28785091272 0x2dfe2d4875296eb)) (q (w 0x1e043b489291282 0x2e3e0fe863c971b 0x2bca5c8c38705bd 0x1f5c3d388e9171a) (w 0x1f5e01480270242 0x24625c6cb591239 0x1e9c44885e9091a 0x24d42d4875311d2)))) (q (q (q (w 0x1e043bf89291727 0x24445ba87d7170e 0x2e5602a811701ce 0x2e1a5cbcaa110e5) (w 0x1f5c5ca89410ed2 0x39c488805516ea 0x2a8440947d7822e 0x1f5c1b98244972b)) (q (w 0x45c073891101ba 0x2e661c98b348faf 0x24e25c1c6af1705 0x24445ba87d715be) (w 0x15406e811701ce 0x45e5ca874080ab 0x1d3a3ebc3110e3d 0xc3438f4adf8d96))) (q (q (w 0x1e045bc892896eb 0x13e25bccb8516da 0x2e6e2d08b8587ea 0x23845cec6990e79) (w 0x15bc26288730f3e 0x2da44264b9f923a 0x13d42d083f50836 0x12340168027158e)) (q (w 0xfd42d084f6909b 0x213c449841b0bc6 0x15bc26288710f3a 0x2464246884d123a) (w 0x13de0168029004e 0x224c20d8b9b0bc5 0x1314438879d109e 0x2464426c56f091a))))) (q (q (q (q (w 0x24d427b8527123a 0x1dfc494893d1282 0x9c3c087750ed2 0x2de406e802d0052) (w 0x1cdc48a44f79242 0x8145754b6986f2 0x102c0458b691222 0x132c49283d90b96)) (q (w 0x22542f1855d0ac6 0x123420d88510f3e 0x16841fa847b1232 0xb40138ac709ea) (w 0x1e0449488ff11ee 0x1da44a08775127a 0x24d45cf877f126a 0x1dd43bf8929127a))) (q (q (w 0x37401680290f02 0x13de27b892116f2 0x1dfc49e884d1269 0x24a448e89190eea) (w 0x9c27b852b0a4e 0x2de406e802d0052 0xf6420544f79242 0x157c5b3893c8f3f)) (q (w 0x2bae262884d8ade 0x4843ec879d10e2 0x2da627b871896cf 0xb4014802716cd) (w 0x17845c2841a96cf 0x23a442787530b42 0x21bc43887a70f3a 0x9c5b3884d098a)))) (q (q (q (w 0x247448c802d0052 0x2d9e29589290a4e 0xc645c2c2911219 0x2442571c71b15c6) (w 0x1e8c40b8ae3168e 0xa442684c510ea 0x24a45b38941005a 0x2136293891d0a56)) (q (w 0x2bae016802915d5 0x2e445a28af11229 0x205c5718911061a 0xdcc57588750f46) (w 0x149c494891d109a 0x37427b8b690a56 0x1c7a27bc92116f2 0x84c15e484d85ce))) (q (q (w 0x21c446f889295c7 0x24d42b78b7a95d7 0xa43ba877f127a 0x24a448e8919005a) (w 0x2136426852b0a4e 0x2e1a578c2e70e39 0x2de427b8115109a 0x2dd448844f79242)) (q (w 0xcec1b982de909b 0x2b4440787a71052 0x20a60158293069a 0x23a43d3880f16ad) (w 0x243459a837316fe 0x24f44a089151052 0x1c5c3ba87691722 0x24a2414c911109a)))))))) (q (q (q (q (q (q (q (w 0x2bcc414884d8f02 0x39c48880dd00aa 0x2e4c4a0405589ee 0x1e043b4877f1252) (w 0x17a2414cb4506e6 0x1e7448c8893091a 0xa4c1a682b51022 0x250449a89150b52)) (q (w 0x1dfc5c88929127a 0x24343c087750ed2 0xb9c01580291052 0x2d161a6833a9053) (w 0x2de408a88290e35 0x39c488805505ce 0x1f1202ac0dd09ee 0xb3a27bc07d0f36))) (q (q (w 0x16842f084f907ea 0xefa2f0c02d004e 0x2cc43cdc315051a 0xdcc1bc891506b6) (w 0x17643c285e10ea6 0x1e9c474873b01ba 0x23443d088531192 0x1e8c3ee8121033e)) (q (w 0xbcc5bc871511a6 0x9c01480551272 0x23d436147c58e96 0x117c16746c391fa) (w 0x1d3c1bf807d08d2 0x1e243dd86c30ea2 0x69c3c187e9126a 0xb447a87c51252)))) (q (q (q (w 0x23a4071805311fa 0x1e8442988c90f4e 0x1e8c3ee812111a2 0xbcc5bc871511a6) (w 0x9c01480551272 0xd6c15e4469921a 0xb40148b548f8b 0x2d1e33189189053)) (q (w 0x11a44a0876d126a 0x2d6a234c0551272 0x4842f0875306f2 0x1e8c47488530fba) (w 0x234446987a70f42 0x1c5401480271192 0x1dec4a0892905e6 0x374234893d0ec6))) (q (q (w 0x15449c892116f2 0x9e418a8b6088d3 0x24541ad83c50786 0x9c1b982d106f2) (w 0x124416747638056 0x21943618b2f0802 0x1e243ca87bb108e 0x17840d387e90fda)) (q (w 0x1d8c3a8875308da 0x1e8447487f910a6 0x1c5446488d10f4e 0x23f4016800311ea) (w 0x4840cf805700a6 0x248406e80e30dd6 0x15449c82f316f2 0x2cb2001c0270052))))) (q (q (q (q (w 0x11a40014057862a 0xe545954003921a 0xc5414683c7043a 0x2464334804d1212) (w 0x944968b47126a 0x24840cf88ff11ee 0x1bac090810d0c8e 0xb3e013802905e6)) (q (w 0x2502200c31516c5 0x24342348003059e 0x3745bc80551272 0xb7c18186528007) (w 0x2d3a167cb2f06e6 0x235c3f4445f88be 0x3c40d384698f9e 0x1d4c09081870bc2))) (q (q (w 0x1e8c47488530fba 0x234446987a70f42 0x447a87151192 0x14c47e8029004e) (w 0xe4c4a0837316f2 0x3744868921166a 0x15449c80031222 0xbec58d89088003)) (q (w 0x243418082e10002 0x24e4001891101ba 0xa44592400180aa 0x2de4001c02b0052) (w 0x11b602a893905f2 0x24545c883091661 0x2c5c408849195d2 0x4236891105f2)))) (q (q (q (w 0x3745bc80551272 0x11b63b689348003 0x2d822f0c6990e7d 0x1f4496825503fa) (w 0x1fa43c487bb059e 0x2dfc0f385b5034e 0xdcc17087530ea2 0x9c47a8b350602)) (q (w 0x23a402988fd0056 0x1e843fc88c90f4e 0x2432029c71511a2 0x1f7409080530922) (w 0x234c3ce87a31022 0xa401387151196 0x199423683c480a7 0x79c484821104f2))) (q (q (w 0x67c16f82e50612 0x1f7415b8121068e 0x1e843d188110ff2 0x232c46888d30f3a) (w 0x24340158029004e 0x250438a8393166a 0x3945bc80dd00a6 0x39c48880551272)) (q (w 0x22cc41d40538002 0xade03e83830f82 0x39c4888b0d00a5 0x37402a89390002) (w 0x14e297871e8003 0x24840008905063e 0xb3e18f871e80ab 0x11b627d8001120a)))))) (q (q (q (q (q (w 0x12344398b770bc5 0x247448c8b590ade 0x2abc3a744918a6a 0x11b4248871e8ca7) (w 0x24f44a089350b52 0x1dd43b4877f1252 0x4482831f0f02 0x23ac43c405580aa)) (q (w 0xc7c02a871a88db 0x21f202ac001120a 0x2b8426f431f919e 0xfec2d48b7f0ccb) (w 0x419289048d87 0x402989048dd7 0x1d8e49c89210dd6 0x16a438f84fb0921))) (q (q (w 0x1dfc49e8941126a 0x448287750ed2 0x24e43b1884d0dd6 0x1bae29787188923) (w 0x2e323b1c001120a 0x21d438c84fb0a6a 0xa4415988170f46 0xac01483131222)) (q (w 0x24343b189210e36 0x1244000890500aa 0x2bec46d40559272 0x2e1a3cac73d0ec7) (w 0x15649c80550922 0x2dfa248c1e70c79 0x1b5431e47a186f2 0x1f761fa86428f47)))) (q (q (q (w 0x214a3fcc6d70c75 0x9ac31e48119172 0xf0241dc1fb043a 0x16fc301484d851a) (w 0x219636a863a90a7 0x1c3a43cc36b057d 0x22ac45d867b0a9e 0x153e3a188db0f4e)) (q (w 0x2a5443ec5a514d5 0x273a455c7250e52 0x276247bc6490c96 0x23fe47b8a350cc2) (w 0x245651c866113b9 0x2c36530852714a1 0x48617a80490241 0x295a58bc6611235))) (q (q (w 0x1b643824b1b8c8a 0x2cae32d89ce964b 0x1fe2596c9150cb2 0x196451d47f9880e) (w 0x2cc618482dc965f 0x80636c82010c79 0x872588c36f1621 0x2d3e1848b4783fa)) (q (w 0x236c3d388e9154d 0x1b4454347a78e82 0x23a630786111502 0xb6e0e482db0581) (w 0x2aa242ac8d710a9 0x4d409c8423083e 0x88c11485530aa2 0x2d5e054813c96ab))))) (q (q (q (q (w 0x1b3c3e1888f1169 0xe4c1e348b580fa 0x2d6e347873c96b3 0x1e1a5b0c3fb09bd) (w 0x19644d047878f12 0x268632e89908f13 0x127c5b3c0bf097d 0x2dd617c871496d3)) (q (w 0xac23d7c7af00bd 0x10dc2124b778176 0xb5a340c6810cfa 0x2ab403e4b7981ce) (w 0x1e2e46c878a955b 0x1cfa5bdc2990e1d 0x12945544b8d8d1e 0x12a43c34b938946))) (q (q (w 0x2e7e17387149737 0x227a5d0c3010791 0x2e5c3a14aa19542 0x2e962d4874e9747) (w 0x26844d24ba78d7a 0x19845a189869343 0x127c25f4ba99322 0x2eb618e871a9757)) (q (w 0x2b6a5d7c3730ea5 0x1af43a74bb18646 0x2ed6236880e9767 0x12f259ecb3d05a9) (w 0xfac25e4bb7893e 0x2ed65da82b09773 0x23225ddc0e709c5 0x76c1594bbd88da)))) (q (q (q (w 0x2f061a38740977f 0xfac26f8ab50979 0x22f25e1c49f07f6 0x20825e2c87b11be) (w 0x12fa5e3c87f1132 0x233c4534b199632 0x207e467881e914f 0x12342f14bc991de)) (q (w 0xaca5e6c5111797 0x21c45dc4bcf817e 0x224a438c8930f3a 0x1d8c3a74bd196a2) (w 0x1d025eac73d17a7 0x1e941574bd78ec6 0x2f663a081db11ce 0x1cf25edc6bf0e9d))) (q (q (w 0x2c23cec79d11ba 0xd343a04bdd81ba 0x2f86346873c97bf 0x1f244bc899112d) (w 0x1ab443747bf8f7e 0x2f965e382d497c7 0x21d643a8b030561 0x18f2581c6bb0ea1)) (q (w 0x14145e54be783ee 0x2fa619083be9797 0x13e25f5c3eb0989 0x2fb600f8405020a) (w 0xafa411c8411045 0x233c4284bef819a 0x2fc63bf871890a3 0x1c625f9c7690e39))))))) (q (q (q (q (q (q (w 0x233c3ed4bf58eea 0x2264479874e8fb7 0x233c44f4bf790fe 0x21ce4678872913f) (w 0xfac39e8b970979 0xa4c1574bf98d32 0x1f0445987d497f7 0x134a5fec07d01da)) (q (w 0x137a5ffc031006a 0x1eea600c70f178a 0x2f145dd47bb91ae 0x184453e4b7b96f6) (w 0x19245174bc58c1e 0x30164bd808a9807 0x27fa603c527099d 0xac2604c2930522))) (q (q (w 0x12845dc47558eaa 0x287c50e8c0b8a22 0x1342606ca19142e 0x291a607c031006a) (w 0x10c5c44c118c92 0x304e1f58a309713 0x126245ec8bd0e1d 0x3e416f4c15889e)) (q (w 0x5b406c4c178722 0x2eda60cc2c1057a 0x117426f4c1b89fa 0x1b260ec5a70bd2) (w 0x1b260fc5910b26 0x13922cbc5970b2a 0x1d4a610c0e70a1a 0x1792611c3810b6e)))) (q (q (q (w 0x22542ba874102b6 0x2ef42734c2591c2 0x19c35b4bbd8e2a 0x80c17246b780d2) (w 0xa641bc833a85cb 0x30a60fe82dc984f 0x1ad2423c8d7108d 0xb5a359c6b300d6)) (q (w 0x23bc3a744dd89ba 0x30ae2538a428d6b 0x292a616c7810e41 0x5840da4c2f8c8a) (w 0x148408f41618316 0x18fc0f382d68317 0x237c46e873e9863 0x30ce5708bba91bb))) (q (q (w 0x18ea61ac5630e79 0x18f45234c3787ea 0x1e2e3c5800e9873 0x30ee5d9876317c1) (w 0x21ea168c2d10235 0x2f1c2734c3d96a2 0xa4407382eb05ae 0x1bfc2278704987f)) (q (w 0x180630087069883 0x1cfa621c5631485 0x129c26f4c458d1a 0x223c3db4c478b62) (w 0x57c15847b780be 0x2ec1aa82b09893 0x312e2d787528177 0x97c1694c4d8702))))) (q (q (q (q (w 0x15cc02f4c4f84c2 0x1cfc39e835506a6 0x314e1aa874098a3 0x1eec03e4c558aea) (w 0x1a9c354806c8f77 0x46e05a811a8d53 0x28b262bc4970c11 0x23744654c598cb2)) (q (w 0x1a5c34a805e91bb 0x1ef446c87b118a2 0x1ec662a86c700fa 0x22b23dec65d1459) (w 0x16c452148ad91be 0x204e467881298a3 0x1c5262dc65d1499 0x1c5262ec8e116e6))) (q (q (w 0x233646784fb119a 0x292a46ec8dd0e29 0x197432c8a4d0efe 0x28b462d8b43145a) (w 0x317e1758ab698b7 0x11d637f84750e0d 0x318623f84730e09 0x14fa631c1af0791)) (q (w 0x319630486030366 0x582633c50f1775 0xcc0f14161812e 0x79601981e483c7) (w 0xfc21f9c03507e5 0x10c10443f1806a 0x82e021820a8413 0x42a06dc03101b5)))) (q (q (q (w 0x10c103410b8082 0x4260208108840f 0x412083c041020d 0x11455f41058082) (w 0x25e04b81b4957f 0xa3a026c03f0099 0xc406c40998132 0x35e01880d681b3)) (q (w 0x12620dac09b0935 0xfc027428f8136 0x13e022840a807f 0x1272204c0450811) (w 0x1143cf440b8136 0x26e04d8c148933 0x30a24dc3190f89 0x24c24740c38052))) (q (q (w 0x12e013804a891f 0x7d21ffc03d07fd 0xe407641f58076 0x3c601c80f081db) (w 0x69a062c0290189 0x23c0d241a7811e 0x246048827e834b 0xa077c03901dd)) (q (w 0xc2c60b400385da 0x127600d8bec84ff 0x3a3c7c78f001d 0x1e5c00747938f26) (w 0x3e3cc800e8f2f 0x17a3ccc7b500bd 0x1ee402f479f8f66 0x1ece3e0807c80bf)))))) (q (q (q (q (q (w 0x71a03ec7c300f9 0x1fcc0e347b58fe2 0x90e4028242838f 0x98a3dcc80704c5) (w 0x21141eb42639012 0xf5e42183d68f83 0x12c2222c85f0889 0x21a425847c390d6)) (q (w 0x12c643684b08fe3 0x1c3a3f9c8c10e1d 0x22fc38748059176 0x2026461870e900f) (w 0x90a387c8c50e1d 0x22e413142439172 0xf5e45c83d684c7 0x21fa222c8b90889))) (q (q (w 0x226444448439132 0x1f0644c87c0908b 0x20c23efc8410fbd 0x23ac44148319082) (w 0x1ed647587b49083 0x20aa402c8eb1009 0x237c442482b91be 0x21a646f88bc90bf)) (q (w 0x201a0e3c8cf038d 0x235c3e74807919e 0x1fee46b87fa8f9f 0x1fc241bc8d7106d) (w 0x23643e447f191ae 0x1ff646c87fc8f93 0x1eb242bc8d910ad 0x231c3e547ad918e)))) (q (q (q (w 0x1f4e46387d28f97 0x1f0a3c7c8c70f1d 0x22cc42d47c3918e 0x1e4e459879290b7) (w 0x1eca3ccc8b30f31 0x223c3f747b39166 0x1e5e44787968fdf 0x3a03ec88f00f9)) (q (w 0x20fc02f400f907e 0x106020802280bf 0x8a041c0830045 0x11401140438086) (w 0x1fe03f8022808b 0x8a040c0810045 0x2534011483f92ce 0x21b64b7802290d7))) (q (q (w 0x8a43fc9490045 0x256c011488392a2 0x22264b98022910b 0x8a447c97b0045) (w 0x25fc011489992d6 0x22e64aa80229167 0x8a45dc95f0045 0x25dc01148bd92c6)) (q (w 0x5e00b808a8047 0x22a00cc0190115 0x23ec045401b8036 0x23401b804a8117) (w 0x136017804c8097 0x22a01fc02f007d 0x249c41f408b9206 0x21ae485886a907f))))) (q (q (q (q (w 0x21fa436c92f10d9 0x243c441487f920e 0x221648d88849107 0x223a444c9331111) (w 0x24ac44c488f9276 0x22ce49f88b29133 0x22ea45cc9131171 0x248c45e48bb923e)) (q (w 0x8e49b8022917b 0x78a45fc4ff1785 0x230616082bf049a 0x2b42461c64513b1) (w 0x136c16b48c583b6 0x114021864289b7 0x23145ca873e918f 0x270a467c34d0d32))) (q (q (w 0x235e53b8a5d0a12 0x226641f85631131 0x23662838521136d 0x132a46fc10105bd) (w 0x26ea475c4d102de 0x236646c8a550a1e 0x23ee4dc80e7140d 0x27e2481c8c513c9)) (q (w 0x233e4ef8a27119e 0x249e49d89a500d9 0x235a01fc095007d 0x147c51d409591b2) (w 0x26ca46bca771386 0x26ea46cca330a42 0x235c46c851d0a46 0x23665e382d691af)))) (q (q (q (w 0x24be01980310581 0x2a12499c3790ea5 0x283249bc6990d1e 0x24fe4998a0f1766) (w 0x299a4a4c68f1515 0x2eea4a6ca730ac6 0x24cc4d749518a1a 0x166c5ff49559362)) (q (w 0x2a1a4adc06500c2 0x24cc54a495f971a 0x278a4b1ca11144e 0x158c53749678cbe) (w 0x14744e7496b94f6 0x1a3c506496f93ae 0x25564aa89c692e7 0xafa4bbc0e709cd))) (q (q (w 0x274a4bdc0d506d2 0x197c4eb897f8a0e 0x158c5354bc38e2a 0xa641694bed94ee) (w 0x22ae4558a76982b 0x29ec53085a314dd 0x16942d48a52982f 0x298c2d88a5498d3)) (q (w 0x154a60bcc1718d2 0x217c1578c69865e 0x157c38a88cb090e 0x127c17b829303b6) (w 0x28244e589e5140e 0x24cc3a98a03140a 0x272417689ca98d7 0xbc417b89e498db))))))))) (q (q (q (q (q (q (q (q (w 0x2dcc5e182f198da 0x2ab2635cc6b11de 0x31b62f28b5f0ada 0x30a637c4a709c5) (w 0x27c0878aa30f92 0x154c271846b02b2 0x128426f84bf0bca 0x26244f789ed0abe)) (q (w 0x31c64f589f1129e 0x2a92639c6151549 0x18542f1809f08b6 0x12fc2a985510c26) (w 0x2c0442f8869112e 0x31d62af88cb11a6 0x1bf41e1836f1705 0x178c2f28483033e))) (q (q (w 0x201c31084bc98ef 0x31dc44a862190e6 0x1d3c35d865713ba 0x261e2af890b130e) (w 0x157c4c3862111dd 0x274c4ea8293094e 0x275c4f089d11392 0xcac55146218cbe)) (q (w 0x31e632f89cc98ef 0x184421346218c42 0x210440285510c26 0x2c445fd8431101e) (w 0x2a8c1e18857068e 0x178c2f2845f033e 0x1d4c1bd837d0526 0x217c6348bfa98f7)))) (q (q (q (w 0x31ec44a88931026 0x21cc4434c698ea6 0x5642a984bf18f7 0x1ecc3f681a502a2) (w 0x157c2f185e508be 0x11ac5524c7d8942 0x184c30a8553013e 0x201c42f84bf09be)) (q (w 0x22544498873063e 0xdec63482f518fa 0x76c3a9874f06fa 0x31fe14984a10abe) (w 0x4dc640c7e90349 0x27c0a980bf0f0e 0x184c30a85530bca 0x217c44b84bf1907))) (q (q (w 0x23b44798873100e 0x12841498c7f11de 0x2a4c52e89f90abe 0x25e44d18a6b144e) (w 0x24ec4d28a7713be 0x2a643108a4d1272 0x32161a48aa88c43 0x26e24b3c9671529)) (q (w 0x251c4c189bb18fa 0x2efe05f8bbe990f 0x184c6394c89990e 0x21a423580b51917) (w 0x76c25384df0566 0x25745218a41136a 0x1d3c2438c891326 0x27542538c749913))))) (q (q (q (q (w 0x27444c2894b13a6 0xa4c5748c8913ae 0x1d3c1be837b18e2 0x11b457d88970ea6) (w 0x234c580848710be 0xc2c38a88cb1192 0x2a64635862105ce 0x188663c8967182e)) (q (w 0x2fc1598b051755 0x31fc173830b1386 0x269449d893912c6 0x157c0ed89a312f2) (w 0x2eaa574ca270526 0x201c42f88971906 0x23bc47688f310e6 0x157c250829315d2))) (q (q (w 0x289c5498a5d13f2 0x29dc4ef897914d6 0x259c3108a4d1272 0x27b2310ca99182e) (w 0x274a574c9ef0b46 0x1c944f04c6b8cbe 0x216263cc65f18e3 0x188242cc4270f1e)) (q (w 0x1c945494c7998f2 0x12f2310c62118f2 0x1e1c3d7856d07da 0x185406080b90692) (w 0x21a41598bfb0c26 0x31e61498b01090e 0x24cc63fcaf3140d 0x249463c88ed1907)))) (q (q (q (w 0x76c27e899912ca 0x27545298b87093e 0x322660b8a6f14c6 0x2484646cb8718f1) (w 0x31a2647c961132a 0xdec1868c7d05ea 0x24cc3a98a0506fa 0x157c647889311da)) (q (w 0x265c4ca896114aa 0x12844918a6114be 0x3c425499783b6 0xf4231884b87fe) (w 0x109c42d87ec98d3 0x179422d885b834a 0x137c23688910bc6 0x2fc05c813718d2))) (q (q (w 0x18441f583ed0182 0x154430786130c2a 0x2b6425e8bab0aa6 0xa4c580885f10d2) (w 0x1fb263ec55f0942 0xd24648c1a50f32 0x2fec09a8433017e 0x1e942a985511756)) (q (w 0x202438788871612 0x76c2508293100e 0x2e44254c938126 0xf425e8bab07d6) (w 0x212e30a86130c1e 0x4d409c84331909 0x1e942a9855117f6 0x212c43788771082)))))) (q (q (q (q (q (w 0x128464986130c2a 0x24c22e803d03b6 0x69423480ec9927 0x11a60bc81350272) (w 0x221c439884b100d 0xba417a84690aa6 0x117402a81791926 0x137c27185e30bca)) (q (w 0x157c63e887b1126 0x29ca63ec4a10526 0x21a4649c6110e4e 0x9145044c958526) (w 0x23b4271893301ba 0x29ec53c8c9510f6 0x305c388899718fa 0x21a447649978942))) (q (q (w 0x1c7264cc933192f 0x13f44dd8c9b864a 0x26da64ec4fb0a06 0x295464fc5151936) (w 0x265e4cb84fb193a 0x24cc650caf31395 0x18a46464ca391da 0x328c5808869097a)) (q (w 0x252c4e9855f09fa 0x275c4f189851212 0x305c64484a1132e 0x1f4c3df49978526) (w 0x2ff61bd8bfc9913 0x280a30cc61907fd 0x138c49980dd048a 0x290c253887b11da)))) (q (q (q (w 0x328e3308c68991b 0x1844652c7271491 0x129c6468869194f 0x326c4da4c8d9486) (w 0x293c64684fb0a12 0x265c5288a451482 0x27924cbc293182e 0x32a64998c8d95e6)) (q (w 0x18546344cab91da 0x192c6344cad8c1e 0x31a66568869053e 0x2a8c43486150f15) (w 0x1d3c1bd833508ce 0x137c42188f30ea6 0xf9409b813918d2 0x12f42a9855107d6))) (q (q (w 0x13f46558b0110be 0x27bc4f6855f0942 0x27c4486894f1312 0x265c4fe89eb1392) (w 0x1a4c1214997982e 0xd1c13c8427044e 0x21543dd8aab07a2 0x1fac27083c3078e)) (q (w 0x116c0d284690fd2 0x178c2f2819f0866 0x4d409b887b1126 0x2940a8813a90ab) (w 0x21cc606415182f2 0x1f9c0a88553110e 0x11740bc82610f66 0x178c2f287530e9e))))) (q (q (q (q (w 0x224c47684df09c6 0x157c4c6895710f6 0x287c27e8a1d0942 0x31dc09d41519432) (w 0x5445808c0c931b 0x28ac50e8a1b0abe 0x265c0a8ca1f1432 0x13f463e4997982e)) (q (w 0x27ec52f89e10b46 0x293c5148a6d14f2 0x188438889970e4a 0x265e64a8a788c43) (w 0x157c2a884631095 0x217c56c84df132e 0x23b4439831f100e 0x212e149849f11de))) (q (q (w 0x1d4c53d8c7d13c5 0x31a2425c7111096 0x15441f583e5013a 0x12f45d584df09c6) (w 0x23b4439831f10be 0x24343a9855f11de 0x212c4fe89c913e2 0x299a425cc9d093e)) (q (w 0x201c30889978e4e 0x29b43a9829311de 0x127c4258a6f13de 0x323c27d8c9e9097) (w 0x1d4c0ed84a111da 0x274c52989ed14aa 0x212e60b884b14c2 0xa4c4778ca7100d)))) (q (q (q (w 0x27ac5278753094e 0x212c5288a431482 0x305c0a8484b982e 0x303632f8a7682a3) (w 0x197c5354c7793ae 0x21a264ac9d5191f 0x32b44e48c9d8526 0x31ac52e4c6998d2)) (q (w 0xf441f58c6898d7 0x12fc2a884bd013a 0x2b6642f8ad90abe 0x2744634c65f1499) (w 0x129c26f84e315b2 0xc7c63b8c9518d6 0x1d4c47788ed10e6 0x5444258a9912ce))) (q (q (w 0x1c9453c4151982e 0x1c4463e8c709097 0x259c39289fa92cf 0x1c9453649679096) (w 0x297a4b3c96715b3 0x259e4b38c9f8e4a 0x259c653c725149d 0x197c63e496796da)) (q (w 0x1c5463c88ca98fb 0x29ac0ed82f71957 0x24944b2899913aa 0x32b463e8c70995b) (w 0x197c4fc4c7d893e 0x31f4657c9c9195b 0x12846554c7d9096 0x27b452a82f703b6))))))) (q (q (q (q (q (q (w 0x24844ca896114a6 0x329c63e8a5d13a6 0x2b624b3c9671532 0x259c64f884b0b46) (w 0x212c3928a289097 0x546310837302a2 0x23b457989331411 0x1c9c539861110d2)) (q (w 0x29ec53c89f10526 0x24c04785e88c43 0x69417a8bfa8127 0x1c9c506484b865e) (w 0x1844579837912cf 0x31f63938a8a95b3 0x284a56cc61115b2 0x32ae1bc8ca795e6))) (q (q (w 0x31256ccad9152e 0xad45fd809d05ea 0x15942b087af0692 0x4d44254cb18526) (w 0x1fb465885530bca 0x11ac3d987bb0f9a 0x24c01e837b0e9e 0x1f2c3cf484b830a)) (q (w 0x2fec15980c50692 0x28541748bbb01d2 0x129c2b2856115e6 0x1c4402a81db0526) (w 0xb9c17488549963 0xcbc15a8bfb021e 0x129c2a985510bca 0x32c404981db0526)))) (q (q (q (w 0x24c27180551096 0x210c42288ed007a 0x1fcc6008891101e 0x2b64402880910d2) (w 0xa4c25387110966 0x1c9c4df485583b6 0x32ce29a8c9a95b3 0x32cc56c8bbb12cd)) (q (w 0x23bc18f861115e6 0x184463e84a716fe 0x3846428bfa92cf 0x271427180e185ea) (w 0x23bc6598813063e 0x269c49e8a9716fe 0x184c30a896712fa 0x15842b281db094e))) (q (q (w 0x138c3a98cb0990b 0x203c42188ed0126 0x201440488691122 0xa4c25384b3190a) (w 0x15409c8ca2990b 0x137c27185530aa2 0x23bc476831f10be 0x1854309860f094e)) (q (w 0x313c0f487b89947 0x9e43dd8787142a 0xf143d782e7061a 0xce41a383490786) (w 0x4e41e88c7d16aa 0x67c0bc8055026a 0x15443a9845d0866 0x178c2f284e30aa6))))) (q (q (q (q (w 0x23b4416803d0126 0x22444218845103a 0x202443488071802 0x129c3888967100a) (w 0x328c40341798526 0x5e454b8b7f11de 0x129c3888855190a 0x1c9c4ed41798526)) (q (w 0x272a1e8c61103d3 0x138c49980dd048a 0x2024434884311da 0x5e44f189e107a2) (w 0x2aa20bcc4a70526 0x1c9c4fa47b98272 0xde464648558c22 0x37412289e492cf))) (q (q (w 0xc7c40384e30532 0x21544b38b7f11de 0x129c0bc89fd13f6 0x18446598ad882f3) (w 0x259e189871c848b 0x3841224ad98a6a 0x138c049803d00aa 0x225c2b2856109be)) (q (w 0x23cc6518813063e 0x129c3888b7f11de 0x76c30a861306e6 0x9161e8861118fa) (w 0x2eec1e8caf31429 0x23b43a98cb3138e 0x91440488691086 0x9161b984a70526)))) (q (q (q (w 0x9ec364822704c5 0xfe43c787bf0f3e 0x79c07289e907ee 0x32cc4fa82e1135a) (w 0x253c4868727061a 0x1584072c0dd1312 0x4d407242638aca 0x15442f185530866)) (q (w 0xa6415089e504c6 0x225c26f84e3053e 0x23cc18f880710be 0x215447788ed11e2) (w 0x9144fe89c916fe 0x2712072c373094e 0x158407082459966 0x184c30a8ca30aca))) (q (q (w 0x204c18f880709c6 0xa4c0ed8b7f11de 0x269c49e89e1152e 0xdcc07289fb12fa) (w 0x129c388862102f2 0x1e4c3e640e196da 0x7ac073834b018a 0xb4c16a8bfb0566)) (q (w 0x2bcc503837905d2 0x207c40384a90956 0x184464188ef1026 0x76c149872714ce) (w 0x25944ea89ef14da 0x12cc0708a6f124a 0x24cc5798a0481c3 0x43c08985e481cb)))))) (q (q (q (q (q (w 0x1e7c3e38561018a 0xd2c1a4878f0f0e 0xb545fd82b303d6 0x28141bc82e905a6) (w 0x225c25784ad15e6 0x23cc409881f100e 0x296430880e511de 0x29540ed82930e4e)) (q (w 0x26544b08a5313da 0x298452f89d31242 0x3862598c1701c2 0x232c539861110d1) (w 0x129c17b8bc30e4e 0xa4c4eb8a6314ee 0x5e642584e281cb 0x217c236889709be))) (q (q (w 0x232c46488d3090e 0x2a1c49882f71786 0x1c2425987270ea6 0x2a1a131c1db0c22) (w 0x2bf4131427b8e4e 0x9ec17b85071786 0x212c3a942638c22 0x2bec44b84df09c6)) (q (w 0x234c243885f08da 0x7a2310c8cb1192 0x31f44cb861104c6 0x7a60728c170c22) (w 0x3002131c2f71785 0x2014407889102f2 0x1d4c40488451086 0xa4c253886911da)))) (q (q (q (w 0x5e42828a3a82f3 0x12cc0ed82631272 0xa4c25388051192 0x300461b89d882f3) (w 0x5e44ef85070c8e 0x21a4476874f0d76 0x278a0bcc293094e 0x23240bc8a9504c6)) (q (w 0x5e614984a7100a 0x1e4e1be837b1559 0x3940f481791929 0x3966358caf182e) (w 0x141c13181db0c41 0x297c4f08a97094e 0x29e44fd8a93127a 0x305c07080e514da))) (q (q (w 0x38619481510966 0x1022072c471051d 0x23b43a7415188fa 0x7a61bc82d482f3) (w 0x98e27e85051459 0x98c52284ff1465 0x1afc5c58bcc84c7 0x212e4998ca68c43)) (q (w 0xaba42ac30d1401 0x2bf61a4899783ae 0xc2c5aac0fd05bd 0x31ae24485e29787) (w 0x14a42654c7d8ac2 0x323607e84f2990b 0x198451d4c958a52 0x328e070865f167e))))) (q (q (q (q (w 0x277c658c65d139d 0x3846518b3f196b 0x32de257878e9947 0x32e62d080dd158d) (w 0x12fc65dc0bf1355 0x2d9a65ec4fb0a5e 0xc944d58b678a2a 0x1e3a65eccbd0e3a)) (q (w 0x119c6394cbf8c2a 0x4dc1ea837b18e7 0x15443a9874f0272 0x210457d88050aa6) (w 0x26141498cbd10de 0x157c250894b1212 0x32f64ea85a513a2 0x12f42f18413139d))) (q (q (w 0x23bc4798873112e 0x2e7c4c34cc18a26 0x252c484898518ea 0xdf41b985130942) (w 0x33042d2875306f6 0x157c2d28cbd13be 0x27844e889d50942 0x198451649878526)) (q (w 0x31d643484a1173f 0x32f647682930c22 0x3306246851f0bc5 0x329405f894718f1) (w 0x1c6427d852f0126 0x23cc44b88ed0e12 0x204c14982b315ce 0x23b41498c7511de)))) (q (q (q (w 0x157c5dc4c7583b6 0x14bc4da89b30942 0xb9c17a871d09f6 0x23bc4398cbd18ea) (w 0x31d65e689c09773 0x31aa652c6611461 0x12943c34cbd8ada 0x2ee46524cc38946)) (q (w 0x2ee42d28ca49773 0x10cc22d84269773 0x1fac42e81a50bce 0x184430a878b001e) (w 0x4d409c813707aa 0x3e5b385530aa2 0x12842af85a5100e 0x293449c897914d6))) (q (q (w 0x23bc43982931772 0x23cc44b88ed10be 0x24cc5798a029773 0x2fc5838b66998b) (w 0x2b941928954960f 0x255638e82e7160e 0x26ca663c2f5160d 0x14bc6638c8710e2)) (q (w 0x21c60ed895509f6 0x1e942a9832f0561 0x2d9c43788771082 0x128414982f5017e) (w 0x157c438432f8abe 0xa4c1948cc50942 0x21c63a9837b06fa 0x258c1978bc31385)))))))) (q (q (q (q (q (q (q (w 0xdcc1948871149a 0x320c53548718ea6 0x484518487190e2 0xacc40b8b7d12ab) (w 0x26e24b1c1db05ea 0x12dc4b18bc38dd6 0x13124b1c5db0bbe 0xacc40b8b091826)) (q (w 0x76c28a82f5017e 0x169414989631786 0x31e43ec895492c7 0x259449282f5017e) (w 0x177c5e181db1332 0x1f664b185a50bb6 0x258c3ec8cc71785 0x29ac2d2829303b6))) (q (q (w 0x2ee443885a51486 0x217c44b800e8fb3 0x23b44798873100e 0x24f44be829311de) (w 0x3e2d2855f0942 0xc34438c52f0e39 0xcbc50989c512ab 0x169400787531266)) (q (w 0x1f645278a6d1526 0xcbe32f8986801f 0xbdc3ecc29315f9 0x15c42b68aaa92c7) (w 0x261c197800e95fb 0x271a007cca301c2 0xa4c0ed8cc70dd6 0x29442af84a113c6)))) (q (q (q (w 0x261e0ed8c78865f 0xbdc28987151196 0x29bc250832f152a 0x26044d489e314a2) (w 0x328c070800f1282 0x1c7429789ba801f 0x26ea197c2e705ea 0xa4c15980bf0dd6)) (q (w 0x2012197c1db065e 0xa4c197880f1926 0x128453c80e113ae 0x328c0078a4514c6) (w 0x2ee6368863a865f 0x3c4eb832f1819 0x4e422d8858801f 0x154c2a885e307da))) (q (q (w 0x12f430986150c22 0x21cc403885f112e 0x128447788ed11e6 0x184c639432f8abe) (w 0x21bc42088050aa2 0x27a405b83eb097a 0xc3438e852f135a 0x1d3c1be837b13ca)) (q (w 0x243419787531266 0x12842d28989129e 0x9f412140b78abe 0x1ebc24781d90d36) (w 0xccc22d878710c2 0xfb41f58337026a 0x154c2a885e307ca 0x21cc42f8897097a))))) (q (q (q (q (w 0x23bc47688f111e6 0xa8414f855f0942 0x12f41f589e883b3 0xcd42a9888710e6) (w 0x243405b81d90ea6 0x12842d28989129e 0x2bec65440b78abe 0x169405b84bf10de)) (q (w 0x27c44f7855f0942 0x27246568b6d13d6 0x384651800f13fa 0x2de32d8a4a801f) (w 0x329a070c25b1071 0x766149810f05aa 0x10ec02f888d0af9 0x24f44d385e50bd2))) (q (q (w 0x7660ec82448487 0xde41e1830d1425 0x90c0cf81d906e6 0xacc1a3834b0692) (w 0x204c40f889717f6 0x76c14988ef11e6 0x212c4f08a4f16da 0x284c56c89c483b3)) (q (w 0x27840ec82e905ea 0x2cfc52f41d9949e 0x293c54b81d90b52 0x76600785450e52) (w 0x4f2121c65f1525 0x8ac19f8245813e 0x278213ec32b0ffa 0x54c19d42438486)))) (q (q (q (w 0x5c02142a18562 0x1ca4121432f8036 0xac20ecc00f03b2 0x90e149834b0182) (w 0x201a199c49f09c5 0x179219bc4a30c36 0x241a21dc0931922 0x26ba2bec9230dd6)) (q (w 0x26fa34dc325061a 0x1c523feca590dd6 0x117c2f1484b8a26 0x1fac3dd8afd10b3) (w 0x3234508488d8fd2 0x313c64480ee91e3 0xf8c25e498985aa 0x2e458c43e38946))) (q (q (w 0x2bf41f1878f094a 0x1eec3df8aa30f5e 0x330c1f687ae9787 0x2c045e14c0d898a) (w 0x2f0e28987151196 0x2a1a609c25b1559 0x196c2474c738c22 0x1f943d6804a98f3)) (q (w 0x8441a0813d0cd2 0x95612a825b04be 0x6fc02580910421 0x17ac1a084890916) (w 0xcac57e81a5027a 0x1ea43f4880b0f5e 0x9545e187bb1546 0x1d443a985af0b5a)))))) (q (q (q (q (q (w 0x2bec4688b131056 0x2b9c46988971192 0x2fc05c87d90486 0x1c5446584870566) (w 0x31b212ac2930a26 0x97e289888d034a 0x12262598b551531 0x2a42245c65713b9)) (q (w 0x127c530480b8cb6 0x31b6394800e911b 0x2f0c17181e70f69 0x284c2d6830b01fa) (w 0xde41bd832d04be 0xa4c12a837306fa 0x43449e89a712fa 0x234c44b88c915f6))) (q (q (w 0x232c24387d90486 0x297c38485130e2a 0xf9c025432d893e 0x70c13c8211097a) (w 0xd1c19688690782 0x23445898b010526 0xde4509830b06e6 0x1eec3d787a91786)) (q (w 0x97c2d68aa315fa 0x2bec46988970486 0x9541bd837d1192 0x1f644be810d03b6) (w 0x144c38a88cb090e 0x76c5fd893d134e 0x144c38a88cb090e 0x1d4c4c388ec8387)))) (q (q (q (w 0x16a427e849f1956 0x269c4be86eb14be 0x37459b4255927a 0x207447682d50ea6) (w 0x70c12a8a9284bf 0x329a0e1c54513c2 0x70c17b8a9305d2 0xdf45fe41c393c2)) (q (w 0x8be0e6822e84ab 0x1e3c3d78afd07c5 0x7ac3dd8aa30f7e 0xb541698c4f01be) (w 0x16bc2d68af31426 0x25f465587530ea2 0xd2c28a893d134e 0x203c57d86ad0692))) (q (q (w 0xa4c15988171612 0x37e0ed82f5017e 0x331a13cc0a501e1 0x68c2ef813d094a) (w 0x48451e41a38306 0x16b4551832b0346 0x1d4c3a8818304b6 0x25f4655833b0672)) (q (w 0x2bec5768515134e 0xac440b8b7d101e 0x151432f8a9301be 0x37e05f829305ea) (w 0x48625184a50f15 0x70c4e281db01bd 0x76463689e1152e 0x1af453940df801e))))) (q (q (q (q (w 0x1ca453c41a394ea 0xcca06fc00f01be 0x185456441c38b52 0x1ebc1f1878a83b3) (w 0x27d435e89f6865b 0xf8e30889f48693 0x3c06f872913f5 0x1eec1968aa2801f)) (q (w 0xcb62d6885881bf 0xc2c24440df81be 0x28444e180df07cf 0x2fc42589791346) (w 0x2b9c15881d30172 0xd345fd82430fb2 0xde41be83730526 0x2dcc409887306f6))) (q (q (w 0x225c46d8afb11c2 0x1ea62b78bdf11ca 0xdcc2d48b5514b9 0xdc40a781a48f6b) (w 0xf1c3dd824b0fd2 0x178c0cf84610786 0x1ed4230c5e50e9e 0x268c50889c30912)) (q (w 0xb9c17b82f512f2 0x239457d88970f52 0xca42b78bdf11b6 0xde41be83730e76) (w 0x8ac19f448986f6 0x1f843fd861b027a 0x1ebc3cf878f100a 0x110c0e980b9096e)))) (q (q (q (w 0x258c5fd82430562 0x121c4158bdf0e7e 0xd3446588c916a2 0x28ca30dc2f70526) (w 0x186c38a88598a2e 0x24a44cd8a7705ee 0xdf42a2848912d2 0x2d544e9448986f6)) (q (w 0x1184468c5a90c37 0x1c545ba82e71356 0x23945b98afb112e 0x144c5ef88e111b6) (w 0x252c4ef89cb0ade 0xca424489d7130a 0xde41be83730e76 0x251c06f448986f6))) (q (q (w 0x265406f493d9306 0x204c462498792c2 0x2f7c564c8e1134f 0x28ba59bc56f15fb) (w 0xe412a487190e2 0x16a424f84e30126 0x198415a80b910e2 0x204c1bc829303b6)) (q (w 0x225c19688e1063e 0x21c646d8afb11ca 0xd3443886611365 0xbd4173856f17be) (w 0x13ec3904871966e 0x2cdc17388711787 0x7540ee80de90e3 0x1bac4e94bfd95f6))))))) (q (q (q (w 0x2fc4d58bfd09fa 0x2fec12182b10172 0x26141bd837d0526 0x4825fec94b1212) (w 0x2fc5b382b503aa 0x1eec551882505fa 0x26143888293065a 0x26aa636c94b1212)) (q (w 0x13f428a89d30dd6 0x225c4388bfd18da 0x2394439881315f6 0x15bc5ef88e111b6) (w 0xdec1bc837d069a 0x2dbe2da8b6e90e3 0x2ff64eb86611465 0x1226007848910e2))) (q (w 0x268c0e980b901bd 0x90c3ec82b112f2 0xa4c1a6884b17f6 0x236c57d8b731026) (w 0x21cc41488e5112e 0x37e2b78bdf11c2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1677910021),(1,544983937114873861),(7,77380624410230995486212155),(11,927837191354343568),(12,927837191689978000),(13,927848737300267152),(17,1080970574069645424),(31,1376393),(32,873787398286360708),(33,873790147803627652),(34,896322989347455108),(37,145140366901257),(38,10201727113),(39,126457663250626),(41,136903627571353),(42,8053252101),(43,9445818436615727816864),(47,15089778950057228369924),(62,14942214005766452543494),(63,873787398823231620),(64,873794545850138756),(65,932351786366419076),(69,113261375897733),(72,1369155862660497452),(73,1585320401457315857),(74,1117015867252736089),(75,1008894837821505688),(76,1080961229026328744),(77,130307161989326),(91,131955623100457),(93,93091900048575593386844185),(97,10182836931263069331474),(98,10182981046451145187346),(107,810733705035423890),(108,954848893111279762),(109,954862087519273109),(111,2765465288831348152063871951123851034461806622),(112,18444864051511679574889418418651529222),(114,123159329734855),(118,10256632915856673923090),(119,10256777031044749778962),(120,10256777044239291965458),(130,819742003801809042),(131,963857191877664914),(132,963870386017198226),(133,963870386419851410),(139,169882935853116),(141,693273020434118520414937464851),(144,14499523693536048365572),(168,131406002446530),(176,123156108107928),(188,228706942304350),(197,693282995584776865948694134792),(209,8855491120847215517792),(210,1297054836638056472),(211,1297089471455674396),(218,131955422773452),(225,103367843486943064869216278),(227,127243058301481241373081635),(236,1769969080590188548),(241,94569275629730),(242,98967590576290),(244,93696436758871651297673238),(250,10847144912193109418018),(256,132506654728355),(259,819750800968704162),(260,1035923583082487970),(261,1035927981531652258),(279,837765199746654375),(289,11363577187812761837597),(290,10404368998033204142101),(298,21103076617032902910794694382447624198),(303,1030031402612367521627907743794),(305,123159530119255),(316,10256777044239291998231),(317,139104864895082),(318,35901635328231150842732386880409452967549609410581),(319,12282224793),(327,123159329751244),(336,6369439205351388386427540016087069),(347,193137688850243785514731831302),(359,136903694655641),(360,5679292585512029887619699707158548),(365,6752323574330410852500),(370,1040435979809480854),(376,819754099503210553),(399,3449175),(405,3219739),(406,115465402853035462873514063),(407,62266099929281262238433412),(409,12617996333166656921622),(411,1896074272699867186),(420,8855491096657959706676),(488,1153061159294713910),(491,128451984265228652957433923),(497,128654940856372),(499,74961665813236575493627989),(504,13691822274),(505,14228750533),(511,12027736546106405347394),(512,9445818437715239444640),(516,117661570228418),(517,131956429430990),(533,986402131136774339),(541,479133691420904558971048070542082453995524),(546,128452353245149422426865732),(559,210015244394575),(560,1287482270614536568096045915995964665784323114196870189358092883460102),(564,27505239355246035083657239),(566,3383639),(570,1153054011597381808),(579,3416373),(580,348491351259709181028502026079850073645109),(581,131952670613544),(583,12396716465226540220488),(584,15973802023),(588,126457663250629),(589,136901748498596),(590,69823657405494696363671704),(600,120895902762751938202714130),(621,767549121555991691221352726566),(622,767551539555204873069378551846),(635,15089787958356128956422),(679,20771418766623103065175181218470658098),(702,1153058402730688536),(715,9335047913924214259844),(752,208915598811196),(768,77380144848953016866701473),(780,98531107105239230348541987),(781,57430765657765111967432744),(784,314470925933356883129806790729),(809,187475256262750),(818,14130629347210840129606),(832,7343049350197241128486661276581930),(845,136901613240344),(852,8892398125842777112708),(853,9335119983611806351492),(854,3383607),(857,138554573168874),(858,230905965559902),(859,131957302050973),(865,314467903397406381426747187262),(870,990910679573176515),(884,16711950552),(885,140754200223897),(887,136903627808952),(903,237501088940082),(938,10367340416192292995092),(945,3137917),(963,14351864145614343290884),(964,16107315273),(965,14499438098204019703812),(966,9445818447612589170864),(967,14647012050793696116740),(968,26598581893041405328302085),(969,21103076649220553042591711637287256068),(970,210564866211932),(971,14942159955973048942596),(972,14794631044877875544068),(973,8892186430823445373088),(974,229256563884124),(975,14610163604140780027908),(976,14093884482798926389303),(977,140203907670182),(978,3547445),(979,38388006954229444257472567),(980,337597328945628467393279761986531596083241),(982,3252489),(983,14315015698961427202052),(984,4237314471934653280185028529401894961879760900),(985,14794640053176776130566),(986,5030493198954072808159050946306111),(987,14942204997467551956996),(988,123875410563966681466545386598760192196612),(989,14351918195407746891782),(990,14228070484),(991,14610172612439680614406),(992,129660910084843282132140099),(993,119989208398040966321684498),(994,102816686710948),(996,3219733),(997,3252501),(999,3186967),(1001,3252503),(1003,136903694672041),(1004,11363460092572981370921),(1005,3449113),(1006,130857387212871),(1007,3547417),(1008,3186971),(1009,1040432131384615062),(1015,3318049),(1016,117571356758811707972272146),(1017,233103042428978),(1018,3252519),(1019,169881123831858),(1020,132506655056079),(1021,3186987),(1022,9445854490696480374808),(1024,3285291),(1026,227055728476210),(1027,231453774987314),(1028,235302065684530),(1029,139654083887145),(1032,3481929),(1033,3449141),(1036,16711950551),(1037,140754200232117),(1039,3449143),(1041,3547447),(1044,12544348973408136634373),(1045,3416379),(1048,3547451),(1051,3187007),(1052,1825609996878532713806429142777862),(1053,1040432680737775752),(1055,981891382267494490),(1056,3383643),(1057,3514711),(1058,3514715),(1059,3187015),(1060,3252551),(1061,1693419986855043128),(1062,9445818437715709329577),(1064,3449161),(1065,77379554481080116186841295),(1066,136901613387830),(1067,3219787),(1068,1008872843427651669),(1069,2150128559605563465806023013662744),(1071,3416411),(1074,140203907670214),(1076,229254751731762),(1077,873790697559441448),(1078,1035934577795940454),(1081,3449173),(1082,12580949705037439189012),(1084,139100570427540),(1086,9150566915105746591839),(1087,873787398353469464),(1089,873797294629208116),(1090,106663500726344),(1092,1053948976305422442),(1094,1144031961552691283),(1095,1116999371088609400),(1099,3514721),(1100,67707889552622769098694749),(1102,3416421),(1103,3449189),(1104,3481957),(1107,3449191),(1108,3481959),(1109,1139547060199948383),(1110,3416427),(1113,1135013769598091388),(1114,2271904730338006148787891343589382),(1116,873798394140835894),(1117,954869784503271508),(1118,963876983758012502),(1119,3800452668132514504777),(1120,828761848514101396),(1121,126455112409128),(1122,11363757331797856657449),(1123,8781690617263169880196),(1126,231461761261624),(1127,614074481177745236606957002808),(1128,3854113441942829442989760260595752),(1131,136354475475033),(1132,12654718666383810674710),(1134,4612231013361833705528),(1135,968378385838825619),(1140,1117025214779031651),(1141,118761551593629),(1144,74961592143371463153352758),(1147,1376359),(1149,8043600154838470156311),(1151,1884328),(1153,762626076965977563893521104937),(1162,16107503728),(1171,1117004869317918840),(1175,12349513861),(1177,1720444882952609847),(1179,131957099831405),(1182,157163363626969713001613963768005873949142385722433225864538898436),(1183,115461271264294843655635003),(1188,1144042956669296749),(1190,8634085152667758051421),(1192,103366625956794904290451481),(1194,1153058408234410137),(1197,1135030266031153285),(1199,14020642517378097152060),(1201,11363739317399145783337),(1203,1153058408301519001),(1205,9371954915616207380573),(1207,1008898683628625960),(1209,1053942376752324662),(1211,103366625961301252495564825),(1213,117110337872029),(1215,7895963134812050104360),(1219,157163363627016106909589395950241352099441662958401973463634034692),(1220,28317832031714857941190544562782150670487830790150),(1222,1582171564033141253508066162376710),(1227,93089501971846011145265193),(1232,2031761),(1235,15532721492456215322665),(1356,1117015867253227609),(1357,123159664599129),(1358,828761848581218452),(1359,972895730301067417),(1360,3121509),(1361,14462598659850004201478),(1362,1582191371073917402547305542893572),(1363,1720444884026351671),(1364,1541626551262151142884897198227460),(1365,14499483139698522718212),(1366,1582216129875072045039775274549252),(1367,3137877),(1368,131956832206944),(1369,15384854804241291034644),(1370,2810197),(1371,93694961032856553415655449),(1372,15033311328),(1373,3088693),(1374,1630363545428901930),(1375,1076469725167599760),(1376,3383659),(1377,3121515),(1378,1630371791967707210),(1379,1121518367436087446),(1380,14056981966559451193385),(1381,7527122861919342559364),(1382,990910679572979859),(1383,1148554809278136473),(1384,11363757331797856657444),(1385,136905372737752),(1386,136905372737751),(1387,1121496924677259414),(1388,1153058408100192409),(1389,16712081592),(1390,16712081589),(1391,1720444883556876367),(1392,3137879),(1393,6936804533563909546151),(1394,140754200232119),(1395,1387139475112869893),(1396,8043744285420178628660),(1397,2892117),(1398,3383611),(1399,15237289861050295271466),(1400,140754200231993),(1401,17181909175),(1402,16980582583),(1403,140754200305877),(1404,1711436584387829820),(1405,3383679),(1406,4612100382032457539625),(1407,136903694655657),(1408,3416405),(1409,210022760964158),(1410,2793781),(1411,1967621538214139726163142689194009),(1412,3514709),(1413,15827702778744751554580),(1414,9372067505057135509588),(1415,210564597612600),(1416,1139522868595523716),(1417,3481897),(1418,228706539470904),(1419,1089577),(1420,36573400640615597048528916),(1421,126458199416918),(1422,1085468676608802952),(1423,1121528809709158536),(1424,16980582584),(1425,169882667384888),(1426,9445818460257039810735),(1427,1053937981860438181),(1428,15503507567),(1429,11275214920),(1430,1966248),(1431,16643981425),(1432,104465886945446),(1433,1013430327178879126),(1434,104465887043734),(1435,37782510914145869040623657),(1436,17114800312),(1437,17181909173),(1438,11400367091519416844310),(1439,140754200223957),(1440,17114800309),(1441,17181909161),(1442,94905288805022433649508378),(1443,8523224525002375504008),(1444,1040432681274646678),(1445,17114800297),(1446,1153058408234655928),(1447,1040432131049070728),(1448,3416445),(1449,3121529),(1450,968378385838825625),(1451,10404369027170396504091),(1452,9445881484811622023328),(1453,208915598762076),(1454,140754199961781),(1455,115465402853035462605004832),(1456,103366958029716727928602697),(1457,9445818437715440771232),(1458,9445872480910902206624),(1459,102762273749971679968665625),(1460,102762089264517644076621849),(1461,210015244378174),(1462,17181909081),(1463,115465033918149040544563279),(1464,227064117452862),(1465,3449209),(1466,1693419986250801177),(1467,93089501971846011145134105),(1468,93694961005834405559975961),(1469,242664660703714292890232872985),(1470,3514649),(1471,1720444883154165822),(1472,16711876777),(1473,9335137999109827461252),(1474,98959737905157),(1475,17181909049),(1476,927846537807249552),(1477,194072326029406),(1478,208915598762044),(1479,130857387352233),(1480,102816686727318),(1481,1724210337328127398455371941068804),(1482,3121461),(1483,3121493),(1484,140200014946454),(1485,117571246064808974679588868),(1486,208915598811228),(1487,14227767337),(1488,9445579743086698168480),(1489,1535796199658586172),(1490,1720444884026662999),(1491,14093884491596361900119),(1492,17181909137),(1493,12544200349672563974164),(1494,140754199945385),(1495,210019539738718),(1496,16712081577),(1497,1720444884228071518),(1498,12654736681332277395476),(1499,12544200349672563974212),(1500,132506923622598),(1501,103366625961301253300871193),(1502,36573474427592990593056790),(1503,93090424309049696622813209),(1504,208919893876828),(1505,140754199969881),(1506,15705358435),(1507,2810167),(1508,3137847),(1509,106389641527148872808980553),(1510,106389641527148872808964169),(1511,93090424309049696622772249),(1512,3121505),(1513,209465488818270),(1514,4686036005156035477596),(1515,210564866080828),(1516,37782326334113491792052265),(1517,1720444884228038750),(1518,84672328654871),(1519,1711436584052023349),(1520,1711436585461702748),(1521,2793783),(1522,12654745688531666354198),(1523,130857387237539),(1524,7010609521507941220505),(1525,12544200349672429658132),(1526,9150593986731625611357),(1527,959370087072440467),(1528,16712081624),(1529,140204444418232),(1530,16980582616),(1531,188574767890526),(1532,37783101241497370002866249),(1533,11363464597822077575204),(1534,15033761888),(1535,14765695109),(1536,29622150964808873643917362),(1537,14362140758),(1538,9150512897751291920504),(1539,1121517267924459668),(1540,102266795630643),(1541,12544222869869992517705),(1542,3791251922284465003377357582027264878343929860),(1543,14497259653),(1544,126458064961609),(1545,18444620657644978308782067274657873924),(1546,11437260581316170539046),(1547,1144037465285902431),(1548,64079857656636174083702916),(1549,12544222869869724082244),(1550,871613154393549479224541831200),(1551,9335065932720770252932),(1552,103366367679854926216224793),(1553,1720444882482815007),(1554,15495828025202067570717),(1555,11585127268431583174682),(1556,1040435979876753577),(1557,981901272838471763),(1558,136904298922168),(1559,131955623256148),(1560,93700274307639331088908310),(1561,115758115612351202341609497),(1562,1711436585126076507),(1563,15973802055),(1564,1071973270687629396),(1565,4686036006805235810396),(1566,3121495),(1567,232759326963731764562383650841),(1568,1153054011731583152),(1569,8043735247984354107476),(1570,1711436585461702716),(1571,12618144953603694714950),(1572,93090719474970923953963037),(1573,1720444883153960991),(1574,1720444883153903647),(1575,11437481256048577101871),(1576,8043735249083731468372),(1577,1711436584051974173),(1578,1711436584387518493),(1579,77380144799411771899748512),(1580,14228004948),(1581,14228463700),(1582,209465085984824),(1583,93694961032856003525623833),(1584,1153054010724966576),(1585,9445579743636118282393),(1586,633900261816965561004399952080),(1587,103367622112502831380881433),(1588,136353669611561),(1589,106389051217826615441072201),(1591,12617996334815991488534),(1592,140199007846440),(1593,136355146301539),(1594,7140002437647005208856540536709144),(1595,136354475606112),(1596,12396576851988690042921),(1597,2842965),(1598,106389051217826065685258313),(1599,1153058408434974774),(1600,1747414799375106072),(1602,990910129817288857),(1605,245135703529223352365711671300),(1606,999917878961954969),(1607,136354072313897),(1608,188180185373013794954013704196),(1610,999917329071923353),(1611,210563054059570),(1612,38387010757986372278476850),(1613,140754200232089),(1614,1878054926186668085),(1615,140202094854230),(1616,1153058405079236648),(1618,14630469673),(1623,136351522816052),(1624,11275280424),(1625,140754200207513),(1626,16644374568),(1627,119989245278008415965200388),(1628,1121514519010205719),(1629,6198790602642570936341),(1630,106389051217824416216490057),(1631,14647160687173585387524),(1632,106389641527148872808865817),(1633,14351949740946371952644)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2474191,get4 s2474191 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2474191 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21c625280b9097d 0x12fc636c1d30241 0x320e09e80c1056a 0x268c551832b10e2) (w 0x20a406f82f712f2 0x204c4398293069a 0x321e2b78bdf11c2 0x90c15880b90279)) (q (w 0xba44784c898526 0x270c551832b1912 0x144c28a89791346 0xd3464384fb1532) (w 0x238440984b30a8a 0x32d4478c56f17be 0x2a662d685af0b42 0xcdc07e89530f1d))) (q (q (w 0x14bc115825f09e6 0x1f9c49e89871002 0x32240e980bf0fca 0x2fec12187d90562) (w 0x2dfc40985450526 0x16bc2d0875104b6 0xcde43988710ea6 0x323249ec6eb12c1)) (q (w 0x1f9c64149878a5e 0x2654641c7b31546 0x21c42a2893d130e 0x261e06082b4927b) (w 0x1ecc3f3813d03b6 0x151449e89531316 0x251c641493d90e2 0xba417a893d1306)))) (q (q (q (w 0x204c2a28293066e 0x16843a8825b16fe 0x21c43a985ad0b5e 0x6ec090433790e6) (w 0x4f406082b5097e 0x252c3d98aa30fce 0x20a44388337130a 0x204c4398b510a8a)) (q (w 0xcec472889711c2 0xa4c576833904b6 0x16b42d78751069a 0x2f7c46d8afb0ea6) (w 0x19e411541218ade 0x12d43f388071002 0x1f641588c8903a6 0x96c409829317f6))) (q (q (w 0x23842a2834d15e2 0x2bc4644433789f6 0x26144a587b30fce 0x2a6409084fb066e) (w 0x1d4c12d85af0b5a 0x2bec19d83390ea2 0x238446d881315da 0xa4c1a6856f17be)) (q (w 0x322419d41218a8a 0x238446d881315da 0x2bbc40743378526 0x1ebc25ac7d90476) (w 0x2f7c39f85770af2 0x1ecc3dd87e7066e 0x1eba19bc293069a 0xcec2bb8c890fc2))))) (q (q (q (q (w 0x20ac12187d917be 0x23bc476881316a2 0xd3419b8b6b0487 0x2e415a43378526) (w 0x8ac02c81d7027a 0xcec19c81c50cf2 0x236c409880715da 0x1eba02cc29311c2)) (q (w 0x1cfc2bb85790d46 0x1f9c401805917be 0x2dac3d9807d0f76 0x24a44cd834d0ea2) (w 0x200c115405992d2 0x19cc0e2823b0f6e 0x1cfc19c85770af2 0x201c5a8882b17be))) (q (q (w 0x16449ec8ef11da 0x26ec3758a55093e 0xa4c1a6833705ea 0x266c49489690a8a) (w 0x20b202ccc7713ae 0x96c19c8337934e 0x1d42577c293069a 0xa4c1a68aef0486)) (q (w 0x1645c3899b1252 0x16663b89d70a8a 0xd340c183370675 0x269c47742438526) (w 0x90c578c753066f 0x16dc49e87528487 0x26ec3758a55093e 0x16403c824305ea)))) (q (q (q (w 0x24a44cd89d718ee 0x3c1a684890242 0x69460e40598526 0xe1441e87ef00fa) (w 0x4f465f87e480fb 0xa4c03e8259067e 0x306c1e78871093e 0x1f627e8bab0182)) (q (w 0x1f40c4817b0bc9 0x5dc2f2407d89fa 0x1e3c3f2813d0b56 0x1f419d8339038a) (w 0x21c440383cf0182 0x13f424f8c1b1756 0x2a544e386eb14c2 0x2cdc17482f705ea))) (q (q (w 0x21cc18f8aed112e 0x2f7c47088db11ca 0x26044d489e30ade 0xd3402c8a7b1282) (w 0x1662a28293001e 0x1f622f81a50bd1 0x1f843d987e90b5a 0x48647788950fce)) (q (w 0x29345558b2312c5 0x16842d68c951546 0x2a8a121c37b06fa 0x23bc44a87eb00fa) (w 0x8ec5ab833e80fb 0x484121807d1556 0x20b41bd837d0526 0x84420c804a870b)))))) (q (q (q (q (q (w 0x8f40fa88151626 0x3456f81d70fb2 0x1fd43e187b30f32 0x4f43f287e70f5a) (w 0xdec1bc837d0152 0x2c00684b083eb 0x1edc3cc88030456 0x1ec40fa833f0476)) (q (w 0xdf414985db0e9e 0xd3439f8c5506f6 0x23bc4168bdf0ae6 0x8f632f8a1083eb) (w 0x31541bc81f5070a 0x2f7c2b9834d0e7e 0xe163518aaa83eb 0x2f7c2b9824300fa))) (q (q (w 0xdec62a834d0e7e 0x8f61bc823d06fa 0x1e6404f87e70279 0x90e14987d90562) (w 0x90c407861f1009 0xf3e1be8293069a 0x8ac0e287f71189 0xcfc11d87b71006)) (q (w 0x176c3a787b1079e 0x151414981f5047a 0x1cfc62a837b06fa 0x20b45ef8573069a) (w 0x197c49c41f591de 0x7d432f8978847b 0x197c52e41f5847a 0x29427141f583ea)))) (q (q (q (w 0x11b409e823d8956 0x1f6411d880f067e 0xa4c090807d1556 0x16a4416837b06fa) (w 0x1f640e98aa88243 0x124454043cf97f6 0x12c0488adf0422 0x2c4c3d5880d1546)) (q (w 0x231435188151556 0x141c28288cf03b6 0xdf42a283290242 0xd3439f8c5506f6) (w 0x1aec2d48bdf0ae6 0x2ef2025c8ef174a 0xf401c89790a0e 0x2b9c2838b228123))) (q (q (w 0x16a4048804b1272 0x197c4e1404b8526 0x1d3a025c04b03ea 0x200c2d6822b0f62) (w 0x2aac3db833f1546 0x2fec3ec824303a6 0xdec1be8293069a 0x20b45ef857318aa)) (q (w 0x1ccc543409191de 0x2a8c555869703eb 0x8461bd837d0b5a 0x8443a787b103e9) (w 0x31541bd837d0e2a 0xd3439f8bdf0ae6 0x2443d288d511de 0x43446b42118a8a))))) (q (q (q (q (w 0x8aa108c04b0422 0x177c401874f0ce2 0x90c08f87b7067e 0x234c2438b7d0fb2) (w 0x25e429087151196 0x84401c8007006e 0xdec1be85450526 0x15cc1a6873f18aa)) (q (w 0x12c477882d17be 0x205c5be811c8423 0x457385210833 0x84401480271272) (w 0x268a025c2930096 0x138c52e42118cbe 0x270c051809d0a52 0x12a244ca4d018a))) (q (q (w 0xcfa025c211134e 0x28c04f88070cf2 0x2a8c3e6827d018a 0x2b24025427d8f66) (w 0x25843388ba48097 0xcfc3fd8c070456 0x74c3d780b312ba 0x1f6415880910486)) (q (w 0xdf41498ae717f6 0x3154477882d06f6 0x15cc2ae834d0e7e 0x2482048c8e117be) (w 0x1ff2248c9050dd6 0x124455586970e66 0xdf42d685a91546 0x1bac520449186f6)))) (q (q (q (w 0x24744da81210963 0x31541c241218a8a 0x2f7c2b9834d0e7e 0x16dc65989048b6f) (w 0xdf4248807d0242 0xd3439f8c5506f6 0x4864708bdf0ae6 0x12464ae8cb3128d)) (q (w 0x9e408d41218242 0x2aac11d833f027a 0x2a8c3c887e70faa 0x16b42d485df0f66) (w 0xdec1bc837d0526 0x9e63998a488237 0x1ec457987331419 0x1d3c1bd837906fa))) (q (q (w 0x9c000811c8b6f 0x46c2db40018052 0xd3439f8c550a8a 0x16de0008bdf0ae6) (w 0x177c60384e712c1 0x257408e811f0166 0x16dc01e8039006e 0x205c2368b7d0242)) (q (w 0x2f7c2ae8091101e 0x151441688e111de 0x486339822a8123 0x117c2b98c910bd1) (w 0x26da2dbc5ad065a 0x24230fc5270a6a 0x2bcc4c54091934e 0x12c5b683790122))))))) (q (q (q (q (q (q (w 0x16a464a8a5c8123 0x15cc1c246738b42 0x309403e8bdf0e7e 0xdec1be834d11c2) (w 0x19cc4d189791272 0x1eae1bc8a111386 0x11ac062809d09cd 0x2aac3cc8aa30f9a)) (q (w 0x1eb60ed86a3056a 0xdcc1498b5514ba 0x25e449c837b06fa 0x28444e186731346) (w 0x1eac18f881306f2 0x2f7c2b98c55149a 0x30723eac34d0e7e 0x1f340d280c50956))) (q (q (w 0x2aac3cc87eb1546 0x29740ed86a3056a 0x25e449c82e716aa 0xbdc17a89c31346) (w 0x1fd624285e88fdf 0x1fde3f58aa3034a 0x2aac24481d70569 0x1ff651d87f70f92)) (q (w 0x224457d87d50e9d 0x315439f85730fde 0xdcc149834d17be 0x270c339837b06fa) (w 0xc7c40983791422 0xbdc17a8a4d0f56 0x2cc26747d585ce 0x29343f7c1db056a)))) (q (q (q (w 0x15d43fe880d85ee 0x225c230855d0ae6 0x1f5446d88e515f6 0x1cec3d58813063e) (w 0xdf41b98293069a 0x25e449c82e706f6 0xbd44e186731346 0xbdc52683791422)) (q (w 0x3c19480590122 0x20f6399895e8ffb 0x1b145404871869a 0x15662ac8c94919f) (w 0x9f43e6800b0189 0x1b1c0fa427d8f66 0x76c15a41f58e9e 0xa4c0fa827d11ab))) (q (q (w 0x25e41bd837d0a8a 0x19cc3a788131346 0xde450882f51386 0x17602e82f7149a) (w 0x8dc55581f51545 0x24e42c3858900da 0x268c4bc89a51276 0x13ec3f7493d8ce6)) (q (w 0xdf402e893c8fdf 0xde45088a4d06f6 0x17617a82f71386 0xad40ac8c790bcd) (w 0x7d427b886703b6 0x17452e805b0a0a 0x225c3f7855d0ab2 0x23944098aed15f6))))) (q (q (q (q (w 0x1ff443888e111b6 0x268c50889c30ce6 0xa4c1a68a4d12f2 0xbdc1bd837906fa) (w 0x3c02c809105ea 0x1d3c3d8827880bb 0x139a3fec993123a 0x307422e84ab01da)) (q (w 0x23cc44b845d8bd2 0x2a8c0d2831f0ffa 0x2aac3e887eb00fa 0x315439f85730d46) (w 0xdec1be834d17be 0xde44c9891d0922 0x16dc55147fd8b52 0x12ac27145b79556))) (q (q (w 0x11ac2734871813a 0x1f1c3e787bb01da 0x75c15a8871018a 0x11842b985750b6e) (w 0xc7c57d88970e9e 0x238446d88e51026 0xd3439d83290ffa 0xdec1be83730526)) (q (w 0x264c48e83790922 0x1bac5208bc30b52 0x24417a82e7136a 0x1eb62d487ac8f8f) (w 0xc7c3d68b8b0fed 0x1a8c555807d1026 0x2f7c62a873f0ae6 0xdec1be8293069a)))) (q (q (q (w 0x1eb62d489051306 0x1ff615a88710189 0x16dc3fb81d70f92 0x225c23085730aea) (w 0x2394409831f15f6 0x16a43d688e111b6 0x187c4c189051366 0x1cec1948ae50a6a)) (q (w 0xdf41b98293069a 0x1c8a3d6c49106f6 0x1eb44d787238a6a 0x2f0c1bc82f505ce) (w 0x244173805d0f8e 0x16da02ec059001e 0x1cfc5fd8573047e 0x2bec44b8bdf18aa))) (q (q (w 0x23244698b51090e 0x2461a687151196 0x2443d6c5070c35 0x24244c289ab0616) (w 0x75411540919296 0x1fec3d8813d067e 0x1e643d7874f0fce 0x15cc11f80b50236)) (q (w 0x315439f8bfb0562 0x20ac57d8b7d17be 0x23244698b51090e 0x24429087151196) (w 0xdf41b98293069a 0x252c484898506f6 0x274a08dc3791396 0x1f1e2d085a9192a)))))) (q (q (q (q (q (w 0x139c26f80a701d9 0x1f4551831f08d6 0x274c1c2807d8fa2 0x252c484898516aa) (w 0x31544e589ab0f8e 0x2a8c0d2845c870b 0x1ff222ec7d10fd6 0x11743e48aab047e)) (q (w 0xc7c44b8b5513a6 0x1d3c47788f31026 0x315439f8573070a 0x2614149834d17be) (w 0x26ac3e3894b1212 0x9521c2c9d11396 0x103c27384df014e 0x6942f486ed091e))) (q (q (w 0x1ecc27b87ed10ce 0x29e1bd837906fa 0x1fa425587cf01d9 0x11ac0d284e709be) (w 0x274c053c0a716be 0x11842b9857516aa 0xc7c57d88970e9e 0xe1447088db11ca)) (q (w 0xdf41b9873b0652 0x1f1c4a5898506f6 0x27441bc89cb1356 0xb9c17c89ab0f5a) (w 0x272c1b985450236 0x15cc63540ed86f2 0x239444b85e4881f 0x3b457989de88bb)))) (q (q (q (w 0x3c1bc805d1396 0x16bc121405d80b2 0x315419d87530ae6 0x121c4158afb17be) (w 0xd3446588c916a2 0x12c44da40ed8526 0x12d614984b48963 0x204c41582430675)) (q (w 0x2bbc3a888ef11da 0x15cc25a8aab1546 0xa4c1a68bdf0e7e 0x382376c5ad0b5e) (w 0xcec19c8751016a 0x204c5768afb0562 0xd3437688e111b6 0x1f3e2d685af0526))) (q (q (w 0x1f3c62a8b950175 0xcdc5bf87530962 0x264c48e85450526 0x2bb4150433792ba) (w 0x315447088db1026 0x138c1e9878e8543 0xad40bf81d309ce 0x8f611e80c5027a)) (q (w 0x1e7c3f087cd1786 0x15cc35187af0f32 0x2f7c62a873f0676 0x204c18f8b511056) (w 0x16a45bf88ef11da 0xbd44da86eb1482 0x2574634833705ce 0xa4c1a6891d1326))))) (q (q (q (q (w 0x1c544bc43378a8a 0x2f7c2ed80ed0dda 0x248464a890481db 0x177c07683d38f22) (w 0xd342d085a90bb6 0x12424744b197be 0x2bc23c8c5e9023e 0x12c62a282110962)) (q (w 0x23c046818b1345 0x201c3e180090f9e 0x314078822b0cf2 0x1f9c3e587d31002) (w 0x96c2d7813d0fca 0x1d443a981d3013e 0xac419d833916fe 0x2bec5738bfb0fb2))) (q (q (w 0x236c3ed881315da 0xd3416384b111c2 0x2442078c5450526 0x176c49c80038006) (w 0x1e42076cbdf01da 0xb543468a110a42 0x5fc0bb80c50456 0x1f2c401807900f6)) (q (w 0x74c04f824310c6 0xce4555879f0f6e 0x2b9c5fd82b10676 0x204c40f882b112e) (w 0x23bc47688f30fb6 0x12d410880ed0ea6 0xd345ef873f0ae6 0x2dd2076c5450526)))) (q (q (q (w 0x1f3c4d1818b8a42 0x19e440387c30012 0x1f2c40080c50456 0x16bc09e87e50fce) (w 0x1d4c0e9809f04b6 0xcec19c8b7f0ea2 0x2b9c5fd87d90562 0x204c5b98aed15f6)) (q (w 0x3c407688e111b6 0x262a28293069a 0x3b6149834d0541 0xcec08f87db1059) (w 0x1f9c64a813d128e 0x1401c803712c2 0x3b414986ed0f32 0xd3439f84b50ae6))) (q (q (w 0x176c2d485af0b42 0x47a078cbdf0bbe 0x260c05980dd0eaa 0x265464a8c07158e) (w 0xd341e980f1011a 0x16a42d0855d0526 0x2365ef85df0bb6 0x4f440e882b0675)) (q (w 0xe44a987e705aa 0xa4c3768799000a 0x12d45ef857301da 0x3c62d7834d0e7e) (w 0x1545738b3d1221 0x97c0598ab28423 0x262c4ca8527180e 0x16a4046821101e2)))))))) (q (q (q (q (q (q (q (w 0x15743888293069a 0x1a343c8408d97be 0x5fc0bb80c50456 0x1f2c401807900f6) (w 0x1e7c3db824310c6 0x133c27d80931556 0xce40e980b3013e 0x2b9c5fd82b10676)) (q (w 0x1f6c409882b112e 0x1d4c47788ed11e6 0x15742b984b5011a 0xa4c1a68bdf0e7e) (w 0x3b40048ac901da 0x270a046c3370a8a 0x1c72078ca110ce6 0x5de2d480f10c3e))) (q (q (w 0x172c2e4838f1809 0x8464d28c9516aa 0x76c15a809f0189 0x24e44d1879f0f96) (w 0x1f2c3f3823c8543 0x24c482879f0f32 0x1c7427d85350c3e 0x15cc11d82a10922)) (q (w 0xd345ef8c550e7e 0xce45a885450526 0xc7c41588970676 0x23bc47688f31026) (w 0xbdc17a81770ea6 0xcdc04682e705d2 0x304a046c293069a 0x2fec19c8751047e)))) (q (q (q (w 0x2324243882b15f6 0x277a11ec2931196 0x176c11e8715167e 0xd345ef873f0ae6) (w 0x3b44a58909130a 0x16a44e985ad0b5e 0x1d4404f80e0866f 0x2bec158833b0672)) (q (w 0x238446d881315da 0xd342d785ad066e 0x3b44a589850526 0x2e3403c822a866f) (w 0x1e6440187e7027a 0x6ec04f85730f6e 0x2f7c19d83390472 0x2d444158bfb0562))) (q (q (w 0x1d4c47788ed1026 0xa4c1a680ed066e 0x26aa19bc909130a 0xf4e17882f90f8e) (w 0x274c1e98b4d13bd 0xad2258c2e70b52 0x187e04f85df8c5a 0xbe430f80c50bbd)) (q (w 0x26ac1758ca08bbf 0x1f2c2ef89df0e46 0xce42b9823b0f3e 0x2f7c62a873f0676) (w 0x23b44098b511056 0xb9c258875311de 0x27444c28909066e 0x3c1a6805d011a))))) (q (q (q (q (w 0x17602c85450526 0x2362bd87991115 0x282432f8af314ed 0x32cc4dd433786f2) (w 0xac4409882c8963 0x2340ab815f0676 0x2f7c39f8443096a 0x20e225ac293069a)) (q (w 0x54c04f8aef0306 0xcec3a8875316d6 0x204c5768afb0562 0xd3425a88e111b6) (w 0x266c49489690526 0xbd42588a76896b 0x291419b84b505ee 0x1514007805d13ae))) (q (q (w 0x1f04404405d80b2 0x96411581210cea 0x90e0c082428963 0xc7c20d85dd09bd) (w 0x90c19f882d10a2 0xf3c25483f70962 0x271c51f80b50092 0x298427d853507be)) (q (w 0x200c60384cf09a6 0xac40e987b70166 0x25041498bfb0fb2 0x90e2ae89a91302) (w 0xf3e24283f90835 0x12c60c2817b023d 0x12d6551862b079d 0x12c425a837507a1)))) (q (q (q (w 0x13ec5868a3f0092 0x2aac65989c70e32 0x29444d489811282 0x205c4088b7d0d46) (w 0x1cfc2b98243102a 0x15141a68bdf18aa 0x29444f1865f152a 0x278c53d800f1592)) (q (w 0x4f2121c05900ba 0x912052c17f014a 0x12408f811d0342 0x271c38c84fb147e) (w 0x29416a8a1515b2 0x8ec2b987990fce 0xcec19c8bdf0e7e 0x1ab45768b7d11ce))) (q (q (w 0x231440788170f4a 0x90c076865f152a 0x1514149800f069a 0x278c4d4894114f6) (w 0x90e02c805d14a2 0x285454a8ad9138d 0x91617482f705ea 0x1744f18a510486)) (q (w 0xf54552405980b2 0x74c05c805d88ce 0xac43a78551100e 0x2bec2d284a117f6) (w 0x25e44d188131082 0x238446d8a6b1272 0x15bc06f8bdf0a26 0xdec1be8293069a)))))) (q (q (q (q (q (w 0x158c57e40df98d2 0x212c43e875283a7 0x238446d8b7315f6 0x1d4a121c56f17be) (w 0x16941bacbdf0ec6 0x74c64743d18ac6 0x1eec0ac8c8083a7 0x12c6049832d0bca)) (q (w 0x239c5ef856318fd 0xde40e988c50f4a 0x239c376875283a7 0x231440787a515f6) (w 0xf4449289651332 0x16400781d301da 0xcec2a4875283a7 0x232c464882b15f6))) (q (q (w 0x1d4c2a48bde896b 0x2bb457d88e70676 0xcdc462880f0f4a 0x3c1a681d314c6) (w 0x2420e9c0590526 0x2464eb87150a42 0x201c2a881bd00b9 0x31ba02ec4a10172)) (q (w 0x149c2f289d3021e 0x2b6438e89ab09f6 0x277c186805d13a2 0x2fec158874f0122) (w 0x2dcc4208afb112e 0x23944e58813063e 0xde41bd88e111b6 0xf445ef837306fa)))) (q (q (q (w 0x252c4ea85630b4a 0x74c4eb89851212 0x164149800f069a 0x69421985e680bb) (w 0x1ecc42e87ed084e 0x19dc1ea813509ee 0x15442a9874f08ce 0x201c4208afb112e)) (q (w 0x2f7c47088db11ca 0x25e44d184a10b4a 0xa4c5268a6b17da 0x310a0e9c37b06fa) (w 0x255460b43378ade 0x152627d8ae48867 0x281c4dc843308c2 0x216a2bdc9651332))) (q (q (w 0x12f42f285e30872 0xf5409a8bc30bbb 0x15442a984670cee 0xdf414984a1100e) (w 0x118230fc5a510e6 0x187c4c9895d1786 0x225c2bd85a50e9e 0x236c472884115f6)) (q (w 0x74c19b8bdf11c2 0xdf41b983290e76 0x1864274457b86f6 0x1efc12a878b1092) (w 0x119c1ea81391546 0x141440385510aa6 0x11845aa8a5d094e 0x210457d88970e9e))))) (q (q (q (q (w 0x238446d88e5063e 0x268c50889c317be 0x29ac5f6893912f2 0xdcc14983290e76) (w 0x15ec0bb837b06fa 0xbdc17a800f00b2 0x95602e82e705d2 0x18665038ad91371)) (q (w 0x1cec194809308c1 0x2bec1bd837d06e6 0x2f7c472889711b6 0x124430c85631786) (w 0x15ec259817704aa 0xba41738059001e 0x5de02e82f505ee 0x1d3c23381391915))) (q (q (w 0x210457d85510aa6 0x2f7c47088db100e 0x10cc52285670942 0x282453b89bb15b2) (w 0x25a4494899b14c6 0x3c1be837b02ee 0xbdc17480590526 0x2f7a0bbc05d05ea)) (q (w 0xcdc1ba42558ec6 0x29ac4dc86190866 0x9521bac3d1140e 0x10cc52287530ace) (w 0x282453b89bb15b2 0xbd40bb837514c6 0x16400782e905ee 0x209417e417780ba)))) (q (q (q (w 0x118423385130f76 0xb9c2508b670aa2 0x118212ac5a50e9e 0xb9c17c89ab0f5a) (w 0x27542d2894b130a 0x454637437593ae 0x13ec29385e513a6 0x277c56c89ab0e3a)) (q (w 0x225c12a89d106ea 0x21cc18f884115f6 0x238446d88e51396 0xdcc1be837906f6) (w 0x158c2d283d117be 0x275c4c2894b13aa 0x1cec02e82e702ee 0x17602c8329001e))) (q (q (w 0x1fa42ee861d0f0d 0x17942f181a508b6 0x4e409b854907aa 0x10cc2a88553026a) (w 0x201c50a8a95138e 0x128417482f705ea 0x250453d8293166e 0x23844398a6f1302)) (q (w 0x239444b88db1082 0x2bf208ac96b17be 0x294412289e312d6 0x16402e89e3022a) (w 0x19844f4400f801e 0x111c14740599392 0x119c645880680bb 0x154c2a88139066a))))))) (q (q (q (q (q (q (w 0x45647088db1082 0x2ab209cc6a30e7d 0x178c196834f087a 0xdec1be87410e7a) (w 0xa640f441778ea6 0x3e007805883d3 0x9161be837b1545 0xd3c39f823b0671)) (q (w 0x144c1f389c284ab 0xdcc18588d0866b 0xa4c1a58b7686eb 0xde41ba89ca87ab) (w 0xf9e1a58c4886eb 0xce405c818301c1 0x38614982b10676 0xf9a219c65f13ad))) (q (q (w 0x7fc16e43e78526 0x6943d987ec83ff 0x197c3bc848a88b7 0x197c4f04461801e) (w 0x101431d446188c2 0x15260f387dc8923 0x277a2bdc1350aa5 0x2ada2eeca8d0cb6)) (q (w 0x15942bd461986f2 0x3c3bc85dc8af7 0x22230c4611526 0x12c07684b30096) (w 0x1ea402540098966 0x2d4c5ef404b81be 0x8f206fc56f1096 0x2d445ef873f0ae6)))) (q (q (q (w 0x3b6076834d1196 0x16bc076896f0e29 0x151408d875316d6 0x3b64a58909130a) (w 0x23844e58b730121 0x24cc1b9837d06f6 0x158c2d283d117be 0x118432f80ed13aa)) (q (w 0x2b44316873e8123 0x23bc476881316a2 0x246230834d0122 0x239418f8897014d) (w 0x274c283838511c2 0x26142b9857516aa 0x1d3c25989ab1296 0x1d4c1bd837d06e6))) (q (q (w 0x16c32e848e814f 0x1eec3f48861034a 0xdf419685e30bca 0x1c4c076c75306f6) (w 0x29c5ef88e5112e 0xbb417882e70dce 0xf4c17c894b130a 0x25fc1c240a785ee)) (q (w 0xdcc1be837b16aa 0x177a08dc4b31356 0x95419d879f0f96 0x315439f85730236) (w 0x204c5a8882b17be 0xa4c05388ef11da 0xbe417882e7069a 0xbdc484898505da))))) (q (q (q (q (w 0x118439d87850966 0x2a62053c091001e 0xcec19c811b84b6 0x16944ea83750ea2) (w 0x2bb457d889701da 0x144c5ef88db11ca 0x26ac05389d10ade 0xbdc17c89851296)) (q (w 0x1b9c1a682930122 0x3c230873b0f0a 0x2fb457e40918866 0x2653b89df0012) (w 0xce43a8811b0ea5 0x236c5768afb0676 0x2934121856f17be 0xd3414980090096))) (q (q (w 0x2032004ca7713be 0x2aac0eb82b50912 0x1f4409831f0f92 0x24e41a682930f56) (w 0x1d3c25989a312f2 0x3c43a9837b06fa 0x297453b85750ae6 0x270c173855d0422)) (q (w 0x241748a1105ea 0x12e048846113be 0x20f447088130fdd 0xd34149855d0096) (w 0x12e04889df08c2 0x25e414984b111a9 0x1f63a9837b06fa 0x16c0ac848f0bcd)))) (q (q (q (w 0x7d43dd827d10c2 0x8dc28281db056a 0x16242ac892714ba 0x225c03e87ef0b0e) (w 0x236c472881315da 0xdec0258bdf11c2 0xa4c3a9874f06fa 0x25e43c286e7069a)) (q (w 0x12cc50889c31346 0xba453b82f501e2 0x1184007873b0012 0x12e2a2809113be) (w 0x12cc14987ef0fa9 0x29dc1a688ef1026 0x23b45a88bdf0aba 0x11844ef80090096))) (q (q (w 0xa8419d405b8122 0x31542b9805b04aa 0x204c5a8882b17be 0xa4c02588ef11da) (w 0x29dc17a84b3069a 0x2444ef84610012 0x1d3c25381148097 0x236c5aa8afb14ba)) (q (w 0x2f7c1b9837d06f6 0x12c5358bed07a2 0x25e449c8a7701e2 0xbd44e182e71346) (w 0x118400482e91422 0x912025c09113be 0xcb415a84bf18da 0xdec3da83350962)))))) (q (q (q (q (q (w 0x29dc149837306fa 0x270c4d189791272 0x16bc12d88f080b7 0xcec19c8b6b0b42) (w 0xa4c02d87530ea2 0x23844098873069a 0x225c46d8afb15da 0x29dc2b78bdf11ca)) (q (w 0x29ac0e983d080b7 0x28440258a4d00b6 0x2417382f505d2 0x118404889df14ee) (w 0x12e24f84de8013 0x2cb202dc30d0ddd 0x26004800f0efe 0x178203ec5350e3d))) (q (q (w 0x12a426f4091869a 0x3b65ca82b0814f 0x4564eb86671465 0x714090411b94ea) (w 0x29e1fb80a68243 0x2f7a0acc4a10979 0x1dfc40541a588ba 0x244f1865f152a)) (q (w 0x74e65781c5801e 0x27220ebc1ef1829 0x1cf20fac9f70cb6 0x1a7c39f421197a2) (w 0x1eba11ec34f046f 0x90e44a8c25081e 0x1d020fac1c503e9 0x1cf2122c57506a2)))) (q (q (q (w 0x9143d785730d3a 0x1dfc0fa423d847a 0x1302007c00f03a6 0xd2c4c341d3817e) (w 0x185c43441f58526 0xa862c684ce84fb 0x201219ac611100d 0x27421a5caa303b2)) (q (w 0x1dcc38c4351893e 0xe160d9860686eb 0x239a1e9cb091011 0x19c43a843f79062) (w 0x92c04c44338672 0x11761868c2c8133 0x47e08f87df1101 0x15457384191209))) (q (q (w 0x10ca013c029004e 0x32ca02ac82d11de 0x8e411544198f02 0x140419944338376) (w 0x2dd455d82b088c3 0x1c0a244c51b017e 0x2ac06b44b18516 0x177625085528ab3)) (q (w 0x18322efc28b0789 0x14c457245e1892e 0x148c2868a5c8bcf 0x13d423d84988c3b) (w 0x18ae24a88528c3f 0x1356018803509a9 0x2b7a316c6d10c79 0x6cc09846738b66))))) (q (q (q (q (w 0x6400d80408ceb 0x1a764bd8aca8cf3 0x1a7e05a82970561 0x1bb60fe83110435) (w 0x97616a825d05ad 0x12fa389c1910209 0xd342b382b1160a 0x1d5618382dc8e47)) (q (w 0x1e1630a829510d1 0xaba09cc3530271 0x2acc40e47918e16 0x25da3d5c2d50f53) (w 0x13022d3c5090b4e 0x74a3d6c2d717c6 0x2d9a0e9c49f0a06 0x1f0625087b58abe))) (q (q (w 0x1ae23e1c8230e1d 0xafa3e3c06900ce 0x149426747c981a6 0x1f4e394883e8f9f) (w 0x20844218bbb094e 0x4c00880e705aa 0x2c5c43547d5802a 0x2eec55a8b668fb3)) (q (w 0x236a3eec4fd093e 0xf9455447e9900a 0x8445e543ed87da 0x1fbe324886c8fd7) (w 0x2eea3fbc6590045 0x127c28180bf176a 0x1ff63c08af28ff7 0x3082400c64510d9)))) (q (q (q (w 0x14c4607480b9086 0x2046193871c901b 0x185630986150f0d 0x14ac40ac7811035) (w 0x20e6146821e9037 0x246a41ec02f0066 0x189425e48538cba 0x21aa42dcb0110d2)) (q (w 0x12ec15948638cbe 0x2d4442d873c8977 0x15bc5ff88ba90cf 0x5400980110aba) (w 0xdfc627875090e3 0x222e2d18bca90fb 0x23460fd828104ed 0x312a244c2f90911))) (q (q (w 0x14944ad48d586fa 0x8c370880091cf 0x5400980110db6 0x191401148018116) (w 0x244618c82c091e3 0x24bc4874921921e 0xb0a493c2e705da 0x24a6018803306d6)) (q (w 0x239e45d88e7181d 0x1b8c43686dd11e1 0x200400a80110026 0x200640288c88dc7) (w 0x22f2478c525181d 0x20fc25384a111ce 0x4c00887250e5e 0x194443648e7802a))))))))) (q (q (q (q (q (q (q (q (w 0x223c48d81b50daa 0x167430486070a56 0x1d6c030806511e2 0x4c39787250eba) (w 0xf1a478c011002a 0x181c09181b50dee 0x14cc60741b58c12 0x4240da893d8b3a)) (q (w 0x1940d6819d11e2 0x1c943718397010e 0x1cc40a6875d0eb6 0x6d639780610022) (w 0x48c49783710785 0x184008819d0212 0x1f74490412380c6 0x48c0d4887f0a7a))) (q (q (w 0x24ac48980310066 0x440098015123e 0xec416141239246 0x21fc3ee890f0582) (w 0x4c00880330352 0x223a1d8c031002a 0xb9c19288d31096 0x42427181311086)) (q (w 0x48c1d8819d01ba 0xbc49184fd0b46 0x247c49589130062 0x4260088013002a) (w 0x243c5a88bc10585 0x249c42580df1196 0x2442091c0310066 0x1c8a1d8c0310066)))) (q (q (q (w 0x220c175853d817e 0x24ec2be85150762 0x247c08484d70246 0x6d4495895b1132) (w 0x245c0a6883f0532 0x1d6c397875d1166 0x4c00887250e62 0xe5c4898061002a)) (q (w 0x3082084c8e70dc6 0xecc161414d87f6 0x6d601880330582 0xece3cc883306ad) (w 0x1db4371c6570045 0x6d41cf87608eb7 0xc401982c10586 0x1db4371888e836b))) (q (q (w 0x15745ff439f8ed2 0x4406f8bdf1176 0x37e49580150026 0xe7a371c0eb09c5) (w 0xe7e0098011002a 0x22ec47088cd181d 0x4c008812301be 0x1c6a06fc5d9002a)) (q (w 0x2fc483875d864a 0x15f2391c4a10e46 0x1c8c2bec4fd0a2a 0x1cbc41f895b123e) (w 0x220c14880df1276 0x4c0088015036a 0xe7c3b0838d122e 0x24ea391c5d90e76))))) (q (q (q (q (w 0x212e17382ed0e36 0x220c42588710e45 0x4c0088015036a 0xc945674723873e) (w 0x247c253853c919b 0x239e29585311246 0x1c742ce83a90c0d 0xd4018806509a2)) (q (w 0x13ec47348f180c2 0x245c466887f11e2 0x4c41f873b071a 0x14f2473c011002a) (w 0x202c410453d8942 0x39c24082d507ea 0x248c2fc891b094e 0xc42698c0f0a4a))) (q (q (w 0x146c29e4481806a 0x12061488481123e 0x246c331c6630045 0x4c0088609092a) (w 0x241c0d9893d002a 0x20fc473888f0902 0x194396872f085e 0x6d4441829100c2)) (q (w 0xdcc0098011002a 0xe5c045838d122e 0x1cec1cf8761072a 0x241a032c7231256) (w 0xbb4175893b119a 0x220c391892b00ca 0x4c0088015036a 0x19439288b280cb)))) (q (q (q (w 0x244c00a80130022 0x2f945dd40658212 0x67c0d241b581ce 0x14f448383250786) (w 0x256c44c891f0afa 0xec444188b31256 0x4400a8013107e 0x1fec40688ba871b)) (q (w 0x1704466892310fe 0xa441a6884b071a 0x220c48b83710e5e 0x1843b483b10e62) (w 0x5445985a100c6 0x303a1c6c0110026 0xd401884d30bda 0x246c1428662806b))) (q (q (w 0x1fec48381b3078a 0x22c4918035123e 0x16842e285c10b8e 0x1941c6888f124e) (w 0x22cc1a689130532 0x245c0088013002a 0x18439282a306e2 0x37a01ac73100c6)) (q (w 0x22cc01a892b1132 0x1c941c6888f124e 0x54009801100ca 0x1cc448b872f1226) (w 0x2264091891e806b 0x54459892b12b6 0x2362030c0110026 0x129c0738c6703ce)))))) (q (q (q (q (q (w 0x171c045892304ee 0x21fc03085c50b82 0xb041618317075e 0x20fc14c8035121e) (w 0x1cb439789170466 0x18c01880330e62 0xe3444789270b42 0x4408480650e4a)) (q (w 0x1d6c48980150026 0x194489838d111e 0x4400980150e4a 0x1861e68424806b) (w 0xd6032875f0069 0x15cc3d782570f75 0xce46268b6b05a6 0x1ab43a0824504aa))) (q (q (w 0x23245a8882b15f6 0x21fc29087151196 0x223c1738317068e 0xcc1d882c10586) (w 0x5400980250022 0xa6448088f90062 0x250c48b891306f2 0x249c06f4063806a)) (q (w 0xb540a980a480cb 0x14c483408b8562 0x24ec191808b05d6 0x96c551832b00ca) (w 0x2dac19d8339117a 0x2bec5768c4d16fe 0x238446d8813103e 0x7144388bdf0f4e)))) (q (q (q (w 0x18c44183d1069a 0x5400980111256 0xde414c890111f2 0xd44a189171226) (w 0x24ec29b867480c7 0xb9c17582ed120e 0x19d2032c031005e 0x2312045c031005e)) (q (w 0x39c16a881d090e 0x19414c88191246 0x54009801110d6 0x44191832510fe) (w 0xde439080150026 0x1eaa052c7811286 0x247c43f80e7017e 0x14ac29885371246))) (q (q (w 0x540098011014a 0xd344a183790532 0x38404640a580ca 0x2dac25a83e70886) (w 0x2f7c12a87511266 0x2d44243882b15f6 0x237438a88cb1192 0xa6448088f9004a)) (q (w 0x22ea06fc34d06f2 0x442ae84b909aa 0x38627d80150026 0x44c0bf84d91311) (w 0x24cc5b5833b013a 0x207c57d8aed05aa 0x2f7c3d388e111b6 0xa6448088f901c2))))) (q (q (q (q (w 0x1eba04ec34d06f2 0x61c3dd844302ae 0xcec12a8bdf0e7e 0x24cc5b582d5189e) (w 0x1ab457688e10ea2 0xac4407881315f6 0x29444780df013a 0x94008834d00ca)) (q (w 0x240447c80150026 0x17644a183790532 0xb0418a8862813b 0x5400980110066) (w 0xd404e890f0062 0xec449d40319226 0x18c04e890f0062 0xc648b80351226))) (q (q (w 0x1f52031c3250115 0x14dc491887f0b62 0x4c00884fb0a56 0x245c1bc8299002a) (w 0x220c0328bf50fa6 0x4c00880151252 0x22e3078c0080cb 0x24a448b8b43001d)) (q (w 0x244c01a894300ca 0x5401888b30eea 0x1c52018c0110026 0x214c44740658a02) (w 0x5400980110062 0x2763bc884c8063 0x2961ac87991065 0x1e94260862f0565)))) (q (q (q (w 0x37e404870f1612 0xb52070c72b1165 0x8da071c38101c6 0x61c3a9410986a6) (w 0x1eea089c38105aa 0x3b439f41238d8e 0x20fc2958b3282ff 0x15bc2b388bd1256)) (q (w 0xb5c39e80dd01ce 0x203c40986ad11c2 0x61e00a80130022 0x246c07383eb0f59) (w 0x330c390852b1246 0x15dc49587af0f02 0x240447c80250ade 0x21cc60684be838b))) (q (q (w 0x7540e2873d11c2 0xd541a981870566 0x79c011869902fe 0xcc191821b107a) (w 0x5400980250022 0xa4448088f9005e 0x2daa0e2c0bf05d6 0x1fb455181a705a2)) (q (w 0x15bc2bb87991556 0x5fc39e81ed06aa 0x23e401281870272 0x205c5be8afb1202) (w 0x1ab4071881311c2 0x2fc0ed82b3101e 0x2222012c29105d6 0x21ac012868f0e6a))))))) (q (q (q (q (q (q (w 0x220c01a8943038a 0xc4429893b0936 0x4c00880150066 0x1dfc39040259226) (w 0x242c41e87f6830f 0x241c192891b0cc2 0x54429893b004a 0x2242012c0130022)) (q (w 0x241a0d3c2d70d5a 0x144428c892b00c6 0x44009888509f6 0x214c49d8025002a) (w 0x18e29886e8804b 0x8c0f381a71795 0xcc191883d0436 0xbc00a80130022))) (q (q (w 0x246c148855d0fb2 0x149c49185a901ce 0x14d443f82eb1256 0x126c4418063181e) (w 0x4c00880150066 0x250c01288bb17fe 0x214c49d8913006a 0x4c00880150062)) (q (w 0x4c008803101c2 0x14ac1ba4023802a 0xc628c8bea804b 0x2fc281887516d1) (w 0x38635e8750806b 0x69e2da83f909bd 0x1c520e2c7670e31 0x15bc5ef41ed8a2e)))) (q (q (q (w 0x956330886a846f 0x95e2508567097d 0x2eea12dc5670e81 0x6e415742778a06) (w 0x9c410441b98382 0x3f42968b328383 0xc2c07e8b9085a3 0x5ec0be875286b3)) (q (w 0xbc01986ec82fb 0x168c27140238046 0x16c43a9402f894e 0xe3624a86fc8067) (w 0x1fba1cfc5b109c5 0x5400980110046 0x44429893b04aa 0x4648d80150026))) (q (q (w 0x137a009c4a7073d 0x561fd84a70b46 0x41a011c6f30c11 0x1e042f342558322) (w 0x40e08182de873f 0xec60ea82950565 0x109618483871851 0xafc161831d03c5)) (q (w 0x10be0b382be8587 0x1206392872b0739 0x10be1b583a9085d 0x1d3a0b2c1650291) (w 0x114c1f8449b8b62 0x12e600886aa896b 0x2c42036c01100d9 0x445c144d58022))))) (q (q (q (q (w 0x14860088c1889b3 0x307a2bec0110d51 0x442cb45b58022 0x179e00888c68b2f) (w 0x10a022c0110089 0x4404140438022 0x10600880408107 0x20203fc01100fd)) (q (w 0x4419740818022 0x17b60088678865f 0x286a008c0110d39 0x26f20ebca5703ae) (w 0xb4c16a81ef01ce 0xa44045462f83ae 0x1de414687068117 0x12140ad8aac8cc7))) (q (q (w 0x56e20785e30bca 0xd4c1c188370f5d 0x7ec31e4383869a 0x6040ab898c890b) (w 0x21a233ac5570aa2 0x1e3c0ec813b053e 0x1ecc3df8aa30fce 0x60404f815304c2)) (q (w 0x15442ee875308ce 0x12b465b41d990be 0x11540b8806c8cf3 0x1aa629384ca8d3b) (w 0x9d41ce80870dc9 0x1ba631388688d57 0x70617081c105bd 0x1c6a26dc70d09b5)))) (q (q (q (w 0xa3437f47238622 0x1eae18082be8eb7 0x1cd41328b270579 0x58c0b38345077e) (w 0xe1c18080670f56 0x1eb606984ce84cb 0xca3d9c1e70c7d 0x2ada3e9c4a7192e)) (q (w 0x1f6643487d5903a 0x14823f6c1a10bc9 0x2dba3f7c2c10156 0x30a23fbc46d15f6) (w 0xdcc581480b8612 0x20862bc8740901b 0x2d823cec79d10f5 0x792419c4a70b62))) (q (q (w 0x20de10f821d0392 0x70a41ec1c903c5 0x16b43fa41c389fa 0x15bc3ce84de8feb) (w 0x1cf23cec5a9093e 0x2f5c3a8483f8ade 0x213600f80d69097 0x1e22429c29118bd)) (q (w 0x26844c88ba90efe 0x218e434887a8f13 0xb5a435c0210811 0x72c0f148718522) (w 0x21d6193871a8397 0x32ca43fc3270e3d 0x1dfc64d48838ed2 0x223e3b487189113)))))) (q (q (q (q (q (w 0x2eea44cc1e71651 0xd3439f44db89b6 0x22ee2d68ade9167 0x22f605f82eb0561) (w 0x5220bfc34d02fd 0x740e048c7803e 0xb820e0c5210fde 0x2dfa466c0fd060a)) (q (w 0x178a46cc4e715c2 0x306a473c5a50ac6 0x2cc15f48f18ade 0x24061bc8c1491f3) (w 0x241e180839305b9 0xcba485c7df10ed 0x1e245c4432f8032 0x6c00c85e6921f))) (q (q (w 0x9522f3c789002e 0x6c4364255815e 0x21b63c48019002e 0x8ba389c0af0e25) (w 0x8ec090422f84da 0x8ee36c84848243 0x32f21e7c505079d 0x23c22d49118a22)) (q (w 0x116e17587fa811f 0x2229ec2930a79 0xd541c140098e96 0x116e148845a8707) (w 0x2762004c2a30011 0x1e2419747fb8cb6 0x274a489c273065f 0x65c55f49178c96)))) (q (q (q (w 0x247e32c8a7e9237 0x1ea455b4921946a 0x248e07d84f28f53 0x1914493c6591469) (w 0x24ae3248a389253 0x298a494c92914fe 0xcde19b8a450ace 0x24be325864513b9)) (q (w 0x1fee49787fb14fd 0x17b63c480170bd9 0x24be32486451471 0x1cf2481c9031395) (w 0x24ee24f87e98fd2 0x24f64f3829913c9 0x154413084671169 0x2bec42087530e9e))) (q (q (w 0x250632589c8916b 0x27a24a1c2850dfd 0x23b43ac49558cb2 0x257e1bc895b90d2) (w 0x258e07f81430161 0x2cc24b7c1f70435 0x3c4f3497f83f2 0x3ce079807e930f)) (q (w 0x263624f84ff17f1 0xb661bc829905b1 0x26461bc829917c9 0x1724d0c8ed154d) (w 0x8442f1405d88de 0x1c1437f84830d12 0x3fe07f807e8423 0x125c2da84d50e91))))) (q (q (q (q (w 0x1e2437f86fd0516 0x269632e89e888df 0xf224d3c19b0c11 0x6cc3054a638516) (w 0x2a663c1875a94df 0x1cf2554c2f313c9 0x11dc31d4ab38ace 0x181c37c860488ef)) (q (w 0x2ad600f81068df3 0x1b20c3c323030d 0x2aee3c4858b0b1e 0x412564c3f109a5) (w 0x246c31e4acb8156 0x246e3c482e10c7e 0x2d6a011c6f10045 0xc5c15f46f18ade))) (q (q (w 0x443e44acf819e 0x9340f240118f12 0x2bbe29484d095bf 0x1e242c4858700d9) (w 0x127c400806495e3 0xece12083b280cb 0x1b225cc7890971 0x1e2455f406d8f12)) (q (w 0x1363c4804c9003 0x136226ac78909a9 0x1e242be44d98f12 0x16d63c485b48afb) (w 0x6a2cbc7890b2d 0x1e2400b401b8f12 0x663c48018802f 0xb7234ec7890d39)))) (q (q (q (w 0x19745174789870e 0x2bf620f8aac957f 0xd761af835d00d9 0x22b440383310cf9) (w 0x18fa198c8ef11da 0x274a0a8c63d02a2 0x81416e4b038cb6 0x13c21cdc39b040b)) (q (w 0xd9c0364b058a4e 0xc2c5c84b0d86d2 0x48e36481229623 0x15c42b681dd0149) (w 0x1f745e7845b0ade 0xc840d9812c814b 0x14cc55d84ce88b7 0x2c5e23884089627))) (q (q (w 0x78a591cb511869 0x148629080d900ce 0x25a593c16f01b1 0x1b6c4894b2986d2) (w 0x13e420385e69663 0x101c00b80448bcf 0xc0c6144b33880a 0x1b543b687608607)) (q (w 0xe3c2f682e0966f 0x2cf61c8890f0602 0x1c0a080c10109f1 0x246c405426984d2) (w 0x2d4e0fe83091017 0x625abc3091691 0x2d6e32186d70db2 0x2d7e28d85171365)))))))) (q (q (q (q (q (q (w 0xb8a5b4c4050089 0x23ac06b4b6b81f2 0x14b427940d789a2 0x22cc1fb833a91d7) (w 0x197c65843f7869a 0x173c2e6832e96db 0x9c6138820696df 0x2bba3dcc1350f71)) (q (w 0x3ec2f64aef81a6 0x2dde27884f3080e 0x1eb2162c1e10589 0x77c4b74b838a52) (w 0x12f42508a5292df 0x207426d4b87976e 0xe3c1e344db90f6 0x17863c185e09713))) (q (q (w 0xdc2537c78314dd 0x29925c5c06900d6 0x42a5caca830ace 0x26da085c191015e) (w 0x64652a8a410a2a 0x2ea627e85031375 0x2ea44da85091489 0x16a453b41918322)) (q (w 0xfec51c4ba994ba 0x19345414bb594fe 0x296c2d48a74977b 0x16a452b4bc19522) (w 0x16a453c4bc394e2 0xaf25e8ca9714be 0x2ef45474bd7863a 0x233c5434bbd947a)))) (q (q (q (w 0x2f8e18b87c8919f 0x2f9650d849f1431 0x2c345f5c3010579 0x292c24f8a5a97eb) (w 0x2d161498b4497f3 0x28ec52e850514ed 0x58c0a44bff9536 0x30363c18702980b)) (q (w 0x303e523864b13a1 0x24dc544868b151d 0x306627584089827 0x306e51b85171491) (w 0x301260ec9370e7d 0x1de43814c05815a 0x28fc32c8a90983f 0x310e18088c0985b))) (q (q (w 0xafa624c51114a9 0x5fc4fb431b8636 0x18445114c4b944a 0x2b963bf8ae4989f) (w 0x317e50a82ed13f9 0x2412633c6c50eb1 0xa4c19d4c698002 0x274a635ca2713f2)) (q (w 0x27f20ebca0503ae 0x140451643498692 0x14bc3894c6d8a16 0xfda637c4f909e2) (w 0xa2c60f43f78526 0x31e6044839c98ef 0xafa134c27504d1 0x16a45ea4c7f961a))))) (q (q (q (q (w 0x320e18282c09903 0x31e2643c0e71361 0x127c52f4c79810e 0x193452d4c89949e) (w 0x323e2c2806c9917 0x324e5138bdf13f1 0x2a1264ac1970bd9 0x29f264bca7f0d8a)) (q (w 0x325e64b86bf0d7a 0x284a650c2850e05 0x26ca651ca2906f2 0x280a285c9b70a16) (w 0x302449e4ca786f2 0x32a61a6833e927b 0xaf2655c8b313e1 0x50c03f4cad83c2))) (q (q (w 0x28945ef89f6995f 0xbb417c89ae9963 0x32de0558040996b 0x27aa65ec2991421) (w 0x15bc5204cbf869a 0x24c4cd4cc594aa 0x32fe65f8a18998f 0x33265008b611415)) (q (w 0xcfc19d82590455 0x283c5da8c208457 0x26f212cca391382 0xdc25daca571776) (w 0x16a450d4ccb8496 0x3442674ccd943e 0x33465d98a24999f 0x2a52446c88d14a1)))) (q (q (q (w 0x15bc50c4ba99752 0x102669ca29143e 0x334451140af815e 0x11ec027493f927e) (w 0xcbc2f682e299a3 0x18742878a2e8bdb 0x15bc53a450b8a16 0x331452f450f951e)) (q (w 0x28bc6248a408c3b 0x15bc524426384c6 0x33161ad8be29893 0x3192287c50f1495) (w 0x196c4e54c658f06 0xbb417188b899ab 0x10e020804305ce 0xb8e36e876d1941))) (q (q (w 0x1c0a45ccc970e9d 0x2742650c47308fe 0x26d266bc9eb03b6 0x29125bcca0316f2) (w 0x297266cca2d0a3a 0x2a2266dca4d093e 0x19844ed4cdd8c22 0x31245394cdf946e)) (q (w 0x338632c8a3c9893 0x1b92671c66113c1 0x33845474ce588fe 0x59403382c299c3) (w 0x280a0a4c149180a 0x275a0b2c9d103de 0x12345164c058c9e 0x177c0364ce7948a)))))) (q (q (q (q (q (w 0x177e2c285fd0bf6 0x21622f6c27f0bd9 0x15022fdccd90a26 0x17f626584d301a6) (w 0x29ba42cc3530e81 0x16046474a6f8a5a 0x180c1dc8604991f 0x31165a88c4499b3)) (q (w 0x1c0a3cac7950ea1 0x15bc51947038db6 0xbec4d64ce9945a 0xa4c19c42fb85ee) (w 0xbb45014ceb869a 0xbb45004ced93d6 0x3d40204cef93d2 0x28945538a0e99e3))) (q (q (w 0x26d42918a2c99e7 0xcc4622452396be 0x1ddc3a4433191da 0x18623280608eef) (w 0x20820e5c2470395 0x2184247424786aa 0x123e122879288cb 0x15a129c1e104a5)) (q (w 0xf22410c783035a 0x15a430c3210366 0x4e43d74b5f8f06 0x1a8c1a7873e988b) (w 0x27d41a68a22869f 0xd8e1b18cac99eb 0x131425e80c11725 0x15cc350873c9727)))) (q (q (q (w 0x1e0c58683c099ef 0x123a67cc28d062a 0xa9c260434f869e 0x28bc2d48a32854f) (w 0xc540f08214891f 0x33ee00e80d8842b 0x33f61ae83890789 0x33fe358836d0e91)) (q (w 0x2012680c49f1405 0x6c45af4d038526 0xf240d784d89a0b 0x312683c7790e92) (w 0x5a415f4d098146 0x32740bc4d0b82ce 0x3dc0204179893e 0x343619083c6993b))) (q (q (w 0x2a22687c1b10c11 0x76c4c24d119892 0x345617b88c49a27 0x2de268bc29910d1) (w 0x1d820b2ca4702ca 0x31fa5bcc6dd072a 0x65c0974c7f862a 0xf740414d19831e)) (q (w 0x10b268dc47d08f2 0x15bc49d4d1d88f2 0x347e17489f89277 0x348652486c514a1) (w 0x348e51b86c5147d 0x412653cca71431 0xd444e94d25803e 0x13fc28689b486a3))))) (q (q (q (q (w 0x259e29b89669a4f 0x28fa694c66113a5 0x2302695ca5107d6 0xbd44d74cb7996e) (w 0xf4c25e4d2d85d2 0x28860078a209a5f 0x34c651f866113c5 0x34ce22a844d0e0d)) (q (w 0x183c69ac3eb1a5d 0x23de47b8a209a6f 0x362510c52f10fd 0x23da056c0ad02c6) (w 0x58e56e8adb0646 0x2f440bc48f7925e 0x24820bcca9714be 0x1cbc0b1c8f702c6))) (q (q (w 0x34e632c89b291ef 0x1df438d4d3b9382 0x93c30048f791ee 0x72456f81e50792) (w 0x1806146821d043e 0x28ba56fc6491401 0x198450b4d299a52 0xc8c47f4d3d939a)) (q (w 0x2c6c52d48f791ee 0x34fe47b892e9637 0x1e0464dc5371935 0x34fc47b89209a83) (w 0x248632589dc91ef 0x274a69fc5371021 0x2a9c504464f8c9e 0x2fc17587a89a87)))) (q (q (w 0x2e6e2558b9a8f53 0xa3a6a2c3b7043d 0x285a6a3c70708ea 0x282a6a4ca250cb2) (w 0x27c1154bb5976a 0x1a76128869c9a97 0x142a60cc47b1831 0xc0443c450b8e22)) (w 0x1a9b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1261056277933662213),(1,819721658540924933),(4,1008898684031033397),(7,1144037462735388731),(8,959378883165462681),(9,12618144953603694714902),(10,103366958043229176145305673),(11,113261375897747),(12,113261375938718),(13,113262785314974),(17,72846599242925462586622112),(18,139104932864215),(19,45943608760281156022583301),(23,12618009845614873600022),(24,12544200348022356516884),(25,1720444882751512638),(26,227807264501303328064137478169),(31,1376393),(32,106663500767378),(33,58639912743720936706351157),(34,109414427410578),(37,12617996333166656921670),(38,1245321),(39,126457663250626),(41,136903627571353),(42,1039908020416364322709259640882),(43,9445818436615727816864),(44,12080971828),(45,136903627808951),(46,15034097867),(47,15089778950057228369924),(48,12175278980096028401733),(49,16711950549),(50,4464553466435654320178),(54,13691617436),(62,136903493353625),(63,106663500832914),(64,106664373272722),(65,113812473921682),(69,255044061096568095639962312757),(70,1947341606001797778061369811271684),(71,23575750731575332442406918),(72,1711436585461309493),(73,1585320401457315857),(74,1117015867252736089),(75,1008894837821505688),(76,1080967826297438376),(77,130307161989326),(78,9335137973273452019881),(82,28134988232722636951518755016411298188626011226116),(83,12617996333166656823363),(86,116558635663509),(87,106663500800151),(91,131955623100457),(93,93091900048575593386844185),(97,10182836931263069331474),(98,10182981046451145187346),(107,7969952814327376576658),(108,954848893111279762),(109,954862087519273109),(111,242662847204281874212022796308),(112,1720444884228071486),(113,93696436745360302324047897),(114,123159329734855),(118,14056689230934203318292),(119,10256777031044749778962),(120,614082639471456575363719020568),(121,873787398823288983),(127,968380583385489559),(128,999917328065290387),(129,968378385838825631),(130,819742003801809042),(131,963857191877664914),(132,1711436585461260333),(133,117659959255191),(137,115463853326510728799469599),(138,123156577525856),(139,169882935853116),(141,131956429095008),(143,103668635911130597608833032),(144,1342132618984276011),(145,117572721930475793989894150),(156,208915598319661),(164,75262495275046689679040658),(166,103366957998188231062380569),(168,127007955894438),(172,12544200351321898524740),(173,263409090149580398795993841135296989075763166640652292),(176,123156108107928),(177,1144051209986638010),(178,51512250315815918939804337382500007986),(187,285881050824717964453197402117884972673210799628533764),(188,42208100588053018892130434807633502261),(190,210015244001311),(191,37782916625420250870333460),(195,136905372663977),(197,1693419986854780953),(200,1008923978503487577),(209,8855491120847215517792),(210,309514329740872988887852949536),(211,103367843446410118131474505),(218,1906764406487333368679663697018905),(220,11363464596172608692259),(224,569516497928940579173858312344),(225,12618144956902162472982),(226,140204444491992),(227,127243058301481241373081635),(229,11476992165),(233,12544177830023884349465),(235,6288116494234483464275679225823288),(236,312071340344536793053234263152011549192619384494931972),(241,94569275629730),(242,98967590576290),(244,11437553315291949621270),(246,1693419986049638456),(250,11363577187812560371741),(255,855785096552505507),(256,132506654728355),(258,1040435979876753583),(259,819750800968704162),(260,1035923583082487970),(261,1035927981531652258),(264,5192893617571343265810665408528472),(266,6678514083336373452936),(277,6369414459848786694579663816376346),(279,102266125508775),(283,14020088499304699224117),(285,132506654728361),(286,960756323050513461608871755780),(289,69792339663148629916429328440216387588),(290,1711436584387567645),(291,1711436583582212125),(297,71333560148283137287602345),(298,117658147291287),(299,12544348970109601751060),(300,846823530906698998390459129938),(301,1711436583985127484),(302,11437233557518980341782),(303,1030031402612367521627907743794),(305,123159665344601),(306,846779546565255325),(308,9445818463005819003055),(312,860287595661549730),(315,103366625956796554161872921),(316,120410751189076),(317,139104864895082),(318,1878059875398467634),(319,12282224793),(327,123159329751244),(336,1139534415280119956),(339,841825826218405933860268695589),(347,193137688850243785514731831302),(353,9187325324954648723604),(354,6936804533563641110676),(359,136903694655641),(360,1013430327111508121),(364,11437553315291882373142),(365,6752323574330410852500),(369,1148550411970019503),(370,1040435979809480854),(376,819754099503210553),(381,810731503931039785),(385,1040435979809628329),(397,846776247090618516),(399,3449175),(405,3219739),(406,115465402853035462873514063),(407,113261375971486),(408,7768472397364624291697602515845179),(409,12617996333166656921622),(410,231454378967090),(411,1008926177526521949),(420,9372026982009962094644),(421,68623058633117540774133881577303752708),(423,517250301749800934404749589343792422502404),(424,963886879764799528),(428,118210050842777),(430,13691756731),(433,842274297536159913),(442,139104932864216),(449,20770729053268071102268319071845089284),(450,9445746397716005191833),(454,9445818464107209957583),(461,1148544910922014895),(463,136904298897591),(472,1387139475112747028),(473,269893900405549592242462785540),(487,99135496268606495168954376),(488,38388006895682099480059957),(489,187473309876274),(490,11363460092572981239833),(491,128451984265228652957433923),(497,128654940856372),(499,11363613216609780801565),(502,1724175665335251888982071854546948),(504,13691822274),(505,14228750533),(507,4612172441275964235802),(511,12027736546106405347394),(512,9445818437715239444640),(516,117661570228418),(517,131956429430990),(519,106390084249006641569701961),(524,136904298897561),(530,127006143865001),(533,986402131136774339),(535,1139515721233211549),(537,1342130966160039973),(541,479133691420904558971048070542082453995524),(546,128452353245149422426865732),(557,8302007703607811686548),(558,136904298922167),(559,210015244394575),(560,12618117933655130808342),(562,14315177848892333588552),(564,27505239355246035083657239),(566,3383639),(567,9445872508952140153057),(570,1153054011597381808),(571,130857387548875),(576,1139515721300426910),(578,130857387286697),(579,3416373),(580,4464494904794943995929),(581,131952670613544),(583,1008923972798767176),(584,130857387614403),(588,126457663250629),(589,1720444884026613847),(590,69823657405494696363671704),(600,9445818464107209818285),(602,15906414786),(604,139104127639708),(605,762599174861357561160967536676),(618,16980213949),(620,139104396091548),(621,8437715154446058632630768436035609),(622,767551539555204873069378551846),(635,15089787958356128956422),(645,117657945710681),(647,9298240000219713241181),(656,524942193923181557990164701330),(657,116558434082905),(670,309512516130751096919064748057),(676,130857386434599),(679,20771418766623103065175181218470658098),(684,810733705035440277),(701,104575662488404121520398365),(702,132507057873052),(715,139103053717676),(723,103366736637257697078992921),(730,139103322218668),(731,2341916595716227675152216090423849792861348126395499331588),(750,12765570287955625025562),(751,596755109167353903601174429884),(752,8892344074404938490016),(755,71939609662749816162336918),(758,7600914343464887763097),(765,123159530381401),(766,74961665948361610772381877),(768,633898146196758697611716010120),(778,1751954682080706564),(780,767561210961707746907247755289),(781,57430765657765111967432744),(782,9298167937128117018710),(783,8486506695384983183510),(784,314470925933356883129806790729),(789,77380144799410672119767247),(790,132506923622566),(791,51512250320768887432064321741725777961),(807,963862686818164822),(809,187475256262750),(817,1139543212715278505),(818,14130629347210840129606),(825,1720444883556851791),(826,3858156880637391879129872562009310750438457350),(828,14647124667723489001476),(832,7343049350197241128486661276581930),(845,136901613240344),(846,15906611389),(847,11363464596172608577555),(852,1121517267924459716),(853,76775645059173299799933110),(854,3383607),(857,138554573168874),(858,230905965559902),(859,131957302050973),(865,314467903397406381426747187262),(870,990910679573176515),(881,103366625961301253300871199),(884,1878060973500547109),(885,140754200223897),(886,9187518980837935972488),(887,136903627808952),(888,1711436585058967637),(892,72846525401904322818277536),(897,77380661380311125581226160),(903,237501088940082),(905,100065961246871),(913,140754199961769),(938,1121500773102297254),(941,1153054011731837097),(942,17181909145),(945,3137917),(955,9335137998564702781628),(962,229253677752355),(963,14351864145614343290884),(964,102816686727334),(965,14499438098204019703812),(966,9445818447612589170864),(967,14647012050793696116740),(968,11363640238757300838436),(969,21103076649220553042591711637287256068),(970,4686036005156035461182),(971,14942159955973048942596),(972,14794631044877875544068),(973,8892186430823445373088),(974,314474552895283164455555997766),(975,14610163604140780027908),(976,14093884482798926389303),(977,140203907670182),(978,3547445),(979,38388006954229444257472567),(980,215427258796989490060163694617),(981,103366375415956),(982,990910679572979865),(983,14315015698961427202052),(984,4237314471934653280185028529401894961879760900),(985,15503769639),(986,102762273745468080341295129),(987,14942204997467551956996),(988,15121510078609214046209153087049875460),(989,14351918195407746891782),(990,14228070484),(991,14610172612439680614406),(992,12544222869319833788441),(993,170980635459634),(994,102816686710948),(995,138554371817629),(996,959370087072440473),(997,3252501),(999,1013430876867567764),(1001,4685914397519326462002),(1002,125731495252644226545369113),(1003,136903694672041),(1004,242662544862056434120058617881),(1005,3449113),(1006,240188780772717486579110027289),(1007,3547417),(1008,3186971),(1009,1040432131384615062),(1012,4612172461069388365874),(1013,309519165960682802767305826377),(1014,106389051217826615440695321),(1015,7822248249101095469207),(1016,117571356758811707972272146),(1017,233103042428978),(1018,106390158035979637269012512),(1019,15237582610421116452943),(1020,132506655056079),(1021,16108011688),(1022,16711950519),(1024,131404995747998),(1026,227055728476210),(1027,231453774987314),(1028,235302065684530),(1029,1040432681274646694),(1030,210022761488511),(1032,1153058408301404313),(1033,3449141),(1034,136904298922165),(1036,16711950551),(1037,136904298913973),(1039,3449143),(1040,8892344056810403340447),(1041,3547447),(1044,12544348973408136634373),(1045,3416379),(1048,3547451),(1049,103367843513966311968006217),(1051,6789212563826609037448),(1052,1085468676608786568),(1053,1040432680737775752),(1054,94569275646117),(1055,1711436585126076501),(1056,3383643),(1057,3514711),(1058,3514715),(1059,3187015),(1060,3252551),(1061,4686036005154961473596),(1062,878300893853974677),(1064,3449161),(1065,11437373172956055117849),(1066,136901613387830),(1067,3219787),(1068,1711436584051974189),(1069,126034538499412710080004146),(1071,3416411),(1072,9445746379021354344601),(1073,188572821504050),(1074,140203907670214),(1075,126035128795223068785655858),(1076,229254751731762),(1077,117661570228387),(1078,1035941175671111782),(1080,11437233557519181594646),(1081,3449173),(1082,140754199847065),(1084,139100570427540),(1086,115463853326510728799469615),(1087,136903694557337),(1089,140204444393625),(1090,106663500726344),(1092,136905372663961),(1093,106389641527147773230243913),(1094,1144031967324389459),(1095,17114800344),(1099,3514721),(1100,15503056935),(1102,3416421),(1103,3449189),(1104,3481957),(1107,3449191),(1108,3481959),(1109,1139547060199948383),(1110,3416427),(1113,1711436585125765173),(1114,4605276765550311644441555680910001317462802438),(1116,14094393464882962882654),(1117,1720444883556900943),(1118,93090424327065194845323289),(1119,3800452668132514504777),(1120,828761848514101396),(1121,126455112409128),(1122,11363757331797856657449),(1123,878304192523108507),(1126,968374537346662553),(1127,9150639029325103300719),(1128,8781690615065019236521),(1130,1720444883153936415),(1131,136354475475033),(1132,314466089897996495039922421782),(1134,4612231013361833705528),(1135,968378385838825619),(1139,106390158162085375443140688),(1140,1117025214779031651),(1141,1013431976378704022),(1144,12544348973408069525572),(1147,136904634491066),(1148,103366442524693),(1149,8043600154838470156311),(1151,1884328),(1152,11437553315291949621286),(1153,762626076966171254961583095862),(1155,140200014946470),(1157,2793753),(1159,113262516822174),(1160,12986944728738130665545),(1161,131405465313438),(1162,16107503728),(1163,117659019305046),(1165,1040436529632567462),(1167,131956831207497),(1168,131952670539879),(1169,999917878961758361),(1171,15435964518),(1172,1966310),(1173,16107044967),(1175,1966183),(1177,1720444882952609847),(1179,131957099831405),(1181,37782916801083178608140338),(1182,102266796671027),(1183,115461271264297046370148446),(1184,98967321632820),(1185,1153054011731837103),(1188,1144042956669296749),(1190,8634085152667758051421),(1192,103366625956794904290451481),(1194,12080521268),(1197,38387453497865138430525490),(1199,314470019054511214022663528498),(1201,986406526565646483),(1203,1153058408905498777),(1205,9371954915616207380573),(1207,8523224523902394065032),(1209,1053942376752324662),(1211,103366625961301252495564825),(1213,117110337872029),(1215,104465886994601),(1219,9371954898027645567028),(1220,28317832031714857941190544562782150670487830790150),(1222,4612194975768654815305),(1224,12655038424156780027926),(1227,93089501971846011145265193),(1232,1873567271356948535),(1234,12080586804),(1235,77379554481075716529324191),(1296,136903627448473),(1329,9445818436615929176224),(1335,8892344075504383033497),(1356,1085498367919530153),(1357,123159664599129),(1358,828761848581218452),(1359,972895730301067417),(1360,3121509),(1361,14462598659850004201478),(1362,1582191371073917402547305542893572),(1363,1720444884026351671),(1364,6715425557287482589209),(1365,14499483139698522718212),(1366,1582216129875072045039775274549252),(1367,3137877),(1368,131956832206944),(1369,1711436585126027349),(1370,963877533245440151),(1371,93694961032856553415655449),(1372,15033311328),(1373,123709890928812),(1374,1630363545428901930),(1375,14362288214),(1376,3383659),(1377,3121515),(1378,1630371791967707210),(1379,1121518367436087446),(1380,990909029701664916),(1381,819742003801809045),(1382,990910679572979859),(1383,103366241001625),(1384,11363757331797856657444),(1385,136905372737752),(1386,136905372737751),(1387,1121496924677259414),(1388,1153058408100192409),(1389,16712081592),(1390,16712081589),(1391,12214657078),(1392,3137879),(1393,6936804533563909546151),(1394,136905372663991),(1395,1387139475112869893),(1396,8043744285420178628660),(1397,2892117),(1398,3383611),(1399,968391031027835033),(1400,121510733455532),(1401,17181909175),(1402,16980582583),(1403,140754200305877),(1404,1711436584387829820),(1405,3383679),(1406,145655974592827369775372087065332959723524),(1407,136903694655657),(1408,3416405),(1409,117659019386966),(1410,1121518367436087494),(1411,1967621538214139726163142689194009),(1412,3514709),(1413,15827702778744751554580),(1414,13691756725),(1415,210564597612600),(1416,102816619372694),(1417,1013427025690697876),(1418,228706539470904),(1419,117661771555010),(1420,36573400640615597048528916),(1421,131956832125014),(1422,1085468676608802952),(1423,1121528809709158536),(1424,16980582584),(1425,1878069771338784859),(1426,9445818460257039810735),(1427,995412076083191954),(1428,8264992624868060283032),(1429,11275214920),(1430,1966248),(1431,16643981425),(1432,1148550412171010206),(1433,8523364145386782736542),(1434,104465887043734),(1435,1148550411634589886),(1436,17114800312),(1437,17181909173),(1438,113262516953269),(1439,140754200223957),(1440,17114800309),(1441,17181909161),(1442,11585118262331840045082),(1443,8523224525002375504008),(1444,1040432681274646678),(1445,17114800297),(1446,1153058408234655928),(1447,1040432131049070728),(1448,3416445),(1449,15503646889),(1450,968378385838825625),(1451,127005875314838),(1452,9445881484811622023328),(1453,8892371083904719020190),(1454,140754199961781),(1455,8892344056810403340448),(1456,103366958029716727928602697),(1457,9445818437715440771232),(1458,9445872480910902206624),(1459,102762273749971679968665625),(1460,1040449724778561682),(1461,7010591510957521100953),(1462,1376377),(1463,1148540514955804839),(1464,227064117452862),(1465,3449209),(1466,1693419986250801177),(1467,8523395679932774727833),(1468,1153061708514443439),(1469,242664660703714292890232872985),(1470,3514649),(1471,1720444883154165822),(1472,16711876777),(1473,990910129817165977),(1474,98959737905157),(1475,102766738411480520912969796),(1476,9445561728687853133984),(1477,1135019818724311220),(1478,208915598762044),(1479,130857387352233),(1480,102816686727318),(1481,3791251922284464986053451287997968896386711556),(1482,9298194960917522522197),(1483,3121493),(1484,140200014946454),(1485,14351958748145626693636),(1486,208915598811228),(1487,14227767337),(1488,9445579743086698168480),(1489,1535796199658586172),(1490,1720444884026662999),(1491,14093884491596361900119),(1492,9372063005311704694879),(1493,12544200349672563974164),(1494,140754199945385),(1495,210019539738718),(1496,16712081577),(1497,1720444884228071518),(1498,6937153601551189208745129422815314),(1499,12544200349672563974212),(1500,132506923622598),(1501,103366625961301253300871193),(1502,138554573111420),(1503,93090424309049696622813209),(1504,9372026976514685665375),(1505,8486511197879192567903),(1506,15705358435),(1507,2810167),(1508,3137847),(1509,106389641527148872808980553),(1510,106389641527148872808964169),(1511,93090424309049696622772249),(1512,9372081019710214209631),(1513,209465488818270),(1514,4686036005156035477596),(1515,1121499673456353444),(1516,37782326334113491792052265),(1517,1720444884228038750),(1518,84672328654871),(1519,1711436584052023349),(1520,1711436585461702748),(1521,117110606307481),(1522,963886880972759098),(1523,130857387237539),(1524,7010609521507941220505),(1525,103366375415972),(1526,9150593986731625611357),(1527,959370087072440467),(1528,16712081624),(1529,140204444418232),(1530,112162468438180),(1531,188574767890526),(1532,1080981572541087827),(1533,11363464597822077575204),(1534,15033761888),(1535,136354475982937),(1536,29622150964808873643917362),(1537,14362140758),(1538,1008898683091869792),(1539,1121517267924459668),(1540,102266795630643),(1541,12544222869869992517705),(1542,8892402629996791333040),(1543,126458065649748),(1544,126458064961609),(1545,138554573144173),(1546,11437260581316170539046),(1547,1144037465285902431),(1548,122610110750914),(1549,1053958869158281305),(1550,1711499815500619836),(1551,9335137999664952508592),(1552,103366367679854926216224793),(1553,1720444882482815007),(1554,15495828025202067570717),(1555,11585127268431583174682),(1556,1040435979876753577),(1557,981901272838471763),(1558,17047617662),(1559,131955623256148),(1560,93700274307639331088908310),(1561,115758115612351202341609497),(1562,1711436585126076507),(1563,15973802055),(1564,1071973270687629396),(1565,4686036006805235810396),(1566,3121495),(1567,232759326963731764562383650841),(1568,1153054011731583152),(1569,824258248886730900),(1570,960756323050346804231322861572),(1571,12618144953603694714950),(1572,8634085149369223168093),(1573,4868238872977289136348878684438548),(1574,1720444883153903647),(1575,128655343509562),(1576,8043735249083731468372),(1577,1711436584051974173),(1578,1711436584387518493),(1579,77380144799411771899748512),(1580,14228004948),(1581,14228463700),(1582,209465085984824),(1583,9371765743541136859193),(1584,1153054010724966576),(1585,9445579743636118282393),(1586,614091105568215151004958228688),(1587,14093884488297558556734),(1588,1261091464453488645),(1589,777501304935034428973220593690),(1590,116556353445975),(1591,9187478466035421986971),(1592,140199007846440),(1593,136355146301539),(1594,7140002437647005208856540536709144),(1595,9335137999664952508589),(1596,1144028117624897718),(1597,2842965),(1598,106389051217826065685258313),(1599,112162334122132),(1600,38388006954238242833793111),(1601,824258248618221716),(1602,990910129817288857),(1603,6862873390395962089495),(1604,1135024768069632083),(1605,1080981565226008649),(1606,999917878961954969),(1607,123709890977964),(1608,188180185373013794954013704196),(1609,114857103286218826661691484),(1610,113262516879511),(1611,1080992568865448047),(1612,38387010757986372278476850),(1613,140754200305817),(1614,968380583385440407),(1615,140202094854230),(1616,9445818463006825767088),(1617,9297996782744386895935),(1618,14630469673),(1619,7822257256847622438975),(1620,94905288791508336031121434),(1621,114856217815451453128179771),(1622,846777897163530409),(1623,986394981894971547),(1624,114856808138313647308800092),(1625,140754200207513),(1626,819738703185780789),(1627,7158165462447820128407),(1628,1121514519010205719),(1629,6198790602642570936341),(1630,1116992771199557683),(1631,7822257255747976593469),(1632,106389641527148872808865817),(1633,14351949740946371952644),(1634,117110539198617),(1635,1585390220445679633),(1636,846820506820866178788146954294),(1637,9298010295745849467036),(1638,8265105217605241397306),(1639,990910679572783257),(1640,126458804101314),(1641,9298167936026860560442),(1642,100066833342518),(1643,954862088324022309),(1644,8302034753247350751421),(1645,1117010369560117331),(1646,138554169589859),(1647,15704850538),(1648,16913399932),(1649,138549740404809),(1650,9372026984762365960366),(1651,1008922872347525201),(1652,1008922873152905288),(1653,11585118262331840045098),(1654,7822239241349198676025),(1655,819754096348692537),(1656,873798943896707223),(1657,115461271048122061541998702),(1658,8633913994991197044797),(1659,208915598680141),(1660,8892344065607100440745),(1661,954852741670437013),(1662,9445651802879423799456),(1663,1153060609002799277),(1664,954863182399823926),(1665,1860040527677186101),(1666,8892344056810403340445),(1667,76473450412164107768037529),(1668,10182981076687983411221),(1669,101167217778845),(1670,9445588746436856774809),(1671,9445746397716005126301),(1672,9298212978621948969053),(1673,92362533806097),(1674,11363757365882918445097),(1675,1878054926186668087),(1676,7969853728537095381128),(1677,1076474123549687954),(1678,1076488967493869762),(1679,9150395774467387613225),(1680,9371999948312939389012),(1681,1144042955662483528),(1682,878301993499820183),(1683,954846689859657801),(1684,14362673238),(1685,139652204838981),(1686,819738698890780713),(1687,29622077177831479294066738),(1688,17047027838),(1689,1153054010590732464),(1690,29622077177831479294107698),(1691,31133234452349765762490418),(1692,10201473048),(1693,16107372568),(1694,12483625018),(1695,1153058408905384089),(1696,16711950489),(1697,115460680734267066616119355),(1698,9482477735382695051400),(1699,9445818463006892851376),(1700,16107651130),(1701,52178243255081260601996605983754985491),(1702,139100503318676)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2474191 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25fa030c43500c1 0x1db45bc4435871e 0x2de63bc8cfe92ff 0x32a200ac5050029) (w 0x1ac463b4ca98526 0x85614382148d63 0x11ba0bfc29302fd 0x16042ef446f8f06)) (q (w 0x1b0e28286c28bbf 0x56a300c7830c01 0xbac052415b8126 0x76601481d8814b) (w 0x992049c09302ed 0xda4567417786ca 0xd9614887a884cb 0x1ec2198c68d0661))) (q (q (w 0x12840ec47a98d92 0x3042b884be83b3 0x2b3e3248a3a8f63 0x22121dac3b50e0d) (w 0x221600b801b0032 0x24ca63bc723001d 0x1dfc5794cff8ec6 0x35465cb873c9a9f)) (q (w 0x26e382809b0dfd 0x61a6a9cbc710a5 0x1c82300c3230c02 0x3262390cb2d0646) (w 0x1ccc60e4c998532 0x25564aa89f69aab 0x1fa26abcae11265 0x28544a4856f0522)))) (q (q (q (w 0x294453d888d152e 0x356e4978a349ab3 0x2eb2490c92114fd 0x2abc5d54d5d8eca) (w 0x2abe2b785a90ea6 0x9dc43d84870149 0x2d9a052c291093e 0x3b43a04bab87a6)) (q (w 0xf040b4809681db 0x243c1704d5f878e 0xfce22983f29ac3 0x283c6b1c6591401) (w 0x359e0078d3c9acb 0x26d255ccab914e9 0x26ca6b4c5110a3e 0x35a66b48a2d0a2a))) (q (q (w 0x872550caa10c65 0x1a3c6884d6b8506 0x27d26b6c7410e7e 0x198451e4d6f8d1e) (w 0x35ce32a89e89ae3 0x26aa6bac6551465 0x7e410e4d778caa 0x35845aa41f98506)) (q (w 0x2f3a141c0fd0626 0x26745564d6185d6 0x357a498c93112e2 0xad24b8c285071e) (w 0x1cdc0b1499d817e 0x2ab65ce8cb082c7 0x27020b1c72f02c5 0x22f25cec9bd0c8a))))) (q (q (q (q (w 0x340450248bd8522 0x357e026821e9a03 0x282a6bcc7811685 0x93c0f24adf95be) (w 0x1d4c3b1873e9af7 0x180469f804c9afb 0x323c30446018efa 0x16ec382828b0756)) (q (w 0x1cdc47b43ab892a 0x115e214845691ef 0x34fa425c6bb1095 0x348c51a4d3f8efa) (w 0x22e1fd808a9a47 0x18fa436c64910d9 0x11da23ec63d08fa 0x244c31d447788f2))) (q (q (w 0x196451b4d7f8c7e 0x68e0d18a7a9b03 0x18fa6c1c6bd1491 0x9cc3724d8583f6) (w 0x18f26c3c63f0c76 0x361a136c26d04de 0x11431f426f96d2 0x29643ce8a88808b)) (q (w 0x28da6c4ca4914e6 0x28bc5198a39174e 0x2a246888c80974f 0x2d0a544ca7314b2) (w 0x100c2154c818eea 0x36066c08a848857 0x1e7425e83eb145d 0x200431e479d8ade)))) (q (q (q (w 0x35626c5cd7f121e 0x35664fe8a8b0c22 0x363651c86bd146d 0x18ea6c1cd831495) (w 0x1c626c7c47b08fe 0x18f22fac5f10bea 0x137a6c8c26b04ce 0x33f2680ca051a02)) (q (w 0x80400c4cfd8bee 0x3656201863a9b27 0x2e7c4e846e18dc2 0x27fc13b89b0973f) (w 0x9de50d8a1917ca 0x35fa290c5211181 0x28da6cbc47707b6 0x263635e8a59131a))) (q (q (w 0x202e0fe83111015 0xb3a242c6df0909 0x321c4ff42cf8a6a 0x1d9438d46df9436) (w 0x3666204863a990f 0x2a4a6cdc3db0c75 0x1c026ceca870d1e 0x6a45f44d9f851e)) (q (w 0x32ae6558a1e97d3 0x28da6d0c65d19dd 0x332c1e34da38cba 0x197451a4ccb8786) (w 0x192451b46478c8e 0x369e02682189b4b 0x36a614481e1043d 0xe126d2cda514f9)))))) (q (q (q (q (q (w 0x10e42f143858a66 0xd345124439887e 0x307221fca8f13ee 0x26b2561c67b1586) (w 0x292a554ccb51552 0x197451c4ce799ce 0xe6e183839a9b57 0x285a6d6c61116f5)) (q (w 0x2dec4e14daf8cba 0x9440b483709b63 0xf041e3835d161a 0x36ce3088c0082d3) (w 0x28ea2d5c5ab0dc5 0x195c59746e387d6 0x2cbc6d58a8c965f 0x36de0fb847c9b6b))) (q (q (w 0x196176829100c9 0x36aa105c1c90415 0x2f7c4f94b2f965e 0x210c2724dab9506) (w 0x36e630887c289cb 0x31645254dbb956e 0x36fe0fe8b2c9b7b 0x370614c86110fd1)) (q (w 0x2372686c1a91a19 0x4f41154dc38d12 0x1b8e3718a4c9b8b 0x1cbc2e484eb1b0d) (w 0x289c0bf89f89b8f 0x27fc45989e49b93 0x30a40fe891a93ff 0x30a60cb839c9237)))) (q (q (q (w 0xb1658682c500d9 0x372e250849f14a5 0x175210ac21500d9 0x7922e8c5d10e5e) (w 0x86e10e821b050e 0x26ea2eac4770859 0x37366b48a330a32 0x29b453c855f149d)) (q (w 0x14642604a79866e 0x14240174dcf817e 0x334427a4dd181ce 0x35c055801f158e) (w 0x16541f840d789a2 0x2b2c08284cf003e 0x66424c8b0499a3 0x187c5634dd3810e))) (q (q (w 0x32b4036461f8a4e 0x32b63ba8b3e958f 0x33426e9cdd31595 0x334627a84f10332) (w 0x1d0421b81550765 0x36445924dd58e7a 0x30ae6e58c2a9baf 0x37664e586611401)) (q (w 0x28f2652cca513a9 0x376e12b84c107d6 0x29b6536868f14cd 0x284a4a4c949152d) (w 0x372c520497392e6 0x22343978c2b9856 0x12e2d8804a911b 0x5426eec7331ad9))))) (q (q (q (q (w 0x2ac29041518042 0x158c52945219182 0x2a5a460ca5514be 0x11dc6cc496b92d6) (w 0x19844d54d999b36 0x1cb44df4ddf9366 0x28543978a069bc3 0x219a6f1c5a90b46)) (q (w 0x185443440a18142 0x28406182a510cf 0x11043d787990f9a 0x1cf425e824102ba) (w 0x2d4458084a104b6 0x30e18a83628143 0x28c40aec65914d1 0x7660ec874e854b))) (q (q (w 0x1d5459a82030a41 0x6646bf43638632 0x364c020444189de 0x2a5a020c0fb01ee) (w 0x41a3aaca510ade 0x87a566c199159a 0x14d443f420b8416 0x13442288c0690ff)) (q (w 0x6400d80449bcb 0x22144368017065e 0x663be8af6802f 0x6e00985b117ed) (w 0x1162af84a1160d 0xcb4197c08f0bc9 0x22164348b1490db 0x1cf221cc4390979)))) (q (q (q (w 0x30d234ac5770d2a 0x2bac6054af78d32 0x26ca583cbcd15d7 0x16941524b1587d6) (w 0x379e22984ca97ef 0x28126f4c64514c9 0x2d8a6f5ca150936 0x9843a94b638642)) (q (w 0x114400842618e9e 0xca008c7ad15de 0x4a332c5b10cca 0x1fa23d6c03315c2) (w 0x7241034ae18942 0x1e3c211867495df 0x1d8214dc29b053a 0x56a14ec76b0b82))) (q (q (w 0x1694626867584c2 0x3ec6c98b689bdb 0x1fe427884f301ee 0x364e1828b5481ef) (w 0x2bca6f7cb0f1265 0x18446f04af38ed2 0x1dec26a83c29bc3 0x37ce29f86069be3)) (q (w 0x37d636c86d7002d 0x8726fbc53715a5 0x14d4391804d0416 0x37e60fe862c8417) (w 0x28fa117c22f0c59 0x8bc3434dfb8cba 0x159c5c3422f8e6a 0x1c04223822e9bfb))))))) (q (q (q (q (q (q (w 0x8be368806b0d4e 0x362a223cdfb1529 0x114c2694dff98f2 0xc5415f8c7f0d3a) (w 0x129c61989329c03 0x28445138a5d0b62 0x30ce54a89c314d6 0x2060418081002d)) (q (w 0xc544bd8b0d158d 0x2b7441085408107 0x1ccc5978c329043 0x1cb439a891b12f7) (w 0x5c41084fb0d66 0x2da4026883b0806 0x33415e81df07ba 0x112422a84cb057e))) (q (q (w 0x20c22983150f92 0x25ac3f58a60958f 0x2a4451f8a7b152e 0xde446c47eb982e) (w 0x23ee47d8a07143a 0x23bc3a98c351945 0x129c26f831f11c2 0x355c4bb44df91f6)) (q (w 0x137c4dd8a09143e 0x294c67f8af689bf 0x286c52a8a0514b6 0x305c3f584df14be) (w 0x14c440587350e66 0x2084359872d158e 0x2da427d883b002e 0x132c02683f50806)))) (q (q (q (w 0x1154224868907ba 0x3343e4808308a6 0xc5415e81df057e 0x1fe03f808089bf) (w 0xaf406681df09be 0xc0a040c315057e 0x351459d44df967a 0x1cb44bd47eb862a)) (q (w 0x137c3f588390d66 0x34c15d84fb009a 0x3804265840316d2 0x112418a807f07ba) (w 0xd6c041845308aa 0x33426940818102 0x20e614682169043 0x20e435986850c79))) (q (q (w 0x2040fb81df039e 0x114c22a8821062a 0x129c33240818106 0x6b44d383c2839f) (w 0x1dd459d46658ef6 0x5c33285fd0d0b 0x1342018b691076 0x1f240ef807f07ba)) (q (w 0x2084040836b057a 0x114c224844f08aa 0x13ca040c3150106 0xbcc50a44038a86) (w 0x342c02b444f938e 0x1c9c15f80d90d6e 0x1d14040836b062a 0x84c355863c88a7))))) (q (q (q (q (w 0x37fa332c3c90786 0x11f437246ab831e 0xa04109847d8c7a 0x1cac33286ab0782) (w 0x12e426c8b570e4a 0x21e415e80cb0156 0xdac18a874508a6 0x297400d8a6a8427)) (q (w 0x346c6c34453952a 0x36d225ccb690c76 0x5ac68346658d0a 0xa343bc84d900ae) (w 0x84c332836b062a 0x84e1c5801682d7 0x292c12b85671745 0x28fa332ca8f14d2))) (q (q (w 0x2912355ca330b4a 0x146451d46b78b4a 0x148e29189c3149a 0x78a3a2cd8f1afd) (w 0x143451d4821849e 0x142e2858a5d1386 0x110627a844109e1 0x21e620284f10b7e)) (q (w 0x25a47dc7831a1d 0x2e5c12b40979a16 0x339c473496b9566 0x25ee5288a451486) (w 0x2f524d3c2911ac1 0x225c6604a1d8b4a 0x173e2e7801694a3 0x126a530c7850f1d)))) (q (q (q (w 0x302c51c4ac78d7e 0x29fc5838a34965f 0x1cf41d9825a960f 0x2cbc43988e1184a) (w 0x24446638935151e 0x14440ae8aeb179a 0x21cc6ed491197ee 0xafc47084fb0166)) (q (w 0x12841ad8af70e3e 0x28e45188a3d13d2 0xc8c39b83291222 0x66c00b49118e56) (w 0xa643e18c1495d7 0x2cf61878b6a8f87 0x1e32272c4e51011 0x5a3c6c409162e))) (q (q (w 0x1e0459d4b578b8e 0x2d5e2e28b5696d7 0x712065c0cb00fd 0x26445dd4ba38a56) (w 0x27f24c8c0e705de 0x27b457485a90e5e 0x2ba63bd874893fb 0x16343bb4bbb86d6)) (q (w 0x2c5658a89b48eef 0xa2c26c85b51775 0xc5c1b583c904ca 0x2e22132c1b30ef2) (w 0xe846504b89850a 0xdb45314bd58e92 0xa4c19a89da86db 0x1d4c4e686a511de)))))) (q (q (q (q (q (w 0x16841b9838717aa 0x37c4357846e866b 0x11fc1a889e3066a 0x182429685330b8a) (w 0x9fc00b84950c1a 0x12a19ac1b31712 0x21cc18f84bd081a 0x10dc0c083828097)) (q (w 0x1d0439e803304c2 0x238447785530aa2 0x278c2b3804b110e 0x274c1a889d113aa) (w 0x14cc2d085bb0b8a 0x18244e784fb0a5a 0x24244c284950c1a 0xdc2025c9e10366))) (q (q (w 0x4ac0b683519622 0xf0c1e3824b007e 0x12c00b839101f2 0x6cc5c489c9066a) (w 0x4ae12583508097 0xf1a125c27f1355 0x5c44d581b30256 0x278c4258c0c8257)) (q (w 0x4ac1b983930742 0x12c2ae83470d3a 0x2e241258017092a 0x4ae4f089ab0366) (w 0x1d4c4e985a114dd 0x275446d8afb0066 0x278c4e68c8f17be 0xdcc1c983870516)))) (q (q (q (w 0x278409583c30792 0x1254025855d1392 0x6cc5c4824b002e 0xdb42da412b9356) (w 0xe4c3d689e2866b 0x1cc44f1435186e6 0xdc4470831f0026 0xf0c1a3817104b6)) (q (w 0x278464789d506a2 0x12c20b8c501066a 0x1a741b989e31096 0xf241e3872f068e) (w 0x1ac033828b0b3a 0x37407e89d302e2 0x92c00b84950256 0x27842ae8b8913a2))) (q (q (w 0x26ac0d9804b066a 0x1254650860a8257 0xf1c34e8391002e 0x14cc55d828b0792) (w 0x6cc5c4804b0256 0x122a025cb2d1356 0xbe4176804b0f06 0x12e4e482e705e2)) (q (w 0x2732095c68f13b5 0x12c397800f0e6e 0x3d607a82de82e3 0x92e4ec8651139d) (w 0x37d41018d950085 0x81413f82dd002e 0x26ac24580f50496 0xe1c17389c905f2))))) (q (q (q (q (w 0x11a42a9404385e2 0x236c18f8841005e 0x158c0d28bdf11c2 0x141c63884a70b46) (w 0x3c1c9861b13ae 0x5c44ea8043139a 0x26ac17682f105ce 0x10e02589c905f2)) (q (w 0x12e1428395078d 0xb8c56688210fdd 0x17042fb85f30bde 0x2e644bf8b8903fe) (w 0x162c30440f58726 0xf1c5fa81c10dee 0x244c10481ad0392 0x2d5c3b08b370db6))) (q (q (w 0x3d61c982dd01ea 0x1154127857d0d71 0x696042897082e3 0x7060d987830791) (w 0x7fe13982670dfd 0x1fa125c37918cd 0x203c5fd40b18162 0x99e3928d30849f)) (q (w 0x215430885b116f5 0x272a139ca2f1462 0x36e430c42e38cc2 0xc3449e827305c6) (w 0x1c6427d872b1a7a 0x1c6c173872719be 0x30ac56e8d290ee2 0x1dc45a18ddf0e52)))) (q (q (q (w 0x9cc5a18d3084e7 0x28ca139c7710e4a 0x11633081db008a 0x1844171c55f1a69) (w 0xd464ed89d7139e 0x27c41f182e313d1 0x32946ef8351008a 0x34840f38c38808b)) (q (w 0x18444ad87c30d76 0x29145248a190b4a 0x37646528045194e 0x116173830d127a) (w 0x11465284a1173d 0x1ca43928b4304ce 0x13ec38d87270e56 0x1dc438c82730a56))) (q (q (w 0x1dc438d832515ba 0x1cac3928d66808b 0x1dc438c80450a62 0x99e2538dac808b) (w 0x1dc438d83190089 0x21a2022c7711686 0x19545324273978a 0xb8e2538a3113aa)) (q (w 0x33440cc8acb09a1 0x290a1a8c4f109ea 0xa1460f436d8d6e 0x11a62c884d48743) (w 0x373a237cc7b0aa1 0x278a245c9ab07d6 0x2022283c9d50b62 0x108457e45918526)))))))) (q (q (q (q (q (q (q (w 0x17162af8c0a8b3b 0x12722f9cb6f19c9 0x12762f986e5010e 0x299453887b513e5) (w 0x2c5425e45f3937a 0xf422fbcd6916ce 0x19844eb43d186f2 0x186e33089d08c33)) (q (w 0x14a328c649160d 0x1dfc5584053864a 0x1bde2888d368d6f 0x365a3b8cd8f0ba1) (w 0x11e43728d1d010a 0x11e46cd85d488f3 0x175618e8a9c88f3 0x36023dacbad1659))) (q (q (w 0x184464c40e181c2 0x2a145078bc117f2 0x359414c8d488fdf 0x28bc32c8a5a9043) (w 0x25c60228b2c9097 0x1ac0f08b0d17ad 0x2f5c02687ea939b 0x187435e87a68fd7)) (q (w 0x18765028a591436 0x16a40d18d43143d 0x1cfc46d8afb0c3a 0x2dec52f461d97a2) (w 0x271450987a79912 0x2d4413b8c1d19ba 0x24fc47788ed063e 0x298c30e8bc094c7)))) (q (q (q (w 0x1d546e0461d9826 0x28ac4468a15152e 0x304c30e8a8b14f6 0xb640998bdc8c3b) (w 0x2bb46b28d49184e 0x79c47088db103e 0x134670821d0e7e 0xedc1d28303185a)) (q (w 0xc7439b83470576 0x2b745d687eb1826 0xe96394872f11ee 0x13141f580e11471) (w 0xde45538d830ade 0x143a070cab910e6 0x2d4439e883f18b2 0x304c55c80e111da))) (q (q (w 0x3122070c72919c2 0x1cf4553850f0d7a 0x338407088e111de 0x38627d87291826) (w 0x3823aacbd10f4d 0xb0c0598aff15ba 0x3864e6801d074a 0x35223d3cadd1ac9)) (q (w 0x2b7439b87a701c2 0xe9416180ab0fc6 0x30b447b89cd003a 0x2eb43c08add0e5e) (w 0x1cbc21484788157 0xb0e3c08bac81c3 0xd1c043826f0c39 0x8448d82bf0292))))) (q (q (q (q (w 0x2b7439787370e52 0x23dc57f84fb063a 0x52605680ab0586 0x524137c5d500fd) (w 0x9ba056c0ab015a 0x11e4070806901b2 0x36647b8add0e5e 0xd1c22884b90c39)) (q (w 0x8448d82bf18fe 0x2b42ad8b2704de 0x2bfc27d831d0e6e 0x1cbc47b8add0586) (w 0x2ae05580d90e52 0xb0c0558dc70a75 0x2ae47b8add15fe 0x9ac02683230439))) (q (q (w 0x36dc0fb863d0dca 0x2b603f872f11ee 0x279c6698be51755 0x27b206cc9b1143e) (w 0x3641a689f11276 0x3666098611197e 0x293c514817913f5 0x187454480d919ba)) (q (w 0x7f435d893d1ab2 0x644609863f0c76 0x24f406c861c81c3 0x36243eb80d98322) (w 0xfd4616853b19c2 0x2ac39b819101c2 0x1ca439788f71826 0x18fc0fe849c81c3)))) (q (q (q (w 0x845b484911b0a 0x5246bc80e08293 0x2b647b80ad0e5e 0x284a06cc0d919e9) (w 0x337451489c50eaa 0x3660c8861d01b2 0x15743ca83791a91 0x18ec63786bb0ab6)) (q (w 0x23dc39b840708ee 0x30b46b28ce11826 0x6720a4c72f0e52 0x361c00b84ed0286) (w 0x36438f8dc70292 0x1cbc39b87291016 0xeb405680ab11ee 0xa045a18781077a))) (q (q (w 0x4040a440d98646 0x2b447b85c9080e 0x20ec4b180168203 0x79403380db009a) (w 0xc8c00e80ab11ee 0x35e407081011abe 0x2ae056832301b2 0x1bb45a3824903c9)) (q (w 0x61c300853a815b 0x2ae5d880aa81b3 0x29d45398331154d 0x24ec24f81a3143e) (w 0x20846b28dbd1096 0x29244c68a8881b7 0x36c3088a851a22 0x36e6168ce11826)))))) (q (q (q (q (q (w 0x36c05583271235 0x23dc39787290e6e 0x28840558bb11a82 0x378c50240ab8156) (w 0xc4405640db9412 0x7940358d46815b 0x37d432040e19af6 0x50e0a8821a8203)) (q (w 0x2a145e087a90e9d 0x313432c8975133e 0x207c5a888ef174e 0x39c4254149903a) (w 0xa44013814910e2 0x1c446b28d3b0e5e 0x2ae4293853109f6 0xbac69d40278a62))) (q (q (w 0xbac50441499aca 0x52401341799376 0x33843978c2d12aa 0x50c0f387291762) (w 0x149c43f804d0646 0x50c0fe80ab1702 0x2e0402685270646 0xc0a013c0ab10fe)) (q (w 0x11f20a4cb47075a 0x64639783b715c6 0x1b4215840b08ad 0xafc57880d5098e) (w 0x3565f781e100fe 0x2e9c49f86591781 0x338439f88db15f6 0x3541a3835b185a)))) (q (q (q (w 0x20ec0a48191043e 0xc744b78c130d66 0x1340138add175a 0x21fc5c085270a62) (w 0x9e05587290e5e 0x24a206ac5271701 0x22404d4191804e 0x61c3bf828d0416)) (q (w 0x64405585d90646 0x61a0f2c0270d76 0x1b140f28a710a62 0x7960c880270156) (w 0x96c0d083530ce9 0x2bec44988e10bca 0x1f044378b0110e6 0x14544ba89350b4a))) (q (q (w 0x283c0e886ec8343 0x3b440982eb133a 0x10fc658829311c2 0x29a447b8737144a) (w 0x143c51c804d0342 0x270405f8b21151e 0xa8c5258a910bb2 0x1ccc0c841a18646)) (q (w 0x68651081a08417 0x86e5b484ef05c9 0xa0a10ec369077d 0x2a7c2038c8d0336) (w 0x237c10d42498a5e 0x14bc6468a9f0492 0x1014220421b8626 0x45e08b82ae8493))))) (q (q (q (q (w 0x2cb212dca211659 0x9be3b4826b90ea 0x30946118261065d 0x21cc57d87f71126) (w 0xa062d4886f1602 0x292c47883eb1471 0x96c3c08a7514b6 0xa0e1358775151e)) (q (w 0xa0c161c87f1659 0xb963c0826a8507 0x1fdc2f28185011d 0x30942b78b7f04c2) (w 0x23e23681c315f6 0x2fe40478775151d 0x296c08689751496 0x21bc439826b1522))) (q (q (w 0x29d41418b011126 0x96c13782e51782 0x6163958a24811f 0x28e2047c2c3011d) (w 0x296c3c08a750a0a 0x23e047826b04b6 0x22a12dc5631439 0x34c641408b894e)) (q (w 0x2f043978a6884d7 0x9be26b85d90b46 0xa0e24f85010fed 0x26e2161cb95148d) (w 0x1822172c9bb0b4a 0x26ca181c6050e2e 0x33242718b6101ce 0x193c52b4313976a)))) (q (q (q (w 0x35a46e68a44864f 0x26ec1728c74865f 0x23c4e042e59366 0xb9617289c68663) (w 0x41a10ec3150439 0x740824107803a 0x7600e814a820b 0x1fa00fc01f0295)) (q (w 0x31c03f4147828e 0x326064807e818f 0x1fa09fc13f00fd 0x16a446c407f819a) (w 0x52e26b8312819b 0x2442189c66b1585 0x4fc05843698bb2 0x92612480fe827f))) (q (q (w 0x31aa1d2c1ad0c11 0x95a0c1c1830312 0x1fb2050cb010142 0x5f42f241898b5e) (w 0x2cc058417d8b5e 0x15e405e8b18875b 0xe4c18483c0817b 0x10040c68b28876f)) (q (w 0x1db41c98b99076e 0x2bec61143b7851a 0x6cc18583c6877b 0x102e43784be8803) (w 0x472215c5351111 0x50a220c4c11216 0x2ec469e414383fa 0x2b5c0cb810688af))))))) (q (q (q (q (q (q (w 0x41e183820305ba 0x12ea0cbc4571a91 0x1e0c5b143078c52 0x1e0c02e44778366) (w 0x11e6146875b0e02 0x11f617682910225 0x13c2228c45107e1 0x2d6224ec525080e)) (q (w 0x16946f744b98ede 0x131e5ab87608977 0x5a276c68f137d 0x2782277c38f0722) (w 0x1a3c51b45019ae2 0x15e63478a488a2b 0x35bc17b8adb1b39 0x140409582e71826))) (q (q (w 0x16bc56e8c128b5f 0x17563478a588b5f 0x14522f2c68f14e5 0x16bc6ce812b0cd2) (w 0x365467845af8a02 0x1a8c49846058406 0x3f45a4461d8d1e 0x101420380408c53)) (q (w 0x18fe226828e8083 0x13d427880fb0e89 0xc3e18786288c9f 0x5a314c1df1071) (w 0x170c334cdf51286 0x2cda351c7830b7e 0xc345c846b3872e 0x37d41c686688d8b)))) (q (q (q (w 0x3c0cb438d8f06 0x2b7439b80ab0cd3 0x159c05040ab8e5e 0x29b435d801a8143) (w 0x39c10387370c7a 0x1b96042873b12e6 0x1aec40f88ef1749 0x10240f3863b10e2)) (q (w 0x21c372802102a2 0x39c2d78add1ade 0x1cc44a489730baa 0x1e82043c73b126e) (w 0x2ec449b46e59792 0x1c5e3478a7c8ddb 0x17643a2c72f001d 0x17523aac6ed0546))) (q (q (w 0x158c5ec476f967e 0xd34149875514da 0x1cec37685af0256 0x1d5632e85148ddb) (w 0x18ea381c76d0e05 0x1cdc53647a79bea 0x145432e8d9c8fc7 0x1fae49b8d4f0e76)) (q (w 0x1fb62df85c3002d 0xd22e3c5c70d65 0x37dc38d84ed05ce 0x175422b8567069a) (w 0x1cc42bc8d6f127a 0x1fac00c8add1746 0x36743b2872f14da 0xd649b873b0eaa))))) (q (q (q (q (w 0x1bb4359cadd1add 0x24dc39d87551b3a 0x179439884570ddb 0x1cec3aa8d9d006a) (w 0x2b542ea4035926e 0x15e43f5897306ca 0x2b746b7834d0032 0x1cec3aa8d9d126e)) (q (w 0xd946fb84ec86cb 0x25241bc86ed0bca 0x36743f58973006a 0xd9649b873b0eaa) (w 0x1d546ce8df7126d 0x189c5e744578e76 0x21bc43b88050f4a 0x146417580bf04ae))) (q (q (w 0xa44250845709da 0x1cdc6b7851514da 0x25cc00c8add0af2 0xd940cb89370fd6) (w 0x115e39d87551b3a 0x1f046e8876f0af1 0x239c44a8873063e 0x1d546ce87eb12e6)) (q (w 0x145428f87e30e76 0x1acc27685e50e76 0x252449b87551b3a 0x1d746ce46b38e76) (w 0x115c359873b0eaa 0x1bf42418365032e 0x24dc3aa8d9d0d12 0x24dc3bf873b006a)))) (q (q (q (w 0xd639d87551b3a 0x372c42d88ed0935 0x15e453c85d504c6 0x1aec6a08cb30dd6) (w 0x1dfc01a86d51292 0x29b456e8d6f0522 0x25cc3aa8d9d126e 0x130a1b2c73b0fd6)) (q (w 0x159c2508bcf0c62 0xbac1488579017e 0x2b746b787eb12e6 0x1cec3aa8d9d126e) (w 0x175222bc81310e6 0x6459f85e51ba2 0x1fac4b9831f08ae 0x1d546ce89370efe))) (q (q (w 0x91c2bc44578e76 0xdfc2ea861d167e 0x1d3c3a8849b0b66 0x13b422b88e111de) (w 0x2b743bf8d6f06ca 0x1d546ce86a114da 0x25246fa81750d76 0x25cc49b80350daa)) (q (w 0x65a1b2c73b0fd6 0x367455384578e6e 0x1b544a486bb0eaa 0x1fac4b98937006a) (w 0x21a2eac3650e76 0x2cfc38c819709f6 0x37d456e877f001e 0x17943f580350daa)))))) (q (q (q (q (q (w 0x1cec3aa8d9d0032 0x2efc2bc4035926e 0x9c2d7812b006a 0x1754477881306ca) (w 0x24dc56e8d6f0522 0x1fac4b987551b3a 0x32cc05540358e76 0x1dfc01a84ed1a82)) (q (w 0x24dc3aa8d9d06ca 0x192453e40358e76 0xb740d68b30810f 0xe4c21a84b9098e) (w 0x1c5a095c315051a 0x15ac6294365806a 0x13b62e685ce8973 0xd428a868f010d))) (q (q (w 0x14563988196810f 0x1f221b2c64906c9 0x3c22b4579860a 0x1dfc5a18dd888af) (w 0x1ea22e6cd4f0b5f 0x173e47088ef189a 0x27b222ec52b08b9 0x1d0c52d834d15ba)) (q (w 0x2e1c43988e10cb2 0x13ec2b3836507d6 0x29043978a53145e 0x1cc40cb852b0a62) (w 0xd96396852b193e 0x13760f784dd0c6d 0x1a6c50380bf04ad 0x1aec26e8a1313ca)))) (q (q (q (w 0x52c0b285a10ec2 0x21bc42188a91046 0x201440487f30e1e 0x1cbc1738319127a) (w 0x185c31a874b111a 0x596022871b041a 0x24f414c8d5d1395 0x2eb44f244dd832e)) (q (w 0x281c50189cb0a7a 0x273a2eaca13135e 0x17545d889ab029a 0x202438d884305ce) (w 0x13ec397816509ba 0x1140cb874b111a 0x1d9c38d414d8c2e 0x14dc3b3814d061a))) (q (q (w 0x5361b2852b0a62 0x131c3b085f11bad 0x27620b2c7670daa 0xa8c29e82f501b2) (w 0x26f452380451506 0x131e3b38b3a81b3 0x1cbc53280d913e6 0x14ac2988537032e)) (q (w 0x36940a6816509f6 0x1d0a06cc72d02ca 0x21cc5d688e1087e 0xd41f58b87165a) (w 0x29a42b3873b1472 0x1c9454740359496 0x3644958a7f006a 0x14c427d87670e5e))))) (q (q (q (q (w 0x338a01ac72d0a56 0x30c206cc71b0622 0x1c3c272882307ea 0x1c6c1738cdd029b) (w 0x364509829901ce 0x1d9c3928a3d138a 0x14c4446853709f6 0xd94396874b0a56)) (q (w 0x1c945de40d9832e 0x36601a86e701b2 0x1d9c01a86e70f69 0x28b429e89b282cb) (w 0x1cbc3338a3113d2 0x274429e89aa8623 0xc445a189c913aa 0x65c27d872f05ce))) (q (q (w 0x26b417789e48623 0xc4438d43659a5a 0xd429885370ece 0xd6398816501b2) (w 0x218a06cc25914b5 0x283c06c860f0532 0x24bc49340d994fe 0x14c4446853701b2)) (q (w 0x14ac39881970e96 0x5963968bc481b3 0xb0c1f582991a5e 0x1cbc51a8a471416) (w 0x1140cb874b111a 0x2ec417789ce84b3 0x26cc5008299156e 0x2802161c81d0c92)))) (q (q (q (w 0x1cb413944dd9a2e 0xb0c3a5888d0532 0x1cc40cb80d904b2 0x14c429b803506e6) (w 0x37f2139c4fb0a56 0x280c5038a1307d6 0xb0c58084dd04e6 0x36402282590c1e)) (q (w 0x223429b84fb0e5e 0xd41b9874b0a62 0xe4c2958731032e 0x300c52b40d9806a) (w 0x164206cc52b01b2 0x2fc30783eb1616 0x39c308814c84b3 0x296c4e08a0f150a))) (q (q (w 0xc443928ce0829b 0x223449e82e7029a 0x14dc3b384fb0e96 0x364396852b0a62) (w 0x36ec66f414d8e62 0xbac4e442739a52 0x1c6a139c27305de 0x9ca0a6c767029a)) (q (w 0x14c444687671686 0x1cb41b9874b0a56 0x9ce01a8731127a 0x9cc50086610ba9) (w 0x14dc27d87670e5e 0x11439881970a62 0x9ce0a68c8705ce 0x9cc4d78de10f85))))))))) (q (q (q (q (q (q (q (q (w 0x321c31e82e703ce 0x223429b814d0daa 0xdcc3a5852b0a62 0x3643988197006a) (w 0xd626380350726 0x35da06cc1ad002d 0x28f20a6c3fb1842 0x203c0a689cf118a)) (q (w 0xb8c2c888051086 0x1f620a6c9170c1e 0x9d464a4273894e 0xd601a81c48587) (w 0x2b2c69283f109a1 0xc463c08b3e838b 0x29a419887c113ed 0x13762b18858898f))) (q (q (w 0x39c1fa87b305b1 0xfec28689768a6f 0x3140058d4a8a7b 0x2b743338a4a8bab) (w 0x65c67489d1001e 0x58a2f2c3370e6e 0xcdc3998337004e 0xcdc56e845702c7)) (q (w 0x275a30ec52b0a4e 0x33a42f2856f0cce 0x1cec30e850f02c6 0x2ae2287c5270a56) (w 0x123447345e58a56 0x25d449a86748c3b 0x19d60c485a51982 0x19d44f186671521)))) (q (q (q (w 0xb943a0873d0482 0x21cc57d889311c2 0x128425e886f1602 0x199e33389d08ceb) (w 0x28e233ac6751496 0x2d4457b468f9656 0x34ac24688e71126 0x143c2f2868f0cea)) (q (w 0x13ec293852f0a56 0x12341f58a4a891b 0x143c2f2868f0cea 0x13ec293852f0a56) (w 0xd3445e42a5854a 0x179606884cc891b 0x254233ac5311029 0x2944472468f894e))) (q (q (w 0x1a6e2b1873d0b4a 0x27dc5078d531ba1 0xcc45348a7514b6 0x1bae2af8b2e8d67) (w 0x1af653486bd14cd 0x363208fc11f0025 0xd4c4cb46ed8cb2 0x97c3a6840f0f5e)) (q (w 0x1eec4728b51112e 0x147c05d80e30f52 0xa446c68813103e 0x277450783490b9e) (w 0x354173830d0632 0x24d44ba86ef0a4e 0x1b1c3648331133e 0x18c0d186ed150a))))) (q (q (q (q (w 0x152427347178e96 0x39c40f831f10e2 0x142435d85cf05d6 0x1aec6df86408a93) (w 0x794596474d992e 0x1d341fa8c4714d2 0x15245078509063e 0x1c5c52d8bc10692)) (q (w 0x2a143a580630346 0x25d449a899f0662 0x29a22a4c6ed192e 0x23542b18a250e6e) (w 0x238447787a90312 0x25d41a48549112a 0x1424542899f126a 0x18c0d1871714b6))) (q (q (w 0x152637683310e96 0xd3c55a8175056d 0x2cd40a48107196e 0x267c49a8975058e) (w 0x2cec54286c70d92 0x103c470808f009a 0x152418c8d8d112a 0xcc40d18a5b0a12)) (q (w 0x2f04477875306e6 0x1bb464b80630e2e 0x304c61a434f8e96 0xd3c49f87370d7a) (w 0x2f0439d88e111de 0x1d2c03181a30e2e 0x30dc4bb434f8dda 0x14245e08c970d76)))) (q (q (q (w 0xcc43a581a314b6 0x524596474d8dda 0x1d34507804d1676 0x18c18c834f063e) (w 0x23c2a48c970e2e 0x202c596434f8dda 0xda44104549992e 0x143c25081a31a5e)) (q (w 0xc7438f86bd0a56 0x14641f58b2d03ca 0xd3c6c183311b1a 0x1d2c30885490546) (w 0x1fba18ec6ed150a 0xda63a5819716d6 0x1af40098c3d1565 0x1cec60983690e6e))) (q (q (w 0x39c1a78d830a06 0x1524507831d14b6 0x4a18ec6ed0662 0x95c52d886f08da) (w 0x37438f84fb054a 0x1cdc2128b910d7a 0xc741a480bf192e 0x360c37683310e96)) (q (w 0x1992152c30d069e 0x1f5c27d8c1303ca 0x2a141528b2d087e 0xc741a480bf0e76) (w 0x360c37683310e96 0x204c02a41e5869e 0x10fc625848d06f2 0xa4405f873b032e)))))) (q (q (q (q (q (w 0xf4a02ac33105d6 0x14644b582570cda 0x1cdc35e84a11b1a 0x794507829100aa) (w 0xc741a480bf150a 0x360c37683310e96 0x147c51c4055869e 0x1d2c27d83750346)) (q (w 0x1bb402a8a8f0662 0x1546568a8e83cb 0x1bb448a42a58dda 0x6843428348863b) (w 0x940d182a5063a 0x1bb402a8a8f0e96 0xb9c0f48184804b 0x138c44088231642))) (q (q (w 0x296c07385b1094e 0x152450781e5004a 0x15454787290d7a 0x1342012c6ed0662) (w 0x2ce4616405588a2 0xc8c5964025804a 0xc9403e4025804a 0x6163468c3480fb)) (q (w 0x7120d0c7810e35 0x149c58284f50332 0x65c1a680ec8347 0x4fe07f813e81db) (w 0x2aca0e2cc511481 0x169453a41e58ec6 0xdcc1b142a594d2 0xd263998c16863b)))) (q (q (q (w 0x2ac415285a51bd1 0x1a645ca873c854b 0x5b4036434f8c8a 0x8142f6416d849a) (w 0x9365d88d30840b 0x7041e3869d04d1 0xda614287830366 0x29821bac72f12c9)) (q (w 0x21a44a288fd0c26 0x48465443d38526 0xf4c3f287ff027a 0x1c403780511056) (w 0xa4c4348b511166 0x2e431382b480a3 0x22cc243886900a2 0xa4c1a6856716a2))) (q (q (w 0xb44176898a80a3 0x127c25b89950562 0xa4c244898300a2 0x15bc4cd8487069a) (w 0x262a028c5671332 0xbd424689851016 0x35044c1406f91ee 0xa4c158806f00e3)) (q (w 0x2fc038406f869a 0x266402889a300de 0x121c2b785671336 0x263a028cb5117be) (w 0xbd44c2406f8cba 0x1c64418bb11306 0x3504168c2eb1305 0xb421e9c39f1316))))) (q (q (q (q (w 0x1c8c0c3898b0a6a 0x1c44d483d30012 0x2d4404840718efe 0x357a1e9c99f05a3) (w 0x61c191828d0a6a 0x2b440e88d13030f 0x268c24383d300e2 0x146028899300de)) (q (w 0x2f7a038c66b010d 0x335a1e9c73b14f2 0x2b4415188c51976 0xc8c1a682930562) (w 0x121c6a081a105ce 0xf4e5a883d30343 0x6841a6873b1bb9 0x4f20d0c3d316a2))) (q (q (w 0x1ccc53443d380f2 0x24460e8a7515f2 0x21a048cb51069a 0x10fe5a888b30e66) (w 0xbd4503872313a9 0x2fec15a85d505d6 0x20ac243834d0526 0x61c4ea44518966)) (q (w 0x1f3422881d103b6 0x1edc3cc877f1006 0x14409c843f124a 0x315457c80910342) (w 0x19ac1a687410886 0x11465a888b3010e 0x7440ed818713ad 0x26ec56c8a08830f)))) (q (q (q (w 0x5e2281c2f505d2 0x140c4eb87230856 0x11443bf818717f6 0x684243834d0122) (w 0x272c17589aa8123 0x6820bcc2a306ca 0x1c820c3c0910032 0x1e040d081870a62)) (q (w 0x1cb404340918122 0x32a20c3cb511166 0x6862a686790376 0x25fc3b086db0bd9) (w 0x81a228c30b0726 0x18ec24a8d9110d6 0x140e37e86ff0c7a 0x143e4bc89391549))) (q (q (w 0x22ca28cc52d1245 0x33aa038cb5100e2 0x68437445498866 0x1d04459882b0526) (w 0x4820d0cb51069a 0x6046758b4507a6 0x12dc05c8869027a 0x1d04459882b0526)) (q (w 0x4865a88247069a 0x175425b80b910cd 0x1edc3d787cd1006 0x21c09c866b0f32) (w 0x1d0417c844302be 0x2d4454689751166 0xb4404880511056 0xd3415a802917f6))))))) (q (q (q (q (q (q (w 0x482123c4870526 0x200c2ea822b0ace 0x1e643db87e70f9a 0x20ac14981390f0a) (w 0x22cc221802900a2 0x2d441a6874102be 0x19ac243834d056a 0xa4c5a888b3010e)) (q (w 0x25e430a8c448243 0x21a409082f9016a 0xa45fd809100a2 0x1d040af88b30886) (w 0xa4c1a682b516a2 0x4e43cc4121890e 0x22cc22180510f9a 0xf4e5a8834d0e82))) (q (q (w 0x17562a6873314d5 0xff447788a70c6d 0x1c2404687f11176 0x114a1fec6cb0f5e) (w 0xff42a28bed0f9e 0x1e4c00681bf0d96 0x175419d8ca90456 0x37e43db8a811006)) (q (w 0x293450889df0272 0x44417a8979152a 0x31417c82eb0232 0x48425b80a307a6) (w 0x14441580870cd6 0xa45fd81870122 0x22cc22182470166 0x2d443a0815f0aba)))) (q (q (q (w 0x121c149834d056a 0x28e3c18400801b 0xbb450484771969 0x44615182f70086) (w 0x1c14630869d0045 0x7e208cc49508ea 0xf1c0d68017009a 0x702090c28d09de)) (q (w 0x21a08cc1b30232 0x22cc34486fd0da6 0x57e24a878316a2 0x1442b581a10f3d) (w 0xd343a084430056 0x345a888b3047e 0x91e2438d1483f3 0x153400380710455))) (q (q (w 0xac425b808d03f2 0x200c2ec882b090e 0x189c434823f0f6e 0xd343a088b30886) (w 0x144006802b16a2 0x48402140718526 0x1e0c15182e7196a 0xad41f38070856b)) (q (w 0x2d441a68741048e 0x4f215ac15f090e 0x1f9c3c78869095a 0xac3cc879f0c4e) (w 0x86448981750d42 0x744344875b009a 0x277c14689790f06 0x1e3c1e58ac887a7))))) (q (q (q (q (w 0x369a1e5c9790056 0x23bc1258a8103f6 0x38c00b8433103e 0x4f40ba80790306) (w 0x15a41e587e50ffe 0x74415183290862 0x157405989df051a 0x6ec11c83d30e86)) (q (w 0x2844613837919d6 0xac405f8a4d1056 0x121c4e180bb0d3e 0x244006815f056a) (w 0x2d441a6829300a2 0x153430988688307 0x60c3cf808d0f1e 0x6ec11c83d30e86))) (q (q (w 0x2844613837919d6 0xac028882b16a2 0x25e40af85d9001a 0xac405f869f0176) (w 0x270c243834d0526 0x4820c1c2b50122 0x60a090c7830612 0x277c0908a1105d6)) (q (w 0x24415a89c302be 0x8aa090c00d03b6 0x36740ea8b8d0baa 0x1edc401862710d2) (w 0x20ac1498a7718aa 0x3411f802b00a2 0x22cc1a687410886 0x2d44048873b0242)))) (q (q (q (w 0x4f457d88d482bf 0x62c0ea822b1192 0x1edc04687e71006 0xa4c17c80bb0f32) (w 0xac028882b090e 0x1d04221800d047e 0x2e345a888b3069a 0x26e417c81838d3e)) (q (w 0x1d0453c84b3090e 0x62e5a8834d0e76 0x62c57c896903f1 0xd34090815f087e) (w 0x12240c1412196a2 0x25d44e081f905f2 0xd341498121151a 0xb44048848716a2))) (q (q (w 0x2d441a68d548243 0xb444ba81f914d2 0x12ac254879682bf 0x189c11588691006) (w 0xac4158b51171a 0x1cc6614183847e 0x2a42a6808d027a 0xdcc6758b450376)) (q (w 0x1c4434804316c6 0x1e0c0d982470c4e 0x20ac14982a30bb2 0x1f9c3d7815f0242) (w 0x110c11f80510f32 0x2d44459834d0e82 0x3712038c00d0056 0x1c4b48af9171a)))))) (q (q (q (q (q (w 0x1522002c00500e6 0x2a409e80790302 0x20ac1498b8d0456 0x1edc40187990fce) (w 0x1d0422180510056 0x2d44459823f069a 0xdf409e4007801a 0x2c0dd8339067e)) (q (w 0x21a400281f9000e 0x1f9c40180710c4e 0x20ac14987990f6e 0x3411f802b00a2) (w 0x22cc1a687410886 0x60c52a400596a2 0x444051896916aa 0x10c1b981bb051a))) (q (q (w 0x91c19d8ca905ce 0x142ba815707ce 0xa8c459874102be 0x121c5a8834d0526) (w 0x16090800d1056 0x1e0c0d983731995 0xf9c53b833b05ce 0xca40a7857502ae)) (q (w 0xd3439d82930546 0xb44546882b090e 0x12dc684400b8122 0x189c17e82b110d2) (w 0x121c149837903b6 0x1e6441387cd021a 0x14409080050016 0xd343a08443047e)))) (q (q (q (w 0x340158b511166 0x684003886880e3 0x2444bc82930c4e 0x8fc01580510f3e) (w 0xd343a08443001a 0x33ac0dd8b511166 0xd343a0800b00e2 0x484006882b16a2)) (q (w 0x14b466d4005800a 0x24422340078a66 0x382005c187000a 0x2c7c5d6821f0392) (w 0x36191877f051a 0x1f12015c24d1859 0x19844c74051862a 0x2d5c0d98b8880e3))) (q (q (w 0x1e618080f508a2 0x1c0a046c36b17d5 0x2d5c00b860908aa 0x125c3c1804b072e) (w 0x2a60fe87a28147 0x97a070c58b0bc1 0x125400b40f58016 0x486587874e8223)) (q (w 0xf1438281ad0221 0x19644cf414f8f06 0x1bc4d1898f1762 0x311a037c071130a) (w 0x2ec453a4071986e 0x57e2768b7682af 0x34020c1c509187d 0x1a6434d418b81b6))))) (q (q (q (q (w 0x6ee300800c8343 0x36e55380db0e9d 0x26e04d84710e09 0x7e6022861104f5) (w 0x2902115c9fd13e1 0x8e66368a2f0a2e 0x1d4c13082cd0695 0x11840748afb0506)) (q (w 0x25a211fc06f08da 0x16c42d1802b006a 0x92e3248958848f 0x936185839316a9) (w 0x25d213dc65912b1 0x25d213dc27b0efe 0x19844a542838cb2 0x256429788110563))) (q (q (w 0xac44ac42b584f6 0x2eb40dd82828563 0xad402689590562 0x2b7414141bb84f6) (w 0x110405f894f04f7 0x127c01b803907d6 0x6ec4b0895d09fe 0x252c0a18952806f)) (q (w 0x9ec4a782f505d6 0x1340dd824b12da 0xde01b82e7021a 0x70c12383751301) (w 0x23c4437846d09c2 0x19644ba804512fa 0x13fc24f8039007a 0x25741f581bb12c2)))) (q (q (q (w 0x252c69f89748287 0x50c4b486610cb2 0x1b3a01bc037128e 0x2aac1c188b1171a) (w 0x30944a78139187e 0x10ac5d2894715ba 0x2d4444a88ef081e 0x139c066887b063e)) (q (w 0xe447a803d0b52 0x1dc03a803b00e6 0x25a4282804512fa 0xdc12589750032) (w 0xee03781bb12c2 0x1cc44a7809112ad 0x91c270887b0632 0x1cbc6438965094e))) (q (q (w 0x25a4282803b1302 0x25d4022801912fa 0x6ec4b08039007a 0xde4ac8659006e) (w 0xdc4bc865d12b1 0x4c1648032806f 0x157c2898b188027 0x309443640398942)) (q (w 0x4b201dc03704c2 0x12a01ec1a901f6 0x32f4513404b8eda 0x1d655d87ce80e7) (w 0x2cb203bc65d1479 0xdc3d440918322 0x1bc3d7414380de 0x91e0378aaa8377)))))))) (q (q (q (q (q (q (q (w 0x17a125c06f0f3d 0x1bc3db405f80de 0xa0e037879884f7 0xac601b806f09ed) (w 0xad603780370f75 0xb3601b806f0f7d 0xb4601b806f1545 0x1e3a17ec0370f0d)) (q (w 0xdc3c5434b806e 0xdc037898886eb 0x24e01b80928707 0xf2e01b806f0b6d) (w 0xf4e03780370f25 0x8f21f3c0371985 0x1bc121423d80de 0x56e01b815a8487))) (q (q (w 0x22d21f5c0370cf1 0xeca1fec03700de 0x1bc09143b380de 0x1bc3dc4123806e) (w 0xdc5c94401806e 0xdc5cd440f80de 0x29603780a48857 0xfb2219c06f1ba9)) (q (w 0x7621f6c03700de 0x37b20ecc03700de 0xdc14d443f806e 0xdc140429b80de) (w 0xdc03782b68503 0x1bc01b859c856f 0xdc03785ce8883 0xdc03780a08887)))) (q (q (q (w 0x111e0378c908143 0x8fa037c06f0a1d 0x143400d4037806e 0x295c53289bd01ce) (w 0x185c272423f946a 0x26ac4ed80e70a1a 0x114e171865507f6 0x273c4298bc70a79)) (q (w 0x274c28389c91356 0x11c615a81ba88c3 0x10ca17ec2fd0375 0x23bc2a985511266) (w 0x27ba219c88711c2 0x87a244c9ed094e 0xb3215cc2bb0572 0x374401d42bb8696))) (q (q (w 0xe0443d889311da 0x129c3e98869100e 0xee44a803a896f 0x1e4415983550189) (w 0x204c3e5834b037a 0x98401d82c9059a 0x316074829116fe 0x315426e8c7d0875)) (q (w 0x23b44798b51112e 0x69c01785ab018a 0x141425b84a7014e 0x10fa062c2910ac6) (w 0x2254477874109ba 0x31443d831f16a2 0x26ec48285630a0a 0x31625985351366))))) (q (q (q (q (w 0x28420d3cc9d09e5 0x6f617889df1a3e 0x15541f585650495 0x15ec22042f18aae) (w 0x168c3978a6a887f 0x12de53b8a5d1752 0x13863b683930ec1 0x283227bc0870e79)) (q (w 0x141e54389f505da 0x285a028c1df00a1 0x5ca0efc9e91166 0x7dc0a8450f81a2) (w 0x144e32a8a7082a3 0x14be517865514ad 0xb42289c5131465 0x1654041454990ae))) (q (q (w 0x15361b5816b0e92 0x296a114c2290801 0x1fc267426f84de 0x15ae284814a8aaf) (w 0x7a2213c549084d 0x65a2a4c9331972 0x374c30f457586f2 0x52c28289b28b3b)) (q (w 0x1dd4659456b8ad6 0x16842ad8c168b6f 0x89c11184408b9f 0x89e26a8ae88447) (w 0x175604480850ba1 0x14564708bdf0a29 0x5722f6c72d0049 0x301a0aeca311762)))) (q (q (q (w 0x32922cec6a90b3a 0x333c036415d82ba 0x187e1cb8d0c8c2b 0x26e146809b0c75) (w 0x2b6c37083a70f19 0xe541cb801710ca 0x1cc460b43a7966e 0xac397815c8c4f)) (q (w 0x29642d1c5a90b46 0x1d2c1a445a994e6 0xd24396802a8693 0x4542d18b028693) (w 0x275c2d189d2822b 0x29c42d18a568ccb 0x19e6330848e8cdb 0x1a3605c80c105f9))) (q (q (w 0x452137c26f14e9 0x2f0c3a58c17004e 0x3a08ac26f0c8a 0x19e433246459762) (w 0x64233cc72f0056 0x19e61a486791762 0xb1c33681790299 0x1cec2e683a71762)) (q (w 0x1cc40cb82931106 0x8ac2d08c170ed2 0x151c2a7414d8cf2 0x18440a685ed0626) (w 0x5741a485a9010e 0x1cc40cb8293069a 0x5361158679182e 0xd2408a43139682)))))) (q (q (q (q (q (w 0x2b6c189802b022b 0x19b20a6c14d0632 0x2ec433283a70c96 0xc4e01585a10efe) (w 0xc4c3a580ab182d 0x8aa055c14d0692 0x2f8446d888d1a06 0x1cbc308814d066e)) (q (w 0x65c1a485a904de 0x2ac08a802b0e62 0x45401587691676 0x61c43d40ab8156) (w 0x296c50789f71ba2 0xf0a08ac9c114ea 0x13ac43240998132 0x1d9436a87190ec2))) (q (q (w 0x61e0e48208829b 0x11ec170819b121d 0x82637281e88393 0x2b619181490159) (w 0x1cdc012801b02b9 0xad423241498e6a 0x2ec4670422b88be 0x149c5f8426f8a02)) (q (w 0x12fc1f281d88627 0xc7c58088ef176e 0x2d0c4b841d990f6 0x26da19bc26f0ee6) (w 0x1cac13743498a56 0xf9624589ce874f 0x134519800d0c31 0x2ae43bf875d1572)))) (q (q (q (w 0x117e39a84f6801b 0x13da195c32b05a1 0x15bc4768b510e66 0x2ec44fb4465801a) (w 0x122e4f48659001e 0x13ae39b8645032d 0x2ac19880531a71 0x23844098933091a)) (q (w 0x3594006802b046e 0x65c245846509d6 0x2a9c6b140538e6e 0x2b74399802519e6) (w 0x1cdc0cb846500a6 0x2f4c27b40538056 0x2bdc3754237804a 0x23bc476887316a2))) (q (q (w 0x283c439843288cb 0x12842b786eb126a 0x1cd42ba44338b4a 0x239444b8bcd1402) (w 0x11943a9843315ee 0x15bc1518add046e 0x1e72219c02b0b4a 0x288430984fb07fe)) (q (w 0x273c3f483250e3e 0x1a6414885f71092 0x28044f482cd0cb6 0x154c5e686c10302) (w 0x21cc42088970dd6 0x128447088db11ca 0x1d4c2b784330c6a 0x12cc23282610e9e))))) (q (q (q (q (w 0xff2245c02b0b4a 0x1bac507886f189a 0x8dc335848b15ee 0x1694250856f08ca) (w 0x1a1a245c6350056 0x7fc02e8207039a 0x2ec4368862d0dfa 0x1dfc39e84f70d12)) (q (w 0x7fe39a8668839b 0x302c500448d9762 0x201c5c2829a89d7 0xff42338677059a) (w 0x24cc12d875304c2 0x123404384eb189a 0x21cc57d88410aa2 0x1b9c0e688e111b6))) (q (q (w 0x15bc31a84330916 0x14c0ae85a50942 0x348a0e6c00d0056 0x1d3c2b787351816) (w 0x342d28933032e 0x238422f44338056 0x24cc0cb843310e6 0x3401585a50ade)) (q (w 0x326414883568867 0x9ec3078835100e 0x9046058919146a 0x15442a9843702aa) (w 0x2d4442f873d0e82 0x10cc47788ed10e6 0xac2d284a10ade 0x5740e68adf001a)))) (q (q (q (w 0x54c09d405380a6 0x2f344f4409f813e 0x131c17285a50f82 0x202c47b813b82ba) (w 0x225c47088730056 0xa945e6415391ca 0x86c047820b1ab6 0xac472889702a6)) (q (w 0x23c105834e82a7 0x736029873b0436 0x225443986210be5 0x62415a420b979a) (w 0x224c12188bb04c2 0x21bc580887315f6 0x24d453f8331098e 0x1694250856f0416))) (q (q (w 0x3401588f702ba 0x1afc32987c08313 0x28d451c89e91366 0x23dc0ae85a50312) (w 0x9040e6832f1016 0x15bc0a9873d0e82 0x14c006802b0966 0x13dc39a8aac82a7)) (q (w 0x19a20c4c00d0ade 0x2f6c2f941cd86b2 0x131c25085a5039a 0x3401588f702ba) (w 0x2384439815300a6 0x7360c488db15f6 0x26ca09dc13b0055 0x4ea105c9e9017e))))))) (q (q (q (w 0x225c0e6821b08ae 0x62447088e510e6 0x14c006856f02a6 0x12cc18e87948277) (w 0x14c006802b0ade 0x5743998087004a 0x202c006802b0b4a 0x54e029821b0276)) (q (w 0xac2b78733046d 0x2ebc1b14189801a 0x54c0c4815d08ca 0xac259880b0436) (w 0x4ee029813b001a 0x5742d286511ab5 0xac2b7813b11ee 0x22fc583413b801a))) (w 0x54e58d856f1ab6 0xc4cafb0ead 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1261056277933662213),(1,819721658540924933),(2,1878070871990951989),(3,9150598489783376216147),(4,1008898684031033397),(5,229256563482677),(6,16711942240),(7,1144037462735388731),(8,7969961830872748826777),(9,945889557857490451490035671095),(10,12618036870511374032969),(11,13825851550),(12,136905372737749),(13,4685968440714922221590),(14,981874339568910491),(15,981891931754954907),(17,72846599242925462586622112),(18,136905305702511),(19,1121524965579645097),(21,17047691390),(23,12618009845614873600022),(24,12544200348022356516884),(25,1720444882751512638),(26,17114800353),(27,68623971448025848174742170976536215556),(28,4464548965035050205204),(29,69792217973651230754993104748863012888),(30,7969961814928152273044),(31,1376393),(32,8892371093252782366871),(33,810740300024061992),(34,16980582641),(37,1148550408480088224),(38,1245321),(39,126457663250626),(40,102816485286051),(41,9372067508909184622677),(42,995414279200456852),(43,9445818436615727816864),(44,12080971828),(45,136903627808951),(46,15034097867),(47,1842014031989407748),(48,1486240109874995269),(49,16711950549),(50,4464553466435654311989),(54,13691617436),(55,614054530138126393590352691218),(56,103371939267631219202523223),(57,1116994974384062515),(58,1013428127953944724),(59,16912449657),(60,77380661380305076589338792),(62,16711852185),(63,959373385405841557),(64,1067480119575486633),(65,117111680049321),(67,15704498285),(69,255044061207253066430827388981),(70,139100503318692),(71,136905305038960),(72,136905305702619),(73,4259959620605676836568078430263474176424902660),(74,1117015867252736089),(75,8264970106869923430552),(76,633897842673883086158357135520),(77,9445818464106874405033),(78,9335137973273452019881),(79,1270046982769172501),(80,126035128790719469157810180),(81,631422266118133897714948505760),(82,1967626490578870466964298097958916),(83,12617996333166656823363),(84,1148550411634270377),(85,1121519466879885407),(86,77682671429220762410827912),(87,106663500800151),(88,873787398487720084),(91,131955623100457),(93,93091900048575593386844185),(94,309521583074398219282258567193),(97,102816485318825),(98,2776747706277453595370433345656355388461064216),(99,873797844385079445),(100,959373384130699413),(101,873797844385112213),(102,38386973837479376612474902),(106,136903627808937),(107,616563660768709048950863593624),(108,123708883976353),(109,115460680878412492402704443),(111,242662847204281874212022796308),(112,8892344072205713907872),(113,93696436745360302324047897),(114,123159329734855),(118,616550359226831837539376447508),(119,10256777031044749778962),(120,614082639471456575363719020568),(121,873787398823288983),(122,35893516918732064875555494580699177010),(123,8892371097102214422681),(127,968380583385489559),(128,1085494517078212766),(129,968378385838825631),(130,819744752983539863),(131,75264155630643657657573528),(132,1711436585461260333),(133,117659959255191),(136,1085491219281592478),(137,115463853326510728799469599),(138,347127895643020424776383836462086340960315),(139,37782326334113491792052260),(140,77380144799403523146383513),(141,131956429095008),(143,2576091351350490100261172856143880),(144,4686017990756586422328),(145,1751970081485447198),(149,77380661380305076589338793),(156,208915598319661),(157,76775977105064730251206741),(159,7932973739093930516628),(161,7707630123940640769769795095871492),(163,986394983572717723),(164,75264487550409001923174422),(165,846820506821127390865136476242),(166,9408961006405741633726),(167,72846562295374875903525038),(168,127007955689635),(169,594280739987379839962857562197),(171,1121519463859880032),(172,12544200351321898524740),(173,3925101312243646365344432609309211210545348612),(174,16711893082),(175,9408879927867479539865),(176,123156108107928),(177,9187487471583462662237),(178,17114644579),(180,77380550681814691420242096),(181,1139541013356257449),(182,112162870960277),(184,9298244510966770606236),(187,102816619602077),(188,819747501359177781),(190,115465402853035462873514015),(191,4612172439626495467540),(193,240188780588173468155540455449),(194,14020088508102268952667),(195,1035923583082487973),(196,1860056472475123774),(197,846818694613259853994939433014),(200,1121528264315855017),(203,16711630906),(208,38388006967742993999142937),(209,75263565330341245337649304),(210,77380144794887279068176536),(211,8191327264457073377433),(218,1906764406487333368679663697018905),(220,11363464596172608692259),(221,1747438439814627332),(222,1116992775226982457),(224,8892344056810604724377),(225,12618144956902162472982),(226,8043744303014377939028),(227,127243058301481241373081635),(228,8228144178216016732310),(229,11476992165),(231,4685882870672667492414),(233,12544177830023884349465),(235,6288116494234483464275679225823288),(236,6957180959235652813733030173253714),(239,14020363264514386133064),(241,94569275629730),(242,1724947384008138837),(244,11437553315291949621270),(246,1693419986049638456),(250,11363577187812560371741),(252,139104395133027),(255,9372067514959317598376),(256,132506654728355),(258,8523323608043005337753),(259,819750800968704162),(260,38386973832960382882734102),(261,810731501515243541),(264,5192893617571343265810665408528472),(265,113262516986030),(266,7527086826525925015688),(270,7010577996310549627037),(273,264946674236744958718098243588),(275,1139540463198109900),(276,2170443155649904483204641665015812),(277,945824577541238800366258470942),(279,1085496718316380336),(283,75264487762078186892673116),(284,117661972242521),(285,132506654728361),(286,117279824591127131544051716),(287,569518312424335004261038211127),(290,1711436584387567645),(291,1769956437951479812),(292,69823436044571857820835991),(293,1783467236833591300),(294,140202162446489),(295,15200387365153664311332),(297,71333560148283137287602345),(298,117658147291287),(299,12544348970109601751060),(300,255042247597135686307265552409),(301,4686036005156035502171),(302,11437233557518980341782),(303,1030031402612367521627907743794),(304,210015244501039),(305,123159665344601),(306,1139543211976859801),(307,264947581521536108629080858649),(308,9445818463005819003055),(309,959367338091905177),(310,15503581355),(311,16913473660),(312,860287595661549730),(313,242663753972343489486328840217),(315,846815672224806747541147992122),(316,120410751189076),(318,1878059875398467634),(319,12282224793),(320,56660919495866032511736614891655979032),(321,1805985234970443780),(327,123159329751244),(333,36267367550848847772746870389987736727366463242244),(334,9408924975959052574910),(336,1139534415280119956),(338,8855473106454813073503),(339,841825826218405933860268695589),(344,224855362748446),(346,213860246470686),(347,2877975834164675854366),(348,6973684508163130433672),(349,23576488659887275137712132),(353,131405465510039),(354,7527100343922078220436),(358,217708537167902),(359,136903493329049),(360,215509513912350),(364,11437553315291882373142),(365,6752323574330410852500),(369,1035947772337643603),(376,57491078444189398967406892503074553860),(381,810731503931039785),(382,22972025741072761161400324),(385,75263934305763912939151520),(387,762600988545306953025147281458),(391,1040449723704877209),(392,136904298914005),(393,136905372655829),(397,846776247090618516),(399,3449175),(403,1035945573314601046),(405,155586130198558),(406,115465402853035462873514063),(407,123159530635353),(408,136905304703000),(409,12617996333166656921622),(410,77380587593328784301293728),(411,16711950460),(420,9187491977930727931928),(421,1787965338231652356),(424,76472528052456168988524696),(430,13691756731),(434,819754098428944425),(436,72846082662024456281907353),(438,8265123246297402040404),(442,1769950939722170372),(449,421968579764885573702909716409178833223698),(450,9445746397716005167257),(454,1085497268072358046),(461,9408961000904961990831),(463,136904298897591),(464,9335137999664952508591),(466,9445746397716005126303),(467,16711639164),(469,77380144857960216255914175),(470,873787398487719957),(472,1387139475112747028),(473,32946032764349315459284996),(474,9445818463005818986657),(475,77077913339983071884419224),(478,1860056470931300383),(485,34897276695314462112668396389839795125444950556676),(487,99135496268606495168954376),(488,38388006895682099278700597),(489,314460346836157933512206548996),(490,11363460092572981239833),(491,128451984265228652957433923),(497,128654940856372),(498,102764893457846124367224872),(499,1751946989861617668),(501,1787979085415464964),(502,25692219515670119061798916),(504,13691822274),(505,15906537669),(507,4612172441275964235802),(510,68623971425746554798507030023783464990),(511,12027736546106405347394),(512,225328059175747842285173432324),(513,74961665957369359715467414),(516,117661570228418),(517,15200531496286605164564),(519,56494056020445599944195915579765571588),(524,136904298897561),(530,127006143865001),(531,32039412254177979615526942),(533,1751948089373245444),(535,1139515721233211549),(538,12282355881),(540,7140250009032021575736528674111565),(541,479133691420904558971048070542082453995524),(543,3858174576317636185872762697997317640739340292),(544,264946674236686412472698241028),(545,8518926508086707586727685281718276),(546,128452353245149422426865732),(547,22971214034791723016847364),(551,9371765728147974070329),(552,9445881516150320717977),(553,38884584370710266787757595665329741874),(557,8302007703607811686548),(558,136904298913975),(559,208919759659100),(560,42207410961357419703664323173147926568),(564,139103322218685),(566,3383639),(567,12581102847218529484874),(568,23576857594774246886965252),(570,1153054011597381808),(571,1085491218006483097),(572,1085498367919349929),(574,115463853326546462927396895),(576,1139515721300426910),(578,129208119845033),(579,3416373),(580,981902378591215668),(583,1008923972798767176),(584,130857387614403),(588,126457663250629),(589,1720444884026613847),(590,8523409194030192042191),(600,9445818464107209818285),(602,15906414786),(603,1117015867252473951),(604,1711436583984865309),(605,314473343563608158605127647287),(618,16980213949),(620,139104396091548),(621,8437715154446058632630768436035609),(622,14020088499305101828141),(623,1040444775902650537),(624,1148550412104351927),(626,29621929599373639917387798),(630,140202699579566),(631,13825990839),(635,208922913775708),(640,16912810108),(641,5192893617573557352551447853973672),(643,9150639002940380889145),(645,136353804386393),(647,66498779238544706291056793),(649,126458870366249),(650,15496413576718589853749),(652,1013431976378753177),(656,64079857656638373778096279),(657,136353670168665),(663,126458199195689),(667,767592644508883362198726303769),(670,103366958029716177233043481),(676,7748648066682860368017192259092535),(678,9445872503452903841961),(683,8117540287062723698850),(684,810733705035440277),(693,846820506821127392514806571090),(700,959370087005331609),(701,104575662488404121520398365),(702,132507057873052),(712,1927594522087743541),(715,139103053717676),(718,75264118764194702336376984),(721,136895707996247),(723,103366736637257697078992921),(725,103366736641765695558180895),(727,136905372385334),(730,139103322218668),(731,139104932765849),(738,1531277205727518793),(739,1148550411634614431),(742,16712081462),(743,76775054677783553795899487),(744,1008928926440472734),(746,123160269340847),(750,12765570287955625025562),(751,72846082662030505810575548),(752,8892344074404938490016),(754,8117540287062857719961),(755,71939609662749816162336918),(762,136904298979537),(765,123159530381401),(766,74961665948361610772381877),(768,1121528813467369641),(770,71939609595178229095932055),(778,8117540287063394713753),(781,116559507521609),(782,871548175663875456522982719561),(783,9445881480412635848857),(787,1008926177661247583),(788,8892159405376585121955),(789,77380144799410672119767247),(790,132506923622566),(791,51512250320768887432064321741725777961),(799,123160135082190),(803,1884281),(807,1040450275608412313),(817,1139543212715278505),(819,954855487563268169),(820,9372067508909453508776),(825,1720444883556851791),(826,136904298897589),(832,7343049350197241128486661276581930),(834,16980582581),(838,210472778704296257388619669508),(839,103366625974812051579002905),(842,1711436585058869325),(846,15906611389),(849,8892393620048757645527),(853,1144037457030504520),(854,3383607),(856,1139543212849496237),(857,5050914270236012560800576193822782),(858,230905965559902),(859,1157562008868749408),(865,38387195238940658578825278),(866,136901748514966),(870,990910679573176515),(879,7896044233144138154007),(881,136353669906501),(887,136903627808952),(888,1711436585058967637),(891,31133418937804901367488562),(892,72846525401904322818277536),(903,237501088940082),(905,100065961246871),(930,1008926725135204411),(941,1153054011731837097),(945,3137917),(952,1040454674191925406),(955,9335137998564702724284),(964,102816686727334),(966,9445818450910587142320),(970,4686036005156035461182),(973,8892186430823445373088),(976,14093884482798926389303),(978,3547445),(979,132506654916766),(981,103366375415956),(982,4685882870672667426838),(984,102762273731957281459183645),(990,14228070484),(992,12544222869319833788441),(993,29621708125842119395303462),(995,138554371817629),(999,1013430876867567764),(1002,125731495252644226545369113),(1004,242662544862056434120058617881),(1005,3449113),(1006,240188780772717486579110027289),(1007,3547417),(1008,3186971),(1012,4612172461069388365874),(1014,123710025162926),(1017,233103042428978),(1018,106390158035979637269012512),(1020,132506655056079),(1021,16108011688),(1022,16711950519),(1024,131404995747998),(1026,227055728476210),(1027,231453774987314),(1028,235302065684530),(1029,136904701305001),(1030,210022761488511),(1033,3449141),(1036,16711950551),(1037,136904298913973),(1039,3449143),(1041,3547447),(1044,12544348973408136634373),(1045,3416379),(1048,3547451),(1049,103367843513966311968006217),(1051,6789212563826609037448),(1052,1085468676608802980),(1053,1040432680737775752),(1054,94569275646117),(1055,1711436585126076501),(1056,3383643),(1057,3514711),(1058,3514715),(1059,3187015),(1062,878300893853974677),(1064,3449161),(1065,11437373172956055117849),(1066,136901613387830),(1071,3416411),(1072,9445746379021354344601),(1073,188572821504050),(1074,140203907670214),(1076,229254751731762),(1080,11437233557519181594646),(1081,3449173),(1084,1040455223477985475),(1086,115463853326510728799469615),(1087,136903493230745),(1089,140204444393625),(1090,4464553466985208807474),(1093,106389641527147773230243913),(1095,17114800344),(1099,3514721),(1100,15503056935),(1102,3416421),(1103,3449189),(1104,3481957),(1107,3449191),(1109,1139547060199948383),(1110,3416427),(1113,1711436585125765173),(1116,14094393464882962882654),(1120,9298167939327274491990),(1121,126455112409128),(1122,11363757331797856657449),(1123,878304192523108507),(1126,968374537346662553),(1127,9150639029325103300719),(1128,8781690615065019236521),(1131,136354475475033),(1134,4612231013361833705528),(1139,106390158162085375443140688),(1140,1117025214779031651),(1141,1013431976378704022),(1144,12544348973408069525572),(1147,16711991515),(1148,103366442524693),(1149,8892344075504718577821),(1151,1884328),(1152,11437553315291949621286),(1153,762626076966171254961583095862),(1155,140200014946470),(1159,113262516822174),(1167,131956831207497),(1168,131956831748208),(1177,1720444882952609847),(1182,102266796671027),(1184,98967321632820),(1190,8634085152667758051421),(1197,38387453497865138430525490),(1199,314470019054511214022663528498),(1203,1153058408905498777),(1205,4612172457220829257748),(1208,16980582568),(1211,103366625961301252495564825),(1213,7140037126569159262533128957919316),(1215,140203907596463),(1219,9371954898027645567028),(1224,2576098778990725929651257982918681),(1232,1873567271356948535),(1234,12080586804),(1235,11363577185613537116185),(1279,114854815871939288167710774),(1296,136903627448473),(1335,8892344075504383033497),(1340,1135030266031145053),(1356,1085498367919530153),(1357,123159664599129),(1359,972895730301067417),(1360,1715930838233284644),(1363,1720444884026351671),(1364,819754098429468729),(1367,314474552489414261887409307668),(1368,131956832206944),(1369,1711436585126027349),(1370,963877533245440151),(1371,93694961032856553415655449),(1373,123709890928812),(1374,1630363545428901930),(1375,14362288214),(1376,3383659),(1378,1630371791967707210),(1379,14093884491596093415511),(1383,16643981415),(1384,11363757331797856657444),(1385,136905372737752),(1389,16712081592),(1390,16712081589),(1392,37782916801080430097506354),(1394,136905372663991),(1395,1387139475112869893),(1397,122609372487854),(1398,3383611),(1399,819750800968704165),(1401,17114800311),(1402,16980582583),(1405,3383679),(1407,136903694655657),(1408,3416405),(1412,3514709),(1414,13691756725),(1416,102816619372694),(1417,1013427025690697876),(1419,117661771555010),(1422,1085468676608802952),(1425,1878069771338784859),(1426,9445818460257039810735),(1430,1966248),(1433,8523364145386782736542),(1434,104465887043734),(1435,1148550411634589886),(1436,17114800312),(1437,17181909173),(1438,7010586999661312336025),(1439,140754200223957),(1440,17114800309),(1441,17181909161),(1443,8523224525002375504008),(1445,17114800297),(1446,1153058408234655928),(1447,1040432131049070728),(1448,3416445),(1449,15503646889),(1453,8892371083904719020190),(1454,140754199961781),(1455,8892344056810403340448),(1457,9445818437714434064537),(1458,9445872480910902206624),(1461,16711950517),(1462,1376377),(1464,227064117452862),(1465,3449209),(1466,1693419986250801177),(1468,139104395952301),(1469,242664660703714292890232872985),(1470,3514649),(1471,1720444883154165822),(1472,16711876777),(1473,990910129817165977),(1476,9445818434416838828192),(1477,1135019818724311220),(1479,130857387352233),(1480,102816686727318),(1483,3121493),(1484,140200014946454),(1486,131956831617048),(1488,9445579743086698168480),(1490,1720444884026662999),(1496,16712081577),(1497,1720444884228071518),(1499,12544200349672563974212),(1500,132506923622598),(1501,1139540463198109877),(1506,15705358435),(1509,106389641527148872808980553),(1510,106389641527148872808964169),(1511,93090424309049696622772249),(1514,633901773564598941694027227327),(1520,1711436585461702748),(1521,117110606307481),(1523,130857387237539),(1524,7010609521507941212313),(1525,103366375415972),(1528,16712081624),(1529,140204444418232),(1534,15033761888),(1535,136354475982937),(1536,29622150964808873643917362),(1538,1008898683091869792),(1540,102266795630643),(1541,12544222869869992517705),(1543,126458065649748),(1544,126458064961609),(1545,138554573144173),(1547,1144037465285902431),(1548,122610110750914),(1549,1053958869158281305),(1554,15495828025202067570717),(1555,11585127268431583174682),(1556,9371806279240076607639),(1557,119861130461267),(1559,131955623256148),(1562,1711436585126076507),(1563,15973802055),(1565,4686036006805235810396),(1568,1153054011731583152),(1569,824258248886730900),(1574,1720444883153903647),(1575,128655343509562),(1578,1711436584387518493),(1579,77380144799411771899748512),(1581,14228463700),(1582,209465085984824),(1583,9371765743541136859193),(1585,9445579743636118282393),(1586,614091105568215151004958228688),(1588,1261091464453488645),(1593,136355146301539),(1595,77380624522845176433377339),(1596,1144028117624897718),(1600,16980582569),(1602,990910129817288857),(1605,1080981565226008649),(1606,999917878961954969),(1609,114857103286218826661691484),(1612,4685914399168258334775),(1613,140754200305817),(1616,9445818463006825767088),(1621,114856217842503288603115616),(1622,139104932782293),(1623,986394981894971547),(1625,140754200207513),(1627,7158165462447820128407),(1634,117110539198617),(1638,8265105217605241397306),(1642,100066833342518),(1644,8302034753247350751421),(1646,138554169589859),(1651,1080987070098997329),(1652,1008922873152905288),(1654,7822239241349198676025),(1655,819754096348692537),(1659,208915598680141),(1660,8892344065607100440745),(1661,954852741670437013),(1662,633893310419657244998746112175),(1665,1860040527677186101),(1666,8892344056810403340445),(1670,9445588746436856766617),(1676,7969853728537095381128),(1681,1144042963648503880),(1683,954846689859657801),(1687,29622077177831479294066738),(1689,1153054010590732464),(1699,9445818463006892851376),(1702,139100503318676),(1703,16712081591),(1704,187475122028636),(1709,16108011592),(1713,12214738998),(1717,8892159402078050238600),(1718,114857251076368393546211388),(1721,98962959138857),(1722,123152215310377),(1725,130304208838818),(1726,4686036004055584063548),(1733,127007418998942),(1735,15503974607),(1737,968378385771700377),(1740,130857387606219),(1742,1135043461243666541),(1743,72846562344933164710461616),(1744,100067638714425),(1745,15704465514),(1748,8892159405376853581960),(1749,114857251058329798398672955),(1751,12483239994),(1752,41209151092727378693378533700319797303),(1753,32342234058941789287006258),(1754,2031856),(1761,8744319707418108330040),(1764,614074481177551579073395228692),(1768,12618009845614806229017),(1771,1153054011261845679),(1772,12215189558),(1773,102767992236132579771301908),(1778,9187451444438664585364),(1779,1067474072463122637),(1781,115461787683056913834795062),(1783,38387859308217061452742711),(1785,5192910944804581875748044407046296),(1786,132507192058014),(1788,1085496718316200105),(1789,17046683769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2474191 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cb20e6c83b002d 0x57210dc05316a6 0x2ac10d88f702a6 0xada09dc00d0276) (w 0x15442a9818108ce 0x21043a9874f04c2 0x353c029415395f6 0x4ee57980538276)) (q (w 0x2ce210dcd8f0409 0x362a120c053064a 0x179a121c089010a 0x1d7c4328b33020a) (w 0x1b540a68397072a 0x14c09d8241165a 0x14a0a6c0531696 0x14ec38c427b9682))) (q (q (w 0x1da40a682410966 0x1bdc4f4414d80a6 0x15bc4f98731127a 0x1cbc0ae84a1001a) (w 0x9060a6813b00a6 0x342b788070a29 0x14c397815d0942 0x343988c08801b)) (q (w 0x53409d805302ca 0x8da006c27b0482 0x177c18140538e6a 0x1e341d583af0776) (w 0x1e0460c8409162e 0x17e42ad413b8a56 0x2146eb88c70bea 0x4ec01083db040e)))) (q (q (q (w 0x18ec31e85030f8e 0x2b4c29587330e36 0x2a9c48140218f02 0x238446d881315f6) (w 0xde424f87d8810b 0x27fc1f189ad13da 0x4ee043893d1166 0x4ec04286bb0041)) (q (w 0x65c29582e70e66 0x23dc39b8ad30e36 0xac30087810e76 0x140a010c00d006a) (w 0x23fc56986d10a56 0x1e0427b8ab30d12 0x1804010815d0ace 0xa4402c4085801a))) (q (q (w 0x4ee25088071bb2 0x2b4c4d385b10691 0xf9408981db07fa 0x1b9c3088dd90c1e) (w 0x2bec25080350056 0x207c09d80590e16 0x238446d88731026 0x159c0068601010a)) (q (w 0x2722010c02102ba 0x1804010836502f2 0x1e045a18b2d001a 0x343c08c9b001a) (w 0x843fe800c8043 0x2c2431284c28043 0xacc4078817100a 0x12542df8a6e80b3))))) (q (q (q (q (w 0x3e40974085802e 0x2dac01040f98356 0x1bec1e1400d801a 0x2de430a4021877e) (w 0x6cc2c6853301c2 0x53614688608277 0x5f20b2c6b10b69 0x234c44b88c915f6)) (q (w 0x5f61908c6282f3 0x1e20d5c29104b9 0x243c10a40798256 0x2c3402b818f0362) (w 0x125424b878319f2 0x81e12a83448257 0x1d04049843d0765 0x23bc61285e30e7a))) (q (q (w 0x283a049c89511c2 0x7fa10acd631762 0x33520ffc0190e5a 0x8562d78a0f042a) (w 0x90610a865d1421 0x37d212ac65d1401 0xf0402b875b031e 0x8bc041427b851a)) (q (w 0x5e401d42b3851a 0x1b4438042e596e6 0xd1413682308607 0x9b632e8a308463) (w 0x29aa18ec28d0381 0x2f8a0aec15d04da 0x6cc29980e1161a 0xd26366855684db)))) (q (q (q (w 0xd3e14683150781 0x1362109c3890425 0x1e0c0b2874911f6 0xd66148887c86af) (w 0xd8e3c18c57044d 0x9d40cd847f002d 0x164c0d883c50c12 0x1e0c35784d909aa)) (q (w 0x8121b2c6f30dea 0xc0416e42058616 0x6960d284ec85bb 0x17a21cac123154d) (w 0x50c3a74397888e 0x232c4648b5115f6 0x108c20f82fc8757 0xebe0158a9485fb))) (q (q (w 0x316a1d9c197144d 0xeee395826f001a 0xb1c0a988db09ed 0x714615815d14f2) (w 0x54e137800d0056 0x1b120e2c77d16b9 0x5ec15b43db81ba 0x6c3d686c90d8e)) (q (w 0x12417a83db023e 0x259c51689b51a4e 0x274416383290efa 0x1cac13783bb001a) (w 0x274405b873702ba 0x340a98a411492 0xeec395826f0056 0x2da08fc3290e6e)))))) (q (q (q (q (q (w 0x274408f89eb038a 0x1cac0a9826f001a 0x2de19487370776 0xdb461d8d4f1495) (w 0x292439b845d14f2 0x9bc05b802b001a 0xe7c39a87310e56 0xc3456d8b2c816f)) (q (w 0xaa0a9c425023f 0xa94558856300a6 0x54c05b815d0056 0x1cc41d382c70b9a) (w 0x149c6f240538e6e 0x54e12d8ab0816f 0x5ee253886309c5 0x14c407380c51359))) (q (q (w 0x71622a8de6818b 0x23b200dc0c50035 0x316c30d42a59646 0x341d342b7945a) (w 0xf640d142b7856e 0x149c05b84d107e2 0x57400d88c0816f 0x21fc10a802709ee)) (q (w 0x23b45a8871f09f6 0x2ac5d880250e9e 0x1cd4640826f00c6 0x1bbc0298b4b0056) (w 0x8520d1c2b70646 0x6e27d80530036 0x296452d88c117c1 0x23b45a8815d0036)))) (q (q (q (w 0x9bc05580250e9e 0x39c0a4401b8e6a 0x23b45918a551376 0x21fc02982150e9e) (w 0x2b74012808709f6 0x2bfc29885270156 0x9c0ae872b04de 0x52639a82b70346)) (q (w 0x1c440a48731075d 0x2ac3478a548293 0x26ac6e889d28347 0xf6e39b815c86db) (w 0x574043825b0235 0xac56d80250e6e 0x52439a87310632 0xadc33a872b04de))) (q (q (w 0xf9603182b68237 0x5ea204c1491659 0x189c27d88c1018a 0x1dfc5f8802b167e) (w 0x253430882b70e62 0x14c10a82910e6a 0x9bc08d856313e2 0x15141f28409008a)) (q (w 0xada062c2b700fa 0x1984115411b80fa 0xa2c37e86b90862 0xdb447382110906) (w 0x1dfc5f88b3f09f6 0x96c62682610d76 0xadc02982150b4a 0x238418f86e70292))))) (q (q (q (q (w 0x239444b88db15f6 0x11413780c50e7a 0x2ff408d87350812 0x1cc401583e50292) (w 0x21c1d340c587b6 0x2912062c735018a 0xaa08dca4b030a 0xc8c5f9814982a6)) (q (w 0x149c012819102ba 0x3141888735010e 0x2ec41dd8cad04de 0x21c062814882a7) (w 0x52639a802504de 0x1fea0c2c769167d 0xc4c108c153018a 0x3140a98c0e8457))) (q (q (w 0x844022826f001a 0x21ec00a41538456 0x84639283ae802b 0x290a093c127012d) (w 0x1cd439b8a490236 0x6440ae411b801a 0x1cc439a8b2d0292 0x25044f941498e56)) (q (w 0x5240628bb115ba 0x19d462d8c0e8293 0x8ae19b800d018a 0x8ac15bc06313d5) (w 0x5260a48337001a 0x1cc401581910035 0x2e0429a872b1762 0x52415181530e6a)))) (q (q (q (w 0x8da00dc3bb07ca 0x54c398802b0156 0xf94395826f0e6a 0xb5c0f5834a8323) (w 0x2e7457380e70496 0x1f417484ab0952 0xa445e288c3100e 0x204c00d8053042a)) (q (w 0x42408d88ef103e 0x22e44768b510292 0xf94398802b0156 0x9bc39a8153018a) (w 0x31540c885730e56 0x22e44768b510292 0x54c062802b0156 0x1cac13787310e6a))) (q (q (w 0x6c490410987ca 0x3014538411b818a 0x31408d83270212 0x4260a983e50036) (w 0x3145388d7513ad 0x2e9208dc01b07ca 0xb8c397802b1a46 0x28dc40f827d11de)) (q (w 0x60c32a82d709b6 0x31439a850901ce 0x9bc055801b0522 0x46c0a983e50e56) (w 0x8540f7814905d2 0x19544d9418380a6 0x4243bf8cb30306 0x60c32a8a2c8307))))))) (q (q (q (q (q (q (w 0x60e395826f001a 0x60404f84210655 0x154408e88530356 0x217c3ef88230aa6) (w 0x158c6e8887b1102 0x27e073815d05c6 0x60647784431749 0x38c0d581eb0575)) (q (w 0x207c174829110e2 0x25dc05380b507f2 0x6043ed831f023a 0x39c04f872f0056) (w 0x28d44de85050092 0x29f44968a471966 0x85419482e90306 0x52406280530e6a))) (q (q (w 0x9bc055800d0036 0x1dfc0a983e50e56 0x602024c11b0212 0x14f4397802b063e) (w 0x32cc4e789ab08a6 0x27644ed89d11212 0xa4406287350092 0x3400d8053042a)) (q (w 0x1cac13780ab0292 0x4243bf815307ca 0x14bc4e940498236 0x3140a9801b0092) (w 0x1260c2852e8037 0x28bc4e98bb11915 0x572024c1850092 0x4dc19e40538e66)))) (q (q (q (w 0x2d6392826e813f 0x572062c01b0cd1 0x42625080e38e52 0x46e33e82230cf5) (w 0x47617885610aa9 0x5720a4c5091365 0x147c51741538e5e 0x646394826e8307)) (q (w 0x26da0a4c5050291 0x2d20c1c1490306 0x12452b41eb801a 0x1cbc104802a8093) (w 0x2d2c3d0802a83df 0x65c017831f11de 0x1ec09e42098036 0x6fc1ff834100f7))) (q (q (w 0x1f84423842b03e6 0x12ac254823d048a 0x2d4441582d909c6 0x23bc476881f063e) (w 0x9bc1bc8753019a 0x57439787290056 0x28e448c80e70412 0x168c5d881491366)) (q (w 0x4f600d81970532 0x6fe00d81ef032d 0x154459186970881 0x28dc4b8826f0ac6) (w 0x2adc12e83770e5a 0xebc42f88230af6 0xbc4c8887b1102 0xbbc0df815d094e))))) (q (q (q (q (w 0x5244d9891901ce 0xa642d18711139e 0x85409e801b032e 0x2ec46ad407d80fa) (w 0x47c03e413d91fe 0x54402680ac823f 0xc3426b887f0e36 0x1f603e813d023e)) (q (w 0xde4173800b0fa9 0x1c744d9893d13d2 0x19d4298802b042a 0xcdc1cf87810832) (w 0x65c03e8a33006a 0xbac07a407d8036 0x24f44f489b306f2 0xe7c40d8419042a))) (q (q (w 0x149c00d8197066e 0x2207ac07d145e 0x1f45178b4d0646 0x6c0cb89e901ea) (w 0xb9c2a488548013 0x23b440e807d145e 0x243ba826f0016 0x1bbc00d819713d2)) (q (w 0x1bba004c07d145e 0x28bc01580090632 0x28bc293888f00fa 0x7ac516400980fa) (w 0x1a14137407d8012 0x28b408fc00d01eb 0x3204007413d8012 0x3419b826f00fa)))) (q (q (q (w 0x65c09e8009145a 0x9644fb40098036 0x224c5e68a7f0662 0x6c0cb8c0b1602) (w 0x3413780450942 0x169400485110abe 0x9bc392815d0056 0x1934538407d801a)) (q (w 0xcdc022807d14ea 0x1f6004800d04de 0xde4175832303ad 0x14c44db82150e3a) (w 0xac5208cb3073e 0xcdc005881d006a 0x118209ec01b032e 0xb9c19183790c5e))) (q (q (w 0x32cc1cf871d042a 0x20cc27d881d0526 0x21ec0ae807d027a 0x6c0cb83370016) (w 0x52600480350056 0x4bc01f8601185d 0x52469381b3064a 0x20cc27d84e901ba)) (q (w 0x2c43d800907f6 0x129c00d8197066e 0xac03e813d0b62 0x52a097c15d006a) (w 0x32cc1cf89bd0a1a 0x129c2d8812f148e 0x65c005887b027a 0x1f40ae80090036)))))) (q (q (q (q (q (w 0xd601a802b066e 0xac00588ed158d 0x27c45388a5514ea 0x1e043bf876904de) (w 0x4be00d81970eea 0x144c326815713ad 0xada09eca710012 0x574097813d006a)) (q (w 0x132405b403580fa 0x2de29380d70b3a 0x2ac206bc6b71965 0x149c06b80b715ca) (w 0x1f401a8819148a 0xf445c08986806b 0x85405b85b704de 0x149c0ae801b032e))) (q (q (w 0xd42ec81850056 0x224c445405b80b6 0x27cc52b8a7f0016 0x158c004801b032e) (w 0x5205bc15d006a 0x65c4fb8a5b0016 0x2dc32680090036 0x5601a815d0012)) (q (w 0x9bc00a877f18ed 0xd42ec801b032e 0x5657a805b0e96 0x1acc012864d047d) (w 0x2402287270b6e 0xde402d80350bb2 0x6c0cb8015042a 0x27cc24486c2816f)))) (q (q (q (w 0x2dc13783d113da 0x65c00a821506f2 0xd40ae80090036 0x2ec44e4401580b6) (w 0x36ac4458d73022a 0xc7c5a8800b112a 0x65c253856b10f6 0xebc44180090036)) (q (w 0x17640558711002a 0x57401a826f0ac6 0xebc02d804900b6 0xebc5798711002a) (w 0xebc3928711002a 0x2200ac711002a 0x23dc03e80151822 0x141429b8976802b))) (q (q (w 0x2c4f689f1135a 0x23bc476881f063e 0x2400d81971266 0x3a01ac0ab002a) (w 0xc4400d819701aa 0x1245a58b2c8093 0xf1a024c52717e2 0x76c1b6405b8132)) (q (w 0x23844098bfd15a2 0x65c00588b310f6 0x32cc00c80490036 0x85456d82e70efe) (w 0x9bc6a781ff010e 0x2dea03ecb2d008a 0x27b424489ad07c6 0x6c0cb854500fa))))) (q (q (q (q (w 0x2fc427d877f1966 0x2ac6a781ff042a 0x2cb400c804504de 0x1d140ae407d8092) (w 0x65c596801900fa 0xd413740198036 0x3204031802b042a 0x6443f8b4b1016)) (q (w 0x26ea00cc049002a 0x186c00440358346 0x64022826f001a 0x12659680459762) (w 0x43c07640639696 0x8542f582eb03d2 0x202c0b1832f136a 0xac00a80491442))) (q (q (w 0x29140228ce700c6 0x2c449881d0526 0x9bc00c800d13d6 0x9e200ac01b032e) (w 0x98c055897b1766 0x2c44988ed002a 0x9bc00689eb1496 0x11400c801b032e)) (q (w 0x312006c0630056 0x3600680631902 0x1143c08b431659 0x565b5800d801a) (w 0x2439980270ccd 0x57200cca4b11ee 0x26d452280190342 0x3d400a80091496)))) (q (q (q (w 0x2d041d74015801a 0x3438880150033 0x3408f800d15ba 0x23c32c8008802b) (w 0x560068add002a 0x32013cadd0019 0x192400440458d0a 0xc6437780148093)) (q (w 0x64460b4063801a 0x3400a86750156 0x5433a80ab016a 0x3418c86ef001a) (w 0x247c004407d802a 0x242024c049004e 0x16a047c733004e 0xe4c1cd8ab5031a))) (q (q (w 0x1ce403f87691732 0xc6408380451886 0x1241678063004e 0x23c00680150036) (w 0x6c1338196808b 0x574004850d00fa 0x2b45a1405b811e 0x16c10a8107008a)) (q (w 0x12416789bb009a 0x19d4539806314aa 0xaa022c00d002a 0x1da41378c1304b6) (w 0x94047815d0eea 0x2cb2012c045004e 0x9459d402b804e 0x202c0154025801a)))))))) (q (q (q (q (q (q (q (w 0x60c30e402b8092 0x18c0048a5514b6 0x9bc047815d059e 0xde43a988f3112e) (w 0x19d403e801b032e 0x540128727001a 0x1160158215004e 0x158c6e88bcb0661)) (q (w 0x9bc047815d0012 0x23cc44b88ef063e 0x6c0cb83790ea6 0x9c012872700fa) (w 0xd4022802b042a 0xde43a988ef063e 0x1f433a8009032e 0x3400d82cf00c6))) (q (q (w 0x1c9c137808f02ba 0xac10a8015004a 0x26388800d0032 0x22da006c6dd002d) (w 0x2fc01c40158562 0x6e225828e8033 0x297451d808b13f1 0x2456740258012)) (q (w 0x29746d88a26804f 0x1fa2015c0091422 0x1542ab4035894e 0x245ff403980fe) (w 0x12639a83b2808b 0x13202ac5a500a5 0x2a0202dc2190642 0x244e140638012)))) (q (q (q (w 0x22e00489f880fb 0x150a047c0091499 0x2429f40918012 0x2ae0048a5c8133) (w 0x28ea056c0090a81 0x2454940b58012 0x3160048a8c816f 0x2a1a06ac0091421)) (q (w 0x2449c40d78012 0x3d60048a7681db 0x14e2083c00913bd 0x24474410f8012) (w 0x47e00488aa822b 0x235a04ac0090129 0x24078412f8012 0x4f60048c9281e3))) (q (q (w 0x17f20a4c00918c9 0x246ce41518012 0x58e00486e282af 0x148a0c1c0091b91) (w 0x2428541858012 0x6460048db4831b 0x31ca0cbc0091be5 0x2400341a18012)) (q (w 0x1be004806e800f 0x1ca0d1c0090805 0x2425b40738012 0x6f600481bc837f) (w 0x233a0ebc0090a0d 0x1447640098012 0x156c0ae40059266 0x7be6fa8b8e83d7))))) (q (q (q (q (w 0x35a021c043020d 0x317c1d741f39836 0x826676808e83ff 0x5c210accef0169) (w 0x170c28c417189b2 0xe00180ec8433 0x1e2111c3150589 0x1db422840798ed6)) (q (w 0x81627782048457 0xcd2016c02d07d9 0x1e41db42378ef6 0xa6014868c847b) (w 0x2aba11fc4ed0bcd 0x14a407b424589fa 0x46294801084b3 0x2f212ec77917a9))) (q (q (w 0x1e0c08c40bd8a36 0x99e39d8d6c8233 0xd62137c31504f5 0x129c0ec427985da) (w 0x9ee386829a83b3 0x57213ec5c902b9 0x16040ae429b8afe 0xade2c1815c8563)) (q (w 0x57215dc58502b9 0x16ec0ae42c58b72 0xb5e2de815c859f 0x57216cc5cb02b9) (w 0x5140ae42e38852 0x5060a0815c828b 0x572174c58902b9 0x51c0ae42ed8b0e)))) (q (q (q (w 0x576657815c828f 0x7200fc545003d 0x15142cc401d8a8a 0xc362a285d285e3) (w 0x166a188c5450e71 0x15142eb43138a8a 0xc8e2df849c8633 0xc1a192c4a11bb5)) (q (w 0x16c40ec43078e16 0x9ee14c827a83b3 0x2a7c27885bf065d 0x724646429989f6) (w 0x1f0a07ec0fd153e 0x3541d981a1094e 0x269404541c98156 0x10d406c83c6864f))) (q (q (w 0x312195c309051a 0x692062c0d70d16 0x1384180876d00f2 0xa7c20041a5849a) (w 0x93642f88690bba 0x217c12684230aa1 0xa7e3928156849b 0x27e338809f0245)) (q (w 0x155409b813508e1 0xcc636386c90cde 0x18a19ac72b0765 0xcf605a83378c92) (w 0xd6614587791a8d 0xd621b6c07312bd 0x1de43a485970b2a 0xcec114833886b3)))))) (q (q (q (q (q (w 0x256c47684ad1056 0x198408342298eb2 0x2d41bbcb530677 0x3b4114837901aa) (w 0xebc34986910c22 0x83c0dc42298526 0x20b408e8813038e 0xf4c168809f026e)) (q (w 0xcc42b282470376 0xa4c34986910c22 0x19bc33886c90d8e 0x4d41e9409f83b6) (w 0x41a08ec33f0672 0x20bc422809f0eb6 0x1aec3638671023a 0xdac04582930452))) (q (q (w 0x3d40768689068e 0x1de41d786930d22 0x1cac1d980e3023e 0x27c1ac808e813f) (w 0x1a2406b829f067a 0x2aa04fc0c502ae 0x33ec06e88cd0386 0x1ac41e81e305c2)) (q (w 0x5bc12682f110f6 0x9bc08f80e30aba 0x1eac180808d0e92 0x3d4076877906d6) (w 0xa4c045870d0966 0xebc308832900e6 0xb7404e883c823b 0x1ac476875906e6)))) (q (q (q (w 0x15740b782f1049a 0x2343a4811f01c6 0x1de41b587ab0602 0xa4c045811d0012) (w 0x1844076870d00e6 0xca425980d7075e 0xdf421f8550813b 0x201c4ad888706f6)) (q (w 0x1f208ec4a10abe 0x474071413585ea 0x3d40768009023b 0x27c04e83af0c22) (w 0x1a4c0ab80c5053e 0x2634480d70d22 0x184406a81091931 0x70e3bc875a8373))) (q (q (w 0xcba0dcc1b9075d 0x76c2078107061e 0x204c2b881f50c62 0x23bc05581bb10e6) (w 0x256c3ac849f07ce 0x83e25980f501da 0x204c261863103e9 0x2d2114c0c110e6)) (q (w 0xca6083824d8cc2 0x19c408e432f861e 0x1a4c30880f501da 0x118c1e9411d875e) (w 0x22bc5848abd0f62 0x36cc403859112b6 0x3b40558263093e 0x12cc1d7861101ea))))) (q (q (q (q (w 0x8a4443857a8663 0x11ba114c55f0942 0x1f411487c10882 0x38c250855f065e) (w 0x3d4076837b06fa 0x62443742298d26 0x3d4197807d0f82 0xcfe308895a8313)) (q (w 0x1ec3404359875e 0x17c141885d0fce 0x20ac45681f50682 0x75447788ed1026) (w 0x1294251820f0eb2 0xcc4114818906b2 0x1a4c348861101da 0x1ee08e81b9075e))) (q (q (w 0x1aec34481c30651 0x23bc3a9407b80f6 0xdcc59a411d900e 0x210c19980dd023a) (w 0x2ac131849f1012 0x33ea08ec4b3075e 0x1ac0f1883d119a 0x9bc3a4816f05e2)) (q (w 0xdac0468d4d01c6 0x9f400b416f8ef2 0x5bc08e418985b2 0x240dc807b0116) (w 0x27c04e84b30c22 0x1a4c0ab80c5053e 0x47c34480d70d22 0x7c40e3400982ae)))) (q (q (q (w 0x1ee308822503aa 0x27607a85110169 0x198c3a486d70c7d 0x27e3bc83610386) (w 0x260ab80090669 0x2c208ec5a50125 0x16c41c4147828e 0x1b641d0405b851a)) (q (w 0x336423d87ed0932 0x2ac29283510996 0x125c04582eb04e6 0x4ec113836b00fa) (w 0x38c1d9807306f2 0x16343bb872b075e 0x55c0d080c50e4a 0x4ee06a80090d12))) (q (q (w 0x201c4778671154d 0xe541d7416f8422 0x55409b81bb0e4a 0x3b40b783410672) (w 0x1c3c41886930d22 0x84209bc80711de 0x128409b415586f2 0x35c0d080e302aa)) (q (w 0xecc09d808f01aa 0xbac03e413780e6 0x2c3424b8a6e8277 0x130c1eb802882ab) (w 0x4de09b81568053 0x2da0b7c37308ed 0x4de09b80870e56 0x6e624a82cf0c11))))))) (q (q (q (q (q (q (w 0xf1200fc01f015d 0x5ea057c5ef0e8e 0x97427d82df01ba 0x1fb400b85e10156) (w 0x8dc5c48293044e 0x6cc185827f0116 0x38c2d0878304ca 0x93a0e3c72b0766)) (q (w 0xd1c68181db05ea 0x41c5dd87490116 0x328423f828d02ca 0x1cac1d98783092a) (w 0x1ddc04741f180fa 0x203c1578bcf068e 0xb9c1498d0303b6 0x6645b282df0116))) (q (q (w 0xcac18c8107035a 0x2ac25381f109de 0x1cac1d980e30f06 0x71e39281c700fa) (w 0x2bc11384970e0d 0x71c3f6838f050a 0x1a240ab81a10f06 0x55a057c009026e)) (q (w 0x5940ab41c78b1a 0x59600484950dae 0xed20f8c46902ad 0x13541b181f5892e) (w 0x243c1868902ae 0x7c600481f1015e 0x83e15882bb00d9 0x13ec30b8d030815)))) (q (q (q (w 0x1f43058063017e 0xc2c1d9849502ca 0xf241c384ef0116 0x1e0c06b83c51742) (w 0x4dc2ae81f1015e 0x16d414582b70942 0x2aa0b2c00902ae 0x21bc2d884bf0532)) (q (w 0xa4c05f8d0312b6 0xb82112c4a10966 0x78467d81870a42 0x8940458d4d011a) (w 0x13bc1d488010766 0x12cc1b98387071e 0x1aec0d9807d075e 0x37d403186170e4a))) (q (q (w 0xa4c19a408d835a 0x22c05f81db00b2 0xb9c1848301020e 0x1f41ab808d0782) (w 0xa2c0b281b30bfe 0xadc2da85930942 0x4dc06b855d02ae 0x7c405780090f06)) (q (w 0x1643a4815680b3 0x7c434480090f06 0x1a241b1815680b3 0x1d22046c0af0012) (w 0x1a240ab822703ea 0x71c004808d0f06 0x260048059011e 0x31202cc3db0765))))) (q (q (q (q (w 0xbdc021408d8012 0x13540be40af8546 0xa3433186af09b2 0x6a46fa40c58ef2) (w 0x9a45758362826f 0x1364234849718f2 0x1e0c26a836f06c2 0x16942b182e482af)) (q (w 0x8520b2c8c915f6 0x14b443c41878482 0x1d6c23a800c838f 0x143a006c76d051a) (w 0x1cf404781410aba 0xd345a882450766 0x35f447683470556 0x17640df80ab0ea6))) (q (q (w 0xefc1ae83b28283 0x5f20edc37306f2 0x34458941f186de 0x944430406780ce) (w 0x4ec04541f5850e 0x132a09dc1871552 0x2d20e2c1c50626 0x1de40f84215882a)) (q (w 0x139a0f8c28d09b2 0xb2418f8225881a 0xd1c39f8d7d11c2 0x2d40f880b70d12) (w 0x4ec0c88187042a 0x6fc05581ff037a 0x1fd403d82b48453 0x15f4223834b03ae)))) (q (q (q (w 0x3ac074824b0376 0xd4c1aa88ef0282 0x35f45bf81cf019a 0x1a24086802106e6) (w 0x2ac1f083e901da 0x7fc0df8229081a 0x3d410a81870522 0x22c17380b5016e)) (q (w 0x4ec0c881bd03e2 0x67c20985e880f7 0x85407a80b500f6 0xfe4273407b837e) (w 0x98412382c905a2 0xef409c8c5516fe 0x224418f8b5115f6 0x6fc03d88951126))) (q (q (w 0x7c405b80ed0156 0x85407a80b507d2 0x4ec0c881870116 0x19ea03dc1ff037a) (w 0x6840a1874f00c2 0x1334068857d03ae 0x313402f855d10ba 0x4e439e8c55186a)) (q (w 0x22445a888ad15f6 0x2dc07686891126 0x2d41f483df03e2 0x7fc0c3808b01ea) (w 0x6440b1807b0a52 0x3da02fc1bd0276 0x239c030c23b0312 0x14a4324841300c6)))))) (q (q (q (q (q (w 0x2dc0ff807b00be 0x85407a80b503e2 0x6f409d819102c6 0x1ee0e2815280bf) (w 0x1ea01ac0350155 0x6843e380350a52 0x17c0a9872d0ac6 0x22c148868901ea)) (q (w 0xf7c0f880b7030e 0x6f409d819102c6 0x1a742f2806c80bf 0x70429981f501c2) (w 0x58c02f87830366 0x4ec0c8828d07be 0x1b202fc2e7037a 0x6cc29980e100ce))) (q (q (w 0xe74121833680cf 0x1ae41ae819b0e5a 0x2d40f885e10df2 0x1e0c0fa84770366) (w 0x1ee14681c10d3a 0x106a074c5f10e09 0x19240238063186e 0x3a43048483106e)) (q (w 0x1a0c1d9800b109e 0x2dc05a87c706be 0x1ec27d869d0366 0x7c40e0878303ea) (w 0x644045805f051a 0x3a609d82e7037a 0x84c69785670371 0x3a42be83710342)))) (q (q (q (w 0x82403d84fb000e 0x7040fa869d00ce 0xa343c181b308ee 0x61c045829105ce) (w 0x4ec0c881f1016e 0x1312033c05f037a 0x227c4398633055a 0x1ee2b786f111c2)) (q (w 0x54c57d8b7f03fd 0x1a2439e803511b6 0x2dc0c3808b0522 0x6f409d819103e2) (w 0x3a6055806701ea 0x35f444f82a90c65 0x158c0a981ff0302 0x14a405581bf01d2))) (q (q (w 0x61c1b9807b011e 0x2dc04580ed0d12 0x6f409d819103e2 0x13ec03380f500be) (w 0x20da074c1a103ae 0x5a4094c12900d6 0xb9c14680e916c6 0x6f409d819103e2)) (q (w 0xecc1e8805281d3 0x15f40ff817d06be 0xa340c380e90e5a 0x6440f880b70116) (w 0x19c07a81bd0276 0x1c24156863281d3 0x227c43984bd098a 0x50e2b7883f11c2))))) (q (q (q (q (w 0x76c0a082a516fd 0xb9c353857d035e 0xb420a0c0ab0d12 0x11c1bf8381079e) (w 0x75410f8d7d06ea 0x18cc023c1d10552 0x227c42884a90956 0x75c0d08181100e)) (q (w 0x14a405581bf0282 0x1db40ff8143011e 0x3b434484fb01d2 0x2d40c3808b0522) (w 0x7c405b82e7051a 0x17c0de813b0322 0x11a074c06701ea 0x201c31980a70956))) (q (q (w 0x60444f8851063e 0xb9c05581bf008a 0x3d405a829101da 0x29e064803c808f) (w 0x7dc0fd84051666 0x74403182170c9e 0xf2a064c6330c92 0x176c3a8837f0702)) (q (w 0x4e439e8cf718aa 0x225c47184430e9e 0x228c450889f15f6 0x68402380c91136) (w 0x1a24086818703ae 0xa3405a808b01da 0x3d402f80b705ce 0x7c403381ff01d2)))) (q (q (q (w 0x5060de813b0322 0x1546be834d0091 0x1a9c2be81af03b6 0xa3434481870282) (w 0x3d405b808b05ce 0x6440f8806703fe 0x50a024c1bd0276 0x1a2402482090a22)) (q (w 0x7c405b80b50116 0x17c0de813b0322 0x1ea024c06701ea 0x2d404586890a22) (w 0x6f40f880b700be 0x6840eb806701ea 0x4ec0c880490e5a 0x238444f80c880ab))) (q (q (w 0x1540478c35006a 0x54c39685630342 0x19c07a80e90092 0xa4405a80b700be) (w 0xa3434481870116 0x4ec0c881f105ce 0x21a01acda1037a 0x5140ce404980a6)) (q (w 0x1fb40e381a680ab 0x2c4d0405f8a5a 0x1ee6d0833c80cf 0xe743a4863f04d1) (w 0x3263bc83a318f2 0x23aa074c15708ed 0x4646fa82c30b86 0x50614684771532))))))))) (q (q (q (q (q (q (q (q (w 0x8242d284a1067d 0x66c0c98c8503d6 0x37d402e844b089a 0x1c1c6a38b630d76) (w 0xa3404582910eb6 0x1ec0a080f503ae 0x6f409d80350322 0x36841d9837905ce)) (q (w 0x3920a1c18703fe 0x11e431d81eb089a 0x1aec09985a10e02 0xd341fb83d11afa) (w 0x22c3bc80b700ce 0x5161bc80f5051a 0x5143ad81370285 0x240ff81870766))) (q (q (w 0x64403d81411b42 0xb9c0de813b006a 0x3dc09480e4826f 0x4a66fa87010c76) (w 0x4a4239830d07b5 0xa340d48df50e02 0x101c31d41298282 0x82428888e68287)) (q (w 0x239444b8c8507b6 0x113422583470e7e 0x50c109828f077e 0x2d414687010906) (w 0x2dc07a800903fe 0x4a40a0809f1b42 0xd40c8807b026e 0x50e17381bd0276)))) (q (q (q (w 0x3ec1c5818900a9 0x1aec6fa86d904b6 0x27c05b81290286 0x1ec0a080f5026e) (w 0x4ec0de82e70012 0x7fc0c88da1006a 0x8bc072830280ab 0xa340a0807b9772)) (q (w 0x4de1c58be88253 0xb9c02a81290679 0x6446d080350276 0x187c0064055837a) (w 0x4ec02a800d8eda 0x6f40c8828d006a 0x36146800c80ab 0x340ff85b10009))) (q (q (w 0xd40c3808b0322 0x15405581bd0276 0x313401d41439b42 0x16c407a80450ac6) (w 0x11da01dc8ef0156 0x6f4173831d0686 0x10ea0a2c1910276 0x225c62a84dd0d42)) (q (w 0x23b44798b511646 0xec18f85ab0026 0x16c425380ed008a 0x51407a85630156) (w 0x340ff81430766 0x22c01a813b021a 0x6f40c881871b42 0x7e405b400d80aa))))) (q (q (q (q (w 0xecc4af81fe8027 0x70c04f86bb0daa 0x129c0c3808b0522 0x3405b80130156) (w 0x6fc0de80350322 0x18a009cda100aa 0x61c0228013004a 0x4e6d08055037e)) (q (w 0x11dc26a80a302ad 0x2dc00981b3063a 0x368409d82e7001a 0x360de8191051a) (w 0xac45c581b90425 0xb2c31b40138f06 0xee1fd84e5004b 0x1b440eb80090cf5))) (q (q (w 0x201c457803b00c6 0x15405581870522 0xecc00588a5016a 0x2dc045801306ba) (w 0x340a9847702ae 0x6f409d831d0366 0x1aec6d0819105ce 0x13ec003841d022a)) (q (w 0x16840c9860703d6 0x1aec13a8759002e 0x31e41b9878303fe 0xd741d9800b11da) (w 0x55c05b808b0026 0x6cc006815308ee 0xb9c0de813b063a 0xd454c8da10322)))) (q (q (q (w 0x232003c191037a 0x23843a1803b80a6 0x13fc0b18bb710e6 0x1c2ae829b0412) (w 0x2d41a38157016e 0xb9c0d9831d08ee 0x2ac0c8813b037a 0x340a980551b42)) (q (w 0x28e14088f0800f 0x346d080530341 0x50e0068052822b 0xd4c1aa8897072d) (w 0x3ac5bf8d7d11e6 0x11c1f482250592 0x6040df80b5063e 0x120c05580f501da))) (q (q (w 0x22c0e18701016e 0x139a023c009051a 0x1ad418f88a7004a 0x11c0eb402587f6) (w 0x4340c381bd0286 0x7fc0c880350276 0x154003800d02a6 0x61a023cda1022a)) (q (w 0x1c0df80ab004a 0x1aec05a811500aa 0x54c0ff8da1008e 0x64c0f540eb801a) (w 0x351c5b1844d0336 0x50e0d4828d0e0e 0x1cfc1d98347026d 0x50c3bc80b700ce)))))) (q (q (q (q (q (w 0x2d44456867b083a 0x18c6fa874f11da 0x61c0eb800901d6 0xa3404580350276) (w 0x54c0ff81bd0322 0x15400381bf001a 0x11c35d81151b42 0x1b440128062806b)) (q (w 0x2d402386bb006a 0x7fc0558191030e 0x1c0df800d02a6 0x11408a8da100aa) (w 0x542003c055000e 0x1e0c3808491089a 0x361f7828d0eb6 0xc92012c56715c1))) (q (q (w 0xf6a01ac5671aa2 0x761ad8345003a 0xeca023cb5316d9 0x38202ac0d506da) (w 0x28ca033c1b30a66 0x197424740e18cba 0xf64379863a81d7 0x132c0b384b50c1a)) (q (w 0x45626c858d0542 0x16d200ac0150d9d 0xb14278413b83c2 0x4ee09d82bc828b) (w 0x3f20abc42d03d5 0x18ca07ecd93060a 0x22745808869054e 0xe001890c82cf)))) (q (q (q (w 0x109a0b4c56d0871 0x15441308673079a 0xff444b8169097a 0x5e4580885f15f6) (w 0x128446588c911a6 0x3bc0d541698b4a 0x3be1ba87d105a2 0x285a0becccd04ed)) (q (w 0x60650f8a190b8a 0x127c57d8c4d006d 0x5ac09d8bba806f 0x1d6a09dc31506d6) (w 0x61e3bc86d10d4a 0x18cc0cec1d100b5 0x1fcc3e188a103ce 0xecc1bc8109033f))) (q (q (w 0x1c06a82910e56 0x6440c380090116 0x2d1a084c725075e 0x69e184830f009a) (w 0x23c0b181a10211 0x64414681a7030e 0x6ae3088da28213 0x82c500829101bd)) (q (w 0x12840d5865d13d2 0x79c0ce41b9800e 0x1ab43d28901134e 0xf120cec86f10ee) (w 0x6140dc41bd8426 0x7c419081408373 0x61c0dc80e2838b 0x6440e2828d034e))))) (q (q (q (q (w 0x6e608487bd0212 0x4543318497044d 0x1de40dc858d0a4a 0x82c06f41158322) (w 0x6e625082910cba 0x6e45048019135d 0x38c0d589a5000e 0x17ec14681a7030e)) (q (w 0x232c0f686aa8033 0x368c308886912b6 0x34341b98dfb0942 0x24f435d8df50286) (w 0x31404f81c300ba 0x1c943bc801903e2 0xa340d38007030e 0x1ef408a81090322))) (q (q (w 0xf5408d40198212 0x23bc4768813115a 0x47c1d983790eb2 0x35c0d080d500fa) (w 0x3b404583af0012 0x2600380e30e56 0x4bc07085a50241 0x61c0048dfb000e)) (q (w 0x3432004cb5301c6 0x5d400482590336 0x1fe404d80170d76 0x1c9408a80190476) (w 0x260c8828d0ef2 0x660d68391078d 0x2402ec6470679 0x49c07e80c88013)))) (q (q (q (w 0xaf40f085b5012e 0x63c26c82bf0e92 0xd3c02b872b085e 0x1c943bc836b062a) (w 0x5ea004c1910012 0x1cac02a40978b62 0x3161bc81b4813f 0x72207ecb530679)) (q (w 0x153400380551132 0x3541bc802700c6 0xecc25385b101fa 0x2ac3bc872b01c6) (w 0x64439381a10012 0x23c24f809e80ab 0x27e00481bf0156 0x1f40458b7b0149))) (q (q (w 0x1aec3ad81f102d6 0x3d40df8263013e 0x127c0c880ed0ef2 0x35400480ab011e) (w 0x53204fc02700c6 0x1f4052c1b301d2 0xa444048b0903a6 0x27c09d81630116)) (q (w 0x3f406a802700c6 0x68402a808f093e 0x1de400480ab0e4e 0x191a02ac74b0322) (w 0x32204fc05516a6 0x10bc395818f09b2 0x1de41b58057069e 0x28346f78a228193))))))) (q (q (q (q (q (q (w 0x3a4308888481d3 0x24f439384a70b62 0x1540048a9b01c6 0x1d2c04f80c9000e) (w 0x12ec50d40e98322 0x2a6c0748a55140a 0x32400380550012 0x38c04f81910e96)) (q (w 0x240412a40c98e56 0x29207ec81d01d3 0x218c0a540a58ef2 0x3f436f4109978a) (w 0x129c0c6809710d2 0x26fa07ec93d000e 0x313c3088a0d018a 0xf12062c93d000e))) (q (q (w 0x198c1b9849709aa 0x1aec1b281ad12b6 0xfd40f386410202 0x4240628c0101fa) (w 0x1541468779127a 0x1d2c04f80a5031a 0x1c9c0c880c90012 0x31607185b1094e)) (q (w 0x6b426c82690901 0x15c1a7842f0256 0x2afa071c77906d6 0x38c0048055018a) (w 0x3243a580a5009a 0x26395809f0322 0x246fd40558422 0xca4004c72500aa)))) (q (q (q (w 0x1540048b6c80ab 0x146c05f80de8013 0xa5414b802c80ab 0x2d3a016c055017a) (w 0x37e45b64055851a 0xc2400c81ee813f 0xb200cc783051a 0xec41f384c1060e)) (q (w 0x232c2438b01017e 0x2403b402d8e2a 0x2c0412b805280ef 0x29600387151196) (w 0x6ea05ec35f0379 0x1a5427b8c69005a 0xd545a88b7d1b46 0x237446588d306a6))) (q (q (w 0x31604382f916ea 0x314064c65d1365 0x26943de809f00ee 0xb4064409f830a) (w 0x2d4427b85770376 0x2374465835306aa 0x1dc04380030e2a 0x269404f8185000e)) (q (w 0x2c041928052805b 0x28f405f81ed1196 0x292062c009138a 0x28402940a5817e) (w 0x26cc0f680c99196 0x1c06280a5120a 0xb40c289a5013e 0xf6c0c1402d8f7a))))) (q (q (q (q (w 0x2405b8035806a 0x41a04fc08b017e 0x61404f82f50032 0xb403e808f0116) (w 0x2fc0038034813f 0x23404f808b016e 0x24016807d011e 0x37e419d4035830a)) (q (w 0x1cd40c1409f816a 0x41c3c1875b0d12 0x2d404f80070cc2 0x1f405f80350da2) (w 0xb405b808b011e 0x2d4c003402d8012 0xd638a865f1392 0x140204fc51713d1))) (q (q (w 0x2d4c50940a58012 0x196052800900ca 0x2960038019015d 0x269452f8cdd00c9) (w 0xc8418e40658012 0x2db404388dd068e 0x13ca032c065005a 0x28446540c5858a)) (q (w 0x10406287150006 0x4345b6830f0c9e 0x29403280770a5a 0x312032c02d134a) (w 0x1041488025804a 0x273c187864f1402 0x7cc04386110cbe 0x13ec28b8239147a)))) (q (q (q (w 0x2401689a500ca 0x434064803480cb 0x27ec4868065005a 0x14a01ac09f0012) (w 0x370a038c6d100e2 0x2db40a6875b068e 0x194368802d0f06 0xd603b8035014a)) (q (w 0x1b442428be700bd 0x27e11c803480bf 0x27c02f865f139d 0xb403280350a2e) (w 0x203459e40358f7a 0x1960fe81ef171e 0x76c1ae819f0765 0xc8423b814d0026))) (q (q (w 0x159c3c181b3051a 0x19406a82911a5e 0x59c476824d020e 0x22c05b802d02c6) (w 0x23c055849f075e 0x2401a81a1011a 0x23b4032833a8027 0x1c05a816302ce)) (q (w 0xb404681a10026 0x2ac24f83af0116 0x762009c035011e 0x2dc02980710ace) (w 0xd405583af011e 0x2d2009c0090026 0x2ac009806589fe 0x92009c035011e)))))) (q (q (q (q (q (w 0x17c020808d0342 0x35414883290c9e 0xb4009852d065e 0xd4047808b016e) (w 0x111401440138012 0x104406080b905fa 0x12f40ea81dd082e 0x227c43986330986)) (q (w 0xd343a188e111c6 0x6841d980b502c6 0x159c250808d01ae 0x4c0a9872d0e62) (w 0x3b405b808b011e 0x191c009c009006a 0x14a009c013067a 0x1bc451f84f702d2))) (q (q (w 0x1dc070865d0ade 0x1c544658b510dce 0x26a012c0130bf6 0x191c014c6d50eda) (w 0x96009802516da 0x7f40f783911679 0x191c016c055009a 0x9400389a5015e)) (q (w 0x1f7405540258f7a 0x2dc07a856f037e 0xb419d40358012 0x127c051405f816a) (w 0x15bc055803500e3 0xd600480b701ea 0x68447087350279 0x2dc25e8d2f10e6)))) (q (q (q (w 0x117c1d9409b8012 0xc4439819d11c2 0x3d42b7807d017e 0xebc05a80b7011e) (w 0x75407740318012 0x225c3198c4d065a 0x239444f881f15f6 0x23427b88e111b6)) (q (w 0x27e00480b701da 0xecc470881f1201 0x79c34487350e7a 0xc8404f862d0252) (w 0x12942518031021a 0xd426b809b0e12 0x17c06a82910652 0x58c05b856f0116))) (q (q (w 0x3d404780b50a22 0x240098025075e 0xc601280b5066e 0x198401ac029020d) (w 0x2d4018864900c6 0x17a009c0250026 0xcf40098007004a 0x2f2009c191004a)) (q (w 0x2a62012c4950362 0xc634480870da2 0x6c454c857d146d 0x1d3c1e286bb0246) (w 0xb4422c85b30426 0x91c0dd827908fa 0xd1c48c81df1402 0xc439e873f0ad2))))) (q (q (q (q (w 0x12e45a9828d0f06 0x2bec32e819100bf 0x2d4409c88c90d5a 0x1ec043409b9196) (w 0x38461a807b8d12 0x26c4658b51051a 0x28e428e832c813f 0x984123847d05a2)) (q (w 0x158c2d28cf7141e 0x24d45128a75084a 0x2c5b6809b013e 0x225c46486ad15f6) (w 0x2d4409c84b911a6 0x26e03b89a51196 0x2ccc3f680ff09e5 0x1b445dc848517ce))) (q (q (w 0x5340c6409f90f2 0x2863c1873f068e 0x28bc0c6816f0065 0xce05088db15f6) (w 0x1ab457d813900bd 0x23441ae814e80bf 0x19fc35d82211882 0x18443c1828d158a)) (q (w 0xd4c0ee81168147 0x2ec051854b0882 0xde423b8a171366 0x2d44409825f06e6) (w 0x9e423e805f11c2 0x2bec56086ad100a 0x280414889190062 0x27c51b861116a6)))) (q (q (q (w 0x234411686b880bf 0x37d41c680171882 0xd1c10983c5035a 0x17c46d873f03be) (w 0xc40198323013e 0x13ec009828d0f06 0x1c5432e81910012 0x2f9c053830c8067)) (q (w 0x193c35d847b080a 0x4bc12d832101ee 0x13ec1468a3300f6 0x4c0198a9b0322) (w 0x1c5403b8b6d134a 0xce6fd809b0cba 0x6c41f885590999 0xe143038405092e))) (q (q (w 0xf6c0ef405f8c06 0x28e4658b510137 0xe1446d837316e1 0x1c540c680a108ee) (w 0xa6c3c1865d0146 0x1c4c24b81568143 0x21e406280f70c06 0xb141918525013e)) (q (w 0x2d4c3c180310142 0x64403b80130536 0x286a050c0e1013f 0x1d3c23585a707b6) (w 0x9e41e582b50b5a 0x33dc0dd8255189a 0x12439f83550142 0x1ab423688970272)))))))) (q (q (q (q (q (w 0x234c5a8800b15f6 0x1c5400188cb1192 0xe5a9809f1536 0x232c5a8865d0135) (w 0x13ec030812e8137 0xc03d809b0e2a 0x1dc0c8809f051a 0x37ec5b68033134a)) (q (w 0x1db43ad40038cae 0x1cc465540338daa 0x54c3968087186a 0x12d42488a2e80c3) (w 0x2aec25382890dfe 0x188c26784d1100e 0x204c0bf8ad10166 0x2dcc38a84fb142e))) (q (q (w 0x2a449e81df11c2 0x1cb4398876b010e 0x2db419381530daa 0x4c00180770cba) (w 0x8ec0af409b8322 0x1c5427d8a9b025e 0xc03088e116e6 0x1dc5b6809b0322)) (q (w 0x1860f3805a8007 0xa34382823b0221 0x51204dc6d50b8e 0xc323409f8a4a) (w 0x534033835c8007 0x213426640a18f06 0x6c424a8499009e 0xb143038603070a)))) (q (q (q (w 0xa6c3c18525013e 0xd1438984f2809f 0x28e00486b8813f 0x2712052c0090b3d) (w 0x2405b40a78012 0x2be0048a128153 0xc4205bc0090f8d 0xa3403d40098012)) (q (w 0x2a412681070173 0x35403089008177 0x23140e8810716a6 0x22cc470881315a2) (w 0x22c054800b103a 0x10540ad40618006 0x754157863306a6 0x227c409811300de))) (q (q (w 0x12b440e889311da 0x238436486c7095e 0x30d412d87e91646 0x2d41ed85630b4a) (w 0x3b45a980d50522 0x68406b808b0152 0x2ec03083b30e6a 0x9c03180f5075e)) (q (w 0x64400183290006 0x3c5a980d480c3 0xebc04580a9000a 0x3e1268034800b) (w 0x6440018061067a 0x51402f80c4806b 0x4c292829b058a 0x942be405f8f06))))) (q (q (q (q (w 0x1e0c146875b0e0a 0x17c02740258da2 0x5b422d404f8026 0x16c299806710c2) (w 0x2adc0f380dd00fa 0xde440e82d305aa 0xa4414680a90016 0x2d4c06a805900bf)) (q (w 0x13c05580130116 0x27a027c003006a 0x5c1ae806d045a 0x180c0d881ad092e) (w 0x33f202cc62b0c0e 0x8046bd4061892e 0x13cc02d87ed0d46 0x7a448080dd03ce))) (q (q (w 0xd42928b5301aa 0x22c005881d0026 0x2c92005c0030152 0x18614687ed00c2) (w 0x163c1f8855909a1 0x18402c84f30b16 0x14945a980a110f2 0x16600983230426)) (q (w 0x22c01a805f0025 0xc19e405f8006 0x17c00580aa80c3 0x2d4c06a80350f06) (w 0x63404b400b8006 0x13c03e80ab01ce 0x9405080590342 0x354148800b0766)))) (w 0x4c3c1832916a6 0xebc01a80030116 0x5c0610006 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1261056277933662213),(1,12080586808),(2,76775312950196287038013499),(3,12215287865),(4,139653681725531),(5,139654151438392),(6,4888650045273899125586748323045545),(7,1148550411634606200),(8,968391030222528665),(9,1736884),(10,33854018603831621241389086),(11,13825851550),(12,1085494518890291369),(13,123159329751237),(14,57430876329223455153307804),(15,5977456734395329339483),(16,8892398101105913299104),(17,72846599242925462586622112),(19,983143),(20,1148550411634606249),(21,4340896223887804775336847065415762),(22,132506654793897),(23,12618009845614873600022),(24,8892371098748327010413),(25,1148550411970207913),(26,15033860152),(27,8376949639651703506759070779891716),(28,972894630520987810),(29,8053956698),(30,7969961814928152273044),(31,1376393),(32,8892371093252782366871),(33,98967321255976),(34,15034138713),(35,15503646841),(36,8389501018),(37,1148550408480088224),(38,1245321),(40,102816485286051),(41,1925210),(42,1085494516071604360),(43,9445818436615727816864),(45,132502493905060),(46,230),(49,15436021862),(50,65976671068245),(51,1085491219550281881),(54,13691617436),(56,21104029974474172103384657164079915032),(57,102266796179507),(58,1013428127953944724),(59,1015929),(60,1148550411231617205),(61,8892371098199040958573),(62,10201530392),(63,959373385405841557),(64,1067480119575486633),(65,117111680049321),(66,8892344071653340463257),(67,15704498285),(69,12080578612),(70,15704457325),(71,14228062292),(72,123159866671256),(73,8518926508086191019344079693971460),(74,123159664853081),(76,119311374647448),(77,9445881516150925041833),(78,123153356103765),(81,130307833036972),(82,1008927826794610844),(83,10201563160),(84,1015928),(85,14362280022),(86,123159866687640),(87,12214829110),(88,873787398487720084),(90,983112),(91,15906717853),(92,8892371098198571196525),(97,102816485318825),(99,873797844385079445),(101,873797844385112213),(102,38386973837479376612474902),(106,12214796342),(107,15704457322),(108,123708883976353),(109,115460680878412492402704443),(112,15033376864),(114,123159329734855),(116,93698466207000268405932070),(117,1008923972798980191),(118,983045),(120,64379985907959013753405464),(121,873787398823288983),(122,15033368672),(123,8892371097102214422681),(124,68010047175525681025196168),(127,968380583385489559),(128,1085494517078212766),(129,968378385838825631),(130,819744752983539863),(131,11275272232),(133,117659959255191),(135,123159866687700),(140,8892344067255965188249),(142,8518926508086191010336330683416580),(145,1751970081485447198),(149,8892344068355275432072),(151,15033630809),(154,684613117883621417),(155,6936818041613475635353),(159,7932973739093930516628),(160,596758434082319745802506150041),(163,7158178962800133701722),(164,72846082666534654992613584),(168,8265132254601940598965),(169,2089050),(170,72846082666531904535568537),(172,12544200351321898524740),(174,873787398823305306),(176,123156108107928),(177,14228062277),(178,113945944534676807785054232),(184,1085497817156591772),(187,102816619602077),(188,13909417042062166655007),(190,6937138746271824741992624894763066),(192,12544794892999741628474),(194,14228324441),(196,122609976328282),(197,846818694613259853994939433014),(198,14362542169),(200,240),(203,633893310382813301946463813784),(208,15704457315),(209,8265141262350883684502),(210,9408924975958381224117),(211,1040449723704934569),(223,123159664590943),(224,8892344056810604724377),(229,11476992165),(230,8523323604743463616648),(231,4685882870672667492414),(241,94569275629730),(242,1724947384008138837),(245,999920077112557658),(258,127007418933401),(259,64684541958910216168997015),(263,123709890592858),(265,13825990843),(268,123709487833241),(269,8523400169236670636185),(270,7010577996310549627037),(273,918833841128571028),(277,1148550411030290585),(279,1085496718316380336),(280,579425760862250241043085934746),(284,117661972242521),(285,132506654728361),(286,9408924945719529644184),(287,77077802691061418734895254),(292,69823436044571857820835991),(297,71333560148283137287602345),(298,12214804534),(301,4686036005156035502171),(304,210015244501039),(307,14020579461491594338364),(309,959367338091905177),(310,1085491219550085273),(311,77380144848956313455468713),(312,860287595661549730),(313,242663753972343489486328840217),(317,540425889951718565415396725176370899304452),(319,12282224793),(327,123159329751244),(333,123709890928730),(334,9408924975959052574910),(345,8892389116448324624553),(348,6973684508163130433672),(354,123710025162842),(358,217708537167902),(363,123710024704090),(364,122609976205402),(365,6752323574330410852500),(366,104465887043750),(369,112713566543962),(372,121510330343514),(374,121510330736730),(381,810731503931039785),(390,9371954918370355429467),(391,1040449723704877209),(397,846776247090618516),(398,8892344056810604667033),(399,3449175),(404,1376376),(406,115465402853035462873514063),(413,11275272265),(420,8117540287063461896354),(423,9445818437715709305001),(436,72846082662024456281907353),(443,127005874913353),(449,421968579764885573702909716409178833223698),(466,9445746397716005126303),(469,7646782895129538139507718124453892),(470,873787398487719957),(471,17046683768),(473,12483231802),(493,1531994),(501,1787979085415464964),(505,15906537669),(530,127006143865001),(551,9371765728147974070329),(571,1085491218006483097),(572,1085498367919349929),(578,129208119845033),(583,1008923972798767176),(584,130857387614403),(589,1720444884026613847),(600,9445818464107209818285),(623,1040444775902650537),(624,1148550412104351927),(635,208922913775708),(700,959370087005331609),(702,132507057873052),(738,1531277205727518793),(739,1148550411634614431),(743,76775054677783553795899487),(744,1008928926440472734),(746,123160269340847),(752,8892344074404938490016),(765,123159530381401),(770,71939609595178229095932055),(788,8892159405376585121955),(803,1884281),(846,15906611389),(854,3383607),(945,3137917),(952,1040454674191925406),(964,102816686727334),(970,4686036005156035461182),(973,8892186430823445373088),(976,14093884482798926389303),(979,132506654916766),(999,1013430876867567764),(1012,4612172461069388365874),(1014,123710025162926),(1020,132506655056079),(1027,231453774987314),(1039,3449143),(1044,12544348973408136634373),(1054,94569275646117),(1055,1711436585126076501),(1056,3383643),(1081,3449173),(1099,3514721),(1123,878304192523108507),(1126,968374537346662553),(1128,8781690615065019236521),(1134,4612231013361833705528),(1148,103366442524693),(1155,140200014946470),(1177,1720444882952609847),(1205,4612172457220829257748),(1215,140203907596463),(1335,8892344075504383033497),(1356,1085498367919530153),(1357,123159664599129),(1360,1715930838233284644),(1363,1720444884026351671),(1370,963877533245440151),(1398,3383611),(1399,819750800968704165),(1405,3383679),(1414,13691756725),(1416,102816619372694),(1419,117661771555010),(1422,1085468676608802952),(1425,1878069771338784859),(1433,8523364145386782736542),(1435,1148550411634589886),(1448,3416445),(1449,15503646889),(1453,8892371083904719020190),(1455,8892344056810403340448),(1462,1376377),(1465,3449209),(1470,3514649),(1473,990910129817165977),(1476,9445818434416838828192),(1480,102816686727318),(1483,3121493),(1484,140200014946454),(1500,132506923622598),(1521,117110606307481),(1523,130857387237539),(1524,7010609521507941212313),(1525,103366375415972),(1555,11585127268431583174682),(1556,9371806279240076607639),(1562,1711436585126076507),(1568,1153054011731583152),(1569,824258248886730900),(1574,1720444883153903647),(1581,14228463700),(1582,209465085984824),(1596,1144028117624897718),(1627,7158165462447820128407),(1634,117110539198617),(1652,1008922873152905288),(1660,8892344065607100440745),(1666,8892344056810403340445),(1676,7969853728537095381128),(1689,1153054010590732464),(1717,8892159402078050238600),(1726,4686036004055584063548),(1735,15503974607),(1740,130857387606219),(1743,72846562344933164710461616),(1748,8892159405376853581960),(1751,12483239994),(1768,12618009845614806229017),(1781,115461787683056913834795062),(1786,132507192058014),(1789,17046683769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2474191 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xca2012c003004d 0x1dac01280630136 0xe001800b006a 0x400a83ab0125) (w 0x1d3c1308179065a 0x2bec5b985a502ca 0x234c44b8b7d1192 0x7ec6b540018ac6)) (q (w 0x560f2874e8017 0x286a012c3990205 0x9e6f5849b154e 0x61401ac2190109) (w 0x1a027c5c112fe 0x166001805d008e 0x1e2458886d70c09 0x3c400283b3040a))) (q (q (w 0x3d416382e70026 0x10c04582f500fa 0xc02e800716a6 0x8aa002c059075e) (w 0x1f400283930436 0x10c02c808b05ea 0x1c02e82e716a6 0x1a740e040058006)) (q (w 0x125414584b10c1a 0x3446fa801700da 0x19c01f813101f2 0x6cc0098b890a66) (w 0x1400c878305ce 0x4e001800700ba 0x4c17d81350115 0xc00380190086)))) (q (q (q (w 0x2472001c00500ba 0x159c52240059052 0x642003cc350e7a 0x4e15180038006) (w 0x88a00cc5630239 0x34c5c182e905da 0x4c00c40438006 0xc18b80108033)) (q (w 0x232c5a8800680b3 0x6cc025803480bf 0x310a01ac003062e 0x2e6400180d305b6) (w 0x1e844db404b920e 0x1864e389bb135e 0x65a02fc05f0e29 0x18e3c181ad05ae))) (q (q (w 0x1fe454c822f1b3d 0x191c5b686d1051a 0x5c065813e80cf 0x8ec3fc8be70922) (w 0x2db4001857d0da2 0xa033c64700ce 0x191c5b6806f8566 0x1c040728bb88117)) (q (w 0x1b441468a99045e 0x25e3238b6d0127 0x2db40018d0500bd 0x15f4586808b0472) (w 0x19c04b86890d4e 0x19e0c8800300a6 0x1ab46fd80e91b5d 0x1e0c09787151192))))) (q (q (q (q (w 0x15458e826f03ce 0x13432383150102 0x2e0c5b6808b8006 0x13dc39f855d068e) (w 0x25e0018067010e 0x4bc15c829b0f9d 0xa34021804d0116 0x23845b9871516da)) (q (w 0x22a04bc003012e 0x21c39f834717c6 0x63204fc00300ce 0x2860018a9b04da) (w 0x25c0508c5d013d 0x27e5f18002812f 0xc3204bc09716d9 0x34c07b803d1b1e))) (q (q (w 0x20418a85290282 0x1d409740bb8006 0x36a41a382b911ba 0x21c05d804d0116) (w 0x191c18a809700ce 0x9ba03ac003051a 0x41a380e10f06 0x2846fd871511ba)) (q (w 0x19c043863500ea 0x191c04080970dce 0x732000cb6d0006 0x1340d6807598f2) (w 0x22e18e8b5f069e 0xb1407b40978f06 0x28627d85fb030a 0x25c05ec65d19d1)))) (q (q (q (w 0x232c1a38b5109ee 0x69c050871511ba 0xc540008067010e 0x25e001828d0c8e) (w 0x18c1a7804d00e9 0x157405e8783063a 0xd1c5a88b5309ee 0x8e438a88dd1196)) (q (w 0x40338087012e 0x1d60018647062a 0x6cc24b8d330c19 0x13ec2fd81850f06) (w 0xc1a38b0d11ba 0x17e2fd805e812f 0x191c18a80970115 0x22e0018783051a))) (q (q (w 0x15426f81190099 0xa3403a805f0116 0x19c0438647062a 0x6445b680030002) (w 0xc04080328003 0xdcc2d08b368067 0x1db404d802880ab 0x101c13886428053)) (q (w 0x25fc11f8017020a 0x1b542e0829d006a 0xd600185c700f2 0x4323802916d9) (w 0x26ea000c0770322 0xf7202fca0905e6 0x55418e406785c6 0xda42f040758006)))))) (q (q (q (q (q (w 0x66c1ce8b0d092e 0x6cc23b831d00ea 0x26d203ac0030a5a 0x36203cca0305e6) (w 0x33e45af8c7904ea 0x191a045c003161a 0x2ec0214047808e 0x60461382548087)) (q (w 0x238446d887315da 0x5745f48007068e 0x31c05881330326 0x5452240978006) (w 0x1aec2d082d904b6 0x25c202849109f2 0x5411d8016802b 0x56146807b0ff2))) (q (q (w 0x25e00181f70c51 0xb9c04b801500ed 0x1043d340158002 0x37ec00a804181f6) (w 0x417380750086 0x29a00ac647008e 0x1c02021c0af05e6 0x134a04dc6d70926)) (q (w 0x1c0403f844d0036 0x6e001809b0922 0x18e427c80090311 0x20414680830036) (w 0x19a03fc00300de 0x18e407f83ef0012 0x20c04d801b002e 0xc0378081051a)))) (q (q (q (w 0x6541d6400980fe 0x6242028b3312d6 0x24409781a309ea 0x1e43fc80170492) (w 0x2c7400580090122 0x25c146804d00f6 0x54021864705ce 0xe92021c001008e)) (q (w 0x1b446fa80b702e2 0x87c38287070fda 0x1e0c026812b0016 0xb9c14680150086) (w 0x2db400186470002 0x11342258150802b 0x31e410e40438006 0x10c111828f035e))) (q (q (w 0x37ea021c00301a6 0x64c0b9855d0f2a 0x2c341118be906e6 0xc04381a901a6) (w 0x9e3b1802680cf 0x2c41a3815d0e7e 0xc06980f317c6 0xbb401384f680f7)) (q (w 0x1ec1f781510aba 0x19c6fd8003010e 0x10c38086bb1bea 0x25c146808100de) (w 0x191c03b800105ce 0x9e0018047002a 0x87409684851851 0x24c2be80cf035e))))) (q (q (q (q (w 0x1b2021c003051a 0x8d43cd81af04a6 0x1c04147808918f2 0x19e0018b0d051a) (w 0x25ac52081cf1bf5 0xdcc0cd819303d6 0x841ce8d9907ea 0x16c09281fb0c76)) (q (w 0x2940f08da90166 0x19c05b80a30446 0x21c54d8097161a 0xb9c013810f0086) (w 0x11c00a80770002 0x1a010c0030c8e 0x173c0f587530ec6 0x4041b98b17118e))) (q (q (w 0x5c2e881fb11a2 0x31c079812c802f 0x3ac499405b8006 0xc7c57d8daf0316) (w 0x19e54d88e111b6 0xfd403380bd09ed 0x16c033c07707ba 0x21c00b805b8352)) (q (w 0x1ac119806900ee 0x54013810f0086 0x41738097008e 0x112c226809b08f2) (w 0x8414686470e02 0x1a63b881ea802f 0xc09683b90635 0xbc4998a0480d7)))) (q (q (q (w 0x3846d7831f15f6 0x1a400388e111b6 0x1ac06e810b0b9e 0x310454d8097018e) (w 0x5c22a8449051a 0x10c03b80871bf6 0xb9c0238015021e 0x8432380270002)) (q (w 0x11241f980670006 0x43c0218dfb002e 0x41738047002a 0x16c0108647004e) (w 0x8400b83f30892 0x43c0218dfb012e 0x41738047002a 0x1e5200bc647004e))) (q (q (w 0x36c6d74021817a 0xd1c13388db15f6 0x37d4010837317d2 0x21c6fd80170d76) (w 0xb9c013810f0086 0x191c03b828d0002 0x18ea00bc047002a 0xa34380800d01ca)) (q (w 0xa006c0030102 0xbb41a440218106 0x3435d825b0042 0xc0378039010e) (w 0x1841798a00801b 0xc7c57d817d0cba 0x422788e111b6 0x1cf43448092804f))))))) (q (q (q (q (q (q (w 0x1e42b7802709ee 0x113c02f80ad001a 0x540238077002e 0x191c00082e7012e) (w 0x37d40cd8148802f 0x2c3424b8c411a66 0xa341368477063a 0x1782013c0030f06)) (q (w 0x20422a81ad0132 0x1c143838df50116 0x1e0c013804d0256 0x4173828d002e) (w 0xc00a80470c8e 0xa000c19116da 0xa432340118022 0xa000c1910002))) (q (q (w 0x45b640158096 0x51a00bc3db0003 0xc2488041018e 0x123c01b8a2e8053) (w 0x37ec014865d1402 0x238446d8873000a 0x17ec62d80490e7a 0x109404b80e1017a)) (q (w 0xc7439886471bea 0xa3409b8cc5062e 0x16001800106b6 0x25aa014c7350001) (w 0x14014808711f2 0xc7466285fb18b6 0xc000835b062e 0x160c88b6d00ee)))) (q (q (q (w 0xa017c3170005 0xd9c0014037862a 0x1061ad80028073 0xa021c2c10005) (w 0x4c17f4047857e 0x12606980028027 0xa025c3010005 0x2e64001405780ae)) (q (w 0x17e3cd800280b7 0xa030c1770005 0x2c340014067919a 0x1ae621800280d3) (w 0xa036ccc50005 0x36a40014079996e 0x1fe061800280f7 0xa040c0810005))) (q (q (w 0x9ac0014083847a 0x2462bc80028113 0xa049cbeb0005 0x1440014099920e) (w 0x286136800280a3 0xa051c2dd0005 0x4ac00140a584de 0x2be0d28002814f)) (q (w 0x78a001c01d0005 0x224033830f0406 0x8c40b0805e803b 0x26c05282130f06) (w 0x8403f828d0102 0x4020800500a2 0xd14001801e80a3 0xe1c5c880250396))))) (q (q (q (q (w 0x104030804b0126 0x191c03780508007 0x25ac0598046803f 0x61400b8029010e) (w 0x7c62d8041000a 0x2db40c88001006e 0x16054800180ee 0x6200bc00101d9)) (q (w 0x5c2e2851110e6 0x6200fc0b5000a 0x25fa00ccdd1063e 0x37406640258baa) (w 0x2ac02283f506e6 0x2d6c05182e1075e 0xe441e8015003a 0x224016806b04fe))) (q (q (w 0xbc024805d0122 0x5600080a101ea 0xea00ec347008d 0xd1c04f40298002) (w 0xa402c81bf1afa 0xecc1d783790142 0x1400a80d500da 0x743a040298002)) (q (w 0x169449988ed16a2 0x1241d780290ac6 0xecc05080f5005e 0x1400a80d500da) (w 0x2bbc021401d8002 0xcc00880250c7a 0xbc00a801d0daa 0x46024805d0142)))) (q (q (q (w 0x2c7400480ad0019 0xdc04b804d0016 0x1402e80f5075e 0x419480110002) (w 0x1c1c24b808a8013 0xb404087831532 0xca4004805d051a 0xc10340098002)) (q (w 0x2e4404983db0396 0xb4020804b070e 0xe004805d0022 0x8414680810035) (w 0x201c1f581b70d76 0x1d4c46d884104f6 0xb340d08c3511c2 0x169459188ed189a))) (q (q (w 0x3d412d86c70d92 0x35c1d7808d01aa 0x2400183db0e6a 0x14000801700ba) (w 0x22005c0010652 0x2ac04a801907b6 0xebc008807d0016 0x5c00180d501ea)) (q (w 0x292001c001000a 0x104194805d0102 0x400180090f06 0x80c55a80788007) (w 0x16c04c804b0332 0x1b5404184e1015e 0x26001801100ba 0x402e800f0005)))))) (q (q (q (q (q (w 0x9cc02a802a8017 0xd4055818d094e 0x1cc08382ef0016 0x1f402e87310066) (w 0x1cb40d081530022 0x400480d50006 0x2d41bb805c8007 0x4c1c140098002)) (q (w 0xcb409184a5104a 0xde455387e9189a 0x1cc40f8afb112e 0x238446d88e50766) (w 0x20fc06b81a107b6 0x17410680b900a6 0x54c00480d5075e 0x23c05a85110ade))) (q (q (w 0x426b80f50006 0x43405a833b000a 0x1c4055400b8002 0x3541d7810d0016) (w 0x58c2b781530012 0xc04780b50a22 0x2e000800501ea 0x20fc0d081d11541)) (q (w 0xa3405c8053043e 0x3d4047805d006e 0x2c026800302c6 0x2d419d80050002) (w 0xa2c0e0400b8002 0x181c24b820f00d2 0xbc0d9852d14de 0x8a006c2c50f06)))) (q (q (q (w 0x1c141078df5035a 0xa34053807b0e0e 0x1341628783006e 0x2d419d805d001a) (w 0xca2006c0010016 0x2c02e802f004e 0x37d2007c001001a 0x1ec382820f00c6)) (q (w 0x17401b828d014e 0x13419d87830006 0x2c006800f016a 0x2e5c2e2400b8002) (w 0x7c07a4007800e 0xebc001808f0016 0x36000808d0e5a 0x3405a80310675))) (q (q (w 0x36000800500ba 0x4001809d011d 0x11dc1c48074801f 0x4c401e803f010a) (w 0x212008c1b3005e 0xc74142803f1a32 0x1d0c1a381c10786 0x2cc261887311c2)) (q (w 0x13c0d981630022 0x614017800f0f06 0x2c2b384a109f6 0x340048003011e) (w 0x2d2004c001000a 0xc04780f5000e 0x14000800d0016 0x29c6fa8704800f))))) (q (q (w 0xc7402b804d035a 0x1e0c02e8037051a 0x23843a183470676 0x56400680b510e6) (w 0x2c2b3800702c6 0x24003c003011e 0x23a004c0050002 0x24055800300ca)) (w 0x1400080070002 0x322 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h50 h52 h58 h59 h64 h96 h100 h114 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474191 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3522,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z937,(R Z4065 u100 100),Z937,Z937⟩,Z1772,Z2479⟩,⟨⟨(R u71 Z309 71),Z3724,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u96 Z1194 96),Z4155,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z2005,(R Z2726 u61 61)⟩,⟨⟨Z516,Z3901,Z516,Z516⟩,(R u96 Z1402 96),Z2226,(R Z2908 u116 116)⟩,⟨⟨(R u7 Z700 7),Z3977,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1553,Z2357,(R u96 Z3309 96)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3578,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1004,Z4084,Z1004,Z1004⟩,Z1866,(R u52 (R u50 Z2544 50) 52)⟩,⟨⟨(R u1 Z376 1),Z3780,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1235 57),(R u57 Z2070 57),(R u50 Z2770 50)⟩,⟨⟨Z553,Z3919,Z553,Z553⟩,(R u96 Z1418 96),Z2242,(R (R Z3103 u116 116) u123 123)⟩,⟨⟨Z746,Z4008,Z746,Z746⟩,(R u96 Z1615 96),Z2382,Z3335⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3620,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u6 Z1077 6),Z4113,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u6 Z1924 6),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z440,Z3839,Z440,Z440⟩,(R (R Z1319 u89 89) u122 122),(R Z2141 u58 58),Z2814⟩,⟨⟨Z616,Z3937,Z616,Z616⟩,(R Z1454 u61 61),(R Z2274 u100 100),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z806 1),Z4028,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 Z1635 96),Z2414,Z3386⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3689,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u7 Z1130 7),Z4131,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u7 Z1968 7),(R u52 (R u50 Z2663 50) 52)⟩,⟨⟨Z478,Z3876,Z478,Z478⟩,(R (R Z1372 u89 89) u123 123),Z2192,Z2849⟩,⟨⟨(R u70 Z661 70),Z3959,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1511 96),Z2331,(R Z3262 u123 123)⟩,⟨⟨Z882,Z4046,Z882,Z882⟩,(R u50 Z1696 50),Z2444,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3540,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z947,Z4069,Z947,Z947⟩,(R Z1794 u100 100),Z2485⟩,⟨⟨(R u71 Z313 71),Z3739,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1202,Z4160,Z1202,Z1202⟩,Z2022,Z2753⟩,⟨⟨Z524,Z3905,Z524,Z524⟩,(R u96 Z1406 96),Z2230,(R u57 Z2926 57)⟩,⟨⟨(R u7 Z706 7),Z3983,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1562 96),Z2362,Z3318⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3589,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1022,Z4088,Z1022,Z1022⟩,Z1883,(R u50 Z2551 50)⟩,⟨⟨(R u1 Z386 1),Z3789,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1280,(R u57 Z2078 57),Z2783⟩,⟨⟨Z571,Z3923,Z571,Z571⟩,Z1428,Z2253,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u96 Z771 96),Z4013,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1619 96),Z2388,Z3351⟩⟩,⟨⟨⟨Z161,Z3645,Z161,Z161⟩,⟨(R u70 Z1095 70),Z4118,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u70 Z1941 70),(R u52 (R u50 Z2650 50) 52)⟩,⟨⟨Z451,Z3858,Z451,Z451⟩,Z1328,Z2161,Z2821⟩,⟨⟨(R Z627 u69 69),Z3944,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1486,Z2280,(R Z3210 u122 122)⟩,⟨⟨(R u65 Z821 65),Z4032,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1639 96),Z2419,Z3413⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3697,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u71 Z1144 71),Z4136,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u7 Z1976 7),(R u52 Z2667 52)⟩,⟨⟨Z490,Z3880,Z490,Z490⟩,Z1377,(R Z2196 u59 59),(R u52 Z2860 52)⟩,⟨⟨(R u70 Z673 70),Z3963,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1519 96),Z2337,(R u96 Z3297 96)⟩,⟨⟨Z899,(R Z4051 u100 100),Z899,Z899⟩,(R u50 Z1705 50),(R Z2460 u64 64),Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z972,Z4074,Z972,Z972⟩,(R u52 Z1807 52),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3758,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u57 Z1220 57),Z4164,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z2035,(R u50 Z2759 50)⟩,⟨⟨Z530,Z3909,Z530,Z530⟩,Z1410,Z2234,Z3052⟩,⟨⟨(R u71 Z723 71),(R Z3992 u100 100),(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1566 96),Z2369,Z3322⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3596,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1053 u69 69),(R Z4104 u100 100),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1905,(R u50 Z2560 50)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3820,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1292 u58 58),Z2086,Z2794⟩,⟨⟨Z579,Z3929,Z579,Z579⟩,Z1433,Z2261,(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨(R u96 Z781 96),Z4018,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 Z1625 96),Z2394,Z3373⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3654,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u70 Z1103 70),Z4122,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u70 Z1949 70),(R u52 Z2655 52)⟩,⟨⟨Z460,Z3862,Z460,Z460⟩,Z1339,(R (R Z2167 u105 105) u122 122),Z2833⟩,⟨⟨(R u6 Z635 6),Z3948,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1491,(R Z2297 u61 61),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z845,Z4037,Z845,Z845⟩,(R u1 Z1653 1),Z2430,Z3424⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3708,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u71 Z1153 71),Z4141,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u71 Z1991 71),Z2704⟩,⟨⟨Z500,Z3884,Z500,Z500⟩,Z1384,(R (R Z2217 u105 105) u123 123),Z2887⟩,⟨⟨(R u70 Z679 70),Z3969,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1532,Z2342,Z3301⟩,⟨⟨Z909,Z4055,Z909,Z909⟩,(R (R Z1742 u100 100) u114 114),Z2466,Z3477⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3570,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1000 u116 116),Z4079,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R u52 Z1819 52),(R u57 Z2503 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3763,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1229 57),(R Z2059 u100 100),(R u50 Z2764 50)⟩,⟨⟨Z543,(R Z3915 u100 100),Z543,Z543⟩,(R u96 Z1414 96),Z2238,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨(R u71 Z730 71),Z3997,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1572,Z2377,Z3327⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3608,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u6 Z1063 6),(R Z4109 u100 100),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u6 Z1918 6),Z2639⟩,⟨⟨Z431,Z3830,Z431,Z431⟩,Z1307,Z2130,(R Z2804 u114 114)⟩,⟨⟨Z599,Z3933,Z599,Z599⟩,(R Z1450 u61 61),(R Z2270 u100 100),(R u125 Z3155 125)⟩,⟨⟨(R u1 Z795 1),Z4023,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1629 96),Z2409,Z3380⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3665,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u7 Z1124 7),Z4127,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1958,(R u52 (R u50 Z2659 50) 52)⟩,⟨⟨Z469,Z3868,Z469,Z469⟩,(R Z1348 u59 59),Z2177,Z2839⟩,⟨⟨(R u6 Z644 6),(R Z3955 u100 100),(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1505 u32 32),(R u125 Z2305 125),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u50 Z858 50),Z4042,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u65 Z1670 65),Z2435,Z3433⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3716,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1163,Z4145,Z1163,Z1163⟩,(R u71 Z2000 71),Z2713⟩,⟨⟨Z506,Z3897,Z506,Z506⟩,Z1391,(R (R Z2222 u105 105) u123 123),Z2899⟩,⟨⟨(R u7 Z691 7),Z3973,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1547,Z2348,(R u96 Z3305 96)⟩,⟨⟨Z929,Z4060,Z929,Z929⟩,Z1751,Z2472,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3524,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z939,Z4066,Z939,Z939⟩,Z1784,Z2482⟩,⟨⟨(R u71 Z310 71),Z3733,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1196,Z4156,Z1196,Z1196⟩,Z2011,(R u125 Z2728 125)⟩,⟨⟨Z519,Z3902,Z519,Z519⟩,Z1403,Z2227,Z2909⟩,⟨⟨(R u7 Z701 7),Z3979,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1555 u32 32),Z2358,(R u96 Z3310 96)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3579,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1013,Z4085,Z1013,Z1013⟩,Z1869,(R u52 (R u50 Z2545 50) 52)⟩,⟨⟨(R u1 Z377 1),Z3782,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1269,(R u57 Z2072 57),(R u50 Z2771 50)⟩,⟨⟨Z563,Z3920,Z563,Z563⟩,(R u96 Z1419 96),Z2243,(R (R Z3104 u116 116) u122 122)⟩,⟨⟨Z752,Z4009,Z752,Z752⟩,(R u96 Z1616 96),Z2383,Z3337⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3627,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,Z4114,Z1079,Z1079⟩,(R u6 Z1925 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z442,Z3840,Z442,Z442⟩,(R (R Z1320 u89 89) u122 122),(R Z2142 u58 58),Z2815⟩,⟨⟨Z619,Z3938,Z619,Z619⟩,(R u125 Z1458 125),(R Z2275 u100 100),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u1 Z808 1),Z4029,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u96 Z1636 96),Z2415,Z3388⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3690,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1132,Z4132,Z1132,Z1132⟩,(R u7 Z1971 7),(R u52 Z2664 52)⟩,⟨⟨Z480,Z3877,Z480,Z480⟩,(R Z1373 u123 123),(R Z2193 u59 59),Z2850⟩,⟨⟨(R u70 Z664 70),Z3960,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1512,Z2332,(R u96 Z3294 96)⟩,⟨⟨(R Z894 u114 114),Z4047,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1698,(R Z2456 u64 64),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3545,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z950,Z4071,Z950,Z950⟩,(R Z1795 u100 100),Z2486⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3746,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u96 Z1204 96),Z4161,(R u96 Z1204 96),(R u96 Z1204 96)⟩,Z2025,(R u50 Z2754 50)⟩,⟨⟨Z526,Z3906,Z526,Z526⟩,(R u96 Z1407 96),Z2231,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z714 71),Z3985,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1563 96),Z2366,Z3319⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3591,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z1027 u5 5),Z4089,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1889,(R u52 (R u50 Z2553 50) 52)⟩,⟨⟨(R u65 Z396 65),Z3801,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1281,(R u57 Z2080 57),Z2787⟩,⟨⟨Z574,Z3924,Z574,Z574⟩,Z1429,Z2255,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z772,Z4015,Z772,Z772⟩,(R u96 Z1621 96),Z2389,Z3352⟩⟩,⟨⟨⟨Z163,Z3651,Z163,Z163⟩,⟨(R u70 Z1097 70),Z4119,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u70 Z1944 70),(R u52 (R u50 Z2651 50) 52)⟩,⟨⟨Z453,Z3859,Z453,Z453⟩,Z1330,(R (R Z2164 u105 105) u122 122),Z2823⟩,⟨⟨(R Z628 u69 69),Z3945,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1487,Z2281,Z3211⟩,⟨⟨(R u65 Z824 65),Z4033,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1640,Z2421,Z3415⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3701,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u71 Z1146 71),Z4137,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u7 Z1977 7),Z2700⟩,⟨⟨Z493,Z3881,Z493,Z493⟩,Z1378,Z2201,Z2862⟩,⟨⟨(R u70 Z674 70),Z3964,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 Z1520 96),Z2339,Z3298⟩,⟨⟨Z900,Z4052,Z900,Z900⟩,(R u50 Z1707 50),(R Z2461 u64 64),Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z978,Z4075,Z978,Z978⟩,(R u52 Z1811 52),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3759,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u57 Z1223 57),Z4165,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z2040,(R u50 Z2760 50)⟩,⟨⟨Z531,Z3910,Z531,Z531⟩,Z1411,Z2235,(R u52 Z3072 52)⟩,⟨⟨(R u71 Z726 71),Z3993,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1567 96),Z2371,Z3323⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3602,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1055 u69 69),(R Z4105 u100 100),(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u6 Z1909 6),(R (R u50 Z2566 50) u58 58)⟩,⟨⟨Z421,Z3823,Z421,Z421⟩,(R Z1293 u58 58),Z2117,(R Z2800 u114 114)⟩,⟨⟨Z580,Z3930,Z580,Z580⟩,Z1434,Z2262,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R u96 Z784 96),(R Z4020 u100 100),(R u96 Z784 96),(R u96 Z784 96)⟩,(R u96 Z1626 96),Z2396,Z3375⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3656,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1105,Z4123,Z1105,Z1105⟩,(R u70 Z1950 70),(R u52 Z2656 52)⟩,⟨⟨Z463,Z3863,Z463,Z463⟩,(R Z1344 u59 59),(R (R Z2168 u105 105) u122 122),Z2835⟩,⟨⟨(R u6 Z638 6),Z3949,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1499,(R Z2299 u61 61),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z847,Z4038,Z847,Z847⟩,(R u1 Z1655 1),Z2432,Z3425⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3710,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u71 Z1155 71),Z4142,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u71 Z1993 71),Z2707⟩,⟨⟨Z501,Z3885,Z501,Z501⟩,Z1385,(R (R Z2219 u105 105) u123 123),Z2888⟩,⟨⟨Z682,Z3970,Z682,Z682⟩,Z1534,Z2343,Z3302⟩,⟨⟨Z913,Z4057,Z913,Z913⟩,(R (R Z1745 u100 100) u114 114),Z2468,Z3481⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1001 u116 116),Z4080,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1821,(R u57 Z2505 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3775,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1231 57),(R Z2060 u100 100),(R u50 Z2766 50)⟩,⟨⟨Z550,(R Z3916 u100 100),Z550,Z550⟩,Z1415,Z2239,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨(R u71 Z732 71),Z3999,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1578,Z2379,Z3328⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3610,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u6 Z1067 6),(R Z4110 u100 100),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u6 Z1920 6),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨Z433,Z3833,Z433,Z433⟩,Z1312,Z2135,Z2806⟩,⟨⟨(R Z601 u5 5),Z3934,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1451 u61 61),(R Z2271 u100 100),Z3158⟩,⟨⟨(R u1 Z798 1),Z4024,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1630 96),Z2410,Z3382⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3666,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u7 Z1126 7),Z4128,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u7 Z1962 7),(R u52 (R u50 Z2660 50) 52)⟩,⟨⟨Z473,Z3873,Z473,Z473⟩,Z1356,Z2185,Z2840⟩,⟨⟨(R u6 Z647 6),(R Z3956 u100 100),(R u6 Z647 6),(R u6 Z647 6)⟩,(R u96 Z1508 96),(R Z2324 u105 105),(R u125 Z3239 125)⟩,⟨⟨(R u50 Z860 50),Z4043,(R u50 Z860 50),(R u50 Z860 50)⟩,(R u65 Z1679 65),Z2436,Z3434⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3718,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1164,Z4146,Z1164,Z1164⟩,(R u71 Z2002 71),(R Z2721 u61 61)⟩,⟨⟨Z507,Z3898,Z507,Z507⟩,Z1395,Z2223,Z2900⟩,⟨⟨(R u7 Z694 7),Z3974,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1549,Z2351,(R u96 Z3306 96)⟩,⟨⟨Z931,Z4061,Z931,Z931⟩,Z1754,Z2473,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3531,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z942,Z4067,Z942,Z942⟩,Z1786,Z2483⟩,⟨⟨(R u71 Z311 71),Z3735,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u96 Z1198 96),Z4158,(R u96 Z1198 96),(R u96 Z1198 96)⟩,Z2016,Z2730⟩,⟨⟨Z521,Z3903,Z521,Z521⟩,Z1404,Z2228,(R Z2910 u116 116)⟩,⟨⟨(R u7 Z703 7),Z3981,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1559 u32 32),Z2359,Z3311⟩⟩,⟨⟨⟨Z35,Z3581,Z35,Z35⟩,⟨Z1017,Z4086,Z1017,Z1017⟩,(R Z1874 u5 5),(R u50 Z2547 50)⟩,⟨⟨(R u1 Z379 1),Z3786,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1275,(R u57 Z2074 57),Z2781⟩,⟨⟨Z564,Z3921,Z564,Z564⟩,(R u96 Z1420 96),Z2250,(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨(R Z760 u32 32),Z4010,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u96 Z1617 96),Z2385,Z3339⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3629,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1084,Z4115,Z1084,Z1084⟩,Z1926,(R u52 (R u50 Z2648 50) 52)⟩,⟨⟨Z443,Z3841,Z443,Z443⟩,(R Z1321 u122 122),(R Z2143 u58 58),Z2817⟩,⟨⟨Z622,Z3939,Z622,Z622⟩,(R Z1475 u89 89),Z2276,(R u125 Z3186 125)⟩,⟨⟨(R u1 Z811 1),Z4030,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1637 96),Z2416,Z3390⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3692,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u71 Z1139 71),Z4134,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u7 Z1973 7),(R u52 Z2665 52)⟩,⟨⟨Z481,Z3878,Z481,Z481⟩,(R (R Z1374 u89 89) u123 123),(R Z2194 u59 59),Z2856⟩,⟨⟨(R u70 Z667 70),Z3961,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1513,Z2333,Z3295⟩,⟨⟨(R Z896 u114 114),Z4048,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u50 Z1701 50),(R Z2458 u64 64),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3546,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z951,Z4072,Z951,Z951⟩,(R u52 Z1802 52),Z2487⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3749,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u96 Z1207 96),Z4162,(R u96 Z1207 96),(R u96 Z1207 96)⟩,Z2028,Z2755⟩,⟨⟨Z527,Z3907,Z527,Z527⟩,(R u96 Z1408 96),Z2232,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z717 71),Z3987,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1564 96),Z2367,Z3320⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3593,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1032,(R Z4102 u100 100),Z1032,Z1032⟩,(R Z1901 u69 69),(R u52 (R u50 Z2554 50) 52)⟩,⟨⟨(R u65 Z399 65),Z3803,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1283,(R u57 Z2081 57),Z2788⟩,⟨⟨Z576,Z3927,Z576,Z576⟩,Z1430,Z2256,(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨(R u96 Z775 96),Z4016,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1622 96),Z2390,Z3353⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3652,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u70 Z1100 70),Z4120,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u70 Z1946 70),(R u52 Z2653 52)⟩,⟨⟨Z457,Z3860,Z457,Z457⟩,Z1334,(R Z2165 u105 105),Z2824⟩,⟨⟨(R Z631 u69 69),Z3946,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1488,Z2283,Z3231⟩,⟨⟨(R u65 Z830 65),Z4034,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1647 1),Z2425,Z3417⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3703,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z1148 71),Z4138,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u7 Z1978 7),Z2701⟩,⟨⟨Z495,Z3882,Z495,Z495⟩,Z1379,Z2205,(R u52 Z2865 52)⟩,⟨⟨(R u70 Z676 70),Z3967,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 Z1522 96),Z2340,(R u96 Z3299 96)⟩,⟨⟨Z903,Z4053,Z903,Z903⟩,(R u50 Z1710 50),Z2462,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3568,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z998,Z4076,Z998,Z998⟩,(R u52 Z1813 52),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3760,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u57 Z1225 57),Z4166,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z2045,Z2761⟩,⟨⟨Z533,Z3911,Z533,Z533⟩,(R u96 Z1412 96),Z2236,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z727 71),Z3995,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1569 96),Z2372,Z3324⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3603,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1056 u69 69),(R Z4107 u100 100),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u6 Z1912 6),Z2594⟩,⟨⟨Z424,Z3824,Z424,Z424⟩,(R Z1294 u58 58),Z2121,(R Z2801 u114 114)⟩,⟨⟨Z590,Z3931,Z590,Z590⟩,Z1440,Z2265,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z787,Z4021,Z787,Z787⟩,(R u96 Z1627 96),Z2399,Z3376⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3661,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u7 Z1120 7),Z4124,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u70 Z1951 70),(R u52 Z2657 52)⟩,⟨⟨Z466,Z3864,Z466,Z466⟩,(R Z1345 u59 59),(R Z2169 u122 122),Z2837⟩,⟨⟨(R u6 Z641 6),Z3950,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1500,(R Z2300 u61 61),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u50 Z854 50),Z4039,(R u50 Z854 50),(R u50 Z854 50)⟩,(R u1 Z1659 1),Z2433,Z3427⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3713,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u71 Z1156 71),Z4143,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u71 Z1994 71),Z2710⟩,⟨⟨Z503,Z3895,Z503,Z503⟩,Z1389,(R (R Z2220 u105 105) u123 123),Z2889⟩,⟨⟨Z686,Z3971,Z686,Z686⟩,Z1545,Z2345,(R u96 Z3303 96)⟩,⟨⟨Z924,Z4058,Z924,Z924⟩,Z1746,Z2469,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3574,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1002 u116 116),Z4081,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1852,(R u57 Z2506 57)⟩,⟨⟨(R u1 Z370 1),Z3776,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1232 57),(R Z2062 u100 100),Z2767⟩,⟨⟨Z551,Z3917,Z551,Z551⟩,Z1416,Z2240,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z735,Z4005,Z735,Z735⟩,Z1586,Z2380,Z3331⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3611,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u6 Z1073 6),(R Z4111 u100 100),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u6 Z1921 6),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨Z434,Z3835,Z434,Z434⟩,(R (R Z1317 u89 89) u122 122),(R Z2138 u58 58),Z2808⟩,⟨⟨(R Z602 u5 5),Z3935,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1452 u61 61),Z2272,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z802 1),Z4026,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1633 96),Z2412,Z3384⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3670,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u7 Z1127 7),Z4129,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u7 Z1965 7),(R u52 (R u50 Z2661 50) 52)⟩,⟨⟨Z474,Z3874,Z474,Z474⟩,(R (R Z1370 u89 89) u123 123),Z2188,Z2841⟩,⟨⟨(R u6 Z650 6),Z3957,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 Z1509 96),Z2329,(R u125 Z3251 125)⟩,⟨⟨(R u50 Z863 50),Z4044,(R u50 Z863 50),(R u50 Z863 50)⟩,(R (R Z1687 u105 105) u113 113),Z2437,Z3437⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3719,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1176,Z4153,Z1176,Z1176⟩,(R u71 Z2003 71),(R Z2722 u61 61)⟩,⟨⟨Z510,Z3899,Z510,Z510⟩,(R Z1400 u32 32),Z2224,(R Z2906 u116 116)⟩,⟨⟨(R u7 Z695 7),Z3975,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1550,Z2354,Z3307⟩,⟨⟨Z933,Z4062,Z933,Z933⟩,Z1763,Z2474,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3539,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z945,Z4068,Z945,Z945⟩,Z1789,Z2484⟩,⟨⟨(R u71 Z312 71),Z3737,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u96 Z1200 96),Z4159,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z2019,(R Z2749 u113 113)⟩,⟨⟨Z522,Z3904,Z522,Z522⟩,Z1405,Z2229,(R Z2911 u116 116)⟩,⟨⟨(R u7 Z704 7),Z3982,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1561 96),Z2360,Z3317⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3585,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1019,Z4087,Z1019,Z1019⟩,(R Z1875 u5 5),(R u50 Z2548 50)⟩,⟨⟨(R u1 Z383 1),Z3787,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1277,(R u57 Z2076 57),Z2782⟩,⟨⟨Z566,Z3922,Z566,Z566⟩,Z1421,Z2252,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R Z763 u32 32),Z4011,(R Z763 u32 32),(R Z763 u32 32)⟩,(R u96 Z1618 96),Z2387,Z3341⟩⟩,⟨⟨⟨Z141,Z3642,Z141,Z141⟩,⟨(R u70 Z1089 70),Z4117,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u70 Z1935 70),(R u52 (R u50 Z2649 50) 52)⟩,⟨⟨Z450,Z3854,Z450,Z450⟩,Z1322,Z2158,Z2820⟩,⟨⟨Z625,Z3943,Z625,Z625⟩,Z1481,Z2278,(R u125 Z3194 125)⟩,⟨⟨Z814,Z4031,Z814,Z814⟩,(R u96 Z1638 96),Z2418,Z3412⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3696,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1142 71),Z4135,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u7 Z1974 7),(R u52 Z2666 52)⟩,⟨⟨Z484,Z3879,Z484,Z484⟩,Z1375,(R Z2195 u59 59),Z2859⟩,⟨⟨(R u70 Z670 70),Z3962,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1518 96),Z2335,Z3296⟩,⟨⟨Z898,Z4049,Z898,Z898⟩,Z1704,(R Z2459 u64 64),Z3446⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3563,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u52 Z960 52),Z4073,(R u52 Z960 52),(R u52 Z960 52)⟩,(R u52 Z1805 52),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3756,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1212,Z4163,Z1212,Z1212⟩,Z2034,(R u50 Z2758 50)⟩,⟨⟨Z528,Z3908,Z528,Z528⟩,Z1409,Z2233,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z720 71),(R Z3991 u100 100),(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1565 96),Z2368,Z3321⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3595,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1051 u69 69),(R Z4103 u100 100),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1903 u69 69),(R u52 (R u50 Z2557 50) 52)⟩,⟨⟨(R u65 Z405 65),Z3805,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1291 u58 58),(R u57 Z2083 57),Z2793⟩,⟨⟨Z578,Z3928,Z578,Z578⟩,Z1431,Z2259,(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨(R u96 Z777 96),Z4017,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1624 96),Z2392,Z3372⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3653,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u70 Z1102 70),Z4121,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u70 Z1947 70),(R u52 Z2654 52)⟩,⟨⟨Z459,Z3861,Z459,Z459⟩,Z1336,(R (R Z2166 u105 105) u122 122),Z2829⟩,⟨⟨Z633,Z3947,Z633,Z633⟩,Z1490,Z2287,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4036 u100 100),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u1 Z1650 1),Z2427,Z3422⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3707,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u71 Z1152 71),Z4139,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u71 Z1988 71),Z2703⟩,⟨⟨Z496,Z3883,Z496,Z496⟩,Z1383,Z2214,(R u52 Z2866 52)⟩,⟨⟨(R u70 Z677 70),Z3968,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 Z1523 96),Z2341,(R u96 Z3300 96)⟩,⟨⟨Z907,Z4054,Z907,Z907⟩,Z1724,Z2465,Z3473⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3569,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z999 u116 116),(R Z4078 u100 100),(R Z999 u116 116),(R Z999 u116 116)⟩,(R u52 Z1816 52),(R u57 Z2499 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3762,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u57 Z1226 57),Z4167,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z2051,Z2762⟩,⟨⟨Z534,Z3912,Z534,Z534⟩,(R u96 Z1413 96),Z2237,Z3097⟩,⟨⟨(R u71 Z729 71),Z3996,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1570 96),Z2374,Z3325⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3606,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1057,(R Z4108 u100 100),Z1057,Z1057⟩,(R u6 Z1915 6),(R Z2620 u59 59)⟩,⟨⟨Z425,Z3825,Z425,Z425⟩,(R Z1295 u58 58),Z2124,(R Z2802 u114 114)⟩,⟨⟨Z596,Z3932,Z596,Z596⟩,Z1445,Z2268,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z792,Z4022,Z792,Z792⟩,(R u96 Z1628 96),Z2401,Z3378⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3663,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u7 Z1122 7),Z4126,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1952,(R u52 (R u50 Z2658 50) 52)⟩,⟨⟨Z468,Z3866,Z468,Z468⟩,(R Z1346 u59 59),Z2170,Z2838⟩,⟨⟨(R u6 Z642 6),Z3951,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1502 u32 32),(R Z2302 u61 61),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z856,Z4040,Z856,Z856⟩,Z1661,Z2434,Z3432⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3715,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1158,Z4144,Z1158,Z1158⟩,(R u71 Z1997 71),Z2712⟩,⟨⟨Z504,Z3896,Z504,Z504⟩,Z1390,(R Z2221 u123 123),Z2895⟩,⟨⟨(R u7 Z688 7),Z3972,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1546,Z2346,Z3304⟩,⟨⟨Z928,Z4059,Z928,Z928⟩,Z1748,Z2470,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3575,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1003 u116 116),Z4082,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1860,(R u52 (R u50 Z2542 50) 52)⟩,⟨⟨(R u1 Z373 1),Z3778,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1234 57),(R u57 Z2067 57),Z2768⟩,⟨⟨Z552,Z3918,Z552,Z552⟩,Z1417,Z2241,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z739,Z4007,Z739,Z739⟩,(R u96 Z1614 96),Z2381,Z3333⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3613,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u6 Z1076 6),(R Z4112 u100 100),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u6 Z1923 6),(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨Z437,Z3837,Z437,Z437⟩,(R (R Z1318 u89 89) u122 122),(R Z2140 u58 58),Z2811⟩,⟨⟨Z607,Z3936,Z607,Z607⟩,(R Z1453 u61 61),(R Z2273 u100 100),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z804 1),Z4027,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1634 96),Z2413,Z3385⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3675,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u7 Z1129 7),Z4130,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u7 Z1967 7),(R u52 (R u50 Z2662 50) 52)⟩,⟨⟨Z477,Z3875,Z477,Z477⟩,(R (R Z1371 u89 89) u123 123),(R Z2191 u59 59),Z2845⟩,⟨⟨(R u6 Z651 6),Z3958,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u96 Z1510 96),Z2330,(R u125 Z3253 125)⟩,⟨⟨Z873,Z4045,Z873,Z873⟩,Z1693,Z2439,Z3439⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3722,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1187 u32 32),Z4154,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u71 Z2004 71),(R Z2725 u61 61)⟩,⟨⟨Z513,Z3900,Z513,Z513⟩,(R Z1401 u32 32),Z2225,(R Z2907 u116 116)⟩,⟨⟨(R u7 Z697 7),Z3976,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1552,Z2356,(R u96 Z3308 96)⟩,⟨⟨Z935,Z4063,Z935,Z935⟩,Z1769,Z2476,Z3521⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
