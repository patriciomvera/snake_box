import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s1829357 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 1908841) (lf 141841429446674) (lf 141841429446674)) (node (lf 8560118009301034123400) (lf 1818814) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 846779546229620890) (lf 116560312827956) (lf 846779546229620890) (lf 846779546229620890)) (lf 1008921229322191048)) (node (node (lf 10403094675) (lf 68727060930667) (lf 10403094675) (lf 10403094675)) (node (lf 12684992677) (lf 3506497) (lf 12684992677) (lf 12684992677)) (node (lf 1564735) (lf 123158724870216) (lf 1564735) (lf 1564735)) (lf 6510288969)) (node (node (lf 50031738707987) (lf 16175194287) (lf 50031738707987) (lf 50031738707987)) (node (lf 1466515) (lf 3539297) (lf 1466515) (lf 1466515)) (lf 106115557171377) (lf 53332555816989)) (node (node (lf 14966841503) (lf 1859795) (lf 14966841503) (lf 14966841503)) (node (lf 35737953542185) (lf 109961363914776) (lf 35737953542185) (lf 35737953542185)) (lf 14832771277) (lf 14967070879))) (node (node (node (lf 13020446866) (lf 1908937) (lf 13020446866) (lf 13020446866)) (node (lf 102816082665643) (lf 3219847) (lf 102816082665643) (lf 102816082665643)) (node (lf 68723839311931) (lf 128654940913716) (lf 68723839311931) (lf 68723839311931)) (lf 14698569875)) (node (node (lf 46732801155093) (lf 139104127639725) (lf 46732801155093) (lf 46732801155093)) (node (lf 11745452199) (lf 3424597) (lf 11745452199) (lf 11745452199)) (node (lf 12953575611) (lf 1736788) (lf 12953575611) (lf 12953575611)) (lf 14564368585)) (node (node (lf 981886983818403986) (lf 1958095) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1387141674337476628) (lf 3482023) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 13490512067) (lf 139103053766869)) (node (node (lf 53330676293661) (lf 1900760) (lf 53330676293661) (lf 53330676293661)) (node (lf 1515701) (lf 128653061865496) (lf 1515701) (lf 1515701)) (lf 14966989007) (lf 12986944728738332016672))) (node (node (node (lf 1417373) (lf 16175145129) (lf 1417373) (lf 1417373)) (node (lf 1053937981860438178) (lf 3211535) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 68723839311925) (lf 131953878499386) (lf 68723839311925) (lf 68723839311925)) (lf 1531274456747122708)) (node (node (lf 954862087519273109) (lf 1135037413930401964) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16040583343) (lf 3391835) (lf 16040583343) (lf 16040583343)) (node (lf 12819325087) (lf 123159932829786) (lf 12819325087) (lf 12819325087)) (lf 1794139)) (node (node (lf 12684861589) (lf 13577312605488510795824) (lf 12684861589) (lf 12684861589)) (node (lf 828761849185206420) (lf 3416479) (lf 828761849185206420) (lf 828761849185206420)) (lf 8560226109437932765320) (lf 8265136760400524181660)) (node (node (lf 29139809902627) (lf 208915598770268) (lf 29139809902627) (lf 29139809902627)) (node (lf 12416622761) (lf 109962437656616) (lf 12416622761) (lf 12416622761)) (lf 14966972615) (lf 1859747))) (node (node (node (lf 148439304618014) (lf 1071986469458690218) (lf 148439304618014) (lf 148439304618014)) (node (lf 15906218155) (lf 3506485) (lf 15906218155) (lf 15906218155)) (node (lf 139100905971885) (lf 1572928) (lf 139100905971885) (lf 139100905971885)) (lf 1777753)) (node (node (lf 18143619768341) (lf 1974511) (lf 18143619768341) (lf 18143619768341)) (node (lf 1482931) (lf 3440993) (lf 1482931) (lf 1482931)) (node (lf 11806208975238779568176) (lf 138553498501216) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 999919527894007962)) (node (node (lf 12819095707) (lf 1085498367919587536) (lf 12819095707) (lf 12819095707)) (node (lf 104465954128022) (lf 3383707) (lf 104465954128022) (lf 104465954128022)) (lf 1053955576194228418) (lf 6376087583)) (node (node (lf 1384615) (lf 16980476092) (lf 1384615) (lf 1384615)) (node (lf 1414164371881812010) (lf 1376296) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 62128917192783) (lf 130857454813350)))) (node (node (node (node (lf 1335443) (lf 62129453998121) (lf 1335443) (lf 1335443)) (node (lf 58827831877675) (lf 15973728446) (lf 58827831877675) (lf 58827831877675)) (node (lf 855786745484361882) (lf 119858847760436) (lf 855786745484361882) (lf 855786745484361882)) (lf 14295916739)) (node (node (lf 10403111059) (lf 62129722712109) (lf 10403111059) (lf 10403111059)) (node (lf 15906349229) (lf 3522881) (lf 15906349229) (lf 15906349229)) (node (lf 35738356244527) (lf 1638472) (lf 35738356244527) (lf 35738356244527)) (lf 6510288921)) (node (node (lf 102815008776339) (lf 1958123) (lf 102815008776339) (lf 102815008776339)) (node (lf 12550824099) (lf 3359083) (lf 12550824099) (lf 12550824099)) (lf 15235326147) (lf 68725718605909)) (node (node (lf 35736342749209) (lf 1859763) (lf 35736342749209) (lf 35736342749209)) (node (lf 35737953542169) (lf 116558433779736) (lf 35737953542169) (lf 35737953542169)) (lf 15906513101) (lf 1008928926708908190))) (node (node (node (lf 11275534473) (lf 1908905) (lf 11275534473) (lf 11275534473)) (node (lf 102815948431523) (lf 3547567) (lf 102815948431523) (lf 102815948431523)) (node (lf 33539064504365) (lf 131953475846196) (lf 33539064504365) (lf 33539064504365)) (lf 981901281160872082)) (node (node (lf 46732801187861) (lf 139104396091597) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452267) (lf 3490133) (lf 16040452267) (lf 16040452267)) (node (lf 1581247) (lf 128657088397396) (lf 1581247) (lf 1581247)) (lf 14564368537)) (node (node (lf 10537361557) (lf 1958063) (lf 10537361557) (lf 10537361557)) (node (lf 1387139475112755220) (lf 3449251) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 13893181639) (lf 139103322218653)) (node (node (lf 53330676293657) (lf 1900728) (lf 53330676293657) (lf 53330676293657)) (node (lf 1581241) (lf 131951596797976) (lf 1581241) (lf 1581241)) (lf 16040730831) (lf 123709890961617))) (node (node (node (lf 1679517) (lf 15638012073) (lf 1679517) (lf 1679517)) (node (lf 90673421238059478307651620) (lf 3408159) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 139100906021037) (lf 109964048269376) (lf 139100906021037) (lf 139100906021037)) (lf 990910679573217476)) (node (node (lf 2080579607) (lf 1957999) (lf 2080579607) (lf 2080579607)) (node (lf 62125695672361) (lf 3440987) (lf 62125695672361) (lf 62125695672361)) (node (lf 1564847) (lf 1785946) (lf 1564847) (lf 1564847)) (lf 1558297154291458122)) (node (node (lf 14832607389) (lf 13577312605488242360368) (lf 14832607389) (lf 14832607389)) (node (lf 12416606375) (lf 3441021) (lf 12416606375) (lf 12416606375)) (lf 58829979623499) (lf 9298167940976811278492)) (node (node (lf 29140078370853) (lf 208915598770236) (lf 29140078370853) (lf 29140078370853)) (node (lf 12416622745) (lf 116559507521576) (lf 12416622745) (lf 12416622745)) (lf 16040714439) (lf 15772442787))) (node (node (node (lf 1433759) (lf 1062978719843958954) (lf 1433759) (lf 1433759)) (node (lf 11879686309) (lf 3391803) (lf 11879686309) (lf 11879686309)) (node (lf 139100905971869) (lf 128655746220096) (lf 139100905971869) (lf 139100905971869)) (lf 6510288981)) (node (node (lf 119307280507029) (lf 16175194319) (lf 119307280507029) (lf 119307280507029)) (node (lf 12148170915) (lf 3473761) (lf 12148170915) (lf 12148170915)) (node (lf 11806208975238779568160) (lf 1917034) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 1810525)) (node (node (lf 14966579355) (lf 1085498367919587504) (lf 14966579355) (lf 14966579355)) (node (lf 101167016493206) (lf 92369177608216) (lf 101167016493206) (lf 101167016493206)) (lf 7315497029) (lf 15101321423)) (node (node (lf 1368227) (lf 16980345020) (lf 1368227) (lf 1368227)) (node (lf 1414164371881811994) (lf 131952670539816) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 62128917192781) (lf 127558517047462)))) (node (node (node (node (lf 1597587) (lf 1974505) (lf 1597587) (lf 1597587)) (node (lf 58827831894059) (lf 15973728446) (lf 58827831894059) (lf 58827831894059)) (node (lf 1548349) (lf 123157382692916) (lf 1548349) (lf 1548349)) (lf 14295916691)) (node (node (lf 7748434236364146507923) (lf 139104396091627) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819243183) (lf 3375445) (lf 12819243183) (lf 12819243183)) (node (lf 35738356244511) (lf 119860995244116) (lf 35738356244511) (lf 35738356244511)) (lf 53332287332377)) (node (node (lf 120407194820755) (lf 16040943823) (lf 120407194820755) (lf 120407194820755)) (node (lf 12550824083) (lf 3408241) (lf 12550824083) (lf 12550824083)) (lf 1613893) (lf 68725987057749)) (node (node (lf 53330676293663) (lf 1728691) (lf 53330676293663) (lf 53330676293663)) (node (lf 31339638497305) (lf 123155503644696) (lf 31339638497305) (lf 31339638497305)) (lf 15906611405) (lf 12986944728738600517712))) (node (node (node (lf 13423018121) (lf 15638012073) (lf 13423018121) (lf 13423018121)) (node (lf 129205167022243) (lf 3178765) (lf 129205167022243) (lf 129205167022243)) (node (lf 68723570860085) (lf 1523770) (lf 68723570860085) (lf 68723570860085)) (lf 1744981)) (node (node (lf 117110136283283) (lf 139104396091565) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226791) (lf 3424599) (lf 12819226791) (lf 12819226791)) (node (lf 1564859) (lf 131955623329876) (lf 1564859) (lf 1564859)) (lf 14564270233)) (node (node (lf 12684861595) (lf 13577312605488510992464) (lf 12684861595) (lf 12684861595)) (node (lf 846777897163571364) (lf 3187075) (lf 846777897163571364) (lf 846777897163571364)) (lf 119311039013063) (lf 139103053717709)) (node (node (lf 11476967587) (lf 1769656) (lf 11476967587) (lf 11476967587)) (node (lf 1515689) (lf 98967321215016) (lf 1515689) (lf 1515689)) (lf 14966972619) (lf 1925347))) (node (node (node (lf 1679533) (lf 1630363545496281130) (lf 1679533) (lf 1679533)) (node (lf 11611234469) (lf 3440941) (lf 11611234469) (lf 11611234469)) (node (lf 139100906021021) (lf 116561118134336) (lf 139100906021021) (lf 139100906021021)) (lf 990909030104334484)) (node (node (lf 10671562903) (lf 62129856929839) (lf 10671562903) (lf 10671562903)) (node (lf 62126769446953) (lf 3375457) (lf 62126769446953) (lf 62126769446953)) (node (lf 1564831) (lf 138553095848026) (lf 1564831) (lf 1564831)) (lf 1558297154291458074)) (node (node (lf 86441664369572614550798358) (lf 13577312604388730732592) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819308711) (lf 3506557) (lf 12819308711) (lf 12819308711)) (lf 58829979607107) (lf 1826911)) (node (node (lf 94569275629730) (lf 208915598639164) (lf 94569275629730) (lf 94569275629730)) (node (lf 12416524441) (lf 119858042454056) (lf 12416524441) (lf 12416524441)) (lf 16040845519) (lf 16040927399))) (node (node (node (lf 1695919) (lf 1071985919098699946) (lf 1695919) (lf 1695919)) (node (lf 12685025453) (lf 3408193) (lf 12685025453) (lf 12685025453)) (node (lf 7084401006900703232156) (lf 131954281152576) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 5973385289)) (node (node (lf 50031738724379) (lf 16175194287) (lf 50031738724379) (lf 50031738724379)) (node (lf 1532083) (lf 3490145) (lf 1532083) (lf 1532083)) (node (lf 11806208974138999439392) (lf 1966192) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 53332555817045)) (node (node (lf 12819095703) (lf 1085498367650955440) (lf 12819095703) (lf 12819095703)) (node (lf 104465954029718) (lf 98966247473176) (lf 104465954029718) (lf 104465954029718)) (lf 14832738507) (lf 15101321375)) (node (node (lf 1433767) (lf 1949918) (lf 1433767) (lf 1433767)) (node (lf 855787295844221098) (lf 105565196386356) (lf 855787295844221098) (lf 855787295844221098)) (lf 62128917192777) (lf 130857454583974)))) (node (node (node (node (lf 1597603) (lf 16175145161) (lf 1597603) (lf 1597603)) (node (lf 58827831861283) (lf 3162371) (lf 58827831861283) (lf 58827831861283)) (node (lf 35738222026805) (lf 1474612) (lf 35738222026805) (lf 35738222026805)) (lf 14698569923)) (node (node (lf 1220629) (lf 139104127639757) (lf 1220629) (lf 1220629)) (node (lf 16040468655) (lf 3391829) (lf 16040468655) (lf 16040468655)) (node (lf 12953575611) (lf 123159530176596) (lf 12953575611) (lf 12953575611)) (lf 15101272277)) (node (node (lf 981871590655615122) (lf 16040943791) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1387141674337476644) (lf 3457393) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 1630279) (lf 53332555767837)) (node (node (lf 53328528777241) (lf 15168323762) (lf 53328528777241) (lf 53328528777241)) (node (lf 35737953443865) (lf 1245208) (lf 35737953443865) (lf 35737953443865)) (lf 1695823) (lf 12986944728738600517664))) (node (node (node (lf 147339658756124) (lf 16175145161) (lf 147339658756124) (lf 147339658756124)) (node (lf 837765199746654370) (lf 3195149) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 35738221977645) (lf 128655343566906) (lf 35738221977645) (lf 35738221977645)) (lf 1531274456747122756)) (node (node (lf 810733705035423890) (lf 1080994218401956012) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 16040452263) (lf 3359067) (lf 16040452263) (lf 16040452263)) (node (lf 12819325103) (lf 138552693194836) (lf 12819325103) (lf 12819325103)) (lf 1008925627771322520)) (node (node (lf 14832345243) (lf 13577312605488510992432) (lf 14832345243) (lf 14832345243)) (node (lf 846777897163571348) (lf 3391869) (lf 846777897163571348) (lf 846777897163571348)) (lf 8560262142083443769540) (lf 139103053717661)) (node (node (lf 15235063971) (lf 15571026104) (lf 15235063971) (lf 15235063971)) (node (lf 1515673) (lf 105564391079976) (lf 1515673) (lf 1515673)) (lf 16040714443) (lf 1859779))) (node (node (node (lf 13691617436) (lf 1071986469458690250) (lf 13691617436) (lf 13691617436)) (node (lf 12684992683) (lf 3424565) (lf 12684992683) (lf 12684992683)) (node (lf 139101174472861) (lf 123158187999296) (lf 139101174472861) (lf 139101174472861)) (lf 1540282755513368598)) (node (node (lf 86871620378770) (lf 16175194347) (lf 86871620378770) (lf 86871620378770)) (node (lf 864788446912544936) (lf 3408225) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1581121) (lf 1835104) (lf 1581121) (lf 1581121)) (lf 999920078253867162)) (node (node (lf 10671579287) (lf 132507192107185) (lf 10671579287) (lf 10671579287)) (node (lf 104465954128038) (lf 3539325) (lf 104465954128038) (lf 104465954128038)) (lf 981897982156300482) (lf 6510338139)) (node (node (lf 98967590576290) (lf 16980476124) (lf 98967590576290) (lf 98967590576290)) (node (lf 34638576050203) (lf 123156577386536) (lf 34638576050203) (lf 34638576050203)) (lf 1712209) (lf 130857454813382))) (node (node (node (lf 13825851550) (lf 1941613) (lf 13825851550) (lf 13825851550)) (node (lf 15906250925) (lf 3440961) (lf 15906250925) (lf 15906250925)) (node (lf 9298023808193998979228) (lf 116561655005256) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 5973385241)) (node (node (lf 50031738740763) (lf 16175194319) (lf 50031738740763) (lf 50031738740763)) (node (lf 1466531) (lf 3514795) (lf 1466531) (lf 1466531)) (node (lf 106115691389105) (lf 2064508) (lf 106115691389105) (lf 106115691389105)) (lf 68725987057755)) (node (node (lf 14966579351) (lf 1085497268139327664) (lf 14966579351) (lf 14966579351)) (node (lf 104465551376534) (lf 105563317338136) (lf 104465551376534) (lf 104465551376534)) (lf 15906480331) (lf 14967070927)) (node (node (lf 8560118005452542083208) (lf 1949886) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 855787295844221082) (lf 109963242962996) (lf 855787295844221082) (lf 855787295844221082)) (lf 132505178595529) (lf 130857051930790)))))
set_option maxRecDepth 65536 in
private def p1829357 : Prog := (q (q (q (q (q (q (q (q (w 0xd06131807903f5 0x89e1148227002d 0x3c14382cd0519 0xa2414740018002) (w 0x5a007c291001e 0x86410e80a302be 0x8a608a822682bf 0x9f2143c1ed04cd)) (q (w 0x2c400f4289847e 0xa3e16c82c2851b 0x86a0b9c1730519 0x14c0e9815d02ca) (w 0x2e407480da851b 0xb0e075826c8523 0x9d2166c0eb04d5 0x3c41374343837e))) (q (q (w 0xd1616882a681e3 0xaac14cc2bf0531 0x3b413540cb8196 0xd2609580dc868f) (w 0x9fa167c2d1059d 0x42413a434b8472 0x2e407480d8869b 0xd46124827c869f)) (q (w 0x9a21a9c0bd01b1 0x8b400b420f841e 0xd5e074826c86ab 0xd0a056c0ad003d) (w 0x4b407f410d821a 0x49c1a94343817a 0x8ae115835486a7 0xada1aac20904d1)))) (q (q (q (w 0x9f2153c2a705a2 0xb2c15643598472 0xd6e104826e855b 0x9721aec12b0501) (w 0x9720bfc23f02fe 0x80c17c423f847a 0x8c21afc33d0646 0x72e0b280170396)) (q (w 0x2040c0790101 0x6020815502a6 0x21c0da81b3007a 0xa406440418106) (w 0x21e01481908107 0x9aa007c00f0031 0x5f41264019840a 0x3a405c80cc82a7))) (q (q (w 0x55614582a2819b 0x7fa118c07b03f5 0x75c0f241ff80f6 0xa2e05a824e849b) (w 0x792151c06b03cd 0x694151436182fa 0xd8e11082708547 0x62a15ec2bf0579)) (q (w 0x3220c5c003000e 0xb1a064c2ab0532 0x6841b042998592 0x10602082148557) (w 0x9f210ac02301fd 0xb2c15442bf8486 0xd8605a82548553 0x6021b2c12f04fd))))) (q (q (q (q (w 0x42418d416382c6 0x5408e430f861e 0x73400b43678026 0x2ac0484369839e) (w 0x8c60f882308157 0x8be0098011045d 0x35a1b5c07b01bd 0x1340af436d80f2)) (q (w 0xb120afc10301fa 0x93e1278273059e 0x852139c0bd06d9 0x23407e4215818a) (w 0xdc60df827086df 0xb1e16382c90575 0x3fa164c1bf0649 0xb2c14b437380b6))) (q (q (w 0x96c0b5825e852f 0x5d40b4825c82d7 0xdd600a811e8597 0xdde03580e30275) (w 0x1521b5c0bf06d5 0xa5404940558526 0xa4e16c82ae8127 0xac214ac2d10535)) (q (w 0x39c09e429b85a2 0x26410e413d80d6 0x28403a4099842e 0xcea03ac0d1019e) (w 0x23a050c33d0442 0x740b6821d0132 0x5ec0bc800e8133 0x57e046815e82db)))) (q (q (q (w 0x5e619381d70649 0x9aa0bdc1d70605 0xa3c020421781de 0x75c19940418526) (w 0x6ac077826c843b 0x2d40708138851f 0xabe0de81908273 0xac60cd81a1063d)) (q (w 0xac4193819d0641 0x74602981d0833b 0x31a158c0b50279 0x69404340c780e6) (w 0x32e01480cb034b 0x9e211bc23703ed 0x19409d4227844e 0x6b41aa4065820e))) (q (q (w 0xb260e282c88277 0xba168c2950539 0x92010c04b0042 0xf40da402580b6) (w 0xf60838376805f 0x4e2017c1c1005d 0xa4c15a4139820e 0xc0e0d6835a85b3)) (q (w 0x472059c0b304a9 0x38c041411d8146 0x1e4076807e8107 0x7bc0f8800880ff) (w 0xc8607480d684ab 0x3f211bc1ed046d 0x25c0814325825a 0x46c00b435b81fe)))))) (q (q (q (q (q (w 0xa9c0f341198232 0x46e0cd806b010e 0xa22136c0f504d9 0x75c155437783b6) (w 0x196092806483af 0xa40cf80c9010d 0x21e08780c68053 0x31e05a817d04a5)) (q (w 0x93a064c1c304e9 0x1fa087c0b50222 0x754140407f8416 0xdee02b803686f3) (w 0x23a1bec24304fd 0x6a41aa408f812a 0x1a40e381e6812b 0x1a4153819080d3))) (q (q (w 0x3c2015c19b0056 0xb4407c40698416 0x3e6108834681e3 0xc60d681a90061) (w 0xda108c0b90641 0x3a41354215842a 0x9aa168c209054f 0x4a413f43218416)) (q (w 0x3d607a83208253 0xd5605e812d01ad 0x3fc06f80570429 0x8c1bd4215825a) (w 0x1b6036808e86f7 0x262047c0bd0649 0x384043409982ea 0x2be057801e810f)))) (q (q (q (w 0x2ba192c05d02e5 0x14408f437f80be 0xc9c0e1833080a3 0x66c12641c38592) (w 0x5660ae8158849b 0x920aec24b0509 0x96131826100be 0x7e2131c06106e5)) (q (w 0x36e06d81fb064a 0x5440a781ad0015 0x52c0fe400b8412 0x44c04580fc8297) (w 0x166023801700b2 0x5a093c12701ad 0x9fa08ac1150226 0x4cc13f414f8496))) (q (q (w 0x9aa0d6c24102a3 0x6a410742858412 0x6a4076826e841f 0x4cc06b426f8426) (w 0x5c413e407d80fa 0xc9616783708593 0x2da127c0b5049d 0x27e12e8259013e)) (q (w 0x8ee11d823d003d 0xd609a803501b9 0x99a06ec2490295 0x4cc0a7414b83e2) (w 0x8340a48340829f 0x65401d81928293 0x64e09a801e8077 0x90413f420d8266))))) (q (q (q (q (w 0x98c04b80908483 0x25e02d80bd0206 0x862131c13504fd 0x15c081433183da) (w 0x77c1a8434180ba 0x66c0cf82e486e3 0xb8c0d183268337 0x28419f419b8336)) (q (w 0xb9605a8318833f 0x44618c8111060d 0x3ea068c0b901a1 0xb9417c40fb820e) (w 0xbcc158831485cb 0x8c00442b185c6 0xc441a6831c8047 0x9d4138830f0442))) (q (q (w 0x99c03780748443 0x1be05c80e901a2 0x346061808d0205 0xaaa13ac0c306dd) (w 0x42412742ab857a 0x7cc061815e849f 0x22604480fc82bf 0x2c614080b10325)) (q (w 0x3f618e81070615 0xbae196802905d5 0xbaa187c1550561 0xc2c18e80fd01c2) (w 0x97a07ec2fb0622 0x6020b2c16502c2 0x7fa175c25f02d6 0x6f412641f183e2)))) (q (q (q (w 0xae0e3802a83ff 0x12204bc01b012d 0x18404b404980b2 0x126001804880b3) (w 0x96a04bc213068d 0xb9a0b1c25d02c6 0x79a041c3190106 0x4c4140406780ce)) (q (w 0xd6c04841c783c2 0x28e051811e8427 0x5660dc8159036d 0x97c12c80a7016d) (w 0x7ec05781f6814f 0x6de0768272815f 0x2bc056817303f1 0x61c0c48008815b))) (q (q (w 0x22e0458100815f 0xca2009c01306e9 0x84c08140838106 0x6c00480c50203) (w 0x5ce1a8801e818b 0x61e19382b10659 0x5760b9812f02b9 0x77c00f824b06c9)) (q (w 0x3cc181415d82ba 0x5760e3815c82e7 0xdb20c4c20b068d 0x36e03c80ed01b6) (w 0xb6a0dcc1ab04d9 0x2c413e40e181c2 0x2fc0a540b186e2 0x77c0a7801e838f))))))) (q (q (q (q (q (q (w 0xa02058c0b103c2 0x82c13441df8326 0x116022815883c3 0x22208ec22f0239) (w 0x4f418c4089825e 0xcdc17382f905ca 0x1e406e412f867a 0x14022801e80f3)) (q (w 0x9ec08e8276808b 0x3a405c807c81bb 0x47603582e080fb 0x48c04280f10271) (w 0xd440ef4085820e 0x3ee14a80fa81e3 0xbe209ec12d0501 0x78c1414159849e))) (q (q (w 0x2c40f141df8162 0x36a0fcc05f03c7 0x6f419740db8416 0x70e0e183350672) (w 0xca419981bd066d 0x19e0e080668427 0x3fa045c0c30115 0xa9a028c35b00a2)) (q (w 0x440e940ff840a 0x60400a80b68023 0x2ce11180b28303 0x58e0b18181013d) (w 0x76401980fb00a9 0xce01f8063024a 0x33a02ac1bd0195 0x41c041406381d2)))) (q (q (q (w 0x4d403c801e8107 0xb1c12840798266 0x33e0c5814a8197 0x77400f40c38186) (w 0x4960ba81e281f7 0x3ea063c203018d 0x74413c40fb83b6 0x474189413384ee)) (q (w 0x52e058817a823b 0x5ee0eb82c7018d 0x29a0c0c12504fd 0x5940b081410312) (w 0x112053c26b002a 0x8ec11e8255004a 0xc40a68133046e 0x5ac0f582eb0352))) (q (q (w 0x46404e825f04b6 0x98413480a7002e 0x9613b827900a6 0x34c1338231015d) (w 0x6a40a6813303f6 0x27412f81eb05d6 0x9ac13480a7002e 0x9413b827900a6)) (q (w 0x7c030827e802f 0x6b411c835902fe 0xda40e581af004b 0x894116821704d2) (w 0xb2c1444031802e 0x29407c80b6808b 0x95c13f826b027e 0xc600b822d0062))))) (q (q (q (q (w 0x27612080fb0501 0x2dc022823902c5 0x69c0d4822d035a 0x8ac13d811704d2) (w 0x11607c8031002e 0xddc04e81ad0325 0x9a413580ef035e 0x2dc0124045808a)) (q (w 0x45c022822d035a 0xc400b822b04f6 0x4ca00bc20501f2 0x7c2012c27906ce) (w 0x1840f1809902e2 0x7b41be8243057e 0x914123801e8063 0xc5c0d282de808b))) (q (q (w 0x4e416d4099862a 0x39c176403d807a 0x38c177409d85fa 0xb7204ec09d01ca) (w 0x27604e82df01c2 0x29e132826101b5 0x1fc040809b00ed 0x2b203bc20b01da)) (q (w 0x73c113406180c2 0xda413b407f84f6 0x1fe03f81130452 0x20617b810f062d) (w 0x26e0a9828b0625 0x11a01bc003006d 0x1402340038006 0x11e0608008800b)))) (q (q (q (w 0x22056c1850011 0xb400440438086 0xb605f80468013 0xb2023c1830159) (w 0x10c062402d8292 0x20e09b80828087 0x3c2056c04704cd 0xd82057c14f01f6)) (q (w 0x17401b40b78406 0x2201bc0d70522 0x2e40e3826703de 0x2e403d80368013) (w 0x15c002403781d2 0x15c00140058046 0x5a400f4003800a 0xd641a58259026a))) (q (q (w 0x87c102814f0472 0x15e0d58268800b 0xa202ec0050141 0xc4c17f810701c6) (w 0x2ec06740a185c2 0x12e02580028177 0x142031c0b900c5 0x41403140218042)) (q (w 0x26004806e80a3 0xd8c16a82bd03ad 0xccc0578337037e 0xcfc1048323067a) (w 0x11a037c0b10676 0xd5c0d7800903e2 0x54400f8171015e 0xa8205fc27d04c6)))))) (q (q (q (q (q (w 0x37401e81bb0556 0xcf419b8323060e 0x82405f830d0632 0x4ac09081d5015e) (w 0x8cc13f812d04fa 0x3a037c20b00de 0x2dc059815b007e 0xa640c7802f036a)) (q (w 0xadc15d82a90536 0xbe411a81d70572 0xcec18c82130652 0x804057819d02fa) (w 0x8cc13e81d50162 0x2bc19b83230416 0x4ec19e828f0666 0x7c186816700de))) (q (q (w 0x2c40a8812b025a 0x3e119826304fe 0xfe19681bd01f9 0x78c0b880d503f9) (w 0x9f41358263015e 0x8cc007806f84fe 0x9f4030827e801f 0x3b4016836c80c3)) (q (w 0x5bc0ab402d80f2 0x1c0f982190436 0x7400d81de800f 0xcdc086833280f3) (w 0x2ce16780b1015e 0x18205bc0bd024d 0x7b412181f70592 0x2fe0a5830480c3)))) (q (q (q (w 0x81c11f80a50695 0xbcc15782f4814b 0x31606581e88183 0x3603b826f0019) (w 0x27a008c0150021 0x5613e816302d2 0xbe01782d900cd 0x7600e801b03c5)) (q (w 0x3605381c70019 0x81c11c80a5013d 0x454024808a80cf 0x1260e683690392) (w 0x1de04d815305e1 0xcca045c0b10439 0xd44106409b8162 0x2960ea809f8502))) (q (q (w 0x4b41a1804b069d 0x6e4006404b80c6 0x6c0988100801b 0xb1403b80808037) (w 0x93c17e40638166 0x52031c06305da 0x2bc11c8359003a 0x76096815e802b)) (q (w 0x37203bc047050d 0x5d41bf40818062 0x3ac09e80b706a6 0xb400540a78252) (w 0xc4c0cb81470412 0x5f4173806b0072 0x6440c78145055a 0x5dc0f382d30552))))) (q (q (q (q (w 0x6340cd80a503ca 0xcdc0e282d5057a 0x3e403381ae8017 0x2c19e820504d2) (w 0xb5415e81e502ee 0x7140c6819b014a 0xa140d7400b866e 0x2c01cc0eb0586)) (q (w 0x14138400b831a 0xccc08880c8800b 0x63401c800b0162 0x884121833080cf) (w 0x1f4066804b00da 0x41410f800500ce 0xe400580c904e2 0xccc19b81c5031a))) (q (q (w 0x56418c40058162 0x85c0fa80348017 0x27c13f80ef024a 0x3c0054035800a) (w 0x64190833d06be 0xc34181803100ba 0x3bc01a812d0256 0x1a002c0af000a)) (q (w 0x1e04682750026 0xd2402f818106b9 0x16c00d400b8256 0x6e0e780488027) (w 0x30a01ac12d06f9 0x4c092403982ba 0xe4096827f027a 0xd601a80af017a)))) (q (q (q (w 0x16201cc12d0695 0x92409281f906d6 0xd413f813d00fe 0x4ba024c12d015e) (w 0x17419b8325053a 0xd540778215020a 0xcfc05380bd00f6 0xe601c80af0666)) (q (w 0x10c092404b8092 0x6540a1813d04fe 0xd3c06c80ef0042 0x12409680a7015e) (w 0xd405e80ad008e 0x40405580788043 0xea021c10306b6 0x10c011837b0286))) (q (q (w 0x12c0568021008e 0x4b40578035017a 0xd405e80770043 0xd3c05180068047) (w 0x234022804d0682 0x8c00e827501a2 0x29c05e80490042 0x2341464007825a)) (q (w 0x47a00ec27503e6 0x7401c402180a6 0x2bc01a80bd0036 0x24200dc007025a) (w 0xc06f80a9050e 0x2f40478343009e 0xa1c080401d825a 0xd3c00181030152)))))))) (q (q (q (q (q (w 0x7402980210422 0x29c05780bd0022 0x6c0238007025a 0x22400f4003806a) (w 0x1fc0ba80130226 0xc13f813d06d2 0xd405e80070036 0x2c409681b7025a)) (q (w 0xc540de83168007 0x79c0be811c800f 0xc012401183ca 0x2bc19b4013815e) (w 0x62410280148037 0x6240044015841e 0x261478037008e 0x84c0c8817b063d))) (q (q (w 0xd140ce83330182 0x6f40bd82f8803b 0xb12010c323003f 0xbcc18f80c7003a) (w 0x3c01383190042 0x3d401880bb00ea 0x3cc0b9833d0172 0xccc00d80af0006)) (q (w 0x7600b80090162 0x9c0578051025d 0xb0415481550322 0xca40de80110572) (w 0x6c04581af00d2 0x66c00b80b10666 0xb4400480af003a 0x61a00ec017067a)))) (q (q (q (w 0x75c18f81730312 0xb5416b82bd02aa 0xc541968109069a 0xcfc0e1800501fe) (w 0x240588333003a 0x6c0578003061a 0x5f417282528013 0x4200ec35f0646)) (q (w 0x79a008c01d058e 0xb8c035819b014a 0xd3416a82bd0036 0x14001830d062a) (w 0x68c170401d815e 0xa8c02082b48047 0x6fc077801c804b 0xcfc00d80b10666))) (q (q (w 0x5600a8019002e 0xcf405281bf0021 0x2c4199801b067e 0xcf200bc015001e) (w 0x54007801b0022 0xde406e81bb0023 0x5c0378249041a 0xc03082690332)) (q (w 0x5e0048057002a 0x18a00cc1a10045 0x2bc19f833d033e 0x3c001830d0012) (w 0x22c008401d802a 0xc00e80810376 0x80400a8009015e 0xc018801b0032))))) (q (q (q (q (w 0x2541478017015e 0x44004800c8023 0x4ec01282dc801b 0x3c184817b05fe) (w 0x87c0c482ed0062 0x2c419981bd0026 0xc2c05f8005067e 0xc18682fd0602)) (q (w 0x54004801b015e 0xa5c0414005801a 0x88c03980928023 0x3dc030816d05d2) (w 0x1940da81ff0246 0xa7c15982b9007a 0xac16d80b50022 0x2404e81070236))) (q (q (w 0x6c0458003061a 0x6cc000831a8023 0x1c41498061036a 0xa402a82a50216) (w 0xb7c1778099005e 0x5401f808b0022 0x66c004809d0036 0x25c001830d015e)) (q (w 0x4ec0068209000a 0xb04016830e8003 0xb8c083806b03ce 0x4196831502f2) (w 0x5400d8003061a 0x66c0d88209000a 0x600680af0276 0x21414b808702d9)))) (q (q (q (w 0x87c05a829f018a 0xbcc158800f0656 0xcc016806104ee 0x5e4171810700d6) (w 0x70c00381c1065a 0x66c00081bb037a 0x5400d80af0276 0xc1868005001a)) (q (w 0x604d81b10412 0x3c050801f0631 0xccc01881bd007e 0x6c001830d0162) (w 0x78405780150012 0x400680af035e 0x3c0108318800b 0x2c4199803101ea))) (q (w 0xcf400d80af0006 0xca40008005002a 0x7d40054001801a 0xb34095835d04fe) (w 0x80af01d6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1829357 : (runProg 5 (evenMask 217) (s1829357,get4 s1829357 0) p1829357).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  intro h50 h58 h59 h64 h91 h107 h114 h115 h122 h125 h128
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u43 := (R (R (R Z4125 u50 50) u107 107) u114 114)
  have u60 := (R u59 (R u57 (R u43 Z3002 43) 57) 59)
  have u63 := (R u59 (R u57 (R u43 Z3011 43) 57) 59)
  have u124 := (R (R (R Z4150 u50 50) u60 60) u114 114)
  have u127 := (R (R (R Z4152 u50 50) u63 63) u114 114)
  have good : Claims4 f s1829357 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2647,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1002,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z1002,Z1002⟩,⟨(R Z1479 u125 125),Z4052,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R Z2059 u72 72)⟩,⟨⟨(R u65 Z399 65),Z2755,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1100 70),Z3618,(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨Z1534,Z4105,Z1534,Z1534⟩,(R u43 Z2228 43)⟩,⟨⟨Z599,(R u127 Z2841 127),Z599,Z599⟩,⟨(R u121 (R u91 Z1258 91) 121),Z3764,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,Z1624,Z2333⟩,⟨⟨(R u71 Z732 71),(R u121 Z2942 121),(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1386,Z4020,Z1386,Z1386⟩,(R u70 Z1946 70),(R u127 Z2424 127)⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u124 (R u115 Z2681 115) 124),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1032,Z3320,Z1032,Z1032⟩,⟨Z1485,Z4058,Z1485,Z1485⟩,(R u121 Z2109 121)⟩,⟨⟨Z437,Z2788,Z437,Z437⟩,⟨(R u71 Z1148 71),Z3710,(R u71 Z1148 71),(R u71 Z1148 71)⟩,⟨(R u127 Z1564 127),(R (R Z4116 u50 50) u114 114),(R u127 Z1564 127),(R u127 Z1564 127)⟩,(R u124 Z2263 124)⟩,⟨⟨(R Z631 u69 69),(R u127 (R u115 Z2849 115) 127),(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R (R Z1292 u25 25) u58 58),Z3830,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u115 Z1775 115),Z2361⟩,⟨⟨Z755,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z755,Z755⟩,⟨(R u124 (R u91 Z1405 91) 124),Z4027,(R u124 (R u91 Z1405 91) 124),(R u124 (R u91 Z1405 91) 124)⟩,(R u71 Z1993 71),(R Z2460 u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u124 Z2691 124),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1053 u69 69),Z3384,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨Z1494,Z4086,Z1494,Z1494⟩,(R (R Z2140 u41 41) u58 58)⟩,⟨⟨(R Z473 u66 66),(R Z2804 u114 114),(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u71 Z1156 71),Z3735,(R u71 Z1156 71),(R u71 Z1156 71)⟩,⟨(R u127 Z1576 127),Z4132,(R u127 Z1576 127),(R u127 Z1576 127)⟩,Z2276⟩,⟨⟨(R u70 Z676 70),(R Z2883 u64 64),(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1319 u122 122),Z3875,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1848,Z2377⟩,⟨⟨Z847,(R (R (R Z3179 u58 58) u61 61) u64 64),Z847,Z847⟩,⟨(R u124 Z1416 124),Z4036,(R u124 Z1416 124),(R u124 Z1416 124)⟩,(R u71 Z2002 71),(R u121 (R u115 Z2529 115) 121)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z2748 u125 125),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u70 Z1093 70),Z3569,(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨Z1525,(R (R Z4095 u50 50) u114 114),Z1525,Z1525⟩,Z2223⟩,⟨⟨Z528,(R u127 (R u115 Z2837 115) 127),Z528,Z528⟩,⟨(R u121 (R u91 Z1246 91) 121),Z3760,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,⟨(R Z1609 u64 64),Z4145,(R Z1609 u64 64),(R Z1609 u64 64)⟩,(R Z2328 u125 125)⟩,⟨⟨(R u71 Z726 71),(R Z2906 u128 128),(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R (R u91 Z1371 91) u123 123),Z3881,(R (R u91 Z1371 91) u123 123),(R (R u91 Z1371 91) u123 123)⟩,(R Z1901 u69 69),(R u43 Z2395 43)⟩,⟨⟨(R u115 (R u91 Z933 91) 115),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u115 (R u91 Z933 91) 115),(R u115 (R u91 Z933 91) 115)⟩,⟨(R (R Z1450 u25 25) u61 61),(R (R Z4041 u50 50) u114 114),(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2019,(R (R u115 Z2642 115) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2666,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1013,(R (R u127 (R Z3262 u123 123) 127) u128 128),Z1013,Z1013⟩,⟨(R Z1480 u125 125),Z4054,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R u121 Z2098 121)⟩,⟨⟨(R u65 Z405 65),Z2757,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1103 70),Z3619,(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨Z1536,(R (R Z4106 u50 50) u114 114),Z1536,Z1536⟩,(R u43 Z2230 43)⟩,⟨⟨Z618,(R u127 (R u115 Z2843 115) 127),Z618,Z618⟩,⟨(R u121 Z1260 121),Z3801,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u65 Z1676 65),Z2335⟩,⟨⟨Z745,(R u121 Z2943 121),Z745,Z745⟩,⟨Z1387,Z4021,Z1387,Z1387⟩,(R u70 Z1947 70),(R Z2430 u107 107)⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u124 (R u115 Z2682 115) 124),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1035,Z3339,Z1035,Z1035⟩,⟨Z1486,Z4059,Z1486,Z1486⟩,(R Z2112 u107 107)⟩,⟨⟨Z440,Z2793,Z440,Z440⟩,⟨(R u71 Z1152 71),Z3713,(R u71 Z1152 71),(R u71 Z1152 71)⟩,⟨(R u127 (R u91 Z1567 91) 127),Z4118,(R u127 (R u91 Z1567 91) 127),(R u127 (R u91 Z1567 91) 127)⟩,(R u124 Z2265 124)⟩,⟨⟨(R u70 Z664 70),(R u127 (R u115 Z2850 115) 127),(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R Z1293 u25 25) u58 58),Z3861,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u115 Z1778 115),Z2371⟩,⟨⟨Z758,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z758,Z758⟩,⟨(R u124 (R u91 Z1408 91) 124),Z4028,(R u124 (R u91 Z1408 91) 124),(R u124 (R u91 Z1408 91) 124)⟩,(R u71 Z1994 71),Z2472⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u124 Z2693 124),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1079,Z3462,Z1079,Z1079⟩,⟨Z1516,Z4090,Z1516,Z1516⟩,(R Z2164 u122 122)⟩,⟨⟨(R u43 Z481 43),Z2806,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨Z1176,Z3737,Z1176,Z1176⟩,⟨(R u127 (R u91 Z1578 91) 127),(R (R Z4133 u50 50) u114 114),(R u127 (R u91 Z1578 91) 127),(R u127 (R u91 Z1578 91) 127)⟩,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨(R u70 Z679 70),(R Z2884 u64 64),(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u91 Z1350 91),Z3876,(R u91 Z1350 91),(R u91 Z1350 91)⟩,Z1860,Z2379⟩,⟨⟨Z856,(R (R (R Z3180 u58 58) u61 61) u64 64),Z856,Z856⟩,⟨(R u124 Z1417 124),Z4037,(R u124 Z1417 124),(R u124 Z1417 124)⟩,(R u71 Z2003 71),(R u121 Z2532 121)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z2751 u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1095 70),Z3591,(R u70 Z1095 70),(R u70 Z1095 70)⟩,⟨Z1526,Z4097,Z1526,Z1526⟩,(R u43 Z2224 43)⟩,⟨⟨Z557,(R u115 Z2838 115),Z557,Z557⟩,⟨(R u121 Z1251 121),Z3761,(R u121 Z1251 121),(R u121 Z1251 121)⟩,⟨(R Z1610 u64 64),(R (R Z4148 u50 50) u114 114),(R Z1610 u64 64),(R Z1610 u64 64)⟩,Z2329⟩,⟨⟨(R u71 Z727 71),(R Z2907 u128 128),(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R (R u91 Z1372 91) u123 123),Z4015,(R (R u91 Z1372 91) u123 123),(R (R u91 Z1372 91) u123 123)⟩,(R u6 Z1924 6),(R u127 Z2416 127)⟩,⟨⟨(R u115 (R u91 Z939 91) 115),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u115 (R u91 Z939 91) 115),(R u115 (R u91 Z939 91) 115)⟩,⟨(R (R Z1451 u25 25) u61 61),Z4044,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2025,(R (R u115 Z2644 115) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u124 (R u115 Z2678 115) 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1019,(R u127 (R (R Z3263 u123 123) u125 125) 127),Z1019,Z1019⟩,⟨Z1481,Z4055,Z1481,Z1481⟩,(R u121 Z2100 121)⟩,⟨⟨Z417,Z2781,Z417,Z417⟩,⟨(R u71 Z1144 71),Z3707,(R u71 Z1144 71),(R u71 Z1144 71)⟩,⟨Z1537,Z4114,Z1537,Z1537⟩,Z2236⟩,⟨⟨Z619,(R u127 Z2846 127),Z619,Z619⟩,⟨(R u121 Z1261 121),Z3827,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1693,Z2341⟩,⟨⟨Z749,(R u121 Z2944 121),Z749,Z749⟩,⟨Z1389,Z4024,Z1389,Z1389⟩,(R u70 Z1951 70),(R Z2456 u64 64)⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u115 Z2683 115),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1048,Z3372,Z1048,Z1048⟩,⟨Z1488,(R (R Z4083 u50 50) u114 114),Z1488,Z1488⟩,Z2117⟩,⟨⟨Z457,Z2794,Z457,Z457⟩,⟨(R u71 Z1153 71),Z3719,(R u71 Z1153 71),(R u71 Z1153 71)⟩,⟨(R u127 (R u91 Z1573 91) 127),Z4119,(R u127 (R u91 Z1573 91) 127),(R u127 (R u91 Z1573 91) 127)⟩,(R u124 Z2269 124)⟩,⟨⟨(R u70 Z667 70),(R Z2880 u64 64),(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1317 u122 122),Z3866,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1830,Z2372⟩,⟨⟨(R u65 Z824 65),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R u124 (R u91 Z1410 91) 124),Z4032,(R u124 (R u91 Z1410 91) 124),(R u124 (R u91 Z1410 91) 124)⟩,(R u71 Z1999 71),(R u121 (R u115 Z2525 115) 121)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z2722 u49 49) u61 61),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1089 70),Z3530,(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨Z1517,Z4091,Z1517,Z1517⟩,(R Z2168 u122 122)⟩,⟨⟨(R u91 Z506 91),Z2810,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1181,Z3758,Z1181,Z1181⟩,⟨(R u127 (R u91 Z1579 91) 127),Z4138,(R u127 (R u91 Z1579 91) 127),(R u127 (R u91 Z1579 91) 127)⟩,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z709,(R Z2885 u64 64),Z709,Z709⟩,⟨(R u91 Z1353 91),Z3878,(R u91 Z1353 91),(R u91 Z1353 91)⟩,Z1869,Z2382⟩,⟨⟨(R (R Z894 u66 66) u114 114),(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,⟨(R u124 Z1421 124),Z4039,(R u124 Z1421 124),(R u124 Z1421 124)⟩,(R u71 Z2004 71),(R u115 Z2627 115)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z2752 u125 125),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1097 70),Z3615,(R u70 Z1097 70),(R u70 Z1097 70)⟩,⟨Z1528,Z4098,Z1528,Z1528⟩,(R u43 Z2225 43)⟩,⟨⟨Z590,(R u115 Z2839 115),Z590,Z590⟩,⟨(R u121 (R u91 Z1255 91) 121),Z3762,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,⟨(R Z1613 u64 64),(R (R Z4149 u50 50) u114 114),(R Z1613 u64 64),(R Z1613 u64 64)⟩,Z2330⟩,⟨⟨(R u71 Z729 71),(R Z2910 u128 128),(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R (R u91 Z1373 91) u123 123),Z4016,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,(R u70 Z1940 70),(R u127 Z2418 127)⟩,⟨⟨(R u115 (R u91 Z942 91) 115),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R u115 (R u91 Z942 91) 115),(R u115 (R u91 Z942 91) 115)⟩,⟨(R Z1476 u125 125),Z4050,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2028,(R (R u115 Z2645 115) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u115 Z2679 115),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1022,Z3317,Z1022,Z1022⟩,⟨Z1482,(R (R Z4056 u50 50) u114 114),Z1482,Z1482⟩,(R u121 Z2107 121)⟩,⟨⟨Z421,Z2787,Z421,Z421⟩,⟨(R u71 Z1146 71),Z3708,(R u71 Z1146 71),(R u71 Z1146 71)⟩,⟨(R u91 Z1561 91),Z4115,(R u91 Z1561 91),(R u91 Z1561 91)⟩,(R u124 Z2261 124)⟩,⟨⟨(R Z628 u69 69),(R u127 Z2847 127),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1291 u25 25) u58 58),Z3829,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1746,Z2342⟩,⟨⟨Z752,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z752,Z752⟩,⟨Z1392,(R (R Z4025 u50 50) u114 114),Z1392,Z1392⟩,Z1958,(R Z2458 u64 64)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u124 Z2690 124),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R Z1051 u69 69),Z3373,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1492,Z4085,Z1492,Z1492⟩,(R (R Z2138 u41 41) u58 58)⟩,⟨⟨(R Z468 u66 66),(R Z2802 u114 114),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u71 Z1155 71),Z3733,(R u71 Z1155 71),(R u71 Z1155 71)⟩,⟨(R u127 Z1575 127),Z4121,(R u127 Z1575 127),(R u127 Z1575 127)⟩,(R Z2271 u107 107)⟩,⟨⟨(R u70 Z668 70),(R Z2881 u64 64),(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1318 u122 122),Z3874,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1846,Z2374⟩,⟨⟨(R u65 Z828 65),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R u124 (R u91 Z1411 91) 124),Z4035,(R u124 (R u91 Z1411 91) 124),(R u124 (R u91 Z1411 91) 124)⟩,(R u71 Z2000 71),(R u121 (R u115 Z2528 115) 121)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z2747 u125 125),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u70 Z1091 70),Z3566,(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨Z1523,Z4094,Z1523,Z1523⟩,(R u43 (R Z2192 u41 41) 43)⟩,⟨⟨(R (R Z522 u67 67) u107 107),(R u115 Z2833 115),(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,⟨(R Z1210 u72 72),Z3759,(R Z1210 u72 72),(R Z1210 u72 72)⟩,⟨Z1587,(R (R Z4140 u50 50) u114 114),Z1587,Z1587⟩,(R Z2325 u125 125)⟩,⟨⟨(R u71 Z723 71),Z2889,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R (R u91 Z1370 91) u123 123),Z3879,(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,(R Z1900 u69 69),(R u43 Z2383 43)⟩,⟨⟨(R (R Z896 u66 66) u114 114),(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R Z896 u66 66) u114 114),(R (R Z896 u66 66) u114 114)⟩,⟨Z1442,Z4040,Z1442,Z1442⟩,Z2011,(R (R u115 Z2641 115) u123 123)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2753,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u70 Z1099 70),Z3616,(R u70 Z1099 70),(R u70 Z1099 70)⟩,⟨Z1533,Z4102,Z1533,Z1533⟩,(R u43 Z2227 43)⟩,⟨⟨Z596,(R u127 Z2840 127),Z596,Z596⟩,⟨(R u121 (R u91 Z1257 91) 121),Z3763,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,⟨Z1618,(R (R Z4151 u50 50) u114 114),Z1618,Z1618⟩,Z2332⟩,⟨⟨(R u71 Z730 71),(R Z2911 u128 128),(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R (R u91 Z1374 91) u123 123),Z4019,(R (R u91 Z1374 91) u123 123),(R (R u91 Z1374 91) u123 123)⟩,(R u70 Z1941 70),(R u127 Z2422 127)⟩,⟨⟨Z1001,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z1001,Z1001⟩,⟨(R Z1477 u125 125),Z4051,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2043,(R (R u115 Z2646 115) u123 123)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1829357 ok1829357)
