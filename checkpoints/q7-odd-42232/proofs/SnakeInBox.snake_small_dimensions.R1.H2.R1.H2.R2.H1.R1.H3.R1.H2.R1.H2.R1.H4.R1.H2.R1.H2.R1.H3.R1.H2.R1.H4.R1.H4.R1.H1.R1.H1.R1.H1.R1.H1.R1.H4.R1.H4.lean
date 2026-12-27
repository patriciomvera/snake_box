import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3195211) (lf 286739) (lf 286739)) (lf 12684992683) (lf 44535120453701) (lf 66528037642281)) (node (node (lf 30238650343447) (lf 128654940913716) (lf 30238650343447) (lf 30238650343447)) (lf 279253966913945638) (lf 5302214727) (lf 69826572574799)) (node (node (lf 6241361941) (lf 119861129461846) (lf 6241361941) (lf 6241361941)) (lf 104466222637210) (lf 53332287332425) (lf 141303956185273)) (node (lf 98967590600869) (lf 35738356260913) (lf 123709890977949) (lf 3293443))) (node (node (node (lf 13423149193) (lf 3342701) (lf 13423149193) (lf 13423149193)) (lf 1958055) (lf 128106595147913) (lf 1117020816129196200)) (node (node (lf 117659959222418) (lf 138550679928886) (lf 117659959222418) (lf 117659959222418)) (lf 35737953558569) (lf 132506252353737) (lf 17114718439)) (node (node (lf 2080595991) (lf 1835104) (lf 2080595991) (lf 2080595991)) (lf 68723839311917) (lf 136903762043081) (lf 68727664902236)) (node (lf 15503515811) (lf 9445602264933595480224) (lf 17114554583) (lf 3293455))) (node (node (node (lf 3422740499) (lf 119856968712216) (lf 3422740499) (lf 3422740499)) (lf 16174817457) (lf 12175256455500821782594) (lf 1071986469458493610)) (node (node (lf 101715631349911) (lf 116561118134336) (lf 101715631349911) (lf 101715631349911)) (lf 106115288719541) (lf 51132995624981) (lf 132507057856721)) (node (node (lf 123708011454617) (lf 138553901154406) (lf 123708011454617) (lf 123708011454617)) (lf 139101174472877) (lf 549489738181656650) (lf 69827176546366)) (node (lf 128105521225897) (lf 46734143692867) (lf 123709622460577) (lf 3211553))) (node (node (node (lf 10182981046451145187346) (lf 123156577386536) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 33538661720085) (lf 6241755205) (lf 132507057873069)) (node (node (lf 10404224882845128286226) (lf 126457259802696) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614182553) (lf 396364601467912214) (lf 811091)) (node (lf 11476983971) (lf 69823216705567) (lf 68725718605909) (lf 141304224686273)) (node (lf 12550758563) (lf 47834058006599) (lf 128108608413863) (lf 3309881)))) (node (node (node (node (lf 1335443) (lf 3211601) (lf 1335443) (lf 1335443)) (lf 12684992677) (lf 44535120453641) (lf 132506789404873)) (node (node (lf 47832446984211) (lf 139650057355316) (lf 47832446984211) (lf 47832446984211)) (lf 101717107859607) (lf 53331750412361) (lf 69826438291535)) (node (node (lf 12684861595) (lf 128657222615126) (lf 12684861595) (lf 12684861595)) (lf 1548349) (lf 48933972287513) (lf 8389615707)) (node (lf 56628540153895) (lf 292768064666533920) (lf 139103053766861) (lf 3211529))) (node (node (node (lf 1417373) (lf 3252619) (lf 1417373) (lf 1417373)) (lf 35737416605737) (lf 128106595131529) (lf 61030211084331)) (node (node (lf 18143619768329) (lf 116560715481146) (lf 18143619768329) (lf 18143619768329)) (lf 66524279136281) (lf 5839167571) (lf 62129856946257)) (node (node (lf 53328528793625) (lf 136354475212896) (lf 53328528793625) (lf 53328528793625)) (lf 95507501207548606221221916) (lf 136904298930389) (lf 68726725247036)) (node (lf 1384489) (lf 4765294659) (lf 17047437526) (lf 3227925))) (node (node (node (lf 10134659219) (lf 128653061865496) (lf 10134659219) (lf 10134659219)) (lf 132504104607913) (lf 129207314784459) (lf 68727060930667)) (node (node (lf 101715094446217) (lf 1572928) (lf 101715094446217) (lf 101715094446217)) (lf 106115288719513) (lf 396363501956268052) (lf 132507057660081)) (node (node (lf 123158188531864) (lf 138554169589866) (lf 123158188531864) (lf 123158188531864)) (lf 9298023808194401697948) (lf 4501419935184131276826) (lf 140754603065534)) (node (lf 8560081976655523119240) (lf 1459212463857246274) (lf 6913024035) (lf 3195173))) (node (node (node (lf 99516339626131) (lf 138549740404776) (lf 99516339626131) (lf 99516339626131)) (lf 270245118056103956) (lf 13758980293) (lf 139104396091565)) (node (node (lf 120409073868947) (lf 138551887888456) (lf 120409073868947) (lf 120409073868947)) (lf 9150449853405299277976) (lf 118761685827734) (lf 2072825)) (node (lf 29140078338083) (lf 106115691405495) (lf 53332555767885) (lf 141303956119745)) (node (lf 1053944578930204834) (lf 56630687948871) (lf 1071984270166769830) (lf 3277119)))) (node (node (node (node (lf 1122313) (lf 3277149) (lf 1122313) (lf 1122313)) (lf 1450155) (lf 3837319128084159954952) (lf 128108608430249)) (node (node (lf 10256777044239291965458) (lf 116560447045686) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 101167352037526) (lf 62128917192781) (lf 140203907735787)) (node (node (lf 14832378013) (lf 139652339056726) (lf 14832378013) (lf 14832378013)) (lf 33539064504365) (lf 66526963769369) (lf 8523833403)) (node (lf 1324114369164140578) (lf 141300197728441) (lf 139103322218701) (lf 3244301))) (node (node (node (lf 647199) (lf 92369177608216) (lf 647199) (lf 647199)) (lf 1369129474381414440) (lf 8560226109437932765320) (lf 4501501009324950700074)) (node (node (lf 3246879176145877778452) (lf 1523770) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 31339638497305) (lf 6107619411) (lf 508967238281003056)) (node (node (lf 53330676293661) (lf 1917034) (lf 53330676293661) (lf 53330676293661)) (lf 106115557187741) (lf 123709622395033) (lf 16980484285)) (node (lf 3837174991453258285064) (lf 5033746499) (lf 53332488683552) (lf 3227927))) (node (node (node (lf 1220629) (lf 139648178307096) (lf 1220629) (lf 1220629)) (lf 3557187603) (lf 128657491853515) (lf 68726792478765)) (node (node (lf 7969822190145161576596) (lf 136352327729216) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614297241) (lf 14832804037) (lf 9445818464107210014896)) (node (node (lf 6644080675) (lf 139654083887216) (lf 6644080675) (lf 6644080675)) (lf 35738356244535) (lf 121510733373595) (lf 141304359002305)) (node (lf 1400875) (lf 117111747322053) (lf 1892455) (lf 3227943))) (node (node (node (lf 810733705035423890) (lf 105565196386356) (lf 810733705035423890) (lf 810733705035423890)) (lf 103915996881045) (lf 15906513101) (lf 1135037413930401964)) (node (node (lf 2214830107) (lf 123159530176596) (lf 2214830107) (lf 2214830107)) (lf 33539064487963) (lf 66526426882133) (lf 2072757)) (node (lf 95119098552483) (lf 140200686117047) (lf 68725987057693) (lf 9482770504547611443392)) (node (lf 7315234859) (lf 127007083520195) (lf 1908841) (lf 3195205)))) (node (node (node (node (lf 145140367032329) (lf 3309923) (lf 145140367032329) (lf 145140367032329)) (lf 1400999) (lf 128107132035271) (lf 136904835670185)) (node (node (lf 118209782145171) (lf 126456051843126) (lf 118209782145171) (lf 118209782145171)) (lf 35737953558581) (lf 12396716473473078771788) (lf 17114734831)) (node (node (lf 8117414157133615939732) (lf 131956025983066) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570860061) (lf 119311441764505) (lf 114248139091603012690067514)) (node (lf 12282306727) (lf 141300197630113) (lf 9298167940976408625308) (lf 3162383))) (node (node (node (lf 1812111379) (lf 105563317338136) (lf 1812111379) (lf 1812111379)) (lf 12953460909) (lf 1663051) (lf 131407546245291)) (node (node (lf 88520954929301) (lf 136351925076026) (lf 88520954929301) (lf 88520954929301)) (lf 66524816023593) (lf 6107586579) (lf 132507192107185)) (node (node (lf 10625756967207516225564) (lf 2080894) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 139100906021037) (lf 9150593986187843240088) (lf 8523825262)) (node (lf 128104447402149) (lf 13624713411) (lf 15101206689) (lf 3195163))) (node (node (node (lf 46731190542357) (lf 105564391079976) (lf 46731190542357) (lf 46731190542357)) (lf 3959840803) (lf 7315497035) (lf 13429788191944845393964)) (node (node (lf 1269787) (lf 117661166649416) (lf 1269787) (lf 1269787)) (lf 136901614280857) (lf 1761367) (lf 9445818463007429755056)) (node (lf 6644129827) (lf 69823350956087) (lf 53332555817045) (lf 141304358904033)) (node (lf 15772000427) (lf 116561924391109) (lf 495453140528414790) (lf 3309867))) (node (node (node (lf 1237015) (lf 119858847760436) (lf 1237015) (lf 1237015)) (lf 1499191) (lf 8707854109071898132676) (lf 69826572574827)) (node (node (lf 2214830101) (lf 131955623329876) (lf 2214830101) (lf 2214830101)) (lf 4501275802401721630746) (lf 53332287348761) (lf 17249018089)) (node (lf 810742502202319010) (lf 17114325179) (lf 105181121531399715726917660) (lf 3195139)) (node (lf 4094009381) (lf 126457260597442) (lf 66527500755017) (lf 3211591))))) (node (node (node (node (node (lf 548883) (lf 3260747) (lf 548883) (lf 548883)) (lf 15906218155) (lf 48933166964805) (lf 62129453998121)) (node (node (lf 47830836387863) (lf 131953475846196) (lf 47830836387863) (lf 47830836387863)) (lf 279253966913945622) (lf 7449731147) (lf 69826438324327)) (node (node (lf 6241624093) (lf 123159664394326) (lf 6241624093) (lf 6241624093)) (lf 855787295844155546) (lf 66526963769429) (lf 1153058409375531192)) (node (lf 1368103) (lf 35738356260897) (lf 121510733455565) (lf 3326211))) (node (node (node (lf 368669) (lf 3285391) (lf 368669) (lf 368669)) (lf 1958079) (lf 128107132035269) (lf 1117024664621220008)) (node (node (lf 1253401) (lf 139650191573046) (lf 1253401) (lf 1253401)) (lf 35737953558553) (lf 123159329734856) (lf 1144046262788374758)) (node (node (lf 4228112411) (lf 126458870415456) (lf 4228112411) (lf 4228112411)) (lf 68723839311901) (lf 119311441666201) (lf 68727664902204)) (node (lf 127005875298467) (lf 9445602264933327044768) (lf 15034171606) (lf 3326223))) (node (node (node (lf 5570224147) (lf 123155503644696) (lf 5570224147) (lf 5570224147)) (lf 106114751766697) (lf 12175328513094859710530) (lf 129758144315562)) (node (node (lf 119307817394327) (lf 117660629778496) (lf 119307817394327) (lf 119307817394327)) (lf 101717107974313) (lf 51132995510293) (lf 132507057856689)) (node (node (lf 105563922071704) (lf 139653412798566) (lf 105563922071704) (lf 105563922071704)) (lf 139101174472861) (lf 414381199000682522) (lf 17249067247)) (node (lf 128104984289417) (lf 46734412128323) (lf 9445746396616225063072) (lf 3244321))) (node (node (node (lf 86321931657363) (lf 1376296) (lf 86321931657363) (lf 86321931657363)) (lf 270246767524986916) (lf 7315497029) (lf 139104127639757)) (node (node (lf 10404368998033204142098) (lf 128656283091016) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9150449853405433594024) (lf 48384350666774) (lf 811059)) (node (lf 93469629776035) (lf 69823216672799) (lf 51133398294557) (lf 141304224555201)) (node (lf 15771984035) (lf 56630151028807) (lf 131407143297191) (lf 3178813)))) (node (node (node (node (lf 1597587) (lf 3342673) (lf 1597587) (lf 1597587)) (lf 15906218149) (lf 3837319128084159971396) (lf 132506789404841)) (node (node (lf 47832447049751) (lf 102266795671606) (lf 47832447049751) (lf 47832447049751)) (lf 105015642742935) (lf 62128917192783) (lf 13503521126143666995278)) (node (node (lf 14832345243) (lf 131955757547606) (lf 14832345243) (lf 14832345243)) (lf 35738222026805) (lf 66526426865689) (lf 8389615675)) (node (lf 56628540137507) (lf 292768064398032928) (lf 139103053766813) (lf 3227913))) (node (node (node (lf 1679517) (lf 3187075) (lf 1679517) (lf 1679517)) (lf 62125695672361) (lf 128107132035209) (lf 59930565173323)) (node (node (lf 31337759301641) (lf 117660227125306) (lf 31337759301641) (lf 31337759301641)) (lf 35737953542185) (lf 6107603027) (lf 62129856946225)) (node (node (lf 53330676293663) (lf 138553498501216) (lf 53330676293663) (lf 53330676293663)) (lf 95509714830349899919622172) (lf 123709622493337) (lf 17249050861)) (node (lf 26940786663433) (lf 5033730115) (lf 1843297) (lf 3277077))) (node (node (node (lf 10403094675) (lf 131951596797976) (lf 10403094675) (lf 10403094675)) (lf 3691421747) (lf 129207314768067) (lf 62129722712141)) (node (node (lf 101715631349897) (lf 126456722931776) (lf 101715631349897) (lf 101715631349897)) (lf 136902151184567) (lf 414379549934518292) (lf 141303419314385)) (node (node (lf 1335331) (lf 139653681234026) (lf 1335331) (lf 1335331)) (lf 9298010295745849426076) (lf 549489187821797402) (lf 141304359002361)) (node (lf 8560118005452542083208) (lf 112713432342723) (lf 7181459523) (lf 3227941))) (node (node (node (lf 117108525670547) (lf 139649252048936) (lf 117108525670547) (lf 117108525670547)) (lf 270246767524872212) (lf 15906480331) (lf 1135039063399416012)) (node (node (lf 102265051635858) (lf 139651399532616) (lf 102265051635858) (lf 102265051635858)) (lf 1531963) (lf 1777753) (lf 2040021)) (node (lf 29140078370853) (lf 12953575611) (lf 68725987057749) (lf 141303419248833)) (node (lf 1417261) (lf 12027664488512367419458) (lf 127558852591782) (lf 3309887)))) (node (node (node (node (lf 40134926082057) (lf 3342685) (lf 40134926082057) (lf 40134926082057)) (lf 1450151) (lf 128106595147973) (lf 136905372803273)) (node (node (lf 100615582834835) (lf 117659958689846) (lf 100615582834835) (lf 100615582834835)) (lf 855785096552431766) (lf 62128917192777) (lf 16175194347)) (node (node (lf 12684861589) (lf 123159932829786) (lf 12684861589) (lf 12684861589)) (lf 33539064504349) (lf 66526426767385) (lf 8255266907)) (node (lf 11342766243) (lf 141300197728433) (lf 139103322218653) (lf 3260685))) (node (node (node (lf 18120032286) (lf 98966247473176) (lf 18120032286) (lf 18120032286)) (lf 1369155862660481064) (lf 8560262138234951729288) (lf 4501492001575335968810)) (node (node (lf 3246879172297385738248) (lf 126456320278586) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 66524279119913) (lf 5839151171) (lf 508967238012370992)) (node (node (lf 53330676293657) (lf 1966192) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472891) (lf 136904298930329) (lf 1153060608667254972)) (node (lf 3837174995301750325256) (lf 6644359235) (lf 53332488618016) (lf 3277079))) (node (node (node (lf 29138736029715) (lf 98967321215016) (lf 29138736029715) (lf 29138736029715)) (lf 3959873587) (lf 1679437) (lf 68727060930637)) (node (node (lf 7969822186296669536392) (lf 138551351017536) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288703145) (lf 121510330671253) (lf 8892402629997261095088)) (node (node (lf 2886000675) (lf 138555109113976) (lf 2886000675) (lf 2886000675)) (lf 35738356244511) (lf 14698504347) (lf 141304358969585)) (node (lf 58827831861283) (lf 112163609419970) (lf 57731273482279) (lf 3309863))) (node (node (node (lf 954848893111279762) (lf 109963242962996) (lf 954848893111279762) (lf 954848893111279762)) (lf 12685058213) (lf 14832738501) (lf 1135039063399170220)) (node (node (lf 1946378261) (lf 1736788) (lf 1946378261) (lf 1946378261)) (lf 67624059232299) (lf 48934106603545) (lf 1745077)) (node (lf 99517145063587) (lf 17114341567) (lf 68725718556749) (lf 9482761497348356702400)) (node (lf 3288703013) (lf 127008023060679) (lf 66528037642343) (lf 3227973)))) (node (node (node (node (lf 110512261243017) (lf 3178861) (lf 110512261243017) (lf 110512261243017)) (lf 1564843) (lf 114912455614601) (lf 1117024664621465800)) (node (node (lf 100065759912082) (lf 128655075131446) (lf 100065759912082) (lf 100065759912082)) (lf 31339772813353) (lf 123709085556937) (lf 140203773485287)) (node (node (lf 2214846491) (lf 136354072559706) (lf 2214846491) (lf 2214846491)) (lf 35738221977645) (lf 123709622509769) (lf 2072701)) (node (lf 15503532199) (lf 7121298999747529801888) (lf 15101288663) (lf 3211535))) (node (node (node (lf 3422724115) (lf 109961363914776) (lf 3422724115) (lf 3422724115)) (lf 16174686381) (lf 58829979623499) (lf 130307900137643)) (node (node (lf 84122774184073) (lf 138550948364346) (lf 84122774184073) (lf 84122774184073)) (lf 66524816023577) (lf 102157552558725185994768402) (lf 141303419363561)) (node (node (lf 106113677893785) (lf 128658296356966) (lf 106113677893785) (lf 106113677893785)) (lf 139100906021021) (lf 9150593986187843141784) (lf 69827176546366)) (node (lf 128105521160359) (lf 13624729795) (lf 17248821409) (lf 3244315))) (node (node (node (lf 46732801155093) (lf 116559507521576) (lf 46732801155093) (lf 46732801155093)) (lf 3959840787) (lf 5436448837) (lf 13429788193594314162220)) (node (node (lf 50031738724379) (lf 119860189937736) (lf 50031738724379) (lf 50031738724379)) (lf 106115288604825) (lf 47834326425623) (lf 1007715)) (node (lf 3615787041520735256611) (lf 69823350956063) (lf 68725987057755) (lf 141304358904001)) (node (lf 102815948431523) (lf 1630279) (lf 495453140528414758) (lf 3178801))) (node (node (node (lf 17044108140563) (lf 123157382692916) (lf 17044108140563) (lf 17044108140563)) (lf 34638307680279) (lf 5436465227) (lf 62129856929871)) (node (node (lf 4093911069) (lf 136353669906516) (lf 4093911069) (lf 4093911069)) (lf 4501284809600976371738) (lf 66526426882121) (lf 16712016089)) (node (lf 94569275629730) (lf 17114325175) (lf 123709890978005) (lf 3219847)) (node (lf 7315234853) (lf 126458200129735) (lf 66527500754985) (lf 3227975))))) (node (node (node (node (node (lf 548899) (lf 3342667) (lf 548899) (lf 548899)) (lf 12685025453) (lf 48933703852103) (lf 66527500509225)) (node (node (lf 47832447000599) (lf 136351522422836) (lf 47832447000599) (lf 47832447000599)) (lf 252231819058266134) (lf 7449731143) (lf 61030076833871)) (node (node (lf 10805813403) (lf 1753174) (lf 10805813403) (lf 10805813403)) (lf 103366643761306) (lf 53332287332377) (lf 8523849851)) (node (lf 30239321546787) (lf 35738356162593) (lf 139103053766869) (lf 3350935))) (node (node (node (lf 630813) (lf 3309935) (lf 630813) (lf 630813)) (lf 1071961176731369638) (lf 114912455598217) (lf 1925227)) (node (node (lf 18143619768341) (lf 105565599039546) (lf 18143619768341) (lf 18143619768341)) (lf 66524816023607) (lf 131956429430988) (lf 1974385)) (node (node (lf 4228112407) (lf 128657893703776) (lf 4228112407) (lf 4228112407)) (lf 68723570810925) (lf 136903762043033) (lf 68727664771132)) (node (lf 15503646887) (lf 9445602263833815416992) (lf 17047486682) (lf 3178773))) (node (node (node (lf 5570256915) (lf 1245208) (lf 5570256915) (lf 5570256915)) (lf 132503030833321) (lf 120410282221763) (lf 130857655943338)) (node (node (lf 101715094462601) (lf 119859653066816) (lf 101715094462601) (lf 101715094462601)) (lf 101717107974297) (lf 414379549934633028) (lf 141303419347153)) (node (node (lf 123156108116120) (lf 131957099724906) (lf 123156108116120) (lf 123156108116120)) (lf 7084401006900703232156) (lf 549489738181656602) (lf 17249067199)) (node (lf 6789194545579406164104) (lf 46734412161093) (lf 7181492323) (lf 3277089))) (node (node (node (lf 99516071190675) (lf 126455112319016) (lf 99516071190675) (lf 99516071190675)) (lf 270246767524986900) (lf 7315628109) (lf 139104127639725)) (node (node (lf 120407060603027) (lf 131954818023496) (lf 120407060603027) (lf 120407060603027)) (lf 9150449853405433594008) (lf 14564384967) (lf 679987)) (node (lf 1351717) (lf 11732417495893935570974) (lf 68725718605901) (lf 141303956250849)) (node (lf 15772115115) (lf 56630687899719) (lf 130857454854342) (lf 3277117)))) (node (node (node (node (lf 1597603) (lf 3227987) (lf 1597603) (lf 1597603)) (lf 15906349229) (lf 3837319124235667931144) (lf 136904835915977)) (node (node (lf 10256632915856673923090) (lf 105565330604086) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 104465954168998) (lf 53331750395977) (lf 13503584176538450182222)) (node (node (lf 10805813397) (lf 136353804124246) (lf 10805813397) (lf 10805813397)) (lf 35738222026797) (lf 66526963769417) (lf 8523833451)) (node (lf 1324087979945549858) (lf 292766964886405152) (lf 123709890928845) (lf 3178765))) (node (node (node (lf 1679533) (lf 3195259) (lf 1679533) (lf 1679533)) (lf 62126769446957) (lf 8560262142083443769540) (lf 59930565173291)) (node (node (lf 48929945346057) (lf 119859250413626) (lf 48929945346057) (lf 48929945346057)) (lf 35737953542169) (lf 5704933443) (lf 62129856716849)) (node (node (lf 35736342732825) (lf 139653010145376) (lf 35736342732825) (lf 35736342732825)) (lf 106115557187765) (lf 119311307448473) (lf 17249050813)) (node (lf 26940786647049) (lf 5570601027) (lf 53332555735073) (lf 3162391))) (node (node (node (lf 10403111059) (lf 136349643374616) (lf 10403111059) (lf 10403111059)) (lf 3959857203) (lf 119860459299010) (lf 62129722712109)) (node (node (lf 6789122479188201341064) (lf 128655746220096) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107875993) (lf 14564368581) (lf 141303419314353)) (node (node (lf 2617548835) (lf 136355548954736) (lf 2617548835) (lf 2617548835)) (lf 9298023808193998979228) (lf 14832853195) (lf 141304359002353)) (node (lf 8560118009301034123400) (lf 117111478853827) (lf 7181459491) (lf 3309861))) (node (node (node (lf 99516339658901) (lf 100067638165556) (lf 99516339658901) (lf 99516339658901)) (lf 12685090997) (lf 14027432133) (lf 1135039063399415980)) (node (node (lf 119857237680274) (lf 117661971955796) (lf 119857237680274) (lf 119857237680274)) (lf 34638710399019) (lf 53332287348821) (lf 2039989)) (node (lf 1315075283132653602) (lf 140200686117051) (lf 53332555767837) (lf 9482770506747171700960)) (node (lf 3020251173) (lf 12027736546106405347394) (lf 1071984270166769830) (lf 3350935)))) (node (node (node (node (lf 145138219417609) (lf 3318163) (lf 145138219417609) (lf 145138219417609)) (lf 1564849) (lf 110514274869385) (lf 136905372803241)) (node (node (lf 118207768879251) (lf 123157516910646) (lf 118207768879251) (lf 118207768879251)) (lf 104465886920854) (lf 12396644407632502292552) (lf 140203907735783)) (node (node (lf 14832345237) (lf 1785946) (lf 14832345237) (lf 14832345237)) (lf 68723570860085) (lf 123709622509781) (lf 8255266875)) (node (lf 100616656707747) (lf 141300197728417) (lf 9298167940976811278492) (lf 3293453))) (node (node (node (lf 1204243) (lf 100065759117336) (lf 1204243) (lf 1204243)) (lf 1369155863667154988) (lf 8560262142083443769480) (lf 4501501008774590709802)) (node (node (lf 3246879176145877778440) (lf 128655343566906) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 66524279119897) (lf 5839151123) (lf 508966138500743216)) (node (node (lf 10625612834976808796184) (lf 2031736) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 103916399665325) (lf 136903761928345) (lf 2089087)) (node (lf 3837174995301750308872) (lf 5570650179) (lf 53332220182560) (lf 3326231))) (node (node (node (lf 46732801122323) (lf 100066832859176) (lf 46732801122323) (lf 46732801122323)) (lf 3691405347) (lf 5436448843) (lf 68727060930605)) (node (node (lf 7969822190145161576584) (lf 139650862661696) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288703129) (lf 14295802005) (lf 9445818464107209818288)) (node (node (lf 3422871587) (lf 139654620758136) (lf 3422871587) (lf 3422871587)) (lf 69823350956091) (lf 120960977551514) (lf 141304358969569)) (node (lf 1342130966025822242) (lf 116561655931074) (lf 61029808365639) (lf 3162411))) (node (node (node (lf 954862087519248530) (lf 116560312827956) (lf 954862087519248530) (lf 954862087519248530)) (lf 12148056213) (lf 15906480325) (lf 1957999)) (node (node (lf 4093878299) (lf 126458065109076) (lf 4093878299) (lf 4093878299)) (lf 4501284810151336230954) (lf 53332287348809) (lf 138555109834932)) (node (lf 99517413499043) (lf 12819325111) (lf 68725718556701) (lf 3162371)) (node (lf 4094042157) (lf 127008023044291) (lf 62129454243913) (lf 3342661)))) (node (node (node (node (lf 11275534473) (lf 3195245) (lf 11275534473) (lf 11275534473)) (lf 1958059) (lf 128107668906183) (lf 1117024664621465768)) (node (node (lf 117657945956498) (lf 131953610063926) (lf 117657945956498) (lf 117657945956498)) (lf 31339772813337) (lf 132505178579145) (lf 16040943847)) (node (node (lf 2214846487) (lf 138553095848026) (lf 2214846487) (lf 2214846487)) (lf 35738221977629) (lf 136904298930391) (lf 68727732019293)) (node (lf 127005875314855) (lf 9445602264933595545776) (lf 17114603739) (lf 3244303))) (node (node (node (lf 5570207763) (lf 116558433779736) (lf 5570207763) (lf 5570207763)) (lf 12953460905) (lf 58829979639883) (lf 130857723322570)) (node (node (lf 101715094462613) (lf 139650460008506) (lf 101715094462613) (lf 101715094462613)) (lf 66524279021593) (lf 1744981) (lf 132507192074449)) (node (node (lf 123705863938201) (lf 131956831289446) (lf 123705863938201) (lf 123705863938201)) (lf 106115557138605) (lf 1794139) (lf 8523825214)) (node (lf 128104447402121) (lf 111063963566275) (lf 123709890961617) (lf 3277083))) (node (node (node (lf 46732801187861) (lf 117659019165736) (lf 46732801187861) (lf 46732801187861)) (lf 1482805) (lf 6241787981) (lf 139104396091627)) (node (node (lf 50031738740763) (lf 123158724870216) (lf 50031738740763) (lf 50031738740763)) (lf 136902151184553) (lf 48384350765126) (lf 1007699)) (node (lf 11208532131) (lf 34638576148511) (lf 53332555816989) (lf 141304358772929)) (node (lf 129204227498147) (lf 47833655337027) (lf 468430992672604198) (lf 3211569))) (node (node (node (lf 30238247673875) (lf 1474612) (lf 30238247673875) (lf 30238247673875)) (lf 30239992635415) (lf 5436465223) (lf 69826572574823)) (node (node (lf 6241394717) (lf 138552693194836) (lf 6241394717) (lf 6241394717)) (lf 103916399583387) (lf 48934106505241) (lf 16712016057)) (node (lf 98967322140834) (lf 1144019871287689398) (lf 123709890977997) (lf 3227907)) (node (lf 7315365933) (lf 126458200121538) (lf 57731273269289) (lf 3342663))))) (node (node (node (node (node (lf 141841429446674) (lf 3178833) (lf 141841429446674) (lf 141841429446674)) (lf 15906250925) (lf 57729796874311) (lf 136905372803303)) (node (node (lf 30238650327059) (lf 138550545711156) (lf 30238650327059) (lf 30238650327059)) (lf 279253966913847318) (lf 1712209) (lf 69826438324303)) (node (node (lf 10537361557) (lf 126458199326806) (lf 10537361557) (lf 10537361557)) (lf 104466155389082) (lf 66526426865737) (lf 8389615723)) (node (lf 56627600613411) (lf 292768064666533936) (lf 121510733455517) (lf 3178761))) (node (node (node (lf 147339658756124) (lf 3342703) (lf 147339658756124) (lf 147339658756124)) (lf 1450033) (lf 128107668906181) (lf 61030211084363)) (node (node (lf 13745439023113) (lf 109963645616186) (lf 13745439023113) (lf 13745439023113)) (lf 66524279136297) (lf 131956429430984) (lf 62129856946281)) (node (node (lf 1318945) (lf 131956428636256) (lf 1318945) (lf 1318945)) (lf 68723570810909) (lf 123709622493385) (lf 563017030879117372)) (node (lf 1035927981128999074) (lf 1597507) (lf 17047486678) (lf 3195157))) (node (node (node (lf 3025491222364862709779) (lf 126454038577176) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 132504104607917) (lf 129206375243971) (lf 1941613)) (node (node (lf 88520954912905) (lf 123158187999296) (lf 88520954912905) (lf 88520954912905)) (lf 106115288719529) (lf 414379549934632980) (lf 141303419347121)) (node (node (lf 123158188531868) (lf 136355146301546) (lf 123158188531868) (lf 123158188531868)) (lf 9298023808194401697964) (lf 549489738181591066) (lf 17114718399)) (node (lf 8560118009301034123428) (lf 1459208065542299714) (lf 6913024067) (lf 3178789))) (node (node (node (lf 117108257235091) (lf 128654135607336) (lf 117108257235091) (lf 117108257235091)) (lf 252230719546621972) (lf 14027432139) (lf 139104396091597)) (node (node (lf 120409073885339) (lf 136352864600136) (lf 120409073885339) (lf 120409073885339)) (lf 9150418326558640242840) (lf 14430036119) (lf 67076786634802)) (node (lf 29139809902627) (lf 11732696719070832541726) (lf 68725718605853) (lf 141303956250817)) (node (lf 129205167022243) (lf 56630687883331) (lf 130857454854310) (lf 3244351)))) (node (node (node (node (lf 13020446866) (lf 3277139) (lf 13020446866) (lf 13020446866)) (lf 8707709976289488486564) (lf 3837319128084159971336) (lf 136904835915945)) (node (node (lf 10256777031044749778962) (lf 109963377180726) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 104465954168982) (lf 62127843418185) (lf 132507192090855)) (node (node (lf 12684894365) (lf 138552827412566) (lf 12684894365) (lf 12684894365)) (lf 68723839311931) (lf 53332287234073) (lf 8523833435)) (node (lf 1324114368224616482) (lf 106115557171361) (lf 123709890928797) (lf 3195149))) (node (node (node (lf 13691617436) (lf 3219847) (lf 13691617436) (lf 13691617436)) (lf 62126769446953) (lf 7969930299079227113608) (lf 58830516477995)) (node (node (lf 18143619751945) (lf 123157785346106) (lf 18143619751945) (lf 18143619751945)) (lf 66524816023605) (lf 5704933395) (lf 508967238281003088)) (node (node (lf 53328528777241) (lf 1884262) (lf 53328528777241) (lf 53328528777241)) (lf 106115557187757) (lf 136904298930377) (lf 16980484317)) (node (lf 3837174995301750325284) (lf 6644342851) (lf 53332488683600) (lf 3211543))) (node (node (node (lf 84672462880915) (lf 138548666662936) (lf 84672462880915) (lf 84672462880915)) (lf 3557187619) (lf 128656552321218) (lf 68726792478797)) (node (node (lf 7969714099905612644488) (lf 131954281152576) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614297257) (lf 14564368533) (lf 9445818464107210014928)) (node (node (lf 2885984291) (lf 138554572243056) (lf 2885984291) (lf 2885984291)) (lf 1564735) (lf 14832853147) (lf 141304359002337)) (node (lf 8560118009301034107016) (lf 117111747289283) (lf 13060772241828601151522) (lf 3211559))) (node (node (node (lf 117108525703317) (lf 102266661453876) (lf 117108525703317) (lf 117108525703317)) (lf 12416622757) (lf 14832771277) (lf 1080994218401956012)) (node (node (lf 119859250954395) (lf 119860995244116) (lf 119859250954395) (lf 119859250954395)) (lf 67624193466427) (lf 48934106603593) (lf 2072789)) (node (lf 1315079681447600162) (lf 12953575607) (lf 68725987057741) (lf 9482770506747171569856)) (node (lf 4094009387) (lf 118210990497987) (lf 130857387475110) (lf 3178821)))) (node (node (node (node (lf 145140366901257) (lf 3195235) (lf 145140366901257) (lf 145140366901257)) (lf 1958065) (lf 119311039013063) (lf 132506789159081)) (node (node (lf 118209782161559) (lf 1490998) (lf 118209782161559) (lf 118209782161559)) (lf 1515577) (lf 12396716465226540220488) (lf 16175194343)) (node (node (lf 14832607389) (lf 128657491050586) (lf 14832607389) (lf 14832607389)) (lf 68723570860077) (lf 119311441764553) (lf 8255135803)) (node (lf 127004935774371) (lf 141300197695665) (lf 9298154428528259072156) (lf 3326221))) (node (node (node (lf 1543675923) (lf 102264782405656) (lf 1543675923) (lf 1543675923)) (lf 11879686313) (lf 8560262142083443753096) (lf 131407546245323)) (node (node (lf 3246879176145877762056) (lf 131953878499386) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 35737953443865) (lf 6107586627) (lf 132507192107241)) (node (node (lf 10625756950164884652056) (lf 2064508) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 103916399665309) (lf 9150593986187843240136) (lf 69827243663423)) (node (lf 97318121824421) (lf 13356277955) (lf 436899747296051232) (lf 3162395))) (node (node (node (lf 29139004497941) (lf 102265856147496) (lf 29139004497941) (lf 29139004497941)) (lf 3691405331) (lf 5167996997) (lf 13429734148749316948012)) (node (node (lf 7969822190145161560200) (lf 116561655005256) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101716973658265) (lf 990910679573102740) (lf 9445818464106941382832)) (node (node (lf 6644097059) (lf 139654889193596) (lf 6644097059) (lf 6644097059)) (lf 35738356211743) (lf 1810525) (lf 141304358969537)) (node (lf 12550774955) (lf 116561924366530) (lf 56631493189671) (lf 3244331))) (node (node (node (lf 954862087519273109) (lf 117659824472116) (lf 954862087519273109) (lf 954862087519273109)) (lf 846777897163456660) (lf 15906611405) (lf 62129856929895)) (node (node (lf 6241361947) (lf 128657088397396) (lf 6241361947) (lf 6241361947)) (lf 4501284810151336230938) (lf 66526963769431) (lf 2039929)) (node (lf 99517413531813) (lf 140200551866551) (lf 105180088500219139439820828) (lf 3187075)) (node (lf 7315267629) (lf 117661167575234) (lf 62129454243881) (lf 3162439)))) (node (node (node (node (lf 13423018121) (lf 3309933) (lf 13423018121) (lf 13423018121)) (lf 1564839) (lf 119310502125705) (lf 1080992019110232232)) (node (node (lf 117659959230615) (lf 136351656640566) (lf 117659959230615) (lf 117659959230615)) (lf 66524279136309) (lf 132506252353741) (lf 17114718443)) (node (node (lf 4228128799) (lf 139652607492186) (lf 4228128799) (lf 4228128799)) (lf 68723839311925) (lf 123709622509721) (lf 68726792364093)) (node (lf 12282290339) (lf 9445602264933595545760) (lf 17114603735) (lf 3260687))) (node (node (node (lf 1812127763) (lf 117657945423896) (lf 1812127763) (lf 1812127763)) (lf 16174686377) (lf 58829979607107) (lf 130857723322538)) (node (node (lf 88520954929289) (lf 109964048269376) (lf 88520954929289) (lf 88520954929289)) (lf 94298575369917379513745432) (lf 48933972369429) (lf 141303419347177)) (node (node (lf 123708011454621) (lf 136354877866086) (lf 123708011454621) (lf 123708011454621)) (lf 106115557138589) (lf 51133398278171) (lf 8523726910)) (node (lf 128104447385737) (lf 1613893) (lf 123709890896033) (lf 3178785))) (node (node (node (lf 10182836931263069331474) (lf 119858042454056) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 33538661834773) (lf 7315529805) (lf 132507057873101)) (node (node (lf 50031738707987) (lf 1638472) (lf 50031738707987) (lf 50031738707987)) (lf 136902151184537) (lf 48384350765078) (lf 1007667)) (node (lf 11476967587) (lf 69823216705591) (lf 51133398294605) (lf 141304224686305)) (node (lf 129205167038635) (lf 56629748359235) (lf 495453140528185382) (lf 3309873))) (node (node (node (lf 47830433718291) (lf 126455917625396) (lf 47830433718291) (lf 47830433718291)) (lf 34638307581975) (lf 7449747535) (lf 62129856897103)) (node (node (lf 4093878293) (lf 139652204838996) (lf 4093878293) (lf 4093878293)) (lf 104466222637226) (lf 66526426882073) (lf 16711884985)) (node (lf 98967590576290) (lf 1581121) (lf 139103322218715) (lf 3260675)) (node (lf 11611234469) (lf 1646665) (lf 66528037642313) (lf 3162443))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23ec48684ed1251 0x140c278890292b3 0x23b427b88f092b7 0x24824acc95912b6) (w 0x24ca4adc90509ee 0x257649a892f0be6 0x257e14f82a510e1 0x257c44682af10d9)) (q (w 0x13dc27d88dc92c3 0x240c28688d892c7 0xae442a496392c6 0xabc4464965911a) (w 0x25a6028804e92cf 0x1e6a4b5c79b0065 0x1c0198779105e 0x1c8a4b7c18b12db))) (q (q (w 0xd7c39d4971863e 0x25d6196830092e7 0x25de3328663005d 0x9c3ba882b0f19) (w 0x25ee02e8979800e 0x1a4bec44b0c85 0x19dc2ed47758eea 0x1dee3bd878e92ff)) (q (w 0x260e3cd8981804e 0xba4c2c21f02c5 0x18fc322820d08d6 0xcec19c802e930f) (w 0x262e19d89769313 0xf1a4c6c589005d 0xcc3cc87770fde 0x26460c48280931f)))) (q (q (q (w 0x25ba4c9c0850505 0xc0a4cac08b0112 0x11ac2aa499783ae 0x266e33b89229333) (w 0x98a19ec33d005d 0x13a24cec24d062a 0xfa426e499f8a2e 0x1fea4d1c4b11343)) (q (w 0x26963ce87fb9052 0x267a4d3c3f30bd5 0x20a43e8499f87e6 0x26a62ad87248fa3) (w 0xba4d5c67d0e75 0x9241d249ad8682 0x26c6160828e935f 0x1d224d9c36d12e9))) (q (q (w 0xc3c39249b58d2a 0x26e625484c8936f 0x1ce24ddc2490745 0x121439c49bd8d02) (w 0x20bc3dc49bf89ba 0x1ede41587b68f73 0x1ce24e0c669005d 0x27162da89c388fe)) (q (w 0x17924e3c6870e81 0xddc18049c987e6 0x27360ce85e69397 0x26c24e7c369051d) (w 0x199c4e049d186e2 0x274e33386d89383 0xc1a4eac6890e71 0x92c13349d781d2))))) (q (q (q (q (w 0x276e37284c893b3 0x16d24eec4b10a89 0xc5417b49df8926 0xcc3c287a293c3) (w 0x1e8e16989ae8f0b 0x17cc4d7c3e50bb1 0x208c3f449e38b8a 0xcc1b287e98f3e)) (q (w 0x279e1ac873c93cb 0x1cea4f4c1830bcd 0xd7c39e49eb86b2 0x27be0c185ee93db) (w 0x27c60b981930395 0x27ce36c82170d9d 0x179a4fac70f13cd 0x146427449f78c12))) (q (q (w 0x27ee0a080d493f3 0x162c4c649fd85b6 0x27fe00980b6931b 0x1a5c36b4a018562) (w 0x237c30188629407 0x11cc1eb46039266 0x281e28e8904940b 0xa32504c6970bc9)) (q (w 0x6842f34a0b858e 0x26b2507c697141b 0x6740e649ad8686 0xd2401483469423) (w 0xee423483d6868f 0x1ffe41587fe8693 0x1a2c3d088151049 0x16c13248258066)))) (q (q (q (w 0x285618f87249427 0x1dd250bc3e509b9 0xd3c17f47758eee 0x286602d84c68eef) (w 0x1e340134a1b8952 0x28760ce82948f1b 0xabc126830b04c5 0x28861858388943f)) (q (w 0x26e2511c1330b69 0x15c13249b980b6 0x289e1258282944b 0x1382514c0850509) (w 0x260c0194a2b810a 0x1de2516c1311307 0x12bc4bc4779905e 0x6242ee4a2f895a))) (q (q (w 0x2141a882829463 0x28d625987749467 0x176a51bc2c10749 0x124c35a4a398d06) (w 0x28f612982829477 0x1ce251fc6830bb1 0x4a42da4a418cea 0x291625484c69487)) (q (w 0x1312523c6790e71 0x19d43694a498952 0x293611786b09497 0x16c2527c08509bd) (w 0x8bc0d94a518266 0xc243924a538312 0x295e03b804e94ab 0x35252cc0f90b61)))))) (q (q (q (q (q (w 0x142c50c4a5b812e 0x25c16480d494bb 0x298624985ae94bf 0x6242ed4a638a02) (w 0x299e02d826694cb 0xca534c50514a1 0x1c3452349a5934a 0x29b62888a5094d7)) (q (w 0x27e21c1c3830b61 0x92c13149f9812e 0x124c28685ae94df 0x29ce2e285d894e3) (w 0xfcc30e4a758cee 0x26de38589b694ef 0x29e638583150e49 0x29ee38386490e41))) (q (q (w 0xa023cec79d0065 0x1ce253ec283132a 0xd5439d4a7f8cfa 0x2a0e2588a169503) (w 0x1ce2530c4f514c1 0x1ab41c54a858e1e 0x1ab616383a48717 0x1c82543c70d0e75)) (q (w 0x1c1439c4a898e0a 0x35c02480a09517 0x9341314a8d81aa 0x1e7c41187b2951f) (w 0x113a548c033011a 0x20ac3cc4a938772 0x934125888a8f33 0x8fc34c86d6952b)))) (q (q (q (w 0x2a661bc8748952f 0x10042d74a9b8d32 0x12ac37344038806 0x94c1a88280953b) (w 0x2a8623884a2953f 0x1aba551c4ed1491 0x124c33b85f50c92 0xac0168344954b)) (q (w 0x16d423e84dc868b 0x16442c9802e954f 0x164e36f82628b23 0x16c2554c3630e79) (w 0x2aae2b8872501f6 0x19ba556c3e509c5 0x2232557c02b0052 0xd7c17b4ab186aa))) (q (q (w 0x6745054ab384a6 0x2ade0ce828c956b 0x1f6a3fbc82b0fed 0x19b255cc0330f32) (w 0x18fa335c66b005a 0x4244c3466d8c8e 0xa4a4c3c30705fe 0x128436b4abb80f2)) (q (w 0x12c44774abd8ed6 0xe740878144957f 0x4140a2410f8746 0x2b0e238842e9583) (w 0xbfa562c3ef09d1 0x17242ed4ac783ce 0x16ec1cd4ac98316 0x8240ff82fe9597))))) (q (q (q (q (w 0x2b360e6815d02fe 0x2b3e384855b0e41 0x5fa568c01b0199 0xf6c2f44ad382be) (w 0x41c03a45e989c6 0x19d42f44ad58096 0x1fc641787f08bd3 0xbfa56bc6e5149d)) (q (w 0x20a43f94ad983ca 0x9c3bd87dc8fe7 0x1de4003477b8462 0x1fa63f480328ef3) (w 0x295a56dc7050e45 0x11c436b4a578662 0x170436c4add8da2 0x2b7e2ad88ee8b83))) (q (q (w 0x1c1c570c6490e45 0x2b9625884dc95c7 0x1e5601388150f29 0x992573c3bb07ed) (w 0xc9c1324ae98202 0x15bc0134aeb80ae 0x1c8c3908327064a 0x2bbe193872495db)) (q (w 0xea41e44af18ae2 0x29ca579c40f0822 0x1e640194a7387ca 0x2bd608087248f33) (w 0xba57bc1df05fd 0x23b257cc65f0cc2 0x75c1124afb8962 0x1944327802695fb)))) (q (q (q (w 0x1e6c417878f15da 0x1c1457886870066 0x1e6e082839e8f1f 0x35a576c63b0aa9) (w 0xa744c94aff8036 0x2c0e00d84349603 0xd32582c13b0749 0x45c2cc8b07805a)) (q (w 0x4cc15683889613 0x2a4e2348a929617 0x1cea569c1ff15a5 0x1c144b84b0d8e0a) (w 0x25ce3888972961f 0x27b24f1c67713c5 0x13ec5564b118e22 0x1df63be8006955b))) (q (q (w 0x1a3bfc77f000d 0x1e0c00347818f02 0x1e0e3c98026800f 0x9a3c8c791004d) (w 0x1e7c01940278f2e 0xce3d080328f27 0x12ea3cbc80d0975 0x20642e744bb901e)) (q (w 0x173e40b85ce8f3f 0x1eb238cc82d0e31 0x20ac3ea47a19056 0x1e9e41787a68f5b) (w 0x20023e4c82f0f91 0x20bc40e47d5905e 0x173e41785ce9003 0x1e2a38cc82f0e31))))))) (q (q (q (q (q (q (w 0x20a43d4478b9052 0x1ec641487b08f53 0x1df23e5c8290f95 0x20a43cb477d9052) (w 0x200e41188028f2f 0x1e0a3bfc8230efd 0x208c3c947839046 0x1e0640a87808f27)) (q (w 0x1ed2019c8150065 0x1fb400347b58fda 0x9e3f68026800f 0x94c1a882a11321) (w 0x5e60ff81788fdb 0x203609982b70719 0x203e31e82030c89 0xe1a40ac44b0779))) (q (q (w 0xba40bc3510542 0x20662a68587101e 0x19ca0bcc15f02f1 0xa1240ec63d101e) (w 0x208e37385dd09b6 0xac07548298312 0x243427c884c9057 0x1074311482d9252)) (q (w 0x21f2417c5e70bde 0x144441f4b1394f2 0x1c2c4564b1589ee 0x2641474b178e12) (w 0x20662c188189633 0x2c5448184ff1085 0x24842ad8914962b 0x248428888449637)))) (q (q (q (w 0x2c7e3248930963b 0xa8615b82a11069 0xa8442a82a31061 0xade30089348543) (w 0x20b24cdc99b1249 0x143c473482d962a 0x20ea58ac929109a 0x210a590c8dd0a22)) (q (w 0x2c54590850d0a26 0x1c2c38288bc962b 0x1aec35f863c9643 0x2c7e58f89329647) (w 0x2c9645289e71115 0x27b444e8a6b1135 0x1cf44f68ab0964f 0xd541af888c9563))) (q (q (w 0x2ac65588b249653 0x245a51cc5c51471 0x22d2592c7090e0e 0x1792595c70b0e0e) (w 0x2be431e4b2d8c12 0x79c57c863e965f 0x2cce0d085ee9663 0x2cd610e822102c5)) (q (w 0x2cde15e80130369 0x2ce615482a71061 0x2ce442a82bd1069 0x2cee04284e29673) (w 0x241c38386770c61 0x260a59ec9091216 0x4a459fc4910916 0x2d0e0f389869683))))) (q (q (q (q (w 0x2d161a8830f070d 0xa025a3c1d90c81 0x1c445584b4984a6 0x1c4438788ac9697) (w 0x214c14f8854969b 0xa9c159886c90ab 0xd54464485590aa 0x21c25a8c73d169f)) (q (w 0x214a5a9c8590566 0x2d4e5a982b9055e 0x16c44e285691305 0x2d5e25884de96ab) (w 0x2d664b587d50885 0x4d25adc7b912d5 0x1e0c3e24b5d8f7e 0x1e725b0c13516bf))) (q (q (w 0x17241f64b638f62 0xf1c3f787f70eea 0x2d9e374893696cb 0x3825b4c34312ed) (w 0x3c608e803f01e2 0x1b9a5adcb5b01c1 0x116c5b24b6b849a 0x131c26280550802)) (q (w 0x1fd25b2c3b308fa 0x24125b6c3c7000e 0x2dbe479892109da 0x1ce424289a507d9) (w 0x2dce3d4879096e3 0x260a5bac0df12f1 0x1bbc49b4b7786c2 0x2dee527889c96f3)))) (q (q (q (w 0xe1a5bec35f0505 0x260a5bfc22f0556 0x13d446b44898912 0x13bc46e4b8189da) (w 0x28e25c0cb8111e2 0x1fdc3f74b838312 0x6cc0a68190970b 0x5ac1314191836a)) (q (w 0xa3a5c4c311170f 0x8bc1c34b8b812e 0x2e3e09383a0971b 0x1b9a5c8c48d0b5d) (w 0x2e562e58b93896e 0x20825cbc60511bd 0xd5439e4b99804e 0x12e625c877c9737))) (q (q (w 0x2e425cec5051431 0x12bc3ba4b9f8ad2 0x1ba449a4ba1895a 0x15642558b9c9747) (w 0x59c0b58a2e974b 0x2e9e33e8972945f 0x2e225d4cba3126d 0x2eae1598b89849a)) (q (w 0x2eb62b685691301 0x17925d7c67912e5 0x120c4c14bb18d1e 0x150439c80dd08ae) (w 0x2ece25584c50a8a 0x2ed62e385c912d9 0x2ede4988a6b1265 0x23ca5dcc2b31269)))))) (q (q (q (q (q (w 0x4c2084bbb8dde 0x18c422c8634977b 0x2efe5dd89368c6b 0x5b25e0c7111271) (w 0x1741324bc38f96 0x2f1e1268313178b 0xc2c5e4c12b0711 0x2f3625484de9797)) (q (w 0x1aba5e7c1dd0c7d 0x19e44984bd1967e 0xc2c4644bd39266 0x2f5e4e185ae97ab) (w 0x1efc3e08799175a 0xa0c5b1808e97b3 0x12b41e184c496c7 0x12bc02a84c68787))) (q (q (w 0x2eb41e1877d17b7 0x1e643ce896b0f1a 0x2f761d786e68787 0x140c1e14bdf898a) (w 0x13241d7879e8787 0x15a451787950dce 0x270c4ea86870b5e 0x2f6409a805b0786)) (q (w 0x1ce439e836116aa 0x5ac49a8503178e 0x1e7e1bf824d02ce 0x2d525f0c3ef001d) (w 0xd842818bd9026a 0x2e24133805b0e7a 0x218c3cf8935178e 0x1ba41268b5106fe)))) (q (q (q (w 0x148c1f984e88f3f 0x1e7c3748bb896a3 0x2d5604b8b508f3f 0x228a3cfc79f10c5) (w 0x24425ecc8d506a2 0xc2c5854be38952 0x1e7e3cf89389617 0x2f960c380170361)) (q (w 0x1e7e5df8bc10f3d 0x2f0604b836f051d 0x12bc3bc4be785be 0x1e7c49b4be9895a) (w 0x2fae23084c88f3f 0x27223cfc79f1241 0x19e44414bed8c12 0x1e7c43e4bef9102))) (q (q (w 0x2fc62b58a788f3f 0x38c5f9c1d505f1 0x1b9c3db87ad0b96 0x13043c687910efa) (w 0x994232816700aa 0x1c8c5d58a8f178e 0xacc126831514f2 0x2fde24284dc97eb)) (q (w 0x1e7c5fccbf11241 0x2ff609a8aa697f7 0x1600080050975 0x38a25dcb891301) (w 0x9943c180390f7a 0x137a5ffc24d1712 0x25e2600c4b5007e 0x2a3c5c48c0382ce))))) (q (q (q (q (w 0x301e3c78738980b 0x1e5417c87d903aa 0x2a3c5c48bff02ce 0x2bc41b0824d062a) (w 0x2ffe29e8a790ade 0x30263ca881f0cad 0x16d2605c62d03a9 0x270c606c56f16c2)) (q (w 0x1bac4794c0f97ae 0x304e10c863e9823 0xbac5908bb917fd 0x91c36c4bff8f3e) (w 0x2604607896a982b 0xdc25a84de981f 0x2fec6088bfe982f 0x1374021808c97f7))) (q (q (w 0x15bc5c84bff89c6 0x2fee5fd88629723 0x24d25b9cb7300c1 0x2f0c3c84c198dd6) (w 0x2c845fd873c9837 0x9a5fdc79f05d6 0x11942bb88131712 0x15dc3c18810983b)) (q (w 0x11945c48aeb183f 0x93418a8a790e46 0x2fee5fd89209843 0x308e092811f0169) (w 0x38a5fdcbfb1271 0x1efa01fc121007e 0x29e2090c1350f32 0x2d544974c258ab6)))) (q (q (q (w 0x211444b890511be 0x309e612891496ab 0x2d763cc80f916b9 0x24845fd8c270f3d) (w 0x2b7e2b58ade8f3f 0x2fee18781330711 0x260a614c4670945 0x16bc5eb831708be)) (q (w 0x1cf41b087250e42 0x30b603581189857 0x2df23cfc79f10f9 0x12142074b7d84a6) (w 0xd844b54c2f9386 0x1c8c0f882f49863 0xacc5e34c33862e 0x30de0e8863e986b))) (q (q (w 0x28922e7c0030b9d 0x99a512c24d0626 0xc2c17b4c3982ce 0x30f65d6896a9877) (w 0xc4e126831315d1 0x3a574c1891691 0x12c0384c3f81ca 0x17944974c41820e)) (q (w 0x31160cf828c9887 0x1b9c623c3b309b9 0x312603f87790966 0x17ba625c0790165) (w 0x112c0074c4d834a 0x18140098c2e989f 0x16d422e85b0985f 0x16c45eb812098a3)))))))) (q (q (q (q (q (q (q (w 0x3156221854a98a7 0x24262bc0db0a89 0x4c50080b500a6 0x298407e85b498b3) (w 0x2d7a530c4f50926 0x16bc08e81350922 0x157462b4b5f8b62 0x315e3d681d48abb)) (q (w 0x3a62dc50311e5 0xacc4314c5d87ea 0xedc20983d298bf 0x318e075855498c3) (w 0x12ea5bfc30b16fd 0xfb225dc2b1144a 0x12a426e4c658766 0x354086814698cf))) (q (q (w 0x19f44974c6981a6 0x1ac2636c93318d7 0x1372637c22b0caa 0xac45094c718966) (w 0x5660ac8c0a98e7 0x1e843ba83dd17fd 0xf761ee8c709817 0x1aba63ac4ab0989)) (q (w 0x102a63bc49108c6 0x49c2d94c7987ca 0xee423483d298f7 0x17240c385da98fb) (w 0x1a2c328872298ff 0x1e145bb8827062e 0x3a345c3610e22 0x7ec3914c818132)))) (q (q (q (w 0x321632a87229907 0x2e443c64c87862e 0x1fcc3c84c899556 0x311400743c98792) (w 0x15c418c87248fe7 0x15bc32987209917 0x32366438c8b0f1a 0x323e2ec86e109b9)) (q (w 0x1322648c4f507ca 0xc2c5c64c9380b6 0xacc15588d0992b 0x1b9c0ab81b0992f) (w 0x103c62484db02ce 0x4e424780b518b2 0x4c2898a250976 0x6c630082b3049a))) (q (q (w 0xf6c26dc6230bc9 0x23a44a984fb17fe 0x25041b087930f66 0x243c28f8a5a9893) (w 0x213c0a082c91892 0x25ac3d987c50362 0x19d433e86810f26 0x27b439c83611142)) (q (w 0x8438885ab0e7a 0x23a44a7895306fe 0x1c445cd88ce9893 0x1ecc3e281b098b3) (w 0xd843408c310f26 0x22fc39e89ed0e72 0x32520d8c7111736 0x13ec5ff4c9586aa))))) (q (q (q (q (w 0x326e0d282949933 0x32644618c9d812e 0x1e4c3d984db07b6 0x19d433e86811196) (w 0x1ce4558834f06c2 0x6c441c873d13da 0x316464a88d1117e 0x325c38885ab05d6)) (q (w 0xf142af84c48363 0x12a45f58b7689b7 0x13fc479805b1436 0x2ac61588a251712) (w 0x2fa404885cf0dcd 0x99c09c81670162 0x16c28587b10f7e 0x23cc618879d0f32))) (q (q (w 0x19f434086ef1562 0x27b439c8a6b06c2 0x9342d58a250e7a 0x24d4158837f0e22) (w 0xecc5b845cf8f3e 0x12a427886e709ba 0x2d54388873d06c2 0x1ce433e86ef11e6)) (q (w 0xffc388824d13da 0x36c2af897893db 0x2ac62a5854101be 0x2d5624a80271015) (w 0x24dc2e789ed1269 0x171437345cf9266 0x2dc611a81b493db 0x11a5f5c45b16ed)))) (q (q (q (w 0x12ac126805501be 0x327e1a08590808f 0x2322650c44d1039 0x173c64b8c59192a) (w 0x50428f8a5e8b9f 0x31661e2840a94bf 0x141c5bb83db091e 0x23cc5e388df1886)) (q (w 0x1bbc5d582b30c02 0x19d433e86810c46 0x24d4388873d0e72 0x504164839e992b) (w 0x24cc64a8c48992f 0x173c0d885cf0f3e 0x201c24a41b18f3e 0x6c60d888628b9f))) (q (q (w 0x3126535867d1275 0xf9446b4c958e72 0x6c65b381b09947 0x1a2a652c2ad1425) (w 0x4042b283e507c2 0x13ec53c84dd0e72 0x182345c4b10e22 0x2dda653c0df01b6)) (q (w 0x2dda654c5650ace 0x2dda655c5750ae6 0x29e439183130ca6 0x1a045c483150e22) (w 0x2fd42b08bb2995b 0xd843888bab186a 0x1c4465687389767 0x1c44499873d1772)))))) (q (q (q (q (q (w 0x26f46554bb98362 0x1c446438a791822 0x2ee4388873d1266 0x5440b641b18362) (w 0x2fd61f684e09773 0x7560a781ed03a9 0x218a0f6c4f11799 0x4e40584cab8362)) (q (w 0x32b63d787c10122 0x170a657c141073d 0x1b52364c3a10d92 0x12ac2a24cb1848e) (w 0x270409f86c89967 0x2112364c75f0e66 0x12ac1ce82c914ba 0x15fc2c88915048e))) (q (q (w 0x232444b86c90aae 0xd7c1aa834f0ebe 0x131c5f48cac8d93 0x16c2858bdb1436) (w 0x11845f484c8995b 0x24da65acb771862 0x325c42246c98d92 0x170a64bc8c9112e)) (q (w 0x5042c88cb7893e 0x23244228341135a 0xc2450983550ebe 0x8265cc24d0566) (w 0x44c2e180d70942 0xe8c102834b022e 0x1dac65dc1410592 0x32e445088d3109e)))) (q (q (q (w 0xacc36483091426 0xd7c1a7824d05d6 0x1e7c5df893506aa 0x1a1c39c46c99956) (w 0x197465cc931177f 0x32b42ab8cb50e66 0x325c02d826702ce 0xacc5d58bbb186a)) (q (w 0xd3c388824d0b56 0x13ac1aa835f06c2 0x2faa656c9350ebe 0x1c44207840d1386) (w 0x32d611a819097d7 0x1e7401987d10fbe 0x4c5f583e507c2 0x1454474890f0c0a))) (q (q (w 0xd541af83610a4e 0x32b449b4beb89d6 0x2414605878c995b 0x14c428f845311be) (w 0x1544648845135a 0x59c5dd8c3500b6 0xacc5d5826304ca 0xd541af8361049a)) (q (w 0x302e49a830909d6 0x14ac4278a2517d5 0x2f325f5cbab0566 0x8448780cd00f2) (w 0x14c428f81410592 0x2fac47e8a13109e 0x254c159826500a2 0xc2460588a111a6))))) (q (q (q (q (w 0x1e7c36484eb195a 0xd7c65586a5049a 0x32a2364cb6706aa 0x1ce453c8c21185e) (w 0x144c27e890c97d7 0x30be12086d49817 0x191c61ac7390cea 0xc5438884a10e46)) (q (w 0x144c5f54cad8ed6 0x32b45c4893511be 0x2fae38885ab0562 0x32ac3cf876b192e) (w 0x1b241aa835f069e 0x179a656c3551192 0x1a2c6104cbd8d1e 0x99449a88df120a))) (q (q (w 0xac447985270a2a 0xc54388824d0b56 0xc541268c729843 0x23243b58c96997f) (w 0xd3c655879f197e 0x32b4364835506be 0x32b60a080d6992f 0x32ac3cf8cbf17d5)) (q (w 0x1b2438d8c97068e 0x32ec4224beb85d6 0xd7c1a7889717d6 0x1c6c64b83470ed6) (w 0x32ac3cf82eb0d92 0x14c4293883c97d7 0x3074345883e992f 0x16ac41e883b0a2a)))) (q (q (q (w 0xacc189824d04ca 0x29e438883150e46 0x1a2c60e4515992e 0x147c29588ed11ae) (w 0x1c8c2d58c970a2a 0x93418a82650e22 0x30841598a790626 0x2fac49a84eb1766)) (q (w 0x1b2465586a50f3e 0x1a2e2e2897e8a2b 0x992364c01b0865 0x2baa029c05304a2) (w 0x72a4bfcaf10dbe 0x9925d9c19d059e 0xddc17f4beb862a 0x30863718262983b))) (q (q (w 0x4b6191812d0719 0x325e11786010d65 0x32ee1808201060d 0x80618382010699) (w 0x2cea50dc4f31435 0x12842e14cbf89f2 0x330e1db83fc9983 0x324a662c4a10869)) (q (w 0x1552649c4a909e6 0xfa44b64cc781ce 0x184c21b4cc987ce 0xac01486709997) (w 0xa14044877c999b 0x293a667c1890b8e 0x285a668c4ed0952 0x13cc5274cd38952))))))) (q (q (q (q (q (q (w 0x29d266bc4a919ab 0x8bc40b4cd987ca 0x336e33e86b0902f 0x2fb266ec7051429) (w 0x1c445404cdf8d1e 0x33861ac82809503 0xa4a671c1e50c7d 0x1c8a672c19906de)) (q (w 0x8f41124ce7862a 0x1acc1c285b699d3 0x40c07f8a4499d7 0x116c22e8a4899db) (w 0x33c62788a4499df 0x284a679c4ab098d 0xd8439e4cf5856a 0xd4c5e54cf78e22))) (q (q (w 0x33e619682fe9797 0xdb467dc33305fd 0x33fe02d8bea99fb 0x2ca646c70b1919) (w 0x1f941944d018032 0x22c26f43298f06 0x11061d584409a07 0x1c82656c5331959)) (q (w 0x1e0c3f24d058ae6 0xa140c185e88fcb 0xd8c04082828bd3 0x341e1928c848103) (w 0x1c0a684c6870f31 0x284a685c7670c26 0x19e45434d0d863e 0xa641a88a209a1f)))) (q (q (q (w 0x34461f084dc9443 0x300a5e2c31d1789 0x22c1414c0382d6 0xd5e125829906ae) (w 0x344e0f28379060d 0x285268ac1e5060d 0x4c41c44d178e12 0x98c0f983869a33)) (q (w 0xc6c5c341f38636 0x12ac2b084c6970f 0x158438487249a37 0x347e38389ec9a3b) (w 0x348612b84af0dcd 0x5560aa814d04c5 0x348e3ad83710e91 0x1c8a692c7070e49))) (q (q (w 0x60c14a4d278e16 0xb2404b89ce9a53 0x34b608f873c9a57 0x34be2e385c90ef9) (w 0x29225d9c60f1765 0x1c3c39e4d318ad6 0x34d61ad89829a67 0x5269bc3770e91)) (q (w 0x1c7426240158f0e 0x270c24c471d8dba 0x34ee09980b09a73 0x1db2543c683150d) (w 0x34f61cf839b0d9a 0x1c9269fc2211825 0xd9a6a0c3230ace 0x182c4e643678fd2))))) (q (q (q (q (w 0x350e3a687488fd3 0x338a6a2c69b0e91 0x18543814d478d3a 0x2c604280b09a93) (w 0x352e1638369156d 0x1cfa6a6c31f0e51 0xa7c5374d4f86b6 0x354608683a094df)) (q (w 0x33a6a9c10901d5 0xea46384d558a5a 0x355e116898298e3 0x35664838ae91155) (w 0x1c26adc6771101 0x15b42d84d5d8226 0x15a42d74d5f8262 0xa641404d618922))) (q (q (w 0x200c3de4d638496 0x13b46af48038886 0xa0433a89ee9acb 0x30224f7c35f12e6) (w 0x2f140fd8d6788c6 0x1b7c38385930e3a 0xabc50a831f1a9a 0x348412a877c8e3b)) (q (w 0x12843b585c29ad3 0x35b61b987489ad7 0x35c63a88d6f8d42 0x182c6b9c19b0bcd) (w 0x48c07b8b5a9aeb 0x12e22a5c54b0a82 0x45c01744b7896e 0x13f450b44b988ee)))) (q (q (q (w 0x35de00e843096b7 0x1c9432983190f19 0x26144c34d798e42 0xfb24c2c6370416) (w 0x35ee39c84dd090a 0xba413c785104d 0x190a6bec335066e 0x87c1474d7f83ce)) (q (w 0x9243684d818522 0x5ec0db839a9b07 0xbfc1808161020a 0xda41608277051a) (w 0x41c4ba41618052 0x6320b0c36902c2 0x18f20dbc0330fa6 0x10da6c2c3fd0776))) (q (q (w 0x1ce2661c4351986 0x361e68886810dba 0x155261cc24f1871 0x15ac53d4d8981d2) (w 0x363627d8a169b17 0x2bd26c7c56b1511 0x2bd6193826b0b26 0xe1a6c8c0e90609)) (q (w 0x16c4ed4d9383ee 0xe324edc2b51426 0xd644c94d95845e 0x1c2c18787229b2f) (w 0x32161908c849b33 0x1c8421c86470c79 0x1e406744398a82 0xa1e15282869b37)))))) (q (q (q (q (q (w 0x36762b983c50989 0xc8439181f70719 0x36862ba87249b3f 0x49426f4da38646) (w 0x40460f4da58e7a 0x36a607e83889b4f 0xfe26d5c56b136d 0x13b45e64dad8776)) (q (w 0x68c0c081629b5f 0x119422f85b69b63 0x7dc0fe838c9b67 0x36d61db83d683ef) (w 0x27da580c24b1601 0xdc450549f78d2a 0x1a36413868c9b6f 0x10da413c24b0509))) (q (q (w 0x341eb4db987ae 0x36f61b687489b77 0x32fa119c2330719 0x28f26dfc79907d2) (w 0x6541464a3d86a2 0x370e0f3863e9b83 0xa14132803700c1 0x57c0bd4dc5853e)) (q (w 0x372627b8b569b8f 0x372e0fc81f5035d 0x99240bc30f102d 0x339a6e6c05b053a) (w 0x1c144f34ce78e16 0x374600580ea9b9f 0xa426e9c6e1098d 0xa326eac097058a)))) (q (q (q (w 0x9440304dd786ee 0x376e2ad85ae9bb3 0x2a8a516c12b1459 0xd7c5a44ddd8ad6) (w 0x37861a7873a9bbf 0x378e47e8daf121d 0x2726f2c067009d 0x7c40ac4de7809a)) (q (w 0x33961638ce482b3 0x2aca6f4c69b0bdd 0x1c3c4ea4ab38e22 0x35d634b8d749bd7) (w 0x28fa6f6c5f519b1 0x181459b4a3f8b8a 0x2e563898b94966f 0x15725cfc501173d))) (q (q (w 0x1c2c643455d8e2e 0x322e3858c8a990f 0x34325c3c2ab170d 0x1c445cd4d0d855a) (w 0x2d2e1758b4a9bdf 0x2c9a67fc24d19fd 0x1cd43cf4b278e22 0x30ce3858c329be3)) (q (w 0x6c2655c25d1955 0x142c4ed41b18e6a 0x14560d4851493b7 0x2ac26b4c6e31ad1) (w 0x1c146074ab18956 0x365e1518d96981f 0x32aa6f8c25d1be1 0x6a40d84cab8e6a))))) (q (q (q (q (w 0x145612e85148363 0x27ba5b2c6e116c9 0x1c5c55849ef84a6 0x37ce56f87209563) (w 0x73a6fac01b0399 0x2a944984df78036 0x10d423683d69bf3 0xb7c1cf4dfb8866)) (q (w 0x37fe34f87489bfb 0x12a43734e0186f6 0x3816089834c9c07 0x34a703c1e5130d) (w 0x51c0a4810d0036 0x16c1568d3a9c13 0x382e0cc828c9a77 0xbfa706c4670949))) (q (q (w 0x38461bc8e0f83c2 0x106c23c4e13801e 0x1584489441b882a 0x21fa56fcadf11e2) (w 0x2fea6adc8831ab6 0x20cc43782a306a2 0x3aa5fdc87110da 0x13b42d74e15809a)) (q (w 0x21bc129886c9c2f 0x386e376887c9c33 0x3876309852f0859 0xfda4fdc2df13f5) (w 0x6840b14e1f8896 0x150424188249c43 0x26140074e238e72 0x112407380e9005e)))) (q (q (q (w 0x33a40c049858896 0x87c2f34ce982ba 0x389e2768c669c4b 0x282a714c1a50bcd) (w 0x2be436a4e2b8332 0x1cca716c5b9027e 0x32c42c84e2f935a 0x94c373472f8e5e)) (q (w 0xe92719c4a91c63 0x8ec36a4e35848e 0x38e630b86d89c6f 0x19243c6815318ad) (w 0xbdc17a846501ee 0x26dc6cc8c871692 0x54e385830f04a6 0x315e12987171539))) (q (q (w 0x35271dc76b1b05 0x185c6fa4e3d9c12 0x38fe34188809beb 0xc12720c2150da5) (w 0x15845444e4381ce 0x391e04c82949c8b 0x11324d3c611134d 0x1d9c6a44e498776)) (q (w 0x17f42ee4d4985ba 0x1a445974e4b8312 0xd441528a7c9c9b 0x190c10e863c9c9f) (w 0x1c14387891c9ca3 0x255c384891e9ca7 0xd6439f4e539ca6 0x395e2c185549cab))))))))) (q (q (q (q (q (q (q (q (w 0x35a272cc4f5142d 0x163c0174d698dbe 0xb40bf458d8b1a 0x163e005800907ae) (w 0x18fa72dc2230bcd 0xdec3a44e5d92ee 0x398615281529cbf 0x398e44a81891245)) (q (w 0x399672586e30509 0x399e4a88359119d 0x39a63a482210529 0x2e2a735c2ad00a5) (w 0x8240bf4e6d859a 0xa3406082949cdf 0x161c2c1802e9ce3 0x296e1668a5a8b0f))) (q (q (w 0xba739c21f13ed 0xbfc18081df01ce 0x39de70d89349ceb 0x24ba73cc1fd0651) (w 0x26a273dc8630bf6 0x1d224d4c53d162e 0x7f46c94e7d843a 0x39fe1b4828c9b27)) (q (w 0x375c14a82cd0139 0xcbc0174e8186ee 0x17145b54e838662 0x3a1e35087489d0b) (w 0x1cf2730c3511cc1 0x1e646bc4e898e2e 0xd8464387171952 0x32a638b8e89137a)))) (q (q (q (w 0xc2418589cb1165 0x1c5438988ac9d13 0x50e0a185c29d17 0x72746c33915ed) (w 0x1cf2747c2d1059e 0x375444b4e918e0a 0xcf2749c1830312 0x1afc107433d867e)) (q (w 0x15842a4433f8d9a 0x1c941c1873c8a93 0xe0e27b87050ad6 0x138274ac19d0521) (w 0x273a74bc4f10952 0x33bc62c4e998592 0x3a6e0bd827698b3 0x3a76010853701a5))) (q (q (w 0x3a7e0d2837b0519 0x2ce15e80130165 0x2ada750c2c31d29 0x112c7284ea38586) (w 0x1f2e3e587909d4b 0x2ad2753c2150da9 0x3aa60ce860b1cb6 0x17ba755c3690601)) (q (w 0x141c41d4ead87ea 0x3ab40074eaf8a16 0x391e72386a11d63 0x712759c44b0c79) (w 0x6641494eb5847a 0x3ae60cc82949d6f 0xa4a75dc6991a85 0x38275ec0970592))))) (q (q (q (q (w 0x1a8472f4ebf8f6e 0x391c2738b329d83 0x1d143a181a5052a 0x2e5c4314ec39d82) (w 0x19263248a4c972f 0x13a762c09305d1 0xae45c64ec780ca 0x2dd606d8b74971b)) (q (w 0x1372764c17704ed 0xef2765c4b109ee 0xf2c2188ecd88ce 0x3b4654985549d9f) (w 0x32da769c36f0745 0xb41a54cb78ed6 0x1340504ed58056 0xbc2248b2e9daf))) (q (q (w 0x3b6623983bc965f 0x39e276dc1fd1305 0x2ed43734edd88be 0x117622e8c1e976b) (w 0x24c276fc33b005d 0x15ac4634ee18e0e 0x25c439088c11dc7 0x2482772cb1f1dc2)) (q (w 0x141441f4ee78ad6 0x210a774c90311da 0x23c2775c4ed09e6 0x3ba4775883d09f2) (w 0x24144dc88f29dd3 0x12a44824eeb908a 0x3bb477384c49ddb 0x24dc776c8f312b2)))) (q (q (q (w 0x3bc674889389ddf 0x3bc2779c95b1269 0x362c4944ef1869e 0x3bd64a6894711f6) (w 0x3bde38287071295 0x3b9670d8ee5126d 0x3be649885c5125d 0x24e44988a39125d)) (q (w 0x24cc64a89389473 0x3bee39e8938992b 0x3bfe49b8efd9dee 0x3c064988683125d) (w 0x3c1677b8f038e76 0x3c144a48a871281 0x1c1449b4f059272 0x1c1438689489e0f))) (q (q (w 0x3c2e1a7873c9e13 0x28fa786c9391e12 0x241449788df07ca 0x3b9c4794a3f9262) (w 0x22a2787c7211dcf 0x2182788c8ab0952 0x171447a4e639cc6 0x12a44854f1391ee)) (q (w 0x43403a4f1591f2 0x21ca78bc0d301aa 0x21fc43b88811bda 0x3c6e67388b09e33) (w 0x278278ec937163e 0x3c7e45889e1849a 0x239c48684f51251 0x41c075496392c6)))))) (q (q (q (q (q (w 0x3c8e3cf88b09e43 0x24e26d8c6111b61 0x366446a4f039e06 0x3c9e3b586d49e4b) (w 0x2c84794cf0912ad 0x3cb610d863e9e57 0x1c4445d4f2f8446 0x3bdc7944f319642)) (q (w 0x24bc54389309e53 0xd3c79ac9391e67 0x3ce60f081629e6f 0xba79dcb1f126d) (w 0x8bc4644f3d827e 0x3d060ba820e9e7f 0x23247a1c31f10f9 0xf527a3c7231e8b))) (q (q (w 0x1b527a4c413076e 0x11b41ec4f4b88da 0x2c4154f4d8846 0x23da415c3d507b2) (w 0x24827a7c8e30a0e 0x1bb47914f518a06 0x3d5658f87229ea7 0x3c3e49b8b1f1e1d)) (q (w 0xd3c3a28f2b1e05 0x88c7a686d50c12 0x254a781c82b042a 0x2cac3904ef59dea) (w 0x2c7c47989210ad6 0x12a44f64f2b926e 0x1c544a44f5784a6 0x3caa595cb2b1176)))) (q (q (q (w 0x17bc7824f2b8b3a 0x87c1118f49069e 0x12c7904f059e56 0x15547818f049e43) (w 0x37441eb4f038692 0x1ccc37883450212 0x37461b98745068b 0x3c1645e87151295)) (q (w 0x3c14388870d1169 0x3cae1a78efa9e0b 0x3c0c6e88f599e0a 0x1b526e8c3490aaa) (w 0x257c4b34f038ec2 0x227c14c88d092cf 0x17bc79a496792ce 0xd3c111821f06f2))) (q (q (w 0x1a2a6e8cdd11e92 0x3a40074f358312 0x240a7aec5551eb7 0x1c344984f5f8a02) (w 0x83a7b1c73d1ec3 0x185c3ad817d068e 0x17bc30e4f658d9a 0x108c23684a29ecf)) (q (w 0x3c7678e887c9ed3 0x85436a8f6b8de6 0x1d1c3a2859d1ed2 0xedc1fb4f6d9ba2) (w 0x3db67b68f0c9edf 0x3c8a7b8c4131edd 0xa7c44b4f738de6 0x1240074f7590fa))))) (q (q (q (q (w 0x228c14f88889eef 0x38fe71f887e9ef3 0x3db27bdc2c11e45 0x3bfa7b6cdd10dde) (w 0x3db4377834f06f2 0xc2c67a4dd19ba2 0x30ee1268c3a9edb 0x22fc4658ded119d)) (q (w 0x32ac43b4f7d9186 0x225479a88609eff 0x3cd64938923124a 0x35664498d5910b9) (w 0x235a5f7cbef1111 0x21fa7c0c4fb09e2 0x21b444088751eae 0x24b27abc87710de))) (q (q (w 0x23ac4a88943154a 0x21a24a5c94b12ae 0x252445089411706 0x3e0e111863c954b) (w 0xaa644b82a91089 0x24da6e8cf2f1ba1 0x3e1e79d8f858e42 0x1d143a382150daa)) (q (w 0x1c827c4cb2b0aae 0x13c42624f8b9e76 0x2cac3904f8d8952 0x3bea7c7c9371e76) (w 0x3d341a78b2b1f12 0x29244794f899ba2 0x1ba44ac8f91920a 0x3d642bf85570b42)))) (q (q (q (w 0x3d666e883bf1f12 0x3be27c4c723126d 0x13c0074f938bde 0x13c0ba800e9f2b) (w 0x3a9e1118ea69f2f 0x3d666e884d11eb1 0x22c47ccc9b71191 0x250457488689f37)) (q (w 0x23427cec8bb1142 0x21c2150cb530542 0x3e0a7cfc315061e 0x3d667ac8dd10a9a) (w 0x3e0e28584f1107d 0x20da7d0cf191105 0x33d27d1c8ab010a 0x19d42f74fa5849a))) (q (q (w 0x23fc65588749f4f 0x1e7c45e4fa99152 0x3eb615389909f57 0x374233bc6771499) (w 0x3b8449b4faf940a 0x37442688fae9f63 0x3ece7948f869f5f 0x3a7dac61707a5)) (q (w 0x3cbc7864fb79bca 0x3cda786cf5906f2 0xf643048f3786f2 0x3ee67ac8dd108e6) (w 0x3ee47ddc1df0c85 0x3d646e88f0d131a 0x3742786cfaf0772 0x24d2786cf0d09a2))))))) (q (q (q (q (q (q (w 0x3ebe47989051f1a 0x155c1df8fb30b42 0xc127dccdd11e1a 0x263419c821b0a9e) (w 0x3ee66e88f591f72 0x3ee42c283791f65 0x3cbc6e885571e1a 0x8541074f0d9eb2)) (q (w 0x13441eb4fb98436 0x183479b4fbd88e6 0x3c346e8847307b2 0x37442688f591e5e) (w 0x24f434189449ba3 0x2fec43d4c499892 0x2c2c4274bfb9e3e 0x22ec49588d3110e))) (q (q (w 0x3c365958bfb1617 0x225c78fc3511191 0x3c367868f379162 0x1bcc17184cd151a) (w 0x240f48225034a 0x1d6c0a380d901d6 0x395c3a686cd0eb2 0x1d242d0802b005a)) (q (w 0x31f41e983d50042 0x3d66304860b0d2a 0x2fee79b8b2b17f5 0x51c786c0cd1e19) (w 0x6643a6875b0de6 0x89436a81bb037a 0x240f48699047e 0x3c840758e150b3a)))) (q (q (q (w 0xb42368e5701b2 0xf4c1ea86210056 0x395e6e88f5918fa 0x1bcc7dfc59d1ddd) (w 0x3e7c17c4fc1877e 0x2cac458887d049a 0x3f0e0cf822503a2 0xa5401782191ec9)) (q (w 0x3f0c007804d01ca 0xf4434c87490d9a 0x1bd42688ed101b2 0x374472b85a11f82) (w 0x3d966e88ebb126e 0x3d947e0c6991a45 0xa9c1a88f9c9ecb 0x254c43488a111a6))) (q (q (w 0x155c7cd4f9d9176 0x3bb61df8eec9f87 0x1bcc17180d317f5 0x3b4406c8f211dae) (w 0x3bb67768f9c97f7 0x3e747768fc317f5 0x15ec5024bfb9eb2 0x1d6c34c8c2e9ddb)) (q (w 0x10a46e88bfb1eb3 0x16747b285a10c2e 0x2fee72b84270846 0x2fea72bc5851409) (w 0x3bba5fdcdd11d76 0xd544664f65877e 0x2d3c4584fc3916a 0x225c1af88b0969f))))) (q (q (q (q (w 0x1ce27e3ceff1f8b 0x3f1439e4fc99e02 0x257c4b3886c9f8b 0x213428288fa92bf) (w 0x1cf27e5cb1d1252 0x3c147e24fcd969e 0x182c7e44fc59272 0x3c141ea89391ee6)) (q (w 0x385427485a69f9f 0xf5c1a485550056 0x104c30b8f73140a 0x3f3e5fd8fcf084e) (w 0x3f462aa8e151935 0x18842aa8e151d71 0x3c9a7e8ca931fa2 0x24e27e9c6970482))) (q (q (w 0x13ec41d4fd59f8e 0x3f447ea4fd7907e 0x3bb46e883d30056 0x3bfa776cbfb1f9e) (w 0x1dac61a4fd1969e 0x24e47828fd1186b 0x2fec7e78eed0846 0x3bb437783d49ddb)) (q (w 0x3f6e1f384dc9fb3 0x225a7eec6f11e45 0x2242559c8b11566 0x2acc49c4fdf86be) (w 0xd14184838f051e 0x3f3c3af85c30e66 0xac2aa8e1501b2 0x108c37783d70692)))) (q (q (q (w 0x3bb472b8fd9084e 0x38621a2cbfb1ba2 0x31f431e438f952a 0x52254ac3450d22) (w 0x2ace08c82191ce2 0xd1c55981d9165d 0xd242a986f309aa 0x348c3a48b230c7e)) (q (w 0x37441a2859d0d22 0x2fee035800e9567 0x3a70cc70b1161 0x3c7c1414e71979e) (w 0xe3c42a88b1112e 0x234451088849ddb 0x1e477688b9113e 0xb8c093814901a6))) (q (q (w 0x2cbc0278e709443 0x28845468119013e 0x1bcc26a834705c6 0x1a4431e83490aa6) (w 0x16842ce86170852 0x2acc1a28a95084e 0x28843ad8c2e9443 0xd143488a950846)) (q (w 0x161c2a68b469443 0xd145108691140a 0x1884347863c9443 0x3c842aa4a9598fa) (w 0x2fee5fd802e9567 0x3a738c23b0449 0x3b1614a828d1d8a 0x1dbc07285bb0231)))))) (q (q (q (q (q (w 0x8440ec86d5005e 0x1bcc26a8347001e 0x18fc224834903c6 0x2a5421186930c7a) (w 0x394254aca21068a 0xd1454a8fb508d2 0x78c31f44699f7a 0x35ac6588f3c952b)) (q (w 0xc5417c4eed8ed6 0x22c4776879e9e43 0x3ed426686f30846 0x18f4224834918fa) (w 0x1a4c2348a21068a 0x350a234cfbd068a 0xd644454a218d22 0xd247284eed914a))) (q (q (w 0xd147dac6ef1e7b 0x3b9c49b434588d2 0x3c3e2ce8f0e88d3 0x21ea7c1cf8311e5) (w 0xefc7df4fcf99ce 0x3e2679d8f889f7f 0x394017820f0612 0x864109800f02fa)) (q (w 0x2cac35085ef1666 0x3efc37983d11da2 0x26c444a4fd98b42 0x36642b5835f118e) (w 0x25644588f911df6 0x24e449b8f3b1656 0x326c7e349b191e6 0xac2aa8e151272)))) (q (q (q (w 0x3a7f0c3d70692 0x13410e80291b62 0x69464d85ef1c2a 0x3f843798ed11faa) (w 0x104c30e8dd11fb2 0x17ba6d8c3450c46 0x3f863508fd98336 0xa3414a82cd1bcd)) (q (w 0x3dac7874fe38332 0x13a44d84f0f9656 0xac21385551c2a 0xf541a48f490dea) (w 0x26c67de83bf07ae 0x26c27f2cfd11271 0x3f524d8cf0f1ed6 0x166c54985551fc6))) (q (q (w 0x3ef46d88f0f1362 0x37a24d8c3451ba2 0x3dcc6a287431826 0x188c30e84131e7a) (w 0x304e4d883451ba2 0x184463e869d0c79 0x24cc73088c89b63 0x18fa787c8b1112e)) (q (w 0x1c9279ec69f03b2 0x2a540074e199c32 0x21f414f82649ed7 0x1a7c5a34f73912e) (w 0xba7f3c5870a9a 0x1a7c31e4fe99e7a 0xb6c04f4feb8692 0x1dcc02781c51416))))) (q (q (q (q (w 0x5fc2a982190422 0x18f431f8749001e 0x1bcc79e869f152a 0x37442d08feb09aa) (w 0x304c6d8861b0852 0x1ce27f5c3451362 0x19d47f6c9391e62 0x3fac0078a951fdf)) (q (w 0x2c4444c4ff19362 0x2c4445b4ff39166 0x3fcc33e8ff5913a 0x3fb67f689391fe7) (w 0x3fac2748ff10132 0x36c430d8413084e 0x304e1a289b11826 0x169a6d8cfef0c7d))) (q (q (w 0x22c2609cfeb1826 0x3f3449c4feb9bde 0x22c44b988969fdf 0x20d27fbc9391fe3) (w 0x3fda7fcc29f056a 0x8642f74ffb8cea 0x3ffe34e863f1ffb 0x26c4609859b1ee2)) (q (w 0x24e47988fcca003 0x36c410c8fed1416 0x16746e890010c3a 0x26c61a289b11826) (w 0x3baa505c56b1245 0x33c378887d12b2 0x10a46b88e15028e 0xf5c1ea802b084e)))) (q (q (q (w 0x155455986ef077e 0x26c472b85a11526 0xf543088fdc9827 0x26c43778c131362) (w 0x26e438a88489827 0x26e648288f31c06 0x36c643e80cf1162 0xe3c4ac8ef9028e)) (q (w 0x26e64dc887c9dd7 0x22c27e6ccd71099 0x8840e282db1372 0x3bac3a8823d0e92) (w 0x1bc41c789591df2 0x16843788fe30b1e 0x385407586ef077e 0x26e662487388b1f))) (q (q (w 0x163c775cf051929 0xd2401585551566 0x109c21486ef07ae 0x3744609861b0c3a) (w 0x163e4d88e57068a 0x24e4593cb271161 0xac70a8c9b1827 0x3f8c7e24fed87ae)) (q (w 0x1bbc7f690018c3a 0x16742cd8a930aaa 0x395c1a28dd10b1e 0xd4446043459362) (w 0xd147da89b08b1f 0x23ec7e6889e868b 0x22466449b1921a 0x3ed6599800e9caf)))))))) (q (q (q (q (q (q (q (w 0x218a7e6c7151261 0x3fb63588f3f9e7e 0x2b022c7c58f1121 0x400e1ce83a105b6) (w 0x4016481856b11d9 0x3542803cc3f1fd1 0x163c0a94d518226 0x22a447c88911182)) (q (w 0x223c63c889882a7 0x223c50b889898f3 0x230c1a88d58a013 0x3326acc8ab1126) (w 0x1d0c1d0500b85c6 0x1e6e084879aa01b 0x2254449849318f1 0x1c2c7904c79911e))) (q (q (w 0x23ec279884c9e43 0x231a279cf83121a 0x365643089271b2a 0x2122742c7151d09) (w 0x211a7c1c909149e 0x38a807c907149e 0x58a808c2f50246 0x8e4107501383c6)) (q (w 0x3fce7f98738a02b 0x232a5f1cbe311fd 0x22a280bc8b306aa 0x406645d88af0ad6) (w 0x3a5eccbd91179 0x32ac440501b809a 0x32ac441501d916a 0x1a0c80b501f916e)))) (q (q (q (w 0x23da7e1c73d1f86 0x252448489251a62 0x302c27f88d89a63 0x2f414a4c0b9fae) (w 0x291c80e40bd851a 0x3c147d58a47a03e 0x23f47c6890e9f57 0x21bc50a88a49faf)) (q (w 0x1c9280bc7251f3e 0x1fb444850219642 0x282c4a0502390b6 0x253c2b589269417) (w 0x4016802890ea04b 0x23b2505ca0b11e9 0x2e065c088d91ebe 0x11a27afc56b126d))) (q (q (w 0x1c2c80b50278b3a 0x1bb4814c8b1126e 0xb7c0a25027a04e 0x3b5410b839d0742) (w 0x409c3ab86ed0e92 0xd142ce83d70056 0x409e1a286eb1ba2 0xf52815c6e90689)) (q (w 0x40be306902d8dd6 0x50a813d02b204d 0x228a380c70105a2 0x250c43588d50fda) (w 0x19f432448d5917a 0x22f445b88a5116a 0x2aca324c8571166 0x1fb4436502b9526))))) (q (q (q (q (w 0x32ac43f885310e2 0x21b2324c8d50c92 0x32ac441887f174e 0x2e9e376834491ab) (w 0x38561478e150aa9 0x192455247018e02 0x39442f887011272 0x3d3450290271ba2)) (q (w 0x109c1eb802b0692 0xf5430686190c26 0x3852324cba7068a 0x235445847018596) (w 0x374432487011272 0xac1a48a05204e 0x183430c861307ae 0x3c8c5d3834507aa))) (q (q (w 0xd141ea8619174e 0x6941464649a04e 0x2356655887c8e03 0x1bac3244aa59162) (w 0x3c047f84649868a 0xd143748648974f 0x19266bf800e868b 0x241a70ac691165d)) (q (w 0x24e2813c8f509e2 0x40ce79490319f92 0xd243788e510b3a 0x40d42d08eeea06b) (w 0x3ce281ac3bf0de2 0x40d48195037833e 0xd246c4800f1afe 0xbfa81ac3450de2)))) (q (q (q (w 0x6840f08f3904e6 0x37441a48d89001e 0x3e1a81ad035068a 0x24dc4988ee70e0e) (w 0x40e62b588f69f0f 0x281650286ed2069 0x40d644b83591191 0xd647994eff9dfe)) (q (w 0x2812799c8971192 0x79c1834a058de6 0x2b8618f8ae0a077 0x226281ed02511f1) (w 0x227281fc8cb06b2 0x92c44b4e679cce 0x410e0dc8224a083 0x3ce2822cb350e91))) (q (q (w 0x60400790478342 0xd2401686111b12 0xd1450283d707aa 0x3dc43508fb4a093) (w 0xc247aa504b8b42 0x3ca449b81e105fe 0x3a4825800f0dde 0xd146e890491da2)) (q (w 0x412e1928982a093 0xf4c0168181208d 0x28143058d89001e 0xd14824860918fa) (w 0x3d721e9c3451a8e 0x41261a28c7d9526 0x3e22826c70d0e71 0xbfc7d8c3091f62)))))) (q (q (q (q (q (w 0x276c422504f83c2 0x21f406789b111e6 0x1d47f189b19dae 0x33f4017814707a2) (w 0xbfc184904f0672 0x10a42d0859d03c2 0xefc30e861b084e 0x241e98a051ba2)) (q (w 0xd1476880e72092 0x33f6042882693b7 0x21f444b8905108a 0x1354067904f8542) (w 0x8940c1819f1dae 0xd34016823b07ae 0x78417f8f59028e 0x167476880e70d32))) (q (q (w 0x10a421185a11d76 0x28146e88621084e 0x276c1a2904907a6 0x64c11f82248847) (w 0x276c211869903c2 0x108e82483451ba2 0x24e24edcf291f91 0x3d847e45049947e)) (q (w 0x108c829c93920a3 0x64c11243d387a6 0x41560748d128847 0x190e2aa82fd0c85) (w 0x415e32185531a29 0x40ea82cc5530601 0xd126bfcd7f0aa6 0x35fc7ae8dd120b2)))) (q (q (q (w 0x415c6e8834507a6 0xf4e1e983451ba2 0x3d741e986eb0691 0xd266e883451afe) (w 0xd146e88e0f18f9 0x184c8164e0f8692 0x3ca464a4f5d87a6 0xd248178f5d205b)) (q (w 0x1d4c54d4f5d87a6 0xf5430c8180a05f 0x1be482286eb0412 0x225c532886287ab) (w 0x31f41ea8f5ca077 0xd241e98a051ba2 0x24e21a4c3451c1e 0x1ba41a443d58e1a))) (q (q (w 0x3d2c017434987a6 0x226a1e9c1d7043a 0x1a0c502c8cd13ce 0xee4728903298fb) (w 0x75c17f4e0f8692 0x3d761e786f49e97 0x3b9c3925045805e 0x8ec1e9820ea0af)) (q (w 0x1b5410985eea0b3 0x4164822505b8d2e 0x24e2822c00d02fa 0x3bfe11281a51dfe) (w 0xbf40178e83040a 0x182c6e890450d2e 0xee42aa80e71ca2 0xd3282cce0f0692))))) (q (q (q (q (w 0x4164016846d185e 0x155407390450d2e 0x383c30583490772 0xbfc10883d2985f) (w 0xa94153885887a7 0x11b482d496592ca 0x383c61783d31afa 0x155407383b71ba2)) (q (w 0x83a1e9c3490772 0x334a617c1d72086 0x23dc49d89091e9e 0x141c46e490991c6) (w 0x3d3e0cc82249c1f 0x2324822c9e7112d 0x416e7fe82fea0b3 0x40cc35d83b71ba2))) (q (q (w 0xbf47418efea0bb 0x1aec7ae83b90aaa 0xcb477f4f5d8d9a 0x40cc82e82fd1eba) (w 0x37441e986bb0d9a 0xd241dc8e510aaa 0xee4728902c87a7 0x405277fc3d30692)) (q (w 0x3e344854f5d83ae 0x399a80ac8f9207a 0x281639e8a0514d6 0xe7282ec76d2005) (w 0x37447a54acb9596 0x417e07383cf005e 0x3ca482f83090e45 0x2fba82fc9371e76)))) (q (q (q (w 0x33b44df8aa92096 0x1c8c39c84f10952 0x24dc79d8f29120a 0x2fbc1698aca97df) (w 0x225c82e859b126a 0x188c6a5823d1272 0x3d2c01784530796 0x39c82f88f31ba2)) (q (w 0x2b2c19686f49597 0x35f417f4acba0be 0x374401781d70dea 0x3a8c502893897df) (w 0x2fbc1e586230dea 0xf4c77f905f1596 0x15540738dd11e52 0xf4e1a483b91ca2))) (q (q (w 0x83a502c309041d 0x2146e24acb8426 0x4043c887a90f2e 0x1c8c39286e708ca) (w 0x1e5e41380370496 0x1e5c36e87071f05 0x24dc44b824b04ca 0x257c76b84d5019a)) (q (w 0x6f40cc893510fa 0xc246be81830376 0x7ac0eb8c2f044a 0x258c310802f046e) (w 0xe9c25e83cd079e 0x3be47ac81470d32 0x413a3cbc3bf1dde 0xb8c26a84cd01ae))))))) (q (q (q (q (q (q (w 0x841e782ff1afa 0x69477786090c16 0x1e5c2f781830432 0x14f47ac8699028e) (w 0x3da41db8dd1077e 0x39441e985a10b3a 0xd241dc855501ce 0x209e7f086228f2f)) (q (w 0x1e5c7df83cd0c36 0xd241db83d30b42 0xee4728905287a7 0x34ec42447978692) (w 0x220447b88cd124a 0xbc19c8f4a92bf 0x155407383d31ba2 0x416a5f7c3490772))) (q (q (w 0x1b5235dc7330d76 0x1a5c2f782130e5a 0xedc6e887970d76 0xd241e986ef1e9a) (w 0x86410e85ee8d77 0x23326e2c2ff0f2f 0x3bfe39c870d1caa 0x3f8c2f788970cea)) (q (w 0x188c2cd819b1272 0x1aec30d8dc50666 0x39445f785550796 0x37441a483b70772) (w 0x3bfc44b4f8387a6 0x1c344af4eff9272 0x1e458a89390e72 0x19d477f8c9b1cda)))) (q (q (q (w 0x186c2d3819b0bde 0x37141998f830c46 0x2fbc1e586bb0c36 0x1bc472883b71ba2) (w 0xd241dc83d30dde 0x1ccc3a18c2e8d77 0xf2c0178339046e 0x257e75d861b0c3a)) (q (w 0xf2c4d88a05005d 0x84c0d284270852 0x51c311817d0432 0x1a846b88fe10bde) (w 0x16842ce8ebb12be 0x346e883bf0d76 0x2c3778075076e 0x155407383d30de2))) (q (q (w 0x319a1e9c3490772 0x1ce235dc3e509de 0x6ec112495f9f86 0x4072502c23d0736) (w 0x3f5258ad01f14d6 0x9245f7c39b058e 0x9041d04dc58c42 0x3f1a7c1c76b1dff)) (q (w 0x371430589391ef6 0xb047e24dc59a7a 0x34f46e286171e46 0x4147f28d3d9f06) (w 0x15540058d5301d6 0xd241e983b91ca2 0x8f45f74dc59ba2 0x2c9c160827697df))))) (q (q (q (q (w 0x2fbc0bd8939162a 0x4140148d53001a 0x37147f2800b01d6 0xf4c7288ab31ba2) (w 0x2c561a483b90aaa 0x2fbe06786f3209d 0xa046e2cf1f1161 0x13345f74f1f912e)) (q (w 0x60c0d28ed70042 0x3c325f7c6210bde 0x6f40cc82771dae 0x8fc11281b90376) (w 0x1a6406c83d917de 0x6ec1e68eee8377 0xedc6e883bf1eb2 0x4140158d531566))) (q (q (w 0x1554075802903d2 0x3472883d30016 0x3da41a483b90b42 0x20f20ddcb150b3a) (w 0x4032514c8911452 0x188a502ca05047a 0x354c5028fbf079a 0x3ac01481e9020a)) (q (w 0x1684006800b0aaa 0xf347df4a058772 0x28143b98e870c36 0x2c542d0859d0376) (w 0xd241dc8dd11ca2 0x143447841bb87a6 0x3c148184a0591ae 0x291a58ac74d0c12)))) (q (q (q (w 0x166c49c90010c22 0x18447d54a479e0a 0x20ac58a8a471dd6 0xe3c6d84a478aaa) (w 0x3be430e8fe31dae 0x2f544584bef92b2 0x17bc0d289b110fa 0x16743a8874317de)) (q (w 0x10a458a8a470b42 0x1bbc378882b084e 0x3ac6a981050e66 0x6ec2aa8e511566) (w 0x2c6e883bf07a6 0x6ee1a483b70772 0x1ce21e9c2e9051d 0x1ce449c442798fa))) (q (q (w 0x23cc28488449057 0x1bac0dd49b191be 0x39448179032948f 0x6ec30383490772) (w 0x318a58ac1bb0dd2 0x291c1ec8bd58056 0x2c540dd86130016 0xba523c3490772)) (q (w 0xe7258ace831eba 0x24e25f7c2ff0422 0x2b844644c63976e 0x31f6499893110fa) (w 0x39442ce8a4718c5 0x26e26d8c3490772 0x19e44994eeb9e52 0x3d7681c89249e1b)))))) (q (q (q (q (q (w 0x3dee44a856b1121 0x3e1a7becf7d1199 0x291c72881bb0dd6 0xd266d883490772) (w 0xd221dcc6eb07b1 0xc1a0ddc1bb0dd2 0x32ec2c341db83b6 0x11cc1eb83498a9e)) (q (w 0xd160dd8dd1068a 0x3942523c4d10375 0x3eba6d8c1bb0a9a 0x6ec2ab83bf0b36) (w 0x291c7b28f83948e 0xc0469e8fd09ecb 0x37447b285a11272 0x45c0888db10a9e))) (q (q (w 0x11cc5238f830b32 0x29ec69845998376 0x256477a8fd7202a 0x29ec2d08fb294f7) (w 0x155c1df8f830b32 0x16665238db10376 0x1d347b486991c6d 0x6ec2cc857f131a)) (q (w 0xce619c899694f7 0x11cc1ec860920a5 0x36c453d81bb148e 0x29ee10c8aca932f) (w 0x25642ab83bf1f21 0x6ec2cc857f148e 0x1ce433a8c4c9597 0x3c1464a8939164e)))) (q (q (q (w 0xd1419c8997076e 0x6ec2a78599131a 0x36c456585a11ba2 0x11cc30983b8868b) (w 0x40b21dcc3450376 0x15ec1ec8e510c1a 0xd140dd854d08e6 0xd1437485a70772)) (q (w 0x291c7288f868b33 0x16741dc81bb0a9a 0x16661a286e90b32 0xf624cbce830605) (w 0x2b2e52381bb08e6 0x3d4c7c383391319 0x291c56586191ca2 0xee42cc859b0b42))) (q (q (w 0x6ec2a7854d1ba2 0x8480541bb868a 0xee65948bd8868b 0xd322ccccdd10f9) (w 0x32c40174a478412 0xc0410d83049597 0x28142818e0e9653 0x93c0c3815a940b)) (q (w 0x1f6c11a415b82ce 0x19444bc41878f32 0x325619287248fb7 0x3bfa698c4ef142d) (w 0x1a4c7034d3d86d6 0x2b626e8cf2f1b63 0xfbc1de4e0f9e5e 0x3c162a783009c6f))))) (q (q (q (q (w 0x3d4e34c82410449 0x3d9646b856b11b9 0x3da62a983bd001d 0x36227c1c0e70699) (w 0x3d944744f87889e 0x3eae10182fe9ecb 0xb2404e4faf865e 0x40fa7d9c295051a)) (q (w 0x1cf439c8e670cfa 0x3efe31d83049ccf 0x3aaa7e1ce830aaa 0xa9c4454fc59d06) (w 0x18d45bb4fc790ae 0xbb618b831905da 0x1034207845b0931 0xacc15e8832881b))) (q (q (w 0xc5412682f48933 0x6de2e481b68c6b 0x10363c2880b0819 0x3a7e8c5c70bb1) (w 0x15cc3c64fd58126 0xaec4184fd78aea 0x144c46b48318572 0x413241eceaf107a)) (q (w 0xccc3994eaf8d06 0x15d467687249fcb 0x34d66d18d34a003 0x2aac6158e790e49) (w 0x402e2818d8f0ad6 0x33243f5825906c9 0x10426e827b0066 0x13c470184a9024a)))) (q (q (q (w 0x7fc6e347eb83da 0x405669685b4a01b 0x2604405896b092e 0xc9c6d0501d804e) (w 0x40c622484789b43 0x36a61918da90e49 0x197c224857d08f1 0x40e64be800ea067)) (q (w 0x16da825c3230e49 0x6ec819504f892e 0x38b41d050338cbe 0x416e349824106d6) (w 0x125a565caf91595 0x4da82ec5b5100e 0x5ac0fb826b00b6 0x1c9443e85730cae))) (q (q (w 0x39d41848d7d15b6 0x25ac3cc88010f7e 0x368c39e834f06b6 0x2e6c39c88b10d12) (w 0x7de38286250572 0x12a43f585d509b9 0x166c6b5890509d6 0x19d45658581027e)) (q (w 0x40cc39c89d50e7a 0x7dc464876b0942 0x1a942d584a12066 0x40720fbc70510c6) (w 0x27542d781fd08be 0x140c5558d8f0e4a 0x1c140fb89211dce 0xffc35288f3126e)))))))))) (q (q (q (q (q (w 0x18fa0fbd0510c42 0x1fae36a85d58422 0x2b2e73a8e8d1dbd 0x2e6e224849d08f1) (w 0x112424e858908f1 0x11f42ec4edf8cba 0x128434987eaa03b 0x2d3a3f5c65d0ebe)) (q (w 0x3c8a82fc34f1596 0x417c4d686f11cea 0x383a82fc73d069e 0x22c4830c9890cba) (w 0x3b7c3f5905f0e22 0x18840fb865d0376 0x3a0fbc92f20a2 0x160c23c4edf80ce))) (q (q (w 0x197c224849d07a2 0x7405d8fb6a0bf 0x18f4217844b0aa6 0x166c3498d85152a) (w 0x1284293857b09ae 0x39d2293c1bb0c42 0x3a0c73a457b9afa 0x1cf41a7905f1b0b)) (q (w 0x3f0e0738fc29f6f 0x7da0eec1dd1e81 0x20346ec4f418de6 0x5ac1148b8704d6) (w 0x1e9c400856f0cae 0x25ac4b8831f19ba 0x275439e88c906b6 0xacc4588af11f6e)))) (q (q (q (w 0x24847a0887d0f3e 0x1a9449b85270e0a 0x12f482886250c42 0x8a6431892f03ee) (w 0x1fac37890611e45 0x41440fb905f0452 0x3f0c45842298c42 0x21f44b88ce71192)) (q (w 0x24dc2c386f30e0a 0x191c32e866115f2 0x41440fb905f0452 0x125c52141f78c42) (w 0xfa42ec422992d6 0x202c11445278d12 0x3452114c0271302 0x3acc007468981d2))) (q (q (w 0x7dc49a47eb9686 0x77c0bb820e83ef 0x22fa107c335048a 0x232a400c8a7136e) (w 0x5041d2480d936e 0x1a4c79348bf85b6 0x29e443d45bf8b7e 0x1a4c54a4a43915e)) (q (w 0x83e330820e9bb3 0xd3c2bd802b165d 0x1c1439c873d0cea 0x15ee49b81f7041e) (w 0xe72759c49f2065 0x924169876b067a 0x402a759ceb31e83 0x2d3c7598921173e))))) (q (q (q (q (w 0x22c439e8def069e 0x97430b88df11e6 0x24dc2bd8f3103ee 0x2e7e0f286448af7) (w 0x3ace344800f0896 0x1cf433a834f1686 0x3ede49b87050e72 0x334c773859b1209)) (q (w 0x22c443e850714f2 0x3edc46f893711e6 0x7dc30b857b125e 0xb0c43e457b926a) (w 0x29c055829304ce 0x26540a68bff112e 0x17743be87b30306 0x1b9425a87930f3a))) (q (q (w 0xd3c092840d0dc2 0x1cf44ea8a1707ba 0x13ec1f28aad00f2 0x24bc2d5859b120a) (w 0x29e49b870511be 0x211443e82b51339 0xb1c4588b8b0de6 0x1b9401f8f208157)) (q (w 0x1bcc72c8aad10fa 0x7ec0f880ab120a 0x225c3dc831715b6 0x2d3c5888c3116ee) (w 0x2e441a78fb71162 0x1434555873d13aa 0x24dc38280a71242 0x17c429e892f11be)))) (q (q (q (w 0x15ec0fb86170d4a 0x112c2c38cc6807f 0x1fac007866115f2 0xfc49a40a79686) (w 0x93443d403f93b6 0x15347dd40ab915e 0x1af4597414d931a 0x4184015802d2062)) (q (w 0xa4e32e81bb029a 0x232444b834f1c55 0x1c446f78b110e7a 0xfc0fb82931162) (w 0x7de7578930807f 0x71201fc03f20a1 0xe82149c2d302ee 0x2d1a2bdce8306d6))) (q (q (w 0x1cca35ecaf90d26 0x2242334c6690682 0x1a4c71647eb8952 0x86c18049db8482) (w 0x1b52597ce4301ce 0xd4c0714b478422 0x413a5ffc2f505f2 0x26043cc88090256)) (w 0xcc78f1a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14757800630218742456355),(3,224854557343762),(10,213307940339721),(19,224855228514332),(25,27179728926),(31,76775940216085131269202047),(35,3357690259822614855699),(41,270246767524782099),(64,4685725226541284319257),(83,596759038692776483009896865938),(85,1008908583192756275),(88,26599578017222485155717140),(89,36573252999084819880263700),(94,855784545655660693),(120,1270046982970499095),(135,77379517465980483096936600),(144,2877980324018797117464),(150,4611978783192714027033),(161,633893310309008307953239031960),(166,9335115480016541671611),(169,594275299009809601196945211448),(170,270246767524896803),(172,163834548215851),(173,3800470661087526985763),(176,7121289991998452179101),(188,98967523492005),(195,4132421988469535244318),(200,727940178934501604305144193032),(216,8855247873136459685929),(219,31133492661713756173426718),(221,129758010237125),(234,163834346430501),(237,855786745148760218),(238,71335294173754012357468323),(246,66526292647958),(249,2398355983549021437997),(251,15704514663),(256,623979815249787191905165213850),(263,8892389092256921264297),(276,2271870062575854517165920159498265),(281,752701396206807393104721936416),(323,4464404833902042333206),(329,58337349310489194053025928),(336,74960485185585412803067961),(340,100065759666233),(347,136347026006057),(374,21104030036376614934867747288560148539),(393,418867204697006109),(404,22971952030670855738851356),(412,1139515171880149146),(414,112163139592373),(415,77682376290325531360313508),(418,41210124826677110246065858751696650388),(419,1135012671898730676),(420,995415928467865787),(427,391848905400557599),(435,4648930821984250937374),(449,38388007003771790749769793),(453,34156249946124945812029472),(455,102266796671027),(476,9371810782839703068731),(481,2454411748102025082672288276660252),(484,3099395315892465532956),(489,614076294935477124259111960726),(490,17046659179),(494,48384350691395),(513,436899746289344581),(518,2271887396154625095608252043083784),(525,71334740848004541286244489),(529,8781505959783380099235),(531,8633941017688607244391),(540,71939756799802109189644370),(544,12175256455500821782597),(558,29017651170518961557438492),(564,138553499222109),(580,29319439840508405241593884),(588,810731503931039785),(603,218259165700130),(604,130306960498860),(605,14499483147946537852953),(621,3357703784917094735945),(633,1117010369560379481),(650,76775939702581303783628841),(659,4685941425714898853967),(676,37783433278385447678591002),(677,302084875673646369434570801170),(686,436899197137412125),(701,9445651806178696888480),(707,121510733455532),(710,123709890928812),(711,7822284278442500808763),(712,139103322218668),(713,553975743273934884),(716,810717760304414785),(735,596758434229893701691321483425),(736,633898146602654643770208157857),(743,14315105791298295660616),(746,130857723322545),(756,4706090989896275897149655771136022),(769,131954818482281),(794,4612235491670747422762),(801,71335294317890092899213499),(804,8707921659767035486354),(820,9445872508950931841197),(821,138554573168874),(822,130857655681133),(827,34156139382775537094631465),(836,1058466321707524243),(837,508965588745117734),(838,4649079464414407147550),(854,77378373745326066140258464),(861,56630687998025),(862,1085496716369961116),(868,70125667436420724566597785),(896,127006345199799),(908,118781610915157872095215674),(910,309521583959873463318189973557),(919,633901773564607949992860713153),(954,213859441066002),(955,103366643761215),(956,216058464321554),(957,2804193356520991555612),(958,218257487577106),(959,220456510832658),(960,222655534088210),(961,220457182003228),(962,27448164382),(965,3252489),(966,213310356422684),(967,38388006958741292705030174),(968,217708402933788),(969,26911293470),(970,222656205258780),(971,15503769771),(972,26105987102),(973,9445602264933326889115),(974,26575749150),(975,1144037462735388731),(976,3186967),(977,77380144655277889508679840),(979,3219733),(980,3252501),(982,3186987),(984,3252503),(986,3350807),(987,3186971),(988,3219739),(996,3219749),(997,161083554103324),(1000,3252519),(1002,3219787),(1005,309517956997875109001481650194),(1010,174277693636636),(1012,1085498367583641769),(1013,954863182399823926),(1014,463906499706937385),(1016,3219781),(1017,873802793664045202),(1019,3187015),(1021,3252551),(1023,3187019),(1024,7379562422875246526536),(1025,10441334570166161858626),(1030,8486367033761171472443),(1031,130857655943341),(1034,1058466322244468931),(1035,4612194960923368546345),(1036,1071985918763294933),(1038,9298240007917838893258),(1041,2474711494307130959577849593741350),(1042,4132570630350539702302),(1043,77078171666485189002461382),(1044,2474711494307130959577849593741353),(1045,17046650990),(1046,1117015867252736089),(1047,74962256325246108887744678),(1048,756688308402659385),(1054,954873082366861401),(1066,819754099503210553),(1119,77379554359467530467483801),(1130,1080962877890748475),(1156,70730646913616595026649194),(1189,628949711139100025439022284926),(1196,1117015867253227609),(1197,123159664599129),(1198,136355549855849),(1199,8634112159975964926074),(1200,864791196093849657),(1201,1117015867253129305),(1202,864791195288543289),(1203,9150449851756030926901),(1204,84672462872597),(1205,26307313694),(1206,351317057100562450),(1207,31132717844420014532444178),(1208,563017030878896181),(1209,69826370822199),(1210,869299194237984922),(1211,139104127639708),(1212,2804202360970796040210),(1213,210472778704296257388619669522),(1214,1062978719374139562),(1215,4612122898381125427225),(1216,216059135492124),(1217,351322555329789980),(1218,71637525768281353465708699),(1219,1071985916682657962),(1220,139101912670395),(1221,1139541013624758459),(1222,139103053766828),(1223,2878034388657419862046),(1224,3800308533151081578537),(1225,3210012722792375926809),(1226,31133049939862585220587543),(1227,7527140881267734954138),(1228,1067474072664383642),(1229,8634112177563251892320),(1230,562982392772861988),(1231,1040449725718405270),(1232,463919145969926223),(1233,463920795304517711),(1234,21945237534),(1235,1040449724912836774),(1236,837738256677953596),(1237,572024230469492798),(1238,139101912703165),(1239,4058752127208774099017),(1240,116561655562329),(1241,1148524020402397338),(1242,1153061708514517182),(1243,68725651284027),(1244,1080992568865448058),(1245,77380144655278989221634208),(1246,69827176570959),(1247,4686022482261116076111),(1248,139104396091548),(1249,69827176308815),(1250,4686022487208985485344),(1251,572024230066643006),(1252,1071984270166909129),(1253,1148521271623344282),(1254,1071984270166646953),(1255,869297544769233046),(1256,1148524020133961878),(1257,77380587593332631719747760),(1258,69827176489039),(1259,986392784549527699),(1260,252231819259576340),(1261,9445818462457204056225),(1262,549489738181697562),(1263,508960090112991264),(1264,4612235491670747422746),(1265,4464621031426389368905),(1266,2877980340513350795294),(1267,69827176177719),(1268,130857454854183),(1269,572024230267854903),(1270,549497985324171314),(1271,8523287544602980450359),(1272,8560118012049813168264),(1273,1153054011597586640),(1274,69825095802935),(1275,1148550411634417830),(1276,968391031162069145),(1277,75263934278727468076679304),(1278,68010047216050380687458440),(1279,26599061508380724706877460),(1280,26599061494869925824765972),(1281,9445818460808339390640),(1282,1008922878186299481),(1283,136904298930262),(1284,132506722296006),(1285,9298194964223439454301),(1286,130857454854307),(1287,132506722295971),(1288,70126220762173494508462216),(1289,3136216739298148761625),(1290,563017029805154357),(1291,463919145969926217),(1292,3394597273064513642521),(1293,414379000178581529),(1294,1040435979809530006),(1295,544971292999589924),(1296,1148557009375551678),(1297,436897547735801881),(1298,265743167897444377),(1299,279253966913970198),(1300,524941588389995759943209599014),(1301,3247018815225137127449),(1302,3579019672856392204321),(1303,25692736168629817238134812),(1304,3837386691973973729321),(1305,26296534919090934823403545),(1306,1751948089373245458),(1307,77378373745326066475860128),(1308,1144042963648446502),(1309,4169450606599229481008),(1310,292766415130648598),(1311,8634112172071532355688),(1312,16040059002),(1313,8264979113517005930588),(1314,414379550068875284),(1315,9298023808193998921884),(1316,414379550068875332),(1317,8892393620597372223599),(1318,4169459615997977174057),(1319,396364601467789337),(1320,436899747295928345),(1321,279805884750127966435708051464),(1322,103912238432348),(1323,4300348737957963156470329735561363),(1324,436899747295633429),(1325,65289927183393321821347976),(1326,4464526443738177118233),(1327,8302003213204337139848),(1328,508960090045882397),(1329,508960090381525065),(1330,4058752127208773836841),(1331,3136198723250170396697),(1332,436899747094601753),(1333,8523751531),(1334,544988887400325145),(1335,544968543952085028),(1336,544997683829112905),(1337,4058765638557747568713),(1338,508965588745117766),(1339,74962256302719313584382120),(1340,68725651234869),(1341,1062952877763649700),(1342,255041945107354301976484962354),(1343,69827176570983),(1344,69826370871355),(1345,463920795304517705),(1346,8523726939),(1347,69826169856062),(1348,69827377856604),(1349,8523849838),(1350,65289890294415920855195784),(1351,270248416993779748),(1352,2877935286372853276690),(1353,15705137349),(1354,130857723322531),(1355,9445881516150992011433),(1356,140754603065531),(1357,140754603090107),(1358,549493036716564530),(1359,292766415130648614),(1360,130307161989320),(1361,436899747228983364),(1362,1080966177231274111),(1363,3579064714901120999456),(1364,69827176095775),(1365,563017030140887069),(1366,544992185599729686),(1367,131957302050973),(1368,27506198676028004617256994),(1369,990912328102264981),(1370,1040437629546848425),(1371,1040435979876753577),(1372,20468842526),(1373,855785096552431639),(1374,72846562326919315621159088),(1375,981901272838471763),(1376,123156108107928),(1377,71636824728955058946343048),(1378,972895730502492310),(1379,1058450378654703779),(1380,495453140528062499),(1381,9335110967619680190651),(1382,4705989501786187262407964290752648),(1383,68726725288027),(1384,60755311598650549368701076),(1385,12080996517),(1386,116560313409685),(1387,396364599655817241),(1388,129205368488123),(1389,69827377856572),(1390,9445818464106941358256),(1391,1008926177526521949),(1392,4612235519711515254837),(1393,68727060914236),(1394,50033685356614),(1395,117661368910023),(1396,3800308534800416170025),(1397,4611938249146934468633),(1398,8744815157811736830106),(1399,563017029805056029),(1400,563017030140600349),(1401,802216580775241701820321046536),(1402,562980743303954461),(1403,1058450378654703789),(1404,132507057873052),(1405,963886874597425235),(1406,8781505965831096737958),(1407,65289410679062857581273236),(1408,391847256133115929),(1409,70125667467947571359850649),(1410,77378373745326615895974041),(1411,9298082356639026282652),(1412,76170591772478738653487284),(1413,623989486730117570584348950590),(1414,69827377872958),(1415,572025879401078837),(1416,8523309111),(1417,98964435861563),(1418,8707782043230314725532),(1419,119859250700411),(1420,968378385838825619),(1421,123159933067357),(1422,123155503849561),(1423,131957099831405),(1424,139650460000379),(1425,1157557611157856458),(1426,128657491206267),(1427,1080992565913108607),(1428,12617998490),(1429,138554170097787),(1430,1085498367583789254),(1431,120409141239965),(1432,8892402629444485013660),(1433,130857387475107),(1434,16040362147),(1435,4464440855001540362265),(1436,819747501359702073),(1437,396364600662482969),(1438,4868357730335916857030051959062570),(1439,4169401054355387564060),(1440,34155733437279335126106137),(1441,1071985916682657955),(1442,4611978784842518552624),(1443,9445818464107209818283),(1444,279255616248537126),(1445,105565331120187),(1446,119859250716795),(1447,105565599555647),(1448,1040449724912705686),(1449,864790095776915513),(1450,29017208394613598349262876),(1451,50033685356566),(1452,3911061066183835402270),(1453,463918595878494233),(1454,2877980324018797084693),(1455,2292152473388800888027381011513367),(1456,22971951954095916701679640),(1457,1744480363300588662870824861237266),(1458,29924308632735136520658997),(1459,2039932),(1460,1139541013624791229),(1461,549493036112371765),(1462,2804229396314603143186),(1463,123159665344601),(1464,6166129849513340479509106300059656),(1465,25390246315180194898550802),(1466,27505866598602031528951835),(1467,38386272807148185243189276),(1468,1745020),(1469,72542264296172123375419417),(1470,571989592027619350),(1471,4169256928722958065705),(1472,1008923978503880793),(1473,4685954937063872061481),(1474,2679109),(1475,292763116193030185),(1476,265743167897575465),(1477,968378385838825625),(1478,4464621008333893500969),(1479,9445602264933595480097),(1480,563003285641470025),(1481,549493036716417074),(1482,58829979541554),(1483,109962438058089),(1484,200665972703260),(1485,596758434229871182594478514372),(1486,3579082728200118640665),(1487,130857655943355),(1488,213860716535842),(1489,2072696),(1490,436899197338689561),(1491,1053968769125630079),(1492,1015928),(1493,544967994061987881),(1494,1769967986112372780),(1495,572019282264154167),(1496,1085496718383702214),(1497,9187518980837935972488),(1498,36876037896863427749724178),(1499,16108044415),(1500,1315105519970877477),(1501,2072660),(1502,31435318297265438351237145),(1503,69827176521807),(1504,968380035106267289),(1505,1787953244006555682),(1506,3136239257296285614109),(1507,382838407678042141),(1508,3578961118364319547423),(1509,3578961116714783645727),(1510,48384350789654),(1511,1071986469458256035),(1512,279807698323500492041283158044),(1513,131957099847791),(1514,8117553793464096211090),(1515,4686022487209253994575),(1516,9371810782839703584831),(1517,414379549934395411),(1518,549484239146999858),(1519,36875632095519254342295602),(1520,968384434159239314),(1521,1144031967324389459),(1522,5354813658024708789466690318786584),(1523,1121514517668749465),(1524,216059739791394),(1525,4611951761595285520404),(1526,1085498367583903945),(1527,9445602264933595570360),(1528,563003285439995957),(1529,6044460151296531513939743304073242),(1530,6612318097158036910111605876342806),(1531,499947942988890191),(1532,1008875041712463925),(1533,7859231816388424515733),(1534,47854175459892269712993571265577189400),(1535,46857761528238784353463136359240925202),(1536,48384350314515),(1537,22972025781609006702493714),(1538,1541626556098776884667132072394770),(1539,38388007008280888606105630),(1540,4132561623149539852316),(1541,9150548940841559203929),(1542,20771155058154311353032667534285045784),(1543,21104029974472962734739579431907721240),(1544,2039892),(1545,1144046262452437174),(1546,77380144848956864553558189),(1547,48384350265363),(1548,1745016),(1549,2804103279580172009500),(1550,1148521271623344298),(1551,29017651170518961221894172),(1552,445889352217042980),(1553,3246910714537811582984),(1554,563003285842649141),(1555,981853444753547317),(1556,123159329726664),(1557,314474553411792000718513594396),(1558,66498779238544706291056787),(1559,4827797863794579862468903344382121),(1560,1765480878152605755),(1561,562984042241605677),(1562,72846488508408477005111418),(1563,130857723322411),(1564,252230718942634004),(1565,4501298322049729994778),(1566,3579087231799477501982),(1567,986394981894955163),(1568,98966449619093),(1569,130857454583910),(1570,104465954168995),(1571,445904747460444227),(1572,1080992568865448047),(1573,5571313057815496654856),(1574,130857387475127),(1575,1058466322579734674),(1576,53332220157984),(1577,2576168106353193499544649937944600),(1578,6693497258614528769236812077482010),(1579,441402796966109239),(1580,31435318328797233416839238),(1581,116556353511513),(1582,1040449724778561682),(1583,92367097372725),(1584,128106796474565),(1585,17047617770),(1586,12027736557651680100423),(1587,48384350789702),(1588,67707815756651370103619720),(1589,126452360945775),(1590,131956831412335),(1591,4612194985665399988265),(1592,48384350658627),(1593,3136216737648679919641),(1594,414381199403425860),(1595,4169459613798484254789),(1596,38219848668466339140406713051588886582),(1597,88517196349520),(1598,8855491103258586357882),(1599,495453140527947811),(1600,968380584794800279),(1601,563017027657506853),(1602,563017031214440493),(1603,68727060521005),(1604,117270416738129944093728812),(1605,68725986779165),(1606,1747465382480584763),(1607,4058752127208103010374),(1608,4058752127208706990153),(1609,391859901389250585),(1610,563017029805056045),(1611,4464621033074113126441),(1612,688331235058777045461239054360),(1613,127006345191574),(1614,1040449724174753945),(1615,1139534415615500477),(1616,76171182144862937153110210),(1617,7822320263809011974215),(1618,3136239259495308869657),(1619,83419239239165634297397269),(1620,572025879736836155),(1621,1080956278068961333),(1622,75263934175139728844816520),(1623,77379554359468630784540825),(1624,77380144857966262831554733),(1625,549489738181681178),(1626,413832209576593665196921019771514287104008),(1627,72846082657525256110481568),(1628,128651384275023),(1629,104466155413658),(1630,1085496718383702182),(1631,436896997308817433),(1632,77380144799410672119652512),(1633,70126184012817579743191176),(1634,72846340934460285912662152),(1635,18611159562527942907260302807733207068),(1636,3800421131386693599250),(1637,75264524574546076341141640),(1638,138554371817629),(1639,8052371658221929967806404574388258),(1640,436896998315450393),(1641,463919145969950793),(1642,391859902328791065),(1643,47834460512281),(1644,4169446103000004878409),(1645,4685981960860727042096),(1646,572025878327337013),(1647,1085496718316462281),(1648,4685765759488022167590),(1649,130857723322555),(1650,106115154387094),(1651,68726724976693),(1652,589317796381210907221628854435),(1653,2292184663456931934276724996972607),(1654,396364601669165085),(1655,396364601669328973),(1656,544986138285875220),(1657,414381199403425812),(1658,4464494904794943995929),(1659,8523309087),(1660,869299194237984938),(1661,1139516821349032106),(1662,3209985700644721573913),(1663,4612068856835065946137),(1664,653658939767295677173799763988),(1665,396364601467789343),(1666,563017030879060045),(1667,563017031214342189),(1668,1751970081485447198),(1669,9187564034978299257016),(1670,4612068860133399478297),(1671,69826572542014),(1672,396364601467985993),(1673,140203504656538),(1674,129205368479898),(1675,563000537063628853),(1676,3578961118364319547421),(1677,562999987106652180),(1678,68725584339004),(1679,563008784206282802),(1680,549493036313665555),(1681,1148550412104114359),(1682,68726658138172),(1683,68726724984891),(1684,104465886789671),(1685,968380035307593881),(1686,69827175915551),(1687,218259971137554),(1688,463918596079894601),(1689,8523571262),(1690,2576175541548957284971302886039596),(1691,1153061708312830135),(1692,101554454870124306534899788),(1693,29319698135453436379078678),(1694,9445818439364976795808),(1695,15839617191),(1696,563017029738045469),(1697,1148557009375576254),(1698,1153061708111863998),(1699,129758144553147),(1700,1121528812863496361),(1701,1040437629345521833),(1702,563009333223759925),(1703,69826370871327),(1704,9445602264932790018197),(1705,103916332343442),(1706,64382716206256697879199880),(1707,34155032438498081972142108),(1708,569517102687011803016435777592),(1709,8855491124149307170868),(1710,851279295821291666),(1711,436897548071346205),(1712,508960090113089613),(1713,292768064330965030),(1714,436896998315532317),(1715,4132561623149070090268),(1716,1787975785739903027),(1717,72846082657525255842046112),(1718,140754603065537),(1719,140754603008193),(1720,140204712976577),(1721,130857454854313),(1722,16175128745),(1723,70125372288515545213763736),(1724,117270416738138740455071788),(1725,6612380004436424075198456341790786),(1726,112162871140533),(1727,8707921669112615887011),(1728,12349530262),(1729,77380144857966264442167465),(1730,8670956115125022998715),(1731,4685981949864469717065),(1732,990912328102273171),(1733,563012083009724501),(1734,544992185599803465),(1735,572025879401341013),(1736,986391685037899923),(1737,490928097672495149),(1738,594278925787187333007814361120),(1739,4685864843627626643481),(1740,68726725025851),(1741,7969714099905478328343),(1742,4612082381929344245833),(1743,4612235493319813472288),(1744,563017029335293981),(1745,563017029335392285),(1746,4686022482261116076063),(1747,29017651170518961221894165),(1748,4612235493320216215581),(1749,563003285440045115),(1750,126457461932231),(1751,53332153114646),(1752,132506923286715),(1753,490945691603542048),(1754,116561924382917),(1755,1148524020133863590),(1756,574469468045031985667647225992),(1757,116561924366499),(1758,1153061708312879291),(1759,117571836423698867709788185),(1760,855785096552456355),(1761,1071986469458370723),(1762,105565599031351),(1763,94569476980901),(1764,544988887333396502),(1765,3837197517698202148902),(1766,3136216738748392947737),(1767,69827377504311),(1768,132506990764219),(1769,445906946550833172),(1770,968374537346662553),(1771,1148520721666203814),(1772,132506990764195),(1773,563003285842886736),(1774,563003285574426692),(1775,571989592027619366),(1776,105011884277870),(1777,9298122900026426138646),(1778,959351393294139539),(1779,117658147291287),(1780,1148547113099509926),(1781,69825901322319),(1782,508965588677877833),(1783,8523358267),(1784,1008898684031033397),(1785,8043735247986031951969),(1786,72845197051658138817970329),(1787,70125113957525223174865049),(1788,8633639238578811445321),(1789,70125667485961969869537416),(1790,77380439803184168842821785),(1791,140754603040958),(1792,140754603040951),(1793,549493036448129074),(1794,9298023808193998979221),(1795,130857655845051),(1796,554662427010565463056349143190),(1797,104465954169001),(1798,131956429430987),(1799,129758144200891),(1800,140200350539939),(1801,1148524570225369234),(1802,9408924974309382127772),(1803,436899747228983376),(1804,102262970744892),(1805,2039860),(1806,75264524615078472987492548),(1807,8670956120623252308167),(1808,127005002858659),(1809,2576168110887181894999365250596894),(1810,130857454854335),(1811,53332153114694),(1812,130857454854327),(1813,106115624263849),(1815,9445872506202152861889),(1816,549493036112371767),(1817,4501446954583073447991),(1818,77380144655277889710039200),(1819,968384984049549507),(1820,77380144848943669944123561),(1821,72846562344937564031951017),(1822,4543794602070552273357611644141704),(1823,8634112153374935605300),(1824,8892402629997261095103),(1825,986391685037899933),(1826,572025879401291861),(1827,77077544364573049471942818),(1828,119860459299015),(1829,3800470672084522426409),(1830,1148550411902861468),(1831,2454426603986959475601243359338546),(1832,15839617226),(1833,139654889947259),(1834,69826370871351),(1835,31133049908331339105681431),(1836,463924093772251209),(1837,127558852534438),(1838,1139541563380416668),(1839,140754603065527),(1840,4612231016109069262903),(1841,8486511180289757937703),(1842,255037713571792705749449490454),(1843,76775645018617812804952186),(1844,1153061705091571862),(1845,292766964684890131),(1846,968378385771602073),(1847,103915929772194),(1848,8892402604704533921958),(1849,1148550411634417855),(1850,8670956115124821655739),(1851,983092),(1852,32946032777861764011687964),(1853,126455112474729),(1854,140754602672299),(1855,869297544769233062),(1856,77076917049169904550592658),(1857,112163139592379),(1858,481941790480883765),(1859,140754603008190),(1860,631418940022373722775865499701),(1861,119859250684011),(1862,1139539911093215405),(1863,136901614297225),(1864,8523849790),(1865,7932915187347213328423),(1866,1040432681274646678),(1867,544983389372465174),(1868,869297544701878422),(1869,56826302738952798155849876),(1870,41210611658986027296301700240565780628),(1871,140203236196535),(1872,1040432131384615062),(1873,1040435979809628329),(1874,129758144454851),(1875,1153054011597390015),(1876,1085494516742807721),(1877,869298094726373530),(1878,1071983719337189542),(1879,8523702375),(1880,8781690628808310538386),(1881,8781708645407454093474),(1882,7121271967703197057160),(1883,855785096552456342),(1884,104465886945430),(1885,140204713058494),(1886,7932969250889076621465),(1887,14351828114618972332050),(1888,140754603008183),(1889,140203236450487),(1890,5030517960476306921193488325591202),(1891,815236205218283667),(1892,6936804533563641110676),(1893,544988887333396550),(1894,941365035351441603),(1895,8560212598639050645640),(1896,1053963273782206618),(1897,9445602261634725052576),(1898,1135019818724311220),(1899,117659959255191),(1900,995408231148339395),(1901,4021741530625152892956),(1902,32946217245302501107204124),(1903,959373384130699413),(1904,15704498299),(1905,8265006104876052815936),(1906,76171514195262913826685120),(1907,123159530414173),(1908,1008923978503487577),(1909,9372081028507650277503),(1910,7084387493899240202298),(1911,9298276029016867242052),(1912,17047216253),(1913,136354475982937),(1914,76171477301774766407581816),(1915,139653681225851),(1916,15705358435),(1917,17046650942),(1918,139653681225790),(1919,9445818439365111021728),(1920,128658296529007),(1921,76473450493255290950525104),(1922,995415926924345531),(1923,16912474235),(1924,138554169614459),(1925,12818833530),(1926,131949919068267),(1927,8855301948775836131449),(1928,963886880972759098),(1929,1053968770869780564),(1930,1080981572541087827),(1931,534854176828936405283429826696),(1932,70730646913609996614639668),(1933,102262970875957),(1934,1135039063197696180),(1935,7084387493894475366438),(1936,4611951759945816686618),(1937,1144037463138140328),(1938,9371810749850529398843),(1939,72846562344933714600403120),(1940,139654890078331),(1941,17047216250),(1942,130857723322559),(1943,15839617215),(1944,1144052856300494971),(1945,1053968769528283263),(1946,594281949503941168048057942112),(1947,105565600006207),(1948,102815478612131),(1949,138554573144173),(1950,140203572158637),(1951,105564391481393),(1952,72846082585455016682102953),(1953,98964435640381),(1954,105565196886077),(1955,864790092891242604),(1956,128107333345477),(1957,104466222637229),(1958,128107333427397),(1959,8781505963632073457833),(1960,123153423212629),(1961,9408924951217691771046),(1962,1080992561818976316),(1963,4746653364357915760769622424371252),(1964,1148550411970019521),(1965,986394983572717723),(1966,8634085149369223168093),(1967,138544975421525),(1968,15704514683),(1969,15704514622),(1970,9298167936027800084552),(1971,74962256325247207124304038),(1972,8080565724774015393938),(1973,1071986469458428050),(1974,36573142282601478087917593),(1975,117661167575237),(1976,128107467563205),(1977,6715425557287683899412),(1978,100067638714425),(1979,106663500767381),(1980,9371765743541136859193),(1981,8265096208206829166646),(1982,72544183289049822015258688),(1983,72543445194081598597414971),(1984,954873080286224471),(1985,623987975572856566946932818075),(1986,138546653266012),(1987,70730278001248720523845779),(1988,1135039063197171772),(1989,9298240005711432990812),(1990,544986138285875268),(1991,1135039063197696092),(1992,963886874664566852),(1993,1071985367463542883),(1994,873787398487720084),(1995,58639580751877653411315860),(1996,105561505628219),(1997,105565599539292),(1998,623996741687014832859635843196),(1999,864790092890742843),(2000,72544183289049822015160372),(2001,7896044216645155479575),(2002,4464494904795346673689),(2003,127006881923183),(2004,76775644937549720843518036),(2005,1067457577909444781),(2006,4464575970687882510377),(2007,1067459227311104173),(2008,138554573144253),(2009,7896075762741657518226),(2010,1071983718196330642),(2012,1062954528037773476),(2013,1062978718233223341),(2014,14832672962),(2015,8744815148463807750298),(2016,140203907358903),(2018,918840439406518426),(2019,6863008542919232012345),(2020,128658296529018),(2021,1117015867118518361),(2022,15704481851),(2023,8264952061681531093051),(2024,495453140528185411),(2025,8892393620048757522625),(2026,873798943896707223),(2027,1747465381138309164),(2028,130857387475113),(2029,463919145969926211),(2030,1144053408606929064),(2031,7822239212209657339963),(2032,140203236311209),(2033,963874786144231579),(2034,9445872506202152771771),(2035,9408902456311379878101),(2036,1148547663123808412),(2037,12483289153),(2038,7084306391171655893096),(2039,139650863153274),(2040,102266796236910),(2041,8855473085561676226682),(2042,1080966177365155952),(2043,139650460467310),(2044,819738703185780789),(2045,139654017269942),(2046,130857387475115),(2047,129758144553158),(2048,4612235505966277894173),(2049,633893007081312119729128022171),(2050,9298167937128117018710),(2051,631420755329857318444950896795),(2052,69520614145174177898446902),(2054,11476992165),(2055,69521130518907949593280567),(2056,46857761528237273159254593129721061394),(2057,129203757678755),(2058,4686022487208985493535),(2059,7084387492799594840156),(2060,9298167936026860560442),(2061,106663500800151),(2062,4058752127208774049871),(2063,8855274923878597517424),(2064,1144016568322850876),(2065,64079783811079544420966459),(2066,9298240000213002199125),(2067,8486466160783004581977),(2068,1135012671697354844),(2069,8634067138823836876949),(2070,1144052859925250278),(2071,140204444623035),(2072,71335294317890093301997764),(2074,105565331120191),(2075,102816619462819),(2076,8707921669111273504914),(2077,6715371508047794724962),(2078,9298240000219713241181),(2079,8486367065098930667583),(2080,12214247475),(2081,71939683305589482179600549),(2082,100064081952833),(2083,127006143709347),(2084,9371999958215457046632),(2085,563017029805154333),(2086,8523726955),(2088,15705358463),(2089,17047568614),(2090,1148547112294113427),(2091,1008922873153142844),(2092,105565331120250),(2093,77380144844449415628816571),(2094,960675323987469012891528134688),(2095,8892389109851255054537)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x202424b847f2039 0x15bc2b885b51302 0x20262888a6d0266 0x190636a8c290c81) (w 0xccc1b590030601 0xfe01f89389c5b 0x24cc49b867d1515 0x289a7dbc03f125e)) (q (w 0x204c2bc4a27853e 0x64c75a4579804e 0x3ad628588449027 0x24ba7e1c6f311e5) (w 0x1c14499900b94fe 0x3ede7db8938a03b 0xff2819c49b2061 0x313c559504f888a))) (q (q (w 0x19940a64c4f80d2 0xabc43f414d931a 0x2bb472146659196 0x11244c44aed81ce) (w 0x41863888b6a9c87 0x2bb26c8c1df1b21 0x2bb64bb858b1316 0x383a831c6e51789)) (q (w 0x15fc0dd90331312 0x19f454088b115da 0x38ba832c92f1266 0x1d8c2bf81bb2066) (w 0x3fc411386ac9c5f 0x2bb45b486b1027e 0x1d8c717864712ee 0x19f42f890651192)))) (q (q (q (w 0x24c2356c92f1266 0x24cc33e86ad209a 0x390c32146ad925e 0x22c4576814d0e66) (w 0x19f43b888c91502 0x39420a6c92f1266 0x22c41998e750892 0x1ce439f8711069e)) (q (w 0x53449789330cfa 0x187430d8fb70d5a 0x2b2c458414d807e 0x1ce439f8711069e) (w 0x24cc33e814d0cc6 0x7dc01f8fb7125e 0x47409b403f925e 0x77c6c89038829b))) (q (q (w 0xfe01f89388c87 0x19400746638b3a 0x231c4db88ae8d5b 0x229457488588ee3) (w 0x3e6c7ce4acb911a 0x2bb629c842e95d3 0x3a6c8c4491c99 0x20044744e2f812a)) (q (w 0x39367cd89369c87 0xfc348854d0c79 0x35f45e786429f6f 0x1a443108b9b005e) (w 0x190e7db81bb007e 0x1a4401784490c79 0x2e6c10786429737 0x39c6894643807e))))) (q (q (q (q (w 0x190e01f86431737 0x38525e7cee71f35 0x3ede01f8d139e7a 0x16841fe86cb15d9) (w 0x22aa576c03f0e92 0x40ce80288c3136e 0x23d446090231151 0x24c7ce9033179a)) (q (w 0x1684027895900f2 0x408e0368c3f001e 0x40e67ce8ee715d1 0x198c3788dd92045) (w 0x3edc01f86431d4a 0x188410d8aeca047 0x6ec3319023003a 0xfc348863f1d4a))) (q (q (w 0x408e819890e95db 0x2f342718ca311e9 0x13c2d080792046 0x3c0348c3f001e) (w 0x2bb430b8a051bb2 0x1bc43218fb71d4a 0x35b2034c663007e 0x2bb634886438eb6)) (q (w 0x2be2034c03f00d2 0x38045744c3f9736 0x2302651c6f10aae 0x137c0f68f111b32) (w 0x24c4ac90231f3a 0x3940278079012a 0x1d227dbc06d001e 0x40ce22586450436)))) (q (q (q (w 0xff42174fb79f6e 0x14e481983d720cb 0x3ede2d08fb7003a 0x49c77385b10ee1) (w 0xdec2a98f9d0232 0x9cc2d089590e92 0x232a139cdc70c8a 0x40641a78d991596)) (q (w 0xb145748f9d0e92 0x4062565c277052e 0x2ba639487230e16 0x9ce03682731595) (w 0x9cc00e853920c9 0x397c7ce8ae90612 0x328c7db800d07ae 0x1b043238621187e))) (q (q (w 0x168432f866115f2 0x198c34880690d7e 0x9da139c03f0de2 0x86c3224539837e) (w 0x1a443a4854d1597 0x3d944004c3f8d7e 0x7b447a480191d2 0x14e40694ca3955a)) (q (w 0x154c322453985ae 0x1e429c81490232 0x408c3a4821b1946 0x404a29ccc4f0b42) (w 0x14e40b98749043e 0x200449b8ae90612 0x185c29b8b9b187e 0x168457c864704e6)))))) (q (q (q (q (q (w 0x198c34880690d7e 0x3d4a034c03f0de2 0x2bb4034427386e6 0xcfa034c6f3007e) (w 0x3ee43a4433f83b2 0x20060158e148a73 0x2e6e01f869119c5 0x2e6c3ac84692051)) (q (w 0x40e261fc03f00d2 0x30fc3a4859d06f6 0x30fe5cd803f0d22 0x1a4461f8f2d1441) (w 0x288601f8aed007e 0xfc034874d0de9 0x313e36e8e58987f 0x2002651c5571c99))) (q (q (w 0x1b5432084a303b2 0x288430b8663047e 0x190601f8691187e 0x522331c02b1b21) (w 0x1ac26b81190a5a 0xcfc017880181ca 0x3f9c752905f001e 0x6ec30b8dd902fa)) (q (w 0x2e6c1a387590c82 0x288601f874d00d2 0x1b3419f81d92085 0x14ec061804e867f) (w 0x39403584d70232 0x40c4007833f005e 0x1d146ec8fe71d4a 0xd1c51086210b42)))) (q (q (q (w 0x1d343ac86cb1736 0x6ec034803f0d22 0x8fc36a40c38c82 0x14e219fc6210946) (w 0x385229cc3470d22 0x3a9400785391002 0x185c6ec817d068e 0x198c34881bb067e)) (q (w 0x19040618fe70b3a 0x1bbc5cd803f00d2 0xfc34886430c82 0x22ac62789708187) (w 0x22cc43788a5115e 0x14e67cf8d26867f 0xcfe29c833f114d 0x38047ce4641926e))) (q (q (w 0x190430b88b10a72 0x197432380690b3a 0x30c01f86bf0b42 0xde45a1800e80d3) (w 0x1afc54d80688c83 0xfa034c03f0186 0x30c35f80691ada 0x24da034c03f0d22)) (q (w 0x4cc05840c3979e 0x2604342896a8cc7 0x2f2c5788c910ca2 0x241443e8931055e) (w 0x24bc46488b11242 0x3e6c19f846511be 0x305c51a48019656 0x9940b3878d0dce))))) (q (q (q (q (w 0x287c578856f049a 0x3bcc43e8bab0616 0x23244588921120a 0x200430b8b5310c6) (w 0x2cac7cd8ef90be2 0x366445848018de6 0x2e6e3238a219192 0xfc2d080691001)) (q (w 0x16844ac4801926e 0x167440080c2987f 0x3f344584801807e 0x22ac50b88a6989f) (w 0x338e36e87151166 0x22ac4538f11142d 0x12a45b54d279166 0x235c46c88731b23))) (q (q (w 0x23cc66989049b8f 0x1bc46e38e15925e 0x16844848ce31a4e 0x1bbc61f80691df2) (w 0x21b261fc03f1002 0x21c43f68ebb06f6 0x1c547014d2790a6 0x93447989051262)) (q (w 0x22c44978d271e5b 0x16843778ef90de2 0x20040348c3f0c2e 0x200601f859d007e) (w 0x232461fca1510f9 0x213a7a9c7071a4f 0x24ac450890f0cc6 0x1c7443e4f6591a6)))) (q (q (q (w 0x1c7649b88f31192 0x1c727cfcf5d1291 0x9f4373446988d2 0x92c414471d8bba) (w 0x241443e88970e0e 0x20a64978863126e 0x3a047dbc00b089d 0xd3410c85550056)) (q (w 0x32ec18083070b0e 0x25bc2ee4e819fc6 0x1a144ca85dc92df 0x26bc1f283dd155a) (w 0x24bc46f8905112e 0x18844b18e811262 0x3a0677c803f0be2 0x9442ee83e70ef9))) (q (q (w 0x2f461c82650306 0x211429684d700a2 0x193c2ab87911012 0x25c450a8aab0ca2) (w 0x3bcc43e8707063e 0x24dc4648921120a 0xffc2d0892f10c6 0x2d4c498882916a6)) (q (w 0x1a942f88e810c2e 0x1d6440080691df2 0x16843a686bf0376 0x11a2404c03f0e8a) (w 0x1d64352880912b2 0x11a601f85a10e9a 0x2564404ce1511bd 0x116c0fe8cc69053))))))) (q (q (q (q (q (q (w 0x16bc69287211342 0x241477384a91b46 0x23cc46489211dde 0x24dc4ac8707125e) (w 0x1bcc41483ff1262 0x1d343ac85a108d2 0x11a603486a5007e 0xfc2348a9b1001)) (q (w 0x2006034893088d3 0x95412b808b1991 0x23f4278890e998f 0x12cc4ca8aac9c2b) (w 0x225a740c2530dce 0x1a142ee8e811a46 0x29ce53983e50cea 0xa9c0c482531045))) (q (q (w 0x208c7e088969047 0x29cc46f861710c6 0x22c2539c5f10e0e 0x24143ad8a731536) (w 0x20044978a73926e 0x16840348ef90dde 0x1cca400c03f08d2 0x1ade78287490d6e)) (q (w 0x1ada740c71516d5 0x3a04458836d0666 0x29cc3ad86f110fa 0x23cc48289310952) (w 0x11a42d08801125e 0x24d401f80691df2 0x11a632e8f2e80d3 0x1a641bc9055014d)))) (q (q (q (w 0x18d63858634814f 0x2f2c5e381670785 0x1ade15c8a1f1756 0x23f44878a1b110d) (w 0x243c71988a09003 0xe6a539c8bb11fa 0x38c444e4e338486 0x1c2c3904eef9e2a)) (q (w 0xb4c0b982769e0b 0x3f9e18788c89f9b 0x2652727c2531c9d 0x2a54803503387ce) (w 0x22ac4f188b4a00f 0x278e45988b7114e 0x233e467830b1105 0x23223ebcbc30fad))) (q (q (w 0x40e643e8bc3855e 0x22444368b9d1069 0x198c41b5043912a 0x22bc452888b1156) (w 0x22c4796887c8cc7 0x12a47404f2d9df2 0x216c42e886710a6 0x214e43288670b8a)) (q (w 0x3c544a28e851105 0x15ac3905065927a 0x41a627888f8a0cf 0x41ae47b868311fd) (w 0x23aa836cf011271 0x22c2837c8e30d06 0x3f7c454507184a6 0x41ce83689ae9fbf))))) (q (q (q (q (w 0x24c283ac00b0135 0x19f449c507794d6 0x41ee23b8672a0f3 0x211283cd0791265) (w 0x32ac49c4a139426 0x17f62fe8862a0fb 0x25027cccf99126d 0x1ca406c8b3101a)) (q (w 0x2032025c04b020e 0x15ac80b40739416 0xe9410585c0820f 0x73c0ae8e6f02fe) (w 0x28ca2e0c249039a 0x1c0a406c2530546 0x282e3b4853305be 0x329283fc0e5009d))) (q (q (w 0x1c0a840c30b049a 0xb64381508385c2 0x14cc84142d98a66 0x28d625a8a34a10b) (w 0x212a44cd00f1131 0x3ba478a890b16f6 0x3ba677c86e696f7 0x25aa5f9c03917e5)) (q (w 0x4ac2d8500f8cfe 0x1742b68cf0a10f 0x2f261a98bc8a113 0x3f6e3c68fdb0ee9) (w 0x12e26fbc2db1bed 0x1cd479844b9841a 0x110622b84409e63 0x302a845c6f310f9)))) (q (q (q (w 0x9744b34c0b8dee 0x19a63b0866892cf 0x30e21dcc2eb0771 0x128470e4c398566) (w 0x13d627a8a829c3b 0x3c824f0c70b13c1 0xde475d4f21849a 0x56e2e4815aa11b)) (q (w 0x1902149c2430525 0xa435e46418d3e 0x385e2ac8e168d7b 0x152269dc5051a75) (w 0x134c81545498e12 0x16ee2dd89da89a7 0x35820d8c25d0361 0x62473249db89da))) (q (q (w 0x1cbe3b5872e9ccb 0x2fba4c2c63b1309 0x1c1c5704bef86d6 0x334e2808cd295c3) (w 0x21f228ac7350a29 0x2b4c674502b8de2 0x13be2778c5899d3 0x2ba262cc23d1c59)) (q (w 0x17ec4114ae98e36 0x17063b585c09047 0x35ea6bcc70b1af1 0x1c1469a4d7b89ee) (w 0xbb638582ec9a6b 0x3922711c70f1c45 0x86c3228f2f08d6 0x16743a4821f0bde)))))) (q (q (q (q (q (w 0x423e34d87551c5b 0x424630c85352105 0x15220b0c33702c1 0x16ac6f843378956) (w 0x2ce28980b28a93 0x35e2674cce902fd 0x1cd47914d79990e 0x333e2e48ccea127)) (q (w 0x131a84ac05d098d 0x274a84bc05d0ada 0x128458149d3893a 0x12cc3734b038a62) (w 0x2fe65fc88f2a133 0x22c284dc4710949 0x1d2284ecb6717f2 0x42863a9909f8d32))) (q (q (w 0x14d616f85351a15 0x1b42851c3731bfd 0x24da550c6d71542 0x429e45890a597f2) (w 0x1d9430984a113e5 0xb742e08d48a153 0x9041b78d508b83 0x35c06a809300ea)) (q (w 0x14d430a8021151a 0x282c0a082df0a66 0x746614d518ed2 0x14bc2508d492157) (w 0x1c2c6c88904a15b 0x184c8564d9191e6 0x36445d44d519aa2 0x33062978cc09b23)))) (q (q (q (w 0x420a6c8cd911161 0x1b6c7f750838c2a 0x18643814fef8b3a 0x32ac857c2dd215b) (w 0x1da412e852f1aa2 0x241435d88de9aa3 0x24bc47989391aa2 0x3644458859d1fde)) (q (w 0x11a475d4d51a13a 0x36466a8893488d3 0x33227f7c2cd1d6d 0xd5c6b184dd0316) (w 0x366477187208317 0xdec8504ee38e16 0x42c64ca868aa13b 0x2114859ca4f112d))) (q (q (w 0x24d46c88e1aa16b 0x73c10981ca9b23 0x1d6c1b9909ea16f 0x1c2c3888956a13f) (w 0x42ee2998a8ca173 0xe7a85ec08b1cad 0x364285fc3a5042a 0x43062d386f7205e)) (q (w 0x1ce41a786751685 0x1a7c70350c38e7a 0x337446450c586f2 0x248449c88f30ad6) (w 0x19042258644a18f 0x190682a869f03ca 0x3b9c3208b1f1a99 0x430437b8d911192))))) (q (q (q (q (w 0x431c49b4d4d926e 0x3536374887d1a9a 0xe1639f83850d65 0x16d282ac12b0b69) (w 0x4bc2d84385870a 0x15a45b6412f8ada 0x5c0b581b496db 0x3f42860c7870f1a)) (q (w 0x1fc5b64fd187ce 0x1aca03fca1b1926 0xba5b6c4931aae 0x432e6be90c9965e) (w 0x2662866c219038d 0x24e24ccc67320f6 0x1bb46a6507b8e0a 0x24dc6fc88de9a9b))) (q (q (w 0x37e6499892f1242 0x218c49885f70ced 0x24e233bc92f1192 0x1ba449b901da03a) (w 0x433e37b8d910c82 0x434686786e92059 0x1ca2833c70720cd 0x2d9c17f83090ad6)) (q (w 0x23cc4908f3b06da 0xdb43a4821d0dd2 0x364486790d10eae 0x34fa394cd4d0dee) (w 0xb2c1468d850cbe 0x353437b8d9106d2 0x211429a88089b0b 0x3614276889719a2)))) (q (q (q (w 0x23cc4908d4d0e52 0x24c475789389a9b 0x3644817892f1a9a 0x1ca648287290dee) (w 0x24e26a6c47507b1 0x8344cc4d859b1e 0x4346106834ca19f 0x8240c050d385fe)) (q (w 0x382e1ba8e0a8413 0x19625a5cb4b1161 0x1f1c0b64b999732 0x12fe25f8264a1ab) (w 0x210c43d830b1949 0x329645788f1118e 0x10d4219846d0949 0x34361258d0ca1af))) (q (q (w 0x43660c181650391 0x436e01387f5078d 0x109e213903f0e79 0x225c4228d0d10f9) (w 0x43760bf90b69a1b 0x2322686cd0d1191 0x26c56245998b32 0x15ac66e4ac5801e)) (q (w 0xdd46d850df9242 0x386c86f8c10a1c3 0x24e446486e9126e 0x438e2b58598a1bf) (w 0x8fc872c1990399 0xf2c3b38df8a1cf 0x154c56083bd0746 0x381c17f83071d06)))))))) (q (q (q (q (q (q (q (w 0x8843f982130432 0x2c641468b8b09ce 0x1ba439482cb139e 0x24da3f9d0df06d2) (w 0x25f4560c6471b0a 0xdac0f28689001e 0xa7453346899242 0xdac5608d7e92fb)) (q (w 0x1ba447989210d12 0x39bc17f4689a1be 0x73c10f82190326 0x1854292801f039a) (w 0xb746fc8d490492 0x6c5668df68a4b 0xc1c0bf90cc9583 0x2b3656280e91976))) (q (q (w 0x2b0456681e10845 0x342c351836b047a 0x1a2429285210c32 0x437c37482dd0fe6) (w 0x2cd216ec6ed0e52 0x26e44a545258302 0x3ca441546a39e52 0xe8c04a81449057)) (q (w 0x2a8437d86fd09d2 0x9041988307043a 0x1d9c0748b2906d6 0x2b0683588f49297) (w 0x60c55085f11471 0xcbc0c08f39166a 0xdac12081e105fe 0x252c0074a398d46)))) (q (q (q (w 0x19d4415494b87f2 0x15542738ed89057 0x514222807501a6 0xe8c741833105fa) (w 0x2a8437d86fd17de 0xdac120882b044a 0x28e40d3894b0016 0x8435187670dda)) (q (w 0xb743f990df0e52 0x2ea2351c6890dd2 0x24844798f3b1b0a 0x2ca42738a569057) (w 0x252e00580e91bf6 0x3a0c197852515b9 0x7841b5824105fe 0x184c00e894b158a))) (q (q (w 0x1bb441587670a6a 0x1ba434486a30a42 0x1ca437b87f305ba 0x88432242dda1be) (w 0xac01486728a4b 0x9041b7810e8d13 0x1a8e02d8268821f 0x386c37482dd214d)) (q (w 0x24ca16ec7290b42 0x1ca679d86778cee 0x24e23f9c24b1b99 0x1fac449482b961a) (w 0xb7c0a090ba8fd7 0x187c0e183a29297 0xb7c0a08533151a 0x15ea51cc7691416))))) (q (q (q (q (w 0x3d2c0174a578472 0x17f62fe892e958b 0x18542e09085003d 0x74411245c18eca) (w 0x41242fe88de959b 0x223466b88388bfb 0x111423c4b199186 0x35fe2e286309a17)) (q (w 0x19266c48ea50c91 0x1124565c2231595 0x373666690d29b0b 0x335e4828cd71089) (w 0x43226fcc21105fd 0x126c2dc8e8314ae 0x42bc50590aa94af 0x3e0a737c7690a5e))) (q (q (w 0x89417f8307040a 0x3ce64b888c89db3 0x83440e89851651 0x1ba439449858ce6) (w 0x154c86886489f07 0xbfc18380e70a9e 0x3cbc11189848c93 0x1bb40f286491b0a)) (q (w 0x1926374902d0dd2 0x18563b286152109 0x24ba4c2d06f11c1 0x304448288df0d76) (w 0x1c0c7478cc29b0b 0x361429786130942 0x330e16e86490eca 0x109c6d8834f1d21)))) (q (q (q (w 0x1ba449b89390e0a 0x379a324ccc30c92 0x84c18383a30282 0xb2c4e7828d0432) (w 0x273e16e876906d2 0x23cc44b8a3919ad 0x17046d885fc9473 0x17061b586ed1472)) (q (w 0x15f42e1814119ad 0x39bc37e8bef1d06 0x14bc479889714ae 0x19243b489cf0b82) (w 0x170616e859b05ba 0x386c2e0859b1aa1 0xb742ce82dd0dee 0x17ac11085e485bb))) (q (q (w 0x17ae63389048b83 0x3c3449c45fd91e6 0x410443e46499262 0x28e610f85ee939f) (w 0x2c1a52bc21f1cb5 0x112c40e4b078056 0x198431f4cc3801e 0x28a4476466183be)) (q (w 0x225c58088449453 0x335e43e8b01920a 0x354610c821d0bcd 0x361610b82130bcd) (w 0x31726d8c69d1d65 0x169c6a88a5713ae 0x169c62e85c09cdf 0x28e61118a389d1f)))))) (q (q (q (q (q (w 0x1bb449b8f2918f9 0x154c8678b2898fb 0x351c34e81e50c8a 0x31f616e8c7d1d67) (w 0x3c364858f1509b9 0x1b4263ec6e918f9 0x35446c287651b9a 0x295c0058e8f0d2e)) (q (w 0x35444eb4dcd8c0e 0x1ba452b8dcd001e 0xb7463e86070dda 0x373452b8db09b9b) (w 0x283c16e8c7d0c0e 0x31f616e8c7d0c0e 0x36c62a98445132d 0x318c3748eb305b9))) (q (q (w 0x2b742dc857a9b9b 0x39bc34b82411406 0x373430387670b82 0x181c5078c7d05ba) (w 0x3e1a63ec2dd1b9a 0x17b2584cb071612 0x12e43694dcd834a 0x3a3e2ce8c7c9cdf)) (q (w 0x1a8400783f10bc9 0x31f43208ee49d67 0xde47434e8f9d1e 0xb74747874b1dcb) (w 0x1a845064e8f98fa 0xfdc3508b329e2b 0xdb47434f87801a 0x3a3c63e82dd0eae)))) (q (q (q (w 0x191263ecc7d205e 0x2c644604e8f8d3a 0x222c66a88369633 0x335645588a91e22) (w 0x1702816c3bb0b81 0x1a746b9504187ee 0x22c44068904a0d7 0x892406c845112e)) (q (w 0x20da837c1d9046e 0xe3c455888b1326 0x25fc51a878ca10b 0x379c14a497f9a3e) (w 0x42ee1bd8c9aa14f 0x17b2406c80d1191 0x3dbc2e050c98336 0x16743b98ee49edf))) (q (q (w 0x237c5388920a19b 0x1bbc86650cf926a 0x75c4cb50cd8dd6 0xdb42c385830a9e) (w 0x437e74182fea1a7 0x41048168d5108f2 0xdb42ce84a70cd6 0x433686686ef21a6)) (q (w 0x8ec2518e6f0605 0x161c2c1854f03ae 0x39be18f82648607 0x3dce49b8f451ee5) (w 0x434458384a30da5 0x361418382ff01ce 0x1d343a286f31aa2 0x433434a8a990eb6))))) (q (q (q (q (w 0x1dca7b7cf6f0b3a 0x16142a781d7132e 0xba866c5870b06 0x11e4741823d185e) (w 0x39c377866b0ee6 0x129c7f083bb0aaa 0x43347b786230d42 0x1bac2ce83791d0e)) (q (w 0x30bc1fb85ee985f 0x1bac31186a10336 0x3dc47f04c2f9ede 0x3dbc3758623185e) (w 0x39c57e802e985f 0xef42aa84790bc2 0x3ff41834afd8376 0x1b2c57e85530776))) (q (q (w 0xde44da86cd0d7e 0x1b2e6178f6f0d2a 0x2ca422786f3160d 0x3c3ad80e91b12) (w 0x30bc36586ef1536 0xde41a446cb9f0e 0x24da365c6cb0693 0x1b2a57ec9311a4a)) (q (w 0x3f3c45746cb8c82 0x2de478d887c985f 0x3dc63778f3b1edf 0x35ca7e7c6cb0de6) (w 0xa40f44d738d42 0x17842aa822501d6 0x22c2869c00b0776 0x60c78f45398a72)))) (q (q (q (w 0x434c62685ef071e 0x1d6c366874516a6 0xd12874c60b0d2a 0x135c075853b020a) (w 0x17bc1dd8ab30aaa 0x3b043a480a1043e 0x1b2c37990e91ade 0x2c30586951f0e)) (q (w 0xd16375859d1f9e 0x6ec7688ccd01d5 0x43a41a28934a1d3 0x1bac37786cb0016) (w 0x1d243ad8f1e868b 0xe3c42a8183043e 0x182c34a8c4d0bde 0x3f3c36586f3126a))) (q (q (w 0xd161a283f70dd6 0x122278fc75b1add 0x16bc8438131091a 0x3e6c49588d30b62) (w 0x258c78f84899c86 0xd142ab858703d6 0x1bbc375859d0d96 0x41406643459f9e)) (q (w 0x3b5c37982e30a76 0xedc0d284d701d6 0x17942f38ab30aaa 0x4104010800b205a) (w 0x16746b986cb019b 0x1a541a28f1f0dd6 0xa9c44b43459f9e 0x1222721c863091b))))))) (q (q (q (q (q (q (w 0xd142ab858703d6 0x16744b186cb1e3e 0xd167e786ef0dd6 0x170276bc5ff11bd) (w 0x2f546614827904e 0xfdc377800b0896 0x206436586eb104e 0x2f567c383450d36)) (q (w 0x3a3c591821b1a89 0x351435f863e9647 0xfdc6f4821f0432 0x2c8e34d8b230896) (w 0x2f5478f8d75019a 0x1a6c36586eb1032 0x3362d0859d068a 0x1c8a1a2ce830601))) (q (q (w 0x24c2365c9370e0e 0x24bc49988df1bda 0x3342d0890517ab 0x37b67708f549987) (w 0x9140e7820b0da5 0x9167b48300839f 0x1b4c3a290d11f55 0x3a41224ee19542)) (q (w 0x91670883791652 0x8441834f69960e 0x39c36986cf0e8a 0x3b82338c02f0ce2) (w 0x128c33880290476 0x1bbc1fd86991ed2 0x1bcc66180cd00d2 0x3b862ce85a10dd6)))) (q (q (q (w 0xf3e1e78b071c25 0x232443e870712e1 0x8ec36986471262 0x24dc1e784a3005e) (w 0x1a4377859d0d32 0x39c66180cd0dd6 0x2a4c7688d890de6 0x1d6c54d43cf9dc2)) (q (w 0x2a821e7ccc3079e 0x3b8634c875b0482 0x1eac3c186511261 0x135c29d80a300c2) (w 0x3dcc0288101007a 0xcfc373901708ca 0x3be459584bd071e 0xabc7374f698de6))) (q (q (w 0x232443e88b1049a 0x19443d08c889f57 0xdc6738bc9011a 0x22c47a28aad055e) (w 0x237c49088c910fa 0x28c498892f120a 0x3eac02884d70a76 0x1bcc49b8f6904f2)) (q (w 0xbe229dcb2b12c6 0x366472c86290dca 0xf942fc830f191e 0x24c449088c91162) (w 0x24dc497890511be 0x258c29d8ed101b2 0x16842ce80cd1656 0x3b841e786ef0dd6))))) (q (q (q (q (w 0x33437580690b3a 0xf3e37589351986 0x167434c83790605 0x1bbc2d089630912) (w 0xf3c2c381eb0aae 0x33437580690b3a 0x1a42ce8ee11986 0xc0e66180cd0dd6)) (q (w 0x3dca1e7c5f911bd 0x121c5254489871e 0x24142fc89ae8a77 0x2392314c92f11be) (w 0x22723d0c5f30bf2 0x11fc4b74bc998f2 0x323c021808b0dc2 0x2ab41ee8a170816))) (q (q (w 0x3cba23fc5f907ca 0x1d245bc833f0c8e 0xc0c3b986410d3e 0x1bbc2d0859d019a) (w 0x1b4a2fcc6f30dd6 0x394431f8c290422 0x1a45bc833f0c8e 0x1bac2d086f30c82)) (q (w 0x16742fc8691019a 0x334497433f8606 0x25be69485dc8bf3 0x16d408e80a90241) (w 0x2984249867f081e 0x253c64883e5155a 0x2a649588e9121e 0x16d4683811d1305)))) (q (q (q (w 0x2984249867f0dba 0xf945568c8f142e 0x22ac45b886f1722 0x6ac3bd48e9915e) (w 0xc5c2498a3b081e 0x1c8c5c88c8b1106 0x6ae3858c2f19ce 0x3cf48038bfb009d)) (q (w 0x191c54a9031001e 0x1e437085dd0356 0x129c1f28aad142e 0x1bbc05488e90d3e) (w 0x17e419f864106fe 0x20542ce86eb12c6 0xc0c06685a107f6 0x2f220d5c5a1120a))) (q (q (w 0x11fc03c86e112de 0xfee1f28aad142e 0x25ac08f811b13c1 0x16d4205898107c6) (w 0x2e446458493190e 0xfec481890b10ee 0x46e05488e9077e 0x46c0d585571625)) (q (w 0x2a4066837311d2 0x17e418186410dde 0x1bac4b1833f06fe 0x1e8446f85a10b3a) (w 0x3b8208dc6f30bf2 0x33408d81ab80d2 0x46e19f86eb0b3a 0xf221fdc5c72131)))))) (q (q (q (q (q (w 0x17d41f2840b190e 0x124c53c85710ade 0xf26385824d07f6 0x12f41e486f31109) (w 0x2434377895312c6 0xc0c32088b90b42 0x167449480cd127e 0xc0e375811b11ce)) (q (w 0x46c18181ab1299 0xcfc2ce80cd0dd6 0x191c29c8936819b 0x6ae6c48e128237) (w 0x36c2181c6ef0cd5 0xfc42f783bd0432 0x3ec4594433f879a 0x33a4823800f01d2))) (q (q (w 0x6aa1e4c773005a 0xcfc1e4844f1d06 0x33437587490ee6 0x1d220d5c6ef06f2) (w 0x1bbc1bc833f8ee6 0xe5454643c98dd6 0x341c5b043958722 0x138c07e86dd023a)) (q (w 0x16d42d78d5b09ba 0x24dc79a86af167a 0x86410881c91266 0x3cec1ca82ff03a2) (w 0x2574051837f1df2 0x138c2ee8906872b 0x3a6405e80790306 0x3bcc4ae8ef9072a)))) (q (q (q (w 0x106c20b84d700e2 0x114c01583db0832 0xe561e88479090e 0x3a41ca8fb10489) (w 0x1bbc18185a10aa6 0xf443a486eb0356 0xf240168ce9019a 0x14b426b430386f2)) (q (w 0x3d54450406780ce 0x3fe413286df0496 0x220c5718886872b 0x25a41ca440b9102) (w 0x19c205828d013e 0xe440f08219001e 0x413c12283070612 0xf441818555088a))) (q (q (w 0x6ac37785a1019a 0x6ae1bc87490792 0x3a0c181cb2f1589 0x1bcc1e483790356) (w 0xe5630e8d768357 0x21f444b8dc51601 0x10bc00d861c8793 0x3dc220dc3fd085a)) (q (w 0xfc41de41ab8356 0x107620e85e688ff 0x17e60078fb50342 0x23a655984d708fe) (w 0x252445d8e81110d 0xe54706855492c7 0x1bac14a8db71bce 0x116c2d74969819a))))) (q (q (q (q (w 0xeec1fe496f88c2 0x6ae37981aa958b 0x1bac1bc90cd0e91 0x2c042ab8f8e9603) (w 0x225a0d5c1ab0b0a 0x5945238a6f1f66 0xf6c1de800f166a 0x1684205892f0bb2)) (q (w 0x1a8477c82210cea 0xc2418380e70aa6 0x1bbc10e874705fe 0x1bac0d586a112ba) (w 0x23222c2c6ef1e3a 0x102c498893315c2 0x38441848e83126e 0xf341e8800f1e3a))) (q (q (w 0x102e06686ef0b0a 0x1d1c20589d71e39 0x1bcc0d5821d0dde 0x102e1bd82948357) (w 0x6ae37581ab1269 0x2c609982a30161 0xa8e4438a6f1141 0x6aa2c2c3791e95)) (q (w 0x2c443841ab8b3a 0x21ec419886d10ee 0x1d1e32081aa8163 0x78c54a820b1c41) (w 0x112c224800f005e 0x19c26b88e900de 0x112c23f48e98a5a 0x3544308882e95c3)))) (q (q (q (w 0x2acc32284d70432 0x31340d2841c905f 0x133c2fc804f013e 0xa44cc8a94883b) (w 0x3d92038c071001e 0x2584058866317d6 0x66c17340b1871e 0x2c41b9839b044a)) (q (w 0x339c4a94663905a 0x42ec33188851172 0x764323820d040e 0x1240a2802f1e7a) (w 0x135c028807100d6 0x20bc2a98449083a 0x1bbc2d086eb11d2 0x6ac34d8ae10e8e))) (q (q (w 0x3ae2024c6f3019a 0x339c459407186f6 0x106a0ecc94110fe 0x135c559844b1c1a) (w 0x339c842441b8a5a 0xdcc585866392ce 0x41bc323834f10fa 0x1c4035802f1e7a)) (q (w 0x6f48098f77001e 0x10bc2168395037e 0x112c2248e0d158a 0x106c37784cf1566) (w 0x168406687470092 0x1ae0d5869f0dd6 0xbc0b881932025 0x15542258449001e))))))))) (q (q (q (q (q (q (q (q (w 0x112c7b5417181d6 0xac014881d0ce6 0x38345628430837b 0x5c42aa861d003a) (w 0x24da0b8c1bd01d6 0xd746df41bd9e36 0x21dc4368c8d1326 0x21ec419886f110e)) (q (w 0x7640de838f1106 0x39f43b9839b052e 0xd2c323821b0422 0x154c4078e510c8a) (w 0x1bac2d0809f009e 0x5160a281ab0d3e 0x6647008db70ee5 0x27c83f8144837b))) (q (q (w 0x426c69f41458b42 0x6f43b9839512d2 0xff40a2837b1c02 0x1a7c03581710016) (w 0x1d1c024841b0dde 0x1bac06681ab0b42 0x1a7c40c40498de6 0x33f2024c0490356)) (q (w 0x213c44388a1056a 0x104c506406b921e 0x51634d8fb5001e 0x1a7c31f86471edd) (w 0xf34320800f03c6 0x5c60d58049019a 0x17ba0dfc285112d 0x76610f8a5718c2)))) (q (q (q (w 0xd2e0dd8d510c7d 0x21540dfc38f037d 0x60c0cd81a5126a 0x19cc1038203044a) (w 0x2dca0ecc1d90696 0x2aac13286550ca6 0x3dd4385831519ce 0x248443e88b11de6)) (q (w 0x27c0518b791266 0x27e49a84bd071e 0x24c0de861d2155 0x13c03c81d9013e) (w 0x133426a881d0aa6 0x1294320869f0dde 0xf440d586eb0b42 0x5c401a80cd0092))) (q (q (w 0x3d3a024c59d0de6 0x684007409f847e 0x24ba0b8c47f13ee 0x273c7b941ab8bba) (w 0x76602886ef037b 0x2f473d81830355 0x16841bc81d91fc6 0x154c1de83db1df2)) (q (w 0x6f20d5c6eb126a 0x3c7088a47206e 0x154c0b889350356 0x12437780cd0dd6) (w 0x2ca20d5c06f00a2 0x1bbc03781ab0402 0x357459441ab86f2 0x5c20d5c1ab1882))))) (q (q (q (q (w 0x1a642fc8b2d0776 0x73e0e790dc82e3 0xc0c01782fd1ce1 0x3d1436541d981ce) (w 0x11e4323893116f2 0x107c0e781a703b2 0x1bbc00683bd082e 0x12403483790d32)) (q (w 0x14b437582e50aa6 0xd5c464400d819a 0x225c4c1887d120a 0x40436586850c9e) (w 0x24bc57e89310bb6 0x64c0358e7b037a 0xd3476c81eb0306 0x3c70881e10612))) (q (q (w 0xde434c86ef001a 0x5c477c85a10a5a 0x33402481ab09ae 0x3f8c1e9400d81ce) (w 0x2741bc86eb001a 0x3340d584d70a5a 0x288c464400d8b42 0x19c42438921108a)) (q (w 0x345948cbb160e 0x13ac1bc86990dde 0x135c0b880690a5a 0x12437580cd0356) (w 0x3aca006c6eb126a 0x1ae4fb86090342 0x14b426b80510911 0x71c569822482e3)))) (q (q (q (w 0x3340b883c8834f 0xba0b8c5a10dde 0x5f422286c514f6 0x67c0078199085a) (w 0x2acc03780bd158a 0xf4a0bec52d09ae 0x5f404e81ab80e2 0x334375837b0e92)) (q (w 0x1bbc1a386990b42 0x5c449a417d8092 0x1ac034800d02fa 0x190c02486eb019a) (w 0xd24006c0490d32 0xb3400d90e682fb 0x5f42ab9028837b 0x1a64321800d0dde))) (q (q (w 0x1094546400d8092 0x67c0c986d305c6 0x51c76c81bb0476 0x39c0f090d1069a) (w 0x1bbc37583791c22 0x14b402486990b42 0x6c171417d819a 0x14b405080d11aaa)) (q (w 0x21f479088b0839f 0x6040b181d1126e 0x4140e781bd033e 0x134c87480eb0052) (w 0x1bac37785a102fa 0x3341e6800f0092 0x5f60068ed101b2 0x273c422846512fd)))))) (q (q (q (q (q (w 0x3d4c490887d120a 0xa8449886cb125e 0x7ac0cf8193126e 0x291c1a68ed9208e) (w 0x384407381e10612 0x12434c86ef06f2 0x3b4437585a10296 0xdec0cf82948297)) (q (w 0x2740a583c9037b 0xf3400785a102fa 0x1a64321800d019a 0x67c112414b8092) (w 0xde40ed417d86f6 0x1b443238f84833f 0x393478f875b00d2 0x153c11d819f1656))) (q (q (w 0x3c0a585570b0e 0x1bac02486ef0d32 0x1bcc066800d079a 0x1a5430485ec801b) (w 0x11ac7ac8b068297 0xde4180844f093a 0x1bbc06680e91b12 0x5c40cfc00b0092)) (q (w 0x259c5194171801a 0x2434468889f109a 0x5c40e7c8851172 0x19c2d086eb071e) (w 0x5c6006819f019a 0x720d5c37b0355 0xff40f48431013e 0x1074016849d00d2)))) (q (q (q (w 0x3ddc2aa84d7089e 0x5c41bd81ab1bce 0x2c00485a10dd6 0x33403380490d32) (w 0x1a64321800d033e 0x1bbc65140678092 0x1a6432180670692 0x1b4a033c6f30092)) (q (w 0x355421484250236 0x27e1e8802f0476 0xf2208dc60900d1 0x16840a3809f0356) (w 0x2a4c55986eb0d32 0x394377819f009a 0x3406680671da2 0x12434c86430092))) (q (q (w 0x342688066801b 0x14b4364400d8de6 0x124053800c80cf 0x29e36385d4813f) (w 0x135c0378af91a25 0x5c602480cd0a5a 0x3e720cfc0e51859 0x191c0d381d98a72)) (q (w 0x154c3228e510432 0xd1c05880510232 0xe3c0e782e5105a 0x67c04e806b0356) (w 0xd1c2d086eb0236 0x29c3a286ef013e 0x5240248691019a 0x3fa2035c00d02e2))))) (q (q (q (q (w 0x417c035809d95f2 0x1ae02480cd001a 0x21f2058c6910e91 0x2c2c36886470cc6) (w 0x3804058834f042a 0x46c006869102e2 0x27c2d086eb019a 0x1ae03580490dde)) (q (w 0x2c62c3854d0d79 0x1ae024800d00d6 0x78c211817d03b1 0x1bbc3488145001e) (w 0x3341e686eb0092 0x8940c181be828b 0x1e4049863b12c2 0x514072804f0aaa))) (q (q (w 0x13543a2809f0c8e 0x27434880a700d6 0x12400680cd20be 0x356427b85b481cb) (w 0x7244b081bf1cc6 0x86409380790126 0x121c21281191bca 0x18fc1a5800f02fe)) (q (w 0x3946ec86d3200e 0xf3437585a10236 0x1354377809f068e 0xa434880a700d6) (w 0x34066905f013a 0x24e37589350092 0x3c2a981e30c89 0x24c0a4819f0232)))) (q (q (q (w 0x417c34884d5013a 0x33403583cd001a 0x124377809f068e 0xbc11d86d080d7) (w 0x1684406409395f2 0x340358e01013e 0x3bcc2da8920813b 0x121c2a98119024e)) (q (w 0x85410d86d70c8a 0x24c04e806f0e92 0x3482f869100d6 0x33437585a10236) (w 0x124377809f068e 0x1bcc00680490162 0x1ac576804880d7 0x1d22006c59d001a))) (q (q (w 0xc0a024c3790e56 0x1aec481406b9312 0x1be49188f111ba 0x23e446b8cd911e9) (w 0x1cb4594409391da 0x1ae03584790aa6 0x1d2425380490376 0x1261bc833f06f2)) (q (w 0x1dcc6a8872d05fd 0x12602483790e92 0x1684024800d1051 0x26342a783388093) (w 0x1d243b98049013b 0x17fc49e404986f2 0x18a204fc7a111c2 0x19d435089351df2))))))) (q (q (q (q (q (q (w 0xf22024c5a10092 0x7040e18e9f151a 0x7a2058c6230a6e 0x51c05882250406) (w 0x188c0cd86a1155e 0xbc08280b0819b 0xeec68582370aaa 0x6ec2f783f721a6)) (q (w 0x129c311819b019a 0x3e1c3508049001a 0x3c5c1e440b18b42 0x69400580a105c6) (w 0x3429b85e72082 0x35cc01086a10092 0x2abc39940cd8b42 0x2c2aa80eb1aa6))) (q (q (w 0x168441383f70776 0x12406680b10e8a 0x3c32058c00d0dea 0x248486788e50806) (w 0x2c42ab89591f22 0x371a058c00d0b42 0x2f32066c8e10b8a 0x4448388471b36)) (q (w 0x16d42088e85024e 0x124c02884c30982 0x3341328cf514e2 0xabc185824d0126) (w 0x3e84484806f19c6 0x27c4f190651efa 0x14dc02480b11b22 0x12600685a112b2)))) (q (q (q (w 0x1ae04e872b00d5 0xefc49085af090e 0x168400689591f22 0x1a841bc87490ee6) (w 0x1ac20c824480df 0x1d241df83790e5a 0x6ba035c3790d42 0xe9c0c1877502ce)) (q (w 0x24e599800f0bde 0x15404980e9009d 0xf6c64990c100a2 0x218c79f84c900f2) (w 0x12a45e684dd10fa 0x18440358b53120a 0x15b42b486a107fe 0x1ae00685a111e6))) (q (q (w 0x24e2f683db0bd5 0x3c5475989d70432 0x23cc1bc86a100d6 0x4322035c00d0b42) (w 0x1ac490409d8c22 0x1d243b9804900de 0x16844ac83790d42 0x17f2035c933001a)) (q (w 0x275c10c85ed07b6 0x1ac2f88f151d66 0x12400685a112b2 0x1ae49a83790d42) (w 0x1adc59f867b192d 0x218c6b28bcb1712 0x2d4c48288b11192 0x18440cd809280df))))) (q (q (q (q (w 0x248443e893100de 0x24cc4ac86a111e6 0x1ac024800d0b42 0xa5444b4049926a) (w 0xf9c03c89950306 0x319c0f6868b07d2 0x24c44798905125e 0x257479683791266)) (q (w 0x89c566406b92b2 0x124006806a80df 0x1dca024c9350b42 0x1a841bc87490de2) (w 0x24e00688f280d7 0x27e1ed83ff104d 0x380c14081831f25 0x225c15c82531b8a))) (q (q (w 0x27c46f809d10c6 0xf6c35088b10e2a 0x7b403c90bb18ce 0x24c00685a112b2) (w 0x2414464804900d6 0x12649a89310b42 0x22cc44589a12161 0x60c205889680d7)) (q (w 0x26841f3868b132a 0x1e463384a9125e 0x16844ac88f303da 0x24cc024895d001a) (w 0x1262d089051262 0x27e4d090330d15 0x17c264896f078d 0x2244b587a70fe2)))) (q (q (q (w 0x24d2058ca4f0116 0x183c6b940498092 0x225c1a88b7e819b 0x2324458887d10c6) (w 0x22c4852887c81cb 0x1d2c76080e481d7 0x358a066c0cd01d6 0x1bb406640e58306)) (q (w 0x340248c7d05ba 0x182c6b940499266 0xde475d86f4819b 0x15547db80a081d7) (w 0x43401581111d3a 0x14dc5468147020a 0x41601085a1001a 0x21f44648f6d1089))) (q (q (w 0xe3c1718105126a 0x41600688f31162 0x4141bd8ebb0185 0x3402480cd01d6) (w 0x3aec5848b28819b 0x2c006837901d2 0x24dc7398eba81d7 0x22c443e892117e2)) (q (w 0x283c75980eb11e6 0x12400680cd0236 0x13142018c66819b 0x237c49b84a90ad6) (w 0x256447989051242 0xde475d85a1001a 0x1bc400680c30092 0x11ac6c440eb819a)))))) (q (q (q (q (q (w 0x35f424e86d30972 0x3a44eb83010422 0x408a074c69906f2 0x3a4061410598ce) (w 0x3ac08d8a0f1d66 0x3402480cd0de2 0x3361e7892e8187 0x342d080c31051)) (q (w 0x184099823281d3 0x28d4131826502ce 0x1dd2075c6e5096a 0x944127810d87ce) (w 0x1f7c07586e709ba 0x1e0c3ca878d0f56 0x1c8c328864f1556 0x23f418f82af0e0e))) (q (q (w 0x3c4c46088f510ea 0x260a075c8f111ee 0x421c4b781118642 0x3b9c6d18ddd1a4a) (w 0x24c438388c91242 0x319c49b892f07d2 0x1684061895911e6 0x24140068049211a)) (q (w 0x1c5477441458b42 0x52643f88b3049a 0x5c643d8e81115d 0x5f62e28e811161) (w 0x393c436837b1cd1 0x1e4254817d10de 0x319c1f383e903da 0x2294740887082fb)))) (q (q (q (w 0x12a40a485c502fa 0x36443a686f111e6 0x16844ac80c3028a 0x62a0a4c00d0092) (w 0x226c0f683510112 0x233449d88b51102 0x23cc2548e5f0292 0x256434c874d0de2)) (q (w 0x340a28d910092 0x5c20a4c0c30b42 0x2cac2e28963020e 0x22045f88948820f) (w 0x1cc0838925116a 0x256435280eb0952 0x16840a28d910092 0x3ae00681490186))) (q (q (w 0x12d451a81d317fd 0x432083c7b70dca 0x1b9c26e825b04b2 0x1944327878d020e) (w 0x23f41878aab1b32 0x3c4c46088f51152 0x41e59588f111ee 0x9646d185730fb5)) (q (w 0x22bc49587711dc6 0xb14427410d918e 0xdec664828f0106 0x1e445d8a7304b2) (w 0x421c08841718082 0x4820bec56b1abe 0x29140c5c11d014a 0x34944b7817d1556))))) (q (q (q (q (w 0x5c42b58ddd0b62 0x17143738041021a 0x4361f383e90952 0x233445a8dab1291) (w 0x1cc0f6810d124a 0x3ac0838b2b020a 0x36444ac853d0292 0x30c2d0800d028a)) (q (w 0x358c11f90d880e7 0x20fc429801b143e 0xc2c1a88cf51f5a 0x397c43b8893071e) (w 0x241c34c874d0de2 0x3447688ab1186 0x5146c880732046 0x34061806901d2))) (q (q (w 0x3892039c0490b42 0x1cc16e90a10c0e 0x12600680490d32 0x24dc49890671241) (w 0x1246b88f1f1e76 0x39f417f40738126 0x30e3a883730666 0x1ae45983e700d5)) (q (w 0x1c5474086f11ead 0xdcc734406b80d6 0x256403540e98ea2 0x3be44ae85a1001a) (w 0x1cc03c80e90186 0x2964522406b8092 0x1ac49840eb8ada 0x24c0f68c670952)))) (q (q (q (w 0x1ae00685a112b2 0x251445b87151ddd 0x1e406180e900d6 0x1cc0498ef903da) (w 0x1ae024800d0b42 0x34a44a0809f1141 0x24846c589410d16 0x7b463380790952)) (q (w 0x248c6c58940813f 0x2d7204fc09f0be6 0x16c405283e9023a 0x3e7c52281ed18ce) (w 0xdfc04f89251276 0x7b40c585b0813f 0x12a45558a451342 0x40f44a7893d0e0e))) (q (q (w 0x1ac04f8927128a 0x1241b9837f0126 0x1684039800d12b2 0x16d41848b8e80d7) (w 0x15b4090409f8e46 0x16bc2da8a4f0116 0x250449588a107d2 0x331c68f40e98952)) (q (w 0x1c1c04f8923112a 0xdfc0f68c6701d2 0x3e7c2d7409f8952 0x121c479809f124a) (w 0x348c36886d70c8e 0x1a643ad824100d2 0x1241b9806b1d76 0x1684039800d12b2)))))))) (q (q (q (q (q (q (w 0x3bd2035c5a1120a 0x1ac6c880c3213e 0x1242d0800d00e6 0x1ce3ab8d6e80d7) (w 0x34024806b05ba 0x163c1528b488093 0x37a462681831122 0x18fa035c8c10d3e)) (q (w 0xf6c6f482190e56 0x27e024869f18ce 0x2412061c5a11209 0x16844ac8d45013e) (w 0x30a04fc049001a 0x37a41ed80c398ce 0x16844ac809f043e 0x27e0498049001a))) (q (q (w 0x230447e8d991151 0x37a432383db020a 0x1dcc6a2821f1e5e 0x16844ac8641013e) (w 0xfda04fc049001a 0x1ac752821913ee 0x1c2c39186470c7e 0x230447e88a9061e)) (q (w 0x1a7c32085a1001a 0x2cb4591406b88d2 0x41e34f85a11762 0x1684006810500d5) (w 0x41c1ed84690c82 0x36ac4a9406b8092 0x24a446888fb1172 0x190404f846900d6)))) (q (q (q (w 0x342d089590092 0x95438c8e0280d7 0x22c664896b0b92 0x137426f83e90112) (w 0x3c4445988ab1116 0xf9c7278896813f 0x1c6c04f892f07d2 0x12431286411b22)) (q (w 0x14f439a800d0b42 0x232406185a1120a 0x12432088b0813f 0x365408e8a908187) (w 0x99467a8fef182e 0xfa4157830b194a 0x9e4491887b0156 0x325a082c1ed00f2))) (q (q (w 0x2a44432848b090a 0x9944238c171fde 0xc2c12690811796 0x9e449e866510fe) (w 0x2052083c1ed00f2 0x305c00784c9077e 0xe32086c4a9006a 0x15a45d68d57061a)) (q (w 0x25ac5488a6d0266 0x5145e5887c828b 0x2d4a0a2cd5f04f2 0x2a420a4c2971d6e) (w 0x233c1268bcb19ea 0x4340a481451106 0x6f4082810707d2 0x3432081ed00f2))))) (q (q (q (q (w 0x24141ed837b04f2 0x19042d08d910bd6 0x12404f86f1001a 0x1e240b38be4820b) (w 0x21645d589811fb6 0x20c62888391fde 0x422435d84a9023a 0x2eb2083c1ed00f2)) (q (w 0x332452e8a6702d2 0x434083896b1522 0xf6c03c81bd0292 0x319c0f683e9049a) (w 0x230c46588710952 0x1bc40618105118e 0x256404f827906f6 0x1684006806b1b22))) (q (q (w 0x257404980490c82 0x1ae024846900d6 0x24da04fc0b109bd 0x24c45889211b56) (w 0x2324024864100d6 0x2c63a890a280d7 0x22c5af8b3f1819 0x21d2061c4e31676)) (q (w 0x339c7da80791d8e 0x112c2a98a29050a 0x18fc32282a70c8e 0x3f840c1821910b6) (w 0x94c06183db1bd2 0x1684476869f1122 0x30e00686411152 0xf6c27180792175)))) (q (q (q (w 0x2aac64380c3189a 0x23e447e88a90e16 0x1a7c32088f111da 0x2c41bf85a112b2) (w 0x1240358f1f001a 0x33b46e58b3e8187 0x215c57485af0116 0x22ec80c888b1f8e)) (q (w 0x210a082c8af116e 0x22546178a4f1d8e 0x2fdc09041079256 0x2eac59f8bd10b6a) (w 0x221a0a2c4a9212e 0x22c42781451d8e 0x253c4508869149e 0x5160f680790952))) (q (q (w 0x41c0a2856b1e09 0x112c2a98fb5020a 0x17c431f86450c8e 0x17047f081830432) (w 0x7b41ed80791bd2 0x256434f864118ce 0x34058837f0b42 0x12a4024806b1e3e)) (q (w 0xf6c63341058186 0x256434f8105189a 0x30c024800d0b42 0x30e49a85a1120a) (w 0x172463390bd03d9 0xa8a082c4a90dce 0x2d243c682ef02d2 0x2284443829f212e)))))) (q (q (q (q (w 0x12a44d0809e820f 0x9740758c6707ce 0x33243cc8491020e 0x2654044808b01d2) (w 0x319c0f689a107ce 0x94c054810507fe 0x250445d88a10be6 0x2d7204fc4a9129e)) (q (w 0x293c2d883e90116 0x222c5228c6703da 0x62a075c4a91166 0x7b42d785b108fa) (w 0x15ac5558a4518ce 0x15ac075870b020f 0x3a204fc37f013e 0x319c0f685af0ad6))) (q (q (w 0x90403486d7090e 0x1a7c490809f0eb6 0x1ac058837f12b2 0x168400680c31b22) (w 0x241404980490c82 0xacc60240698b42 0x2184329871f0aea 0x4346178a4310f6)) (q (w 0x1e40de89d119ca 0x319c0f683db07ce 0x248c49588af124e 0x1a7c69180b10c82) (w 0x3f6c2b48b5e813f 0xf9c0f685c900fe 0x1fe254909718ce 0x56a074c80116bd)))) (q (q (w 0x15a46028fdb05e6 0x2eac03f86e701d2 0x21a412690970566 0x2744672810d110e) (w 0xf6c1f38079037a 0x2a41ff8c6703da 0x253c4a088bb0be6 0x12a434f8d2306fe)) (w 0x36440498069013e 0x1ac05880c30c82 0x12400685a112b2 0xff))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14757800630218742456355),(3,224854557343762),(6,17114554581),(10,213307940339721),(19,224855228514332),(25,27179728926),(31,1144050660432199899),(35,3357690259822614855699),(36,140203437850843),(37,116558635663509),(41,270246767524782099),(51,70125556755956282309288089),(52,1148554259455500470),(53,1148554259455500480),(55,1071961176059289643),(56,140200014848150),(57,140204444541121),(63,9408956493459459375191),(64,4685725226541284319257),(73,17114554452),(78,1071983718397690025),(79,2843664916457408813545083601899354700047376469),(83,1157557611359199409),(85,1008908583192756275),(88,140204713009345),(89,4464440851152175808532),(94,855784545655660693),(97,1148554259925303515),(102,126457259958377),(114,752136876059975733),(120,1270046982970499095),(130,302093943392101773393757921330),(131,309521886523392278300526813248),(135,77380144794892226937675928),(136,37781809897341970301567004),(141,1117025214377189577),(144,2877980324018797117464),(150,4611978783192714027033),(151,436897548071051289),(161,633893310309008307953239031960),(165,9408924972109151125670),(166,10625756950164750401559),(169,594275299009809601196945211448),(170,270246767524896803),(172,163834548215851),(176,869297544702107805),(188,98967523492005),(195,4132421988469535244318),(200,727940178934501604305144193032),(216,1080933733517140009),(219,31133492661713756173426718),(222,140200014798998),(234,163834346430501),(238,71335294173754012357468323),(246,66526292647958),(249,2398355983549021437997),(251,15704514663),(260,103915929796773),(263,8892389092256921264297),(276,2271870062575854517165920159498265),(313,1148550409084027046),(323,4464404833902042333206),(329,7121258459103539544200),(340,100065759666233),(347,136347026006057),(364,9445854489604955480217),(366,136904634491092),(374,2576175537922991572939750506995771),(393,418867204697006109),(404,22971952030670855738851356),(411,562999986905235482),(414,112163139592373),(418,918840439607877786),(435,4648930821984250937374),(449,38388007003771790749769793),(450,314470926191642827008131072065),(453,34156249946124945812029472),(455,102266796671027),(476,1144019870682701883),(481,2454411748102025082672288276660252),(487,109959283810407),(490,17046659179),(494,48384350691395),(509,549495785227051058),(518,2271887396154625095608252043083784),(531,8634112159975696490618),(540,71939756799802109189644370),(544,1486237360290619461),(558,29017651170518961557438492),(564,140204713058539),(575,1040442578087477443),(582,100063678767145),(588,810731503931039785),(603,218259165700130),(604,15906611389),(605,14499483147946537852953),(607,26901735806749787940102194),(621,3357703784917094735945),(631,3837314627233580130374),(633,1117010369560379481),(634,463924094040727625),(650,9150157052351189786665),(658,129206173647015),(659,4685941425714898853967),(666,1121528811856863385),(669,8892393620595224207441),(676,756674562896650293),(677,302084875673646369434570801170),(686,436899197137412125),(700,37480242601799905119141916),(701,9445651806178696888480),(706,140200350539949),(710,123709890928812),(712,139103322218668),(713,553975743273934884),(716,864790093025484892),(733,1085496717913628833),(735,596758434229893701691321483425),(736,15571148998),(743,14315105791298295660616),(756,4706090989896275897149655771136022),(757,117653650448454),(766,117661971972166),(769,131954818482281),(778,1121528813467279513),(788,8486466154185934880866),(794,562984042241630250),(800,140203504918715),(804,139654084771951),(816,1085498367852109997),(820,1139543211641413805),(821,138554573168874),(822,130857655681133),(827,8855491124150112944236),(836,138554573168797),(838,4649079464414407147550),(849,3136216737648679878681),(854,873797844385079445),(896,127006345199799),(910,302088805457413444466253422615),(916,9298240005718479995048),(919,76473450493249244509110465),(954,213859441066002),(955,103366643761215),(956,216058464321554),(957,2804193356520991555612),(958,218257487577106),(959,220456510832658),(960,222655534088210),(961,220457182003228),(962,27448164382),(965,3252489),(966,213310356422684),(967,38388006958741292705030174),(968,217708402933788),(969,26911293470),(970,222656205258780),(971,15503769771),(972,26105987102),(973,9445602264933326889115),(974,26575749150),(975,1144037462735388731),(977,77380144655277889508679840),(979,3219733),(980,3252501),(982,3186987),(984,3252503),(986,3350807),(987,3186971),(988,3219739),(996,3219749),(997,161083554103324),(1000,3252519),(1002,3219787),(1003,1346600480524247074),(1010,174277693636636),(1012,1085498367583641769),(1013,963886880704323638),(1014,463906499706937385),(1017,382838957366747161),(1019,3187015),(1021,3252551),(1023,3187019),(1025,10441334570166161858626),(1028,1035945576268103768),(1033,7121271967703062831240),(1034,1058466322244468931),(1035,4612194960923368546345),(1041,302093943392146809388286795817),(1042,4132570630350539702302),(1045,139646366236734),(1048,756688308402659385),(1054,954873082366861401),(1100,69521130654043427144663122),(1119,77379554359467530467483801),(1130,1080962877890748475),(1156,70730646913616595026649194),(1189,75263934269720270768119944),(1196,1117015867253227609),(1197,123159664599129),(1198,136355549855849),(1199,8634112159975964926074),(1202,864791195288543289),(1205,26307313694),(1206,351317057100562450),(1207,53332220158021),(1208,563017030878896181),(1209,69826370822199),(1210,869299194237984922),(1211,139104127639708),(1212,2804202360970796040210),(1213,210472778704296257388619669522),(1214,3136194219650543026201),(1216,216059135492124),(1217,351322555329789980),(1218,9371999958214516793416),(1219,1071985916682657962),(1220,139101912670395),(1221,1139541013624758459),(1223,2878034388657419862046),(1224,3800308533151081578537),(1225,3210012722792375926809),(1227,7527140881267734954138),(1229,8634112177563251892320),(1230,562982392772861988),(1231,1040449725718405270),(1233,463920795304517711),(1234,21945237534),(1235,1040449724912836774),(1236,837738256677953596),(1237,572024230469492798),(1238,139101912703165),(1239,4058752127208774099017),(1240,116561655562329),(1241,1148524020402397338),(1242,1153061708514517182),(1243,68725651284027),(1244,1080992568865448058),(1245,77380144655278989221634208),(1246,69827176570959),(1247,4686022482261116076111),(1248,139104396091548),(1249,69827176308815),(1250,4686022487208985485344),(1251,572024230066643006),(1252,1071984270166909129),(1253,1148521271623344282),(1254,1071984270166646953),(1255,12215287859),(1257,77380587593332631518388400),(1258,69827176489039),(1260,252231819259576340),(1261,508960090045980749),(1262,549489738181697562),(1263,508960090112991264),(1264,562984042241630234),(1266,2877980340513350795294),(1267,69827176177719),(1268,130857454854183),(1269,572024230267854903),(1270,549497985324171314),(1271,8523287544602980450359),(1272,8560118012049813168264),(1273,1153054011597586640),(1274,69825095802935),(1276,968391031162069145),(1277,75263934278727468076679304),(1278,68010047216050380687458440),(1279,26599061508380724706877460),(1280,26599061494869925824765972),(1281,9445818460808339390640),(1282,1008922878186299481),(1283,136904298930262),(1284,132506722296006),(1285,1121523865665151129),(1287,132506722295971),(1288,70126220762173494508462216),(1289,5608193037365137547314),(1290,563017029805154357),(1291,463919145969926217),(1292,3394597273064513642521),(1293,414379000178581529),(1294,1040435979809530006),(1295,544971292999589924),(1296,105565599539308),(1298,265743167897444377),(1299,544969643463712790),(1301,3247018815225137127449),(1302,3579019672856392204321),(1303,25692736168629817238134812),(1304,3837386691973973729321),(1306,213860850753570),(1307,77378373745326066475860128),(1308,15503769791),(1309,4169450606599229481008),(1310,292766415130648598),(1311,8634112172071532355688),(1312,16040059002),(1314,414379550068875284),(1316,414379550068875332),(1317,8892393620597372223599),(1318,4169459615997977174057),(1320,436899747295928345),(1321,279805884750127966435708051464),(1322,103912238432348),(1323,15571148991),(1325,65289927183393321821347976),(1326,4464526443738177118233),(1327,8302003213204337139848),(1328,508960090045882397),(1329,508960090381525065),(1330,4058752127208773836841),(1331,3136198723250170396697),(1332,436899747094601753),(1333,8523751531),(1334,544988887400325145),(1335,544968543952085028),(1336,544997683829112905),(1338,508965588745117766),(1339,74962256302719313584382120),(1340,68725651234869),(1342,255041945107354301976484962354),(1343,69827176570983),(1344,69826370871355),(1345,463920795304517705),(1346,8523726939),(1347,69826169856062),(1348,69827377856604),(1349,8523849838),(1350,65289890294415920855195784),(1351,270248416993779748),(1352,2877935286372853276690),(1354,130857723322531),(1355,9445881516150992011433),(1356,140754603065531),(1357,140754603090107),(1358,549493036716564530),(1359,292766415130648614),(1360,77380144857964064882098352),(1361,436899747228983364),(1362,1080966177231274111),(1363,3579064714901120999456),(1364,69827176095775),(1365,563017030140887069),(1366,544992185599729686),(1368,27506198676028004617256994),(1370,1040437629546848425),(1371,1040435979876753577),(1372,20468842526),(1373,855785096552431639),(1374,72846562326919315621159088),(1375,981901272838471763),(1376,9371999958215322099796),(1377,71636824728955058946343048),(1379,1058450378654703779),(1380,495453140528062499),(1381,15772238015),(1383,68726725288027),(1384,60755311598650549368701076),(1386,116560313409685),(1387,396364599655817241),(1388,129205368488123),(1389,69827377856572),(1390,9445818464106941358256),(1391,1008926177526521949),(1393,68727060914236),(1394,50033685356614),(1395,117661368910023),(1397,4611938249146934468633),(1399,563017029805056029),(1400,563017030140600349),(1401,802216580775241701820321046536),(1402,562980743303954461),(1403,1058450378654703789),(1404,132507057873052),(1405,963886874597425235),(1407,65289410679062857581273236),(1409,72846340934452039373889689),(1410,77378373745326615895974041),(1411,1135019818925662388),(1414,69827377872958),(1415,572025879401078837),(1416,8523309111),(1418,8707782043230314725532),(1419,119859250700411),(1420,7896161332234021961792),(1421,123159933067357),(1422,123155503849561),(1423,131957099831405),(1424,139650460000379),(1426,128657491206267),(1427,1080992565913108607),(1428,12617998490),(1432,8892402629444485013660),(1433,130857387475107),(1434,16040362147),(1435,4464440855001540362265),(1436,819747501359702073),(1439,4169401054355387564060),(1440,34155733437279335126106137),(1441,1071985916682657955),(1442,4611978784842518552624),(1443,9445818464107209818283),(1444,279255616248537126),(1445,105565600006271),(1446,119859250716795),(1447,105565599555647),(1448,1040449724912705686),(1449,864790095776915513),(1450,29017208394613598349262876),(1451,50033685356566),(1452,3911061066183835402270),(1453,463918595878494233),(1455,2292152473388800888027381011513367),(1457,1744480363300588662870824861237266),(1458,29924308632735136520658997),(1459,2039932),(1460,1139541013624791229),(1461,549493036112371765),(1462,18777576763039185889032050067512737820),(1463,123159665344601),(1464,6166129849513340479509106300059656),(1466,27505866598602031528951835),(1467,38386272807148185243189276),(1469,72543814282109653066383472),(1470,571989592027619350),(1471,4169256928722958065705),(1472,1008923978503880793),(1473,4685954937063872061481),(1474,2679109),(1475,292763116193030185),(1477,968378385838825625),(1478,4464621008333893500969),(1480,563003285641470025),(1481,549493036716417074),(1482,58829979541554),(1483,109962438058089),(1484,4575283480918569091100),(1485,130305014317181),(1486,3579082728200118640665),(1487,130857655943355),(1488,213860716535842),(1489,2072696),(1490,436899197338689561),(1491,1053968769125630079),(1492,1015928),(1493,544967994061987881),(1494,1769967986112372780),(1495,572019282264154167),(1496,1085496718383702214),(1497,9187518980837935972488),(1498,36876037896863427749724178),(1499,16108044415),(1500,1315105519970877477),(1501,2072660),(1502,31435318297265438351237145),(1503,69827176521807),(1504,968380035106267289),(1505,105561236906037),(1506,3136239257296285614109),(1507,382838407678042141),(1510,48384350789654),(1511,1008922877649961085),(1513,131957099847791),(1514,1080992568866046039),(1515,4686022487209253994575),(1516,9371810782839703584831),(1517,414379549934395411),(1518,549484239146999858),(1519,36875632095519254342295602),(1520,968384434159239314),(1521,1144031967324389459),(1523,1121514517668749465),(1524,216059739791394),(1526,1085498367583903945),(1527,1153027620096925880),(1528,563003285439995957),(1529,49516217559421186162194377146967957523),(1530,6612318097158036910111605876342806),(1531,499947942988890191),(1532,1008922873152626741),(1534,47854175459892269712993571265577189400),(1536,48384350314515),(1537,22972025781609006702493714),(1538,1541626556098776884667132072394770),(1539,38388007008280888606105630),(1540,4132561623149539852316),(1541,963880281621602393),(1543,21104029974472962734739579431907721240),(1544,2039892),(1545,1144046262452437174),(1546,77380144848956864553558189),(1547,48384350265363),(1548,1745016),(1549,2804103279580172009500),(1550,1148521271623344298),(1551,29017651170518961221894172),(1552,445889352217042980),(1553,3246910714537811582984),(1554,563003285842649141),(1555,981853444753547317),(1556,123159329726664),(1557,314474553411792000718513594396),(1560,1765480878152605755),(1561,562984042241605677),(1562,72846488508408477005111418),(1563,130857723322411),(1564,544964694721716244),(1565,4501298322049729994778),(1566,3579087231799477501982),(1567,810716660591460417),(1569,130857454583910),(1570,104465954168995),(1571,445904747460444227),(1572,1080992568865448047),(1573,5571313057815496654856),(1574,130857387475127),(1575,15704998011),(1576,53332220157984),(1577,2576168106353193499544649937944600),(1578,6693497258614528769236812077482010),(1579,441402796966109239),(1580,9445872499603271016617),(1581,116556353511513),(1582,1040449724778561682),(1583,92367097372725),(1585,17047617770),(1586,12027736557651680100423),(1587,48384350789702),(1588,67707815756651370103619720),(1589,126452360945775),(1590,131956831412335),(1591,4612194985665399988265),(1592,48384350658627),(1593,3136216737648679919641),(1594,414381199403425860),(1595,4169459613798484254789),(1597,88517196349520),(1598,136903896236219),(1599,495453140527947811),(1600,968380584794800279),(1601,563017027657506853),(1602,563017031214440493),(1603,68727060521005),(1605,68725986779165),(1606,1747465382480584763),(1609,391859901389250585),(1610,563017029805056045),(1611,4464621033074113126441),(1612,688331235058777045461239054360),(1613,127006345191574),(1614,1040449724174753945),(1615,1139534415615500477),(1616,76171182144862937153110210),(1618,554661217752677431302473646130),(1619,83419239239165634297397269),(1620,572025879736836155),(1621,1080956278068961333),(1622,75263934175139728844816520),(1623,77379554359468630784540825),(1624,77380144857966262831554733),(1625,549489738181681178),(1626,413832209576593665196921019771514287104008),(1627,72846082657525256110481568),(1628,128651384275023),(1629,104466155413658),(1630,1085496718383702182),(1631,436896997308817433),(1632,77380440019376194557911200),(1634,72846340934460285912662152),(1636,3800421131386693599250),(1637,75264524574546076341141640),(1638,138554371817629),(1639,982955524685294185523242745897),(1640,436896998315450393),(1641,463924093772275785),(1642,7896161328935487078458),(1643,963870387896254526),(1645,4685981960860727042096),(1646,572025878327337013),(1647,1085496718316462281),(1648,4685765759488022167590),(1651,68726724976693),(1653,2292184663456931934276724996972607),(1654,396364601669165085),(1655,396364601669328973),(1656,544986138285875220),(1657,414381199403425812),(1658,4464494904794943995929),(1659,8523309087),(1660,869299194237984938),(1661,1139516821349032106),(1663,4612068856835065946137),(1664,653658939767295677173799763988),(1665,396364601467789343),(1666,563017030879060045),(1667,563017031214342189),(1668,1751970081485447198),(1670,7084369478402897322069),(1671,69826572542014),(1672,396364601467985993),(1674,129205368479898),(1675,563000537063628853),(1676,3578961118364319547421),(1677,562999987106652180),(1678,68725584339004),(1679,563008784206282802),(1680,549493036313665555),(1681,1148550412104114359),(1683,864790092891242588),(1685,968380035307593881),(1686,69827175915551),(1687,218259971137554),(1688,463918596079894601),(1689,8523571262),(1690,314474552046647362073450242092),(1691,1153061708312830135),(1692,101554454870124306534899788),(1693,3579051192005664382998),(1694,9445818439364976795808),(1695,15839617191),(1696,563017029738045469),(1697,1148557009375576254),(1698,1153061708111863998),(1699,129758144553147),(1700,1121528812863496361),(1701,1040437629345521833),(1702,130306356609221),(1703,69826370871327),(1704,15571148971),(1707,34155032438498081972142108),(1711,436897548071346205),(1712,508960090113089613),(1713,292768064330965030),(1715,4132561623149070090268),(1716,1787975785739903027),(1717,72846082657525255842046112),(1718,140754603065537),(1719,140754603008193),(1720,140204712976577),(1722,16175128745),(1724,1747465382480543803),(1725,54168616996348928938222796650121330754),(1726,112162871140533),(1727,4501501009324950741034),(1728,12349530262),(1729,77380144857966264442167465),(1730,15571148977),(1731,4685981949864469717065),(1734,544992185599803465),(1735,572025879401341013),(1736,8486488679886760657016),(1737,490928097672495149),(1739,4685864843627626643481),(1740,68726725025851),(1742,4612082381929344245833),(1743,4612235493319813472288),(1744,563017029335293981),(1745,563017029335392285),(1746,4686022482261116076063),(1747,29017651170518961221894165),(1748,4612235493320216215581),(1749,563003285440045115),(1750,126457461932231),(1751,53332153114646),(1753,490945691603542048),(1754,116561924382917),(1755,1148524020133863590),(1756,574469468045031985667647225992),(1757,116561924366499),(1758,1153061708312879291),(1760,855785096552456355),(1761,1071986469458370723),(1762,105565599031351),(1764,544988887333396502),(1765,3837197517698202148902),(1766,1071984270166769847),(1767,69827377504311),(1768,132506990764219),(1769,445906946550833172),(1770,968374537346662553),(1771,1148520721666203814),(1773,563003285842886736),(1775,571989592027619366),(1776,105011884277870),(1777,9298122900026426138646),(1779,117658147291287),(1780,1148547113099509926),(1781,69825901322319),(1782,131957099831356),(1783,8523358267),(1784,1008898684031033397),(1785,8043735247986031951969),(1786,72845197051658138817970329),(1787,70125113998057619821199513),(1788,104466222637233),(1789,70125667485961969869537416),(1790,77380439803184168842821785),(1791,140754603040958),(1792,140754603040951),(1793,549493036448129074),(1794,9298023808193998979221),(1795,130857655845051),(1796,554662427010565463056349143190),(1797,102816686727337),(1799,129758144200891),(1802,9298122900026426335321),(1803,436899197473169488),(1804,102262970744892),(1805,2039860),(1806,9187564039926101622980),(1807,8670956120623252308167),(1809,314470623812604960813328515102),(1811,53332153114694),(1812,130857454854327),(1813,106115624263849),(1814,9445881514501926084833),(1815,968380583385440407),(1816,549493036112371767),(1817,58337681405931763935813792),(1818,77380144655277889710039200),(1819,968384984049549507),(1820,77380144848943669944123561),(1821,72846562344937564031951017),(1822,4543794602070552273357611644141704),(1823,8634112153374935605300),(1824,8892402629997261095103),(1825,100066833408057),(1826,572025879401291861),(1827,77077544364573049471942818),(1828,119860459299015),(1829,3800470672084522426409),(1832,15839617226),(1833,139654889947259),(1834,69826370871351),(1835,31133049908331339105681431),(1837,127558852534438),(1838,1139541563380416668),(1839,140754603065527),(1840,4612231016109069262903),(1842,31132533394994226776055830),(1843,76775645018617812804952186),(1844,1153061705091571862),(1845,292766964684890131),(1846,968378385771602073),(1847,4611978783193049743380),(1850,8670956115124821655739),(1851,983092),(1852,32946032777861764011687964),(1853,126455112474729),(1855,869297544769233062),(1856,481939041701814325),(1857,112163139592379),(1859,140754603008190),(1860,631418940022373722775865499701),(1861,119859250684011),(1862,1139539911093215405),(1863,129208120066218),(1864,8523849790),(1865,7932915187347213328423),(1866,1040432681274646678),(1867,544983389372465174),(1869,56826302738952798155849876),(1872,1040432131384615062),(1873,1040435979809628329),(1875,1153054011597390015),(1876,1085494516742807721),(1877,869298094726373530),(1878,1071983719337189542),(1879,8523702375),(1880,8781690628808310538386),(1882,83571004612693),(1886,7932969250889076621465),(1887,14351828114618972332050),(1888,140754603008183),(1889,140203236450487),(1890,5030517960476306921193488325591202),(1892,6936804533563641110676),(1893,544988887333396550),(1894,941365035351441603),(1895,8560212598639050645640),(1897,9445602261634725052576),(1898,1135019818724311220),(1899,109959283875945),(1901,4021741530625152892956),(1902,32946217245302501107204124),(1903,959373384130699413),(1905,8265006104877059448891),(1906,140754603008187),(1907,123159530414173),(1908,1053968764829843506),(1909,9372081028507650277503),(1910,7084387493899240202298),(1912,17047216253),(1913,136354475982937),(1915,139653681225851),(1916,15705358435),(1917,17046650942),(1918,139653681225790),(1919,9445818439365111021728),(1920,128658296529007),(1921,76473450493255290950525104),(1923,16912474235),(1924,138554169614459),(1925,12818833530),(1927,8855301948775836131449),(1932,70730646913609996614639668),(1933,102262970875957),(1936,562982392571445274),(1937,1144037463138140328),(1938,9371810749850529398843),(1939,72846562344933714600403120),(1940,139654890078331),(1941,17047216250),(1943,15839617215),(1944,138550948388987),(1945,1053968769528283263),(1947,105565600006207),(1948,864759856120037429),(1949,138554573144173),(1951,105564391481393),(1952,72846082585455016682102953),(1953,98964435640381),(1954,105565196886077),(1955,864790092891242604),(1956,128107333345477),(1958,128107333427397),(1960,123153423212629),(1962,1080992561818976316),(1964,1148550411970019521),(1965,986394983572717723),(1966,8634085149369223168093),(1967,138544975421525),(1968,15704514683),(1969,15704514622),(1971,74962256325247207124304038),(1978,100067638714425),(1979,106663500767381),(1980,9371765743541136859193),(1981,8265096208206829166646),(1983,72543445194081598597414971),(1984,954873080286224471),(1985,9187559541276222685352),(1988,1135039063197171772),(1989,9298240005711432990812),(1990,544986138285875268),(1993,1071985367463542883),(1994,873787398487720084),(1995,58639580751877653411315860),(1996,138551350755387),(1997,105565599539292),(1999,9298212978621948969053),(2001,7896044216645155479575),(2002,4464494904795346673689),(2003,127006881923183),(2004,76775644937549720843518036),(2007,1067459227311104173),(2012,1062954528037773476),(2013,1062978718233223341),(2014,14832672962),(2015,8744815148463807750298),(2016,140203907358903),(2017,1482836),(2018,918840439406518426),(2020,128658296529018),(2021,1117015867118518361),(2022,7121289988698977624212),(2024,495453140528324675),(2025,8892393620048757522625),(2026,873798943896707223),(2027,1747465381138309164),(2028,130857387475113),(2030,1144053408606929064),(2031,7822257256847622438975),(2034,9445872506202152771771),(2035,105561505374267),(2037,12483289153),(2038,7084306391171655893096),(2040,102266796236910),(2041,8855473085561676226682),(2042,1080966177365155952),(2043,139650460467310),(2044,819738703185780789),(2045,139654017269942),(2046,130857387475115),(2047,129758144553158),(2048,4612235505966277894173),(2049,633893007081312119729128022171),(2050,9298167937128117018710),(2052,69520614145174177898446902),(2053,126452361019505),(2054,11476992165),(2055,1765473183786131486),(2056,46857761528237273159254593129721061394),(2057,129203757678755),(2058,4686022487208985493535),(2059,7084387492799594840156),(2060,9298167936026860560442),(2061,106663500800151),(2062,139654084739197),(2063,8855274923878597517424),(2064,1144016568322850876),(2066,9298240000213002199125),(2067,8486466160783004581977),(2069,2072628),(2071,140204444623035),(2074,105565331120191),(2075,102816619462819),(2076,105565196853305),(2077,6715371508047794724962),(2079,8486367065098930667583),(2081,554661217383715512833328955446),(2082,100064081952833),(2084,9371999958215457046632),(2085,563017029805154333),(2086,8523726955),(2088,15705358463),(2089,17047568614),(2090,436897547735801887),(2091,1008922873153142844),(2092,105565331120250),(2093,77380144844449415628816571),(2094,960675323987469012891528134688),(2096,572011034249224245),(2097,3136320327037581959197),(2100,8855391985029557723223),(2101,129208187412649),(2102,139653682085999),(2104,12482699315),(2105,628944270603391340354541903945),(2106,107214598766743),(2107,15704514673),(2108,139654083764327),(2109,17046675579),(2110,1144046258022211637),(2113,9445854494552153727129),(2115,436899747295928351),(2117,1744948),(2118,140204713058491),(2119,1148554809949610209),(2120,1153058407294771353),(2121,1008908583193346175),(2122,3394597273064513642525),(2123,3579064713801609158685),(2126,140204444623031),(2127,17114734785),(2128,140204444623038),(2129,140754603040961),(2131,7896062248093343768728),(2132,1121528814205935817),(2134,9445854480807251869865),(2135,9445854480807251943593),(2137,819703516532195353),(2138,819738700971434066),(2139,1044936279962452104),(2140,139654889168955),(2143,1153027620096901280),(2145,1058448727709048954),(2146,17114685627),(2147,9371954912322101682229),(2149,986400481131012268),(2154,1747420847360221218),(2155,72544109475053028991615112),(2157,2804229396314603225116),(2159,918840439607877802),(2160,132506923262135),(2161,7084360442064772276309),(2162,8560118013149794607240)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfa408e80a51521 0x7b42d888b3182e 0x41c3858a4518ce 0x256404f807f0ad6) (w 0x340618d9106fe 0x9e404986410b42 0x2414035804900d2 0x183470f40698b42)) (q (w 0x86c52b8de90c8a 0xb7434f85a1043e 0x183c835406b801a 0x35143a5893680ff) (w 0x1a4035800d05ba 0x205c430409f8092 0xb7403f8dab112a 0x40944db40a9801a))) (q (q (w 0x24c45888c90152 0x42846a287570e96 0x190403482dd00d6 0x24e04f800d0092) (w 0x1a7c0d286f90bcd 0x3416e806b1a8a 0x3602480690126 0x126270827d0bb9)) (q (w 0x225c034c2a51191 0x24e7a888f280d7 0x24cc04fced71269 0x30e15b88628153) (w 0x22426f40e99266 0x92c70140eb8eea 0x1abc6778d56821b 0x38c17c41458d62)))) (q (q (q (w 0x3ae075878c8293 0x35e20adc9cf0dcd 0x24120b8cc871fae 0x62e479817d89e2) (w 0x380c2e385c901d5 0x320cfc4a909e2 0x27a4140400d8b3a 0x6ae38d8f8a834f)) (q (w 0x35a437183e70091 0x13c42548791033e 0x194c68240499b46 0x216415e8838833f) (w 0x193c32887908377 0x17cc0cf8048837f 0x13c44604049990a 0x3449c41c19186))) (q (q (w 0x2aa436e8d028387 0x24cc83b81c2839f 0x766676826483a7 0xba0edc5611435) (w 0x25475841e98416 0xec07f897883d7 0x80e56f89368403 0x81e1fe800b0141)) (q (w 0x72e0b981950395 0x82e19e8ec9005d 0x10d4219813b08da 0x8ce16d801b15fe) (w 0x8f40e6821f0735 0x2b7c2ac891c846f 0x23cc6d789208477 0x14b42988079120a))))) (q (q (q (q (w 0x2b7c70c42458a46 0x24545ab890484b7 0xcb412d893684fb 0x66c11e81cc84b7) (w 0xcf4719802e8543 0x6c30882a08547 0xcf411b42a185b6 0x439211bcf770796)) (q (w 0x10cc1f780a1047a 0x2e44f88f77046e 0x91416d801b00ca 0x81c04a8be08143) (w 0x37dc0e681730332 0xa8416d801b047a 0x28605082450466 0x73625584a91201))) (q (q (w 0xc2412d42078992 0x73411d84c68467 0x23b45ab88ee846f 0x8ee4ac8921046e) (w 0x23cc49a8e971209 0x3401f425b87b6 0x5044ac827c807f 0xb6c00d8a8d04fb)) (q (w 0x186401f824500f2 0xade37982a10142 0x1e416d827d15fd 0x28430c803f048a) (w 0x8ea13ec6f30542 0x28430c803f00f2 0x9f402886f30542 0x1e412d842e8477)))) (q (q (q (w 0x91405086f30c32 0xdbc151425b8036 0x13c410342e58936 0xefc4798935120a) (w 0x1bc411d82e504b6 0x9f4028806d0172 0xfc16d82b70de6 0x81e15080a10c32)) (q (w 0x3ddc11dc1731025 0x2bfc03682a30796 0x96e12282db0036 0x3a13ec293005d) (w 0x82c1e582b78476 0x6c12d80b90276 0x96e103809505b6 0xb6c03680b90545))) (q (q (w 0x2bfc09d820a8547 0x3b3412282db0546 0x96c15b83ef085e 0x25412282db0036) (w 0x119c228425b840e 0x2bfa151cf4d077a 0xb9616d806d0276 0xcf401781771f71)) (q (w 0xfbc151842f0796 0x28430c803f0036 0xb9410386f30542 0x6c33582b7048a) (w 0x81c04a861705b6 0x38da050c25b0142 0xbc00783cb088e 0x87c0e2829302e6)))))) (q (q (q (q (q (w 0xb9416d801b047a 0x2841038095048a 0x169a050c6f104b6 0xfbc0bbc5a3001a) (w 0x27f42748176840f 0x8ec5f0801b0142 0x34c03289fd02ee 0x8ee050801b05b6)) (q (w 0x24842548f5f098d 0x14c427588f3120a 0x91611d852d0a46 0x96e4588b111271) (w 0x16c44904293912e 0x24742ac85b08547 0x3b9c2d842b791fa 0x2b4409389371242))) (q (q (w 0x28416d824500a2 0x8ec296853109d6 0x86429240a18de2 0x91679288bc8477) (w 0x195c172c5cd0dcd 0x172c32b42ef849e 0xf7c1f1896c85e7 0x21427c8b5685fb)) (q (w 0xc2e1ac88968607 0xc3665d8e050601 0x177a19cc1991b6d 0xcfe0c483e30cfe) (w 0x23021a3cd851405 0x2afa1a4c8d30ac2 0x1584479434b839a 0xd5e24f89f2869b)))) (q (q (q (w 0xe565ec83b91dd9 0x7361a581cd11d9 0x28221a5cbe3001a 0x2b5c6cb43a7876e) (w 0xf267bd88a08773 0x24e41e8c00d1229 0x1c2401c8cb287a7 0x2f6c177877487c7)) (q (w 0xcda177c4c508c6 0xec01c86e70c56 0xf0432b82ef00be 0x12ac26284630e12) (w 0xfa600183c687cf 0x97c17782f30dcd 0x20841f383e900be 0x1e0c01387ab0fea))) (q (q (w 0x7f407f84630f1a 0x12ac68e8721098a 0x1a5c5f642ef8e12 0xfcc30685c085e7) (w 0xfa627385c087cf 0xfde04a8a0f001d 0xff647f856b12ad 0xb5c04a89f1001d)) (q (w 0x172437340958036 0x172c37344038efa 0x77c72e440b8966 0x184c66244118052) (w 0x185c55e44138a5e 0x185c21a44178492 0xec422144198942 0x106e258854b09ba))))) (q (q (q (q (w 0x4942ef8c7f1cad 0x176c37182850502 0xa060c482a70bf6 0x268c4118ccf0f39) (w 0x6245a4835d04a6 0x1c4c4f6435d854e 0x107e4b784c4883b 0x108e2b9864f1511)) (q (w 0x1096328832515b5 0x2412214c7572145 0xd2c3734431a16a 0x111e54288a28867) (w 0x16c2227c4ab1a61 0xb6c4dd445189ee 0x181c3078caa88db 0x130e31585408913))) (q (q (w 0x6c04b8e0914b5 0x2fa41d484c8899b 0xfbc04a44cf8ef2 0x14c400d8418812b) (w 0x13461628b8a8833 0x134e45582531125 0x35ba26ac3f30139 0x1c2469345258eba)) (q (w 0x23ec2b0891a8a6f 0x6743058cbc8a73 0x1b4c233863c8a9b 0x71a233c68f0cbe) (w 0x7120e3c60b0492 0xe6a2c3c39b018e 0x3a3a2c7c2d31596 0x6e42f7459d8436)))) (q (q (q (w 0x8f42c741b98bca 0x1bc4344820b08d6 0x7ac027458f85a6 0x34077817718ba) (w 0x3a3c0f2839d0eda 0x1a7411e819b00fe 0x11ac7e682d30b3a 0xb4c37886890416)) (q (w 0x6e2027c58f0282 0xb4c13b804f0d3a 0x3c0cb8162809f 0x18e40328275077a) (w 0x1bcc0508d4d0c6e 0x158448a41b9809e 0x6e60dc8fd88b1f 0x167649b8d1b1229))) (q (q (w 0x191410d823d0b0d 0x6e41dd804f0336 0x13c13a869d05a6 0x65c0b990128337) (w 0x13c032819b001e 0x19658b8936809f 0x213447d850911cd 0x13cc1f9819b907a)) (q (w 0x6e434e8fd88373 0x32822c3c6f10cd6 0x2c378866b0d3a 0x168423a8ac28b43) (w 0x6e40cd8587003a 0x18242e0458789d6 0x2c9c7aa89568b43 0x351c7c445a39ffe))))))) (q (q (q (q (q (q (w 0xc243788e530b46 0x304c34e863e8b47 0x1342d187971652 0x13a404c85a10b0e) (w 0x66c27984eb0372 0x214454288408133 0x23dc82688fe8337 0x1a7449a819b0a16)) (q (w 0x26404d8c4d0cea 0x13ac274859b0b3e 0x2667e584f30372 0x26e425850b11f1) (w 0x243442684fd11cd 0xfd42e0419b9816 0x68459a85e68373 0x13f62e38b928343))) (q (q (w 0x161e44a8b11115d 0xc320f3c1e70609 0x92c4be430d95aa 0x38423d88028b47) (w 0x2a122d3d0870b5e 0x156448f45d58cfa 0x17fe1ba8d148bf3 0x18fc322846b0899)) (q (w 0x18de3298b748c57 0x16ba31cc7630e65 0x170a31dc5b11682 0x190e0a086418a62) (w 0x38d2331c2411da5 0xe6a1a0c5910682 0xe4c36746659bf2 0xdcc1d143938da6)))) (q (q (q (w 0x1dac1d246718482 0xfcc2e0467b8282 0x88410986d08d0b 0x22d438b89168d13) (w 0x934219468b9d16 0x23ca35bc87d1162 0x1af648a86bb8956 0x241421884b11229)) (q (w 0x3be434586e68863 0x1b167ef88fe8d17 0x1b1e42f84ab10b5 0x3a3a364c2411e05) (w 0x1b2e10d8c4d15ce 0x23fa0cbc197134d 0x1c4c48e45f98bf2 0x1be658b90168daf))) (q (q (w 0x211238ac65519b5 0x1c4c48a4719973a 0x13602680ec8e5b 0x87460e83070676) (w 0x1d1e1bb87491cd2 0x245a3a5c7131261 0x2522396c74b0e5a 0x222236bcb250dae)) (q (w 0x24c23b8c8810e1a 0xf56396800d07aa 0x33a396c3f50bc9 0x2a044584147828e) (w 0x1e8649c88c90c92 0x1f6e0e98d7505b9 0x1f6a3bdc56f0ef5 0xbbc11b47f18dd6))))) (q (q (q (q (w 0x24644a789270ab6 0xdb41cf423791f2 0xa3411087489003 0x25c6c0480386e2) (w 0x3ec0818450901b 0x333c5fb879c901f 0x392c04586e10dc6 0x204e15382811cca)) (q (w 0xfb2083c4f7020d 0x4d423e87bf0fee 0x2a8c22885af18e2 0xa323fbc4f718ce) (w 0xccc5f748178426 0x207628184c69033 0x13c44df48238dca 0x13c426e48278952))) (q (q (w 0x2c8445d48298952 0x15ac5ce482da172 0x20e61fe892c905f 0x20f66cc8ee31181) (w 0x4062420c34f073d 0x2c5c390483d907a 0x213e3aa8dfe909b 0x21441d485186f2)) (q (w 0x226480484df142e 0x21560288d1a90a7 0x21664808e451221 0xd7242dc08b03d9) (w 0x1d74700435d8e2e 0x136e25584da90bf 0x22ca432c559210d 0x211c4658e891f4a)))) (q (q (q (w 0x211e43f893f11ea 0x3b2437c3491189 0x2c07640098012 0x2e005807481db) (w 0x3a01ac035001d 0x97470d400f80c6 0x1d6282812e80c7 0x277a053c217014d)) (q (w 0x17ec5c1412f8a1a 0x136e28384da8a0b 0x1452055c0ab1949 0x1cd477548718dee) (w 0x214e26c885290eb 0x399a442c6e3199d 0x3c2482b48878e6a 0x1d1e00687469113))) (q (q (w 0x2a0a41ec71b1079 0x13c4082489989f6 0x22963828c2a820b 0x100620084050989) (w 0x3802202c75d0c85 0x15413348b38e9e 0x148c26648b584a2 0xbbc68d44cd859a)) (q (w 0x233e69685b085df 0x235e2738fa70e71 0x200a46ec2210519 0x1cf2165c7550596) (w 0x342439d480386b6 0x368c211878d1a6a 0x3e342318a888847 0x16426348e18ae6)))))) (q (q (q (q (q (w 0xe82473c57500b3 0x2704474c13f0446 0x128430b84170db2 0xc422146d98492) (w 0x15142a083e301c2 0x22c2018c4ab0e12 0x13c445548ef8e22 0x245e33e8e549203)) (q (w 0x76636f805d03b1 0x248e0a082c90745 0x175e37185d70509 0x24a64c886e314c9) (w 0x1dac1a3493f8bee 0xb2440649458942 0x5043b5846c9293 0x258e10c8cbc92c3))) (q (q (w 0xa324b3cd2d0271 0xc62a49699cb6 0x25be258841b1802 0x25e63ad86951b79) (w 0xe7409f8247005d 0x25f63b5833d073e 0x218c15882bd1ced 0xaac73b497f908a)) (q (w 0x263643188c90572 0x24ba4c8c36f09a1 0xb740e689051a62 0x23cc29a88df17ce) (w 0x24d414d88970dd6 0x3cec431887d0566 0x38a24cac97f131a 0x265430389998d2e)))) (q (q (q (w 0xa6c1598897126a 0xa6e4318f3b10fa 0x14c46b5406380c6 0x26860a08a3f132b) (w 0x18c49a84f11f85 0x1bcc14d49a78536 0x22242ab89a09377 0x2a1a4d0cf3b0e4a)) (q (w 0x24bc8368e7905da 0x33b47c684631262 0x23cc41389a10e3e 0x25fc79489391376) (w 0xa6c12e898d06fe 0x18c49a8e7b1df2 0xbb649b8905134e 0x1d6c331814102ed))) (q (q (w 0x263414b8f3b05da 0x18c49a82a7112e 0x25fc4c8897f10c6 0x24d41538897131a) (w 0xa6e14d886300c6 0xa9c44b83711de1 0x24dc4318063126a 0x225c14d8701131a)) (q (w 0x218c0318935054e 0x156c4904063852e 0x24c432889828537 0x1f7465a886285db) (w 0x6fc4c08d4b0fa2 0x232449788b10ca2 0x2ab420484071262 0x4942da889709c6))))) (q (q (q (q (w 0x33dc696880306c6 0x1cf458f86a505da 0x24c2203c70509f6 0x1ce42b884070d0e) (w 0x101a204c4650e0a 0x2aac5c8840917ae 0x101e27d89210e0a 0xfda204c0971d29)) (q (w 0x158417743f787ea 0x102616684088fbb 0x3202172c25505c9 0x1b424bfc3f5141e) (w 0x1dac34b898d8482 0x24e46848a8a9343 0x156c0948915001a 0x4a649885af0b6a))) (q (q (w 0x11f44e18ecb07a5 0x1e344058129092e 0x2c7c3528aab004e 0x24c432786510e0e) (w 0x31f43ed8f228253 0x347a24bc00d0dda 0x21f454d88b1049a 0x1af449789310dda)) (q (w 0x2c7c3a986eb05ba 0x202e81a8d628b6b 0x16d449c906d1515 0x1d943b390c68b6b) (w 0x21f430387030ea6 0x24524d3cb1f0dda 0x2c7c352849705de 0x13ac29988f31dce)))) (q (q (q (w 0x16d405186eb134e 0x16d430389a0934f 0x1af22dacb1f0c8e 0x2e7443e4497892e) (w 0x1bb424b8ee70d7b 0x125e2da892111e6 0x125c42282df134d 0x16d63a98ec0892f)) (q (w 0x245227ac4f5125d 0x1fc448a49bb9352 0x343cf49d1984a 0x26ec4e8825d0b56) (w 0x2c7a4ddc31505d6 0x290449c49d18fd2 0x274434a8ef713af 0x1a5c6e649d1963e))) (q (q (w 0x2c7c30483f313bf 0x16862d08b1e93c7 0x138a4fbca0f1fa9 0x5da4fec07909fe) (w 0x21144fe89352152 0x16841ed83f113ee 0x241458f86090c8e 0x378414a45a193c6)) (q (w 0x1a542f189391dee 0x178e2d08b1f0cea 0x3bdc39e834f1935 0x178c36787591272) (w 0x12842d086090c8e 0x12a441745e3963e 0x1bb443e86eb11e6 0x20be4f189051242)))))))) (q (q (q (q (q (q (q (w 0x13e441781291269 0x241442285e31242 0x30e2094c8df13c6 0x1e9c3bc887d00c2) (w 0x12cc14787af058a 0xd3c0218125011a 0x20a455584e309ba 0x3449c8ef70e7a)) (q (w 0x24d427b8ecb122a 0x10e49080a304f2 0x10c1688a57051d 0x27444318b1f0c12) (w 0x10e2d089e3120a 0x182432386971c81 0x10c64d8b1f0942 0x237c2d083db0252))) (q (q (w 0x4a67f588c88087 0x237c304804313bd 0x19d45454043963e 0x2c7c34a89390967) (w 0x125e375849689f3 0x17b22d0c4f91899 0x3bf22f1c60b033a 0xbb22f6c34f06f6)) (q (w 0x308c22f89c301f2 0x4c059840f016a 0x211449a88630a26 0xa5c2f886070c16) (w 0xa3403c897f012e 0x10c58f81a5052a 0x1c142f685a107b6 0x3b0c49c40b39d22)))) (q (q (q (w 0x1e45ab40b38166 0x211443e82c5051e 0x24842ad8a6d142a 0x348c4da88c90eb2) (w 0x10c58f893509f6 0x1b5c059890509f2 0x16d438d800d122a 0x31f205ac37b163e)) (q (w 0x38a207cc9150dd6 0x168658f860709f2 0x12c42b389bf05d9 0x6b457945b588ca) (w 0x2bd407e8d39071a 0xbb43f788071b46 0xc7c58f86a50f32 0x6b650a84650c0a))) (q (q (w 0x1b947378b871b4d 0x16d40d688271a22 0x16ac27d8a1508ca 0x3f0a0d6c803080e) (w 0x368c7e145b5904e 0x200c23285b505da 0x1ebe32789308bdb 0x1ebc2f6904b05d9)) (q (w 0x6b443e85b51006 0x218c03185a1126a 0x3bdc02188c913a2 0x241438d80b51272) (w 0x12a447341ad8166 0x17b627d86f311e6 0x20be3b581410cc5 0x24e40318905080e))))) (q (q (q (q (w 0x2cc3f4871b016a 0xb0458f804309f2 0x17b44224407835a 0x1ebc2da82ed080e) (w 0x2d449c89051dee 0x2802203c0430166 0xc9c02b872501fa 0xf844e1840e80af)) (q (w 0x1ebc009805705da 0x1f9a02bc60509f6 0x326428a83650f62 0xd9637b83e10e7a) (w 0x1c9418989e50e79 0x15c1b282ed064e 0x9e43d7840710fa 0x241405a89391dee))) (q (q (w 0x1fa4031886306fe 0x10c27c80b3035a 0x313202bc71b163e 0x1cf409284e307b6) (w 0x168449a84fb00ae 0x241405a89391dee 0x10e02184f90166 0x376a02bc7051971)) (q (w 0x25b2059c9210a1a 0x137c01b83e10116 0x54413283dd09ba 0x21f41c786e71842) (w 0x13ec2588309067a 0x16e424f89050742 0x245424380b30b3e 0x1d6c4bc8f590dae)))) (q (q (q (w 0x10c44b8647001a 0x237c38d860b00c6 0x2ce58f82410c12 0x2fbc173826f1629) (w 0x15ec7418141027e 0x9043b58fd3093e 0x2aac02b82ec816b 0x22c405a89210a1a)) (q (w 0x191c39e8b1106c6 0x1bdc02188970f5e 0x24e477b860911be 0x15e58f860b0166) (w 0x3bea059cc4f0e79 0xd3c1b58373189e 0x189c5ac405780ae 0x151c2a283b50906))) (q (q (w 0x2d62b3872501ea 0x1a5c3968a0f1eb5 0x26844ba8177024b 0x5463238b1f00ae) (w 0x2a2c0e7878f1261 0x225c49c892109ee 0x30a42378554835b 0xc047418393093a)) (q (w 0x21f40d68905024a 0x268434b804302a2 0x343238b1f00ae 0x2c4444b412586d6) (w 0x22c41af80b282a3 0x24e4059c043112e 0x237a092c125001a 0x13dc286890517da)))))) (q (q (q (q (q (w 0x121c6ed41ad963e 0x49448a82410da6 0x15c4d08921035a 0x15e58f86970c8e) (w 0x49637982ef11e5 0x6b658f86970359 0x9be49c8ef713cd 0x3e6c059855b07a5)) (q (w 0x11ec2a340b380ae 0x1ebc59482ed01b2 0xc242d785b10256 0x24542ad87250646) (w 0x1b5c02b88c9035a 0x9bc059871b001a 0x15c4648043112e 0x15c6e788c88167))) (q (q (w 0x36a20d6c043112e 0x1d6454d426f854a 0xe4e2cf890486cb 0x28f41c4814d010a) (w 0x26043e08f9b0e3e 0x22c415287af1b26 0x3436b826f06ca 0x2c7c46489210e36)) (q (w 0x6b449c8043112e 0x22c41a880570166 0x24840d6893906ca 0x2c7c02b88c90166) (w 0x1b4202bc043112e 0x191c3a980b39b0a 0x2c7c02b89350c0e 0x24d44dd8e1a829b)))) (q (q (q (w 0xa7467f41ad80ae 0x23cc021889704df 0x24d4376887d0dd6 0x3942f3438980ae) (w 0x211450588c901cb 0x2484376887d0712 0x53449c835f035a 0x24d43038043112e)) (q (w 0x3920d6cb1f00ae 0x181c50588c9206a 0x10c44b814d1272 0x24d458f86ed10fa) (w 0x16c68d40e580ae 0x245407288450a12 0x23cc63e887d11be 0x1b3c37586ed0942))) (q (q (w 0x22c458f86070c8e 0x39602b8935035a 0x1bac4828cd111e5 0x225c02b893507ce) (w 0x3e21c4c9210086 0xe2446f850f1bb6 0x21144908057126a 0x24d437f89a681f3)) (q (w 0x202c464438980ae 0x60c1c4870305be 0x3e4376887d0bce 0x121c0d688b101ca) (w 0x24d430386470d9e 0x53449c8b1f00ae 0x438a072c043112e 0x53449c88f30dda))))) (q (q (q (q (w 0x3943b289210ece 0x1bac02b8935163e 0x27aa072c057126a 0x1a5449c867507aa) (w 0x10c44b8b1f01ca 0x10c24b88c88087 0x1b42021c057126a 0x3d6434c84a10c42)) (q (w 0x24c43d481be80af 0x3fc01d825f00be 0x34742558d1b0dce 0x10c77c86d7122a) (w 0x39646f85070e36 0x90407cca410da1 0x3401f89391dee 0x1dac37b80430c8e))) (q (q (w 0x2d4176403f963e 0x32cc2a081230906 0x15843d787390e7a 0x12847ac89390956) (w 0xfc36b891501ca 0x28c58f86470e36 0x504785846c807f 0x3bdc49c8b1f0ed6)) (q (w 0x1284310898c816b 0x32c42c640e58ed6 0x1ce433a80e50b86 0x1bdc49c8ef7016a) (w 0x50401f88f30a56 0x191c58f80430ed6 0xdcc2368056807f 0x10c323803f0482)))) (q (q (q (w 0x50458f876b0dee 0x15e58888b0807f 0x24e458f849f1d06 0x396021892e816b) (w 0x38e20a6c56715dd 0x191c07c41ad8942 0x3bdc49c8b1f0ed6 0x1bdc1ff86210482)) (q (w 0x6b207cc043163e 0x24121c4c76b0492 0x342cf89151506 0x2d444b43b581ca) (w 0x16e41d083a3058e 0x2c7c3b586471e4e 0xd3c39c867501f2 0xed477b89390e7a))) (q (q (w 0x237c01f88450a26 0x144c1da80f90492 0xfc4228b1f11be 0x24e477b8c34807f) (w 0x191c58f803f0942 0x191c01f84a11eb2 0xbc475f403f963e 0x151408e80410f1a)) (q (w 0x137c40784510dce 0x1c940fe84f70962 0x2c7c3238f588083 0xc2463d83a0816b) (w 0x121c1b982410e4a 0x1b5c58f875b016a 0x1c6c00689150ab6 0x10201fc03f1242))))))) (q (q (q (q (q (q (w 0x7dc07240418ab6 0xfc07cc939016b 0xfbc1e68066807f 0xfc24b893480cf) (w 0x24540069072807f 0x10c37582dc83ef 0x23cc2b08a14876b 0xf5401f88c90dd6)) (q (w 0x1bb443e83b5122a 0x127c2398142876b 0xc7c84541438056 0x103e00680f8880f) (w 0x23cc203c4070e49 0x232420789150956 0x3f22207c6dd007e 0x167c58d446f8086))) (q (q (w 0x11bc49c4473801a 0x103e20786dd08e6 0x2482237c59f1241 0x11ce2b589150b36) (w 0x3be448284b103ed 0xed449a80cd01ca 0x29b20fbc3ff0086 0x103c0fb447b8ab6)) (q (w 0xed423d893483ef 0x21f4092803f1192 0x1a94286855b142a 0x24d401f88c9163e) (w 0x3448a86d7076a 0x2412207c46f0e36 0x24d4072840f1b1a 0x3e607c81f7076a)))) (q (q (q (w 0xedc3568fd501a5 0x12842988b03086e 0x1ab20e5c01b0396 0x13ac04a80d313e2) (w 0x232204ac3ef0036 0x245436b803f1a82 0x1c6c05a8939001a 0x12843ac8a9683ef)) (q (w 0x237c30b80b51272 0x23221dacb1f01f2 0x24542ad803f14da 0x103e05a8939001a) (w 0x1a9450a887d024a 0x1b5c01f88c9163e 0x24541da89210ab6 0x1c6c05a8939001a))) (q (q (w 0x64c7178e3c824b 0x11be11f801b1bea 0x19c23782d7187d 0x13dc42288f3120a) (w 0x49427585110a06 0x185c1da89210ab6 0x237c01f88c9163e 0x3448a86d701f2)) (q (w 0x49638d80b51272 0x245436b855b080d 0x232405a8939001a 0x1b521dac71b007e) (w 0x49c34c838d044e 0xc7c50a85570b86 0x12843ac86f310fa 0x2c7c32383b51242))))) (q (q (q (q (w 0x3436b80f911be 0x49403180b51272 0x49638d803f1192 0x13c41dac3931241) (w 0x13ac09288f30a06 0x492203c0b51272 0x101c3ee88f30a5a 0x237c58f86a5108a)) (q (w 0x24e4006891501f2 0x20c26f40f9816a 0x24144d182ed0962 0x1ebc20789210b3e) (w 0x24e4006891501ca 0x20e07c81f7016a 0x20c28884ff0769 0x20e07c80b51272))) (q (q (w 0x1fd42a083ab078d 0x20c73b40b5804e 0xf5401f88c9142a 0x12f416e89150ac2) (w 0xfe04189350086 0xfc47980831831 0x10e554878e807f 0x2a7a041c7551dc9)) (q (w 0x1bb435b40e58312 0xf5439a851d0a52 0x26d207cc5c5109e 0x24c407c892f0eaa) (w 0x3a1a07cc933109e 0x17d449741258eaa 0xf9453a893083ef 0x27b447141f783ee)))) (q (q (q (w 0x3c641ea824d03ee 0x3e43768125125e 0x14a41a5852f1162 0x281c42787350a3a) (w 0x20c8178bd481f3 0x14bc4278a0701f2 0x38c207cc3790107 0x7de46d888f0e2e)) (q (w 0xa741c7834f1325 0x386c44b8a07108a 0xdec07c80830a66 0xe4a041c6ed0106) (w 0x21447aa40f98962 0xa7600689150e12 0x3e600680f91229 0x1c2461d863712e1))) (q (q (w 0x3e437385c70b92 0x245438489cf125e 0x1bb443e8c87001a 0xbb6499829d1162) (w 0x3cdc176908f1ea9 0x24543848f45053a 0xa7637688c9001a 0xf5438b88511161)) (q (w 0xa7614e8b6685db 0x225c14c80e5125d 0x218c458887d1192 0x181c52b89b481cb) (w 0x76c422908301ca 0x1d542cf8c11120a 0x3448a887d0106 0xa7437489370dda)))))) (q (q (q (q (q (w 0x3e0a072c29d205e 0x76e3aa80e51c02 0x237c0ed82cf2159 0x2414497909d16b6) (w 0x20c07c859f024a 0x20e422875501ca 0x39404182d111b9 0x3941bd87550e92)) (q (w 0x3ba2072c3730107 0xb2c07c8125139e 0x3448a82ed0dda 0x20e072884f0106) (w 0xc2418a82ff1161 0x3e62b3879081cb 0x1142092c55b1929 0x76e2888b57014a))) (q (q (w 0x2fca14ec70f1379 0x1ce2165c0610002 0x397a167c8031a12 0x85e1b88923042e) (w 0x3082176c6111421 0x18fa1c9c3251906 0xdbc38043b58d1e 0xf5e37583d687ab)) (q (w 0x104c21b83b70286 0x1d94309852f003a 0x11dc4f941438942 0x3e5411d9012880f) (w 0x60466685a907de 0x165c014810b13e6 0x1ba404182dd1c92 0x31406486eb05b2)))) (q (q (q (w 0x32c2e184071c3a 0x14bc38181431996 0xd1c30987650942 0xa630987650942) (w 0x104c06284e90b51 0x3ef41d383b705ba 0x1d9438181430106 0xa4375852f0c26)) (q (w 0x32c6da8412818b 0x1d9438180c51982 0x1bac0a1852f0c26 0x11d44f940c58052) (w 0x1d942508029018a 0xedc1eb40298c26 0x3162978437086a 0xbfa064d07d1161))) (q (q (w 0x10ac01040cb86ea 0x45c08985c3195a 0xe7c76a8205005e 0x282c16f81410746) (w 0x50e109839a822f 0x6063ff8443066d 0x8167298c7d1059 0x2de07d80ff016d)) (q (w 0x8ee6d086dd212d 0xa1216cc3ab0885 0x122c2d74185830a 0x97e12f8822874f) (w 0xede45182a710d5 0x1dc0058fd5051d 0xf1c5c283ec80ef 0x150463384570902))))) (q (q (q (q (w 0x12e475343d7875e 0x1dac0a0867b0746 0xeb45ee44078482 0x14c5128c04875b) (w 0x360a158c2b1062a 0x53c60d440f8c16 0xaae13282690556 0xbac0d48b7f203d)) (q (w 0x53c0b6835504ba 0x13040ac86e68827 0x104c54782ad00c2 0x1e443e687d90f52) (w 0xc5415580390f2a 0x18d41268c330e16 0x278407b8b0f08ca 0x15da155ccdd06aa))) (q (q (w 0x37c437385ab0a7e 0x2c3c232870b049a 0x33741aa89e101ee 0x104e312803e855b) (w 0x10ae3ca881f0cae 0x2c3c232824d1866 0x33741aa89e101ee 0x3472155c2ab0d4a)) (q (w 0x115e4798435862a 0x2452237c20314f1 0xaac464445788ae 0xa5c16f8a128557) (w 0x218a23bc315049a 0x7c44b81651766 0x14bc13786a318e6 0x9345058703108a)))) (q (q (q (w 0x2352137c769062a 0x97413786070c1e 0xaac22b82dd08ee 0x9be3758bf911e6) (w 0x9bc0e142ab9272 0x1c6c041846e8387 0x347447f44578386 0x9bc18a8457123e)) (q (w 0x1f2c5dc426f8386 0x309c490445783f6 0xaac0e1808308df 0xaae21488c88387) (w 0x3c8223bcb7505f1 0x11ee29f84b7029e 0x11de5ca862d08ed 0x428a237c00d08dd))) (q (q (w 0x24c423784818eb2 0xd4461b86348907 0x23ca243c1c3113e 0x12c448644978b1e) (w 0x11ec3c844b79236 0xc4c0fd84b9983e 0x339c23282af143e 0x12dc38583150e4a)) (q (w 0x11bc2d5800d0386 0x12de23784bd0b3e 0xc4c0fd84c10971 0x14e41578a1f04ca) (w 0x340e1824d096e 0x339c232846f0b56 0x12de38583150e4a 0x2314258859f1185))))))))) (q (q (q (q (q (q (q (q (w 0x12de237800d096e 0x1a544668d1f1195 0x18b446644b98d22 0x191c1a786351e5e) (w 0x1734328847689bb 0x13743a444778e16 0x339c25b84b90dce 0x934385846f0eb2)) (q (w 0xc4c1c9842a8973 0x1a9412682af0dce 0xc543928ce708ca 0xe4e25c84b70e16) (w 0x1d643488e5f090d 0x12e4673864708de 0xe4e673803f0726 0x93423b847b0dcd))) (q (q (w 0x10ae232870b062a 0x339c1c984130905 0x159c21581be8727 0x1c2c18a8ce70e4a) (w 0x104e3ae90a2837f 0x1c2c1c98f5508de 0x70c49a442b862a 0x1d7434d8d6c88ef)) (q (w 0x121e22b86e68907 0x1b9c5dc8c471809 0x1e543e684b109fe 0x1194126899d03f6) (w 0x1c2c392831319ce 0x10ac23b8bc300a6 0x2bc0c84053862a 0x2324730822f071a)))) (q (q (q (w 0x18044c087cf0b8e 0x2b8c16587cd1772 0x1e543ec8265097a 0x93423287830f56) (w 0x26740fd87250626 0x11dc5e1870b19ce 0x2ee415883150856 0x307c3e6853f0dce)) (q (w 0x12f457182cb0b56 0x1eac3ca87d904ca 0xc4c12684650f06 0x26740fd83150e4a) (w 0x339c23784771786 0x3c820c8c70b0856 0x2b8c0c882b183aa 0x26740fd87950fb2))) (q (q (w 0x2f0c1898ce708ca 0xc54215872508ee 0x6fc32b41918e16 0x16ac25e8c1f0322) (w 0x26740fd80271042 0x1c941898ce708ca 0x11dc5e1870b062a 0x23e20c8c46f0856)) (q (w 0x18d20dfc9191a3a 0x211a0eac35303aa 0x30140a985c71d86 0x28c0298bb911da) (w 0x347429f8ca70dce 0x36401c81d501c6 0x21bc0df8ae30562 0x1eac3e687d90322))))) (q (q (q (q (w 0x7ec3c187950f7a 0x2f0c4ce82650626 0x339c392846508ee 0xbac00683930856) (w 0xc5438d824d04ba 0x121a029c1c30e16 0x339c232824d08f6 0x1c2c18a87250ace)) (q (w 0x9a415a82ca82a7 0x1f640d88153151e 0x1e0c3ca87910f56 0x34742b3853911fe) (w 0x341c571824d0a7a 0x1a943928ce708ca 0x1c2c18a81c300a6 0x6fe0ac86348323))) (q (q (w 0x5261b081590291 0x3de455b8d2f1285 0x1b9c0df834f0292 0x1f6416584c100aa) (w 0x1e543c887bd0f56 0xad408088630f06 0x2a3c13482970566 0x341c571824d04ba)) (q (w 0x14c3928ce708ca 0x6fa0acc70b062a 0x15437380e30246 0x1c94673824d0982) (w 0x48e3858da1062a 0x40dfc14f2021 0x48c13282b302da 0x1edc3d687cd0562)))) (q (q (q (w 0x9346d081710f2a 0x1c942328d0715c6 0x564673870b062a 0xac402281be83ab) (w 0x1f343ec86e702da 0x1e0c3ca84570f7a 0x11946838ae3049a 0x339c38583150e4a)) (q (w 0xac40a787d6808b 0x6fe02280f71e42 0x5640ea88ff0362 0x341c18a8ae30e4a) (w 0x64402986a50e16 0x1b9c0a482f683ab 0x9a426080550246 0x339c12681b1008a))) (q (q (w 0x25540c883150e4a 0x1eb43db870b1b42 0x14c35288fb02e2 0x6fa022c1c303aa) (w 0xc543928d0715c6 0x48e23b81590e16 0x1e7c18985ab183d 0x11dc09181a90566)) (q (w 0x339c2328d0704ba 0x1c2c18a80530e4a 0x24e2091c045097a 0x9343738bb90362) (w 0x1f64158853f0f9a 0x339c23285670f2a 0x2b8c3858d070e4a 0x48c18a80530d4a)))))) (q (q (q (q (q (w 0x64615a893482b3 0x1e543d587d90596 0x56454782690f06 0x11425e81230ace) (w 0x1c945718d0708ca 0x1c2c18a824d19ce 0x48e49980458386 0x1f640a48d1d00c1)) (q (w 0x1dfc3c087bd0f56 0x24bc01c85c90b8e 0x30cc431854d05f2 0x30241598f7503e2) (w 0x70c12e89351272 0x48c547804500a6 0x9a4392810108ca 0x339c01f8625062a))) (q (q (w 0x644385824d0dce 0x52618a8a8f0386 0xbe41b0853f01c5 0x1e0c0f88c331272) (w 0x9343d287ab0f6e 0x1c94673846500a6 0x1820acc70b062a 0x130401e81590322)) (q (w 0x40454781c30292 0xc54134870b0e4a 0x1dac4914149849a 0x22344b08ff882b3) (w 0xacc431829f112a 0x145431686348323 0x70c385824d0dce 0x14fc60f41bf99ce)))) (q (q (q (w 0x11940a980f883ab 0x7ec38583150e4a 0x75207cc14919ce 0xc4c60481bf0982) (w 0x21c415989e104ca 0x1c942328045049a 0x339c0fd870b062a 0x3e460f41538292)) (q (w 0x7ec2d582650982 0x339c23284570dce 0x9340a483150e4a 0x30220dfc3130e16) (w 0x11412682b515d6 0x1c94232814903f6 0x2114673870b062a 0x339c01f862508ee))) (q (q (w 0x14fc5d08c1e83ab 0xd3c31a89e1029e 0x115c373886308da 0x16ac3b5814102a6) (w 0x1e3409181d5049a 0xc54392846503f6 0x7c60a48ce70e16 0xc5439284651835)) (q (w 0x52467381fb0e16 0xbe41b080e284d3 0x9a4000814f05ea 0x37c40d480e381f2) (w 0x9343c187bd03e2 0x1c94232814903f6 0x3e6673870b062a 0x9240c881591241))))) (q (q (q (q (w 0x54c17b8863069e 0x3e42b880f70626 0xc5412687250246 0x11dc0ea837f0e16) (w 0x7ec316865681f3 0x9a40d482ac8247 0x204409186e71742 0x1e543c1878d103e)) (q (w 0x18d44f0814f01ee 0x11412688d106aa 0x1c94232814903f6 0x3e4673870b062a) (w 0x1ef407140458386 0x5240fd824d0f06 0x1c2c18a872508ca 0x2d3c17b40e399ce))) (q (q (w 0xbac0d480e301ee 0xc5407c8725049a 0x54c0df40e38e16 0x9742a48b531be2) (w 0x1c2c18a80f90e4a 0x14c49c80e3008a 0x14e2898bbc808b 0x2802071c1df0609)) (q (w 0x1cf207bc05b0a12 0xdbc73640f98e1a 0x52616d8cae8247 0x26b20a9c2db1be9) (w 0x5661c486d90cce 0x6c16d81411519 0x54e12481528323 0x6fe30b84a1152d)))) (q (q (q (w 0x275a0eac4971a4d 0x27d445041f1840a 0x9a60ea891d11a6 0x31f445881c31751) (w 0x1bb470d86f704d2 0x185c6c141c3840a 0x2114515889684d3 0x141c476429f920a)) (q (w 0x22b2156cf8111b2 0xac645488bb1a3a 0x224a159c2230d95 0x26d2165c89109e2) (w 0xbde3048a03042a 0x7f422c80f51811 0x2b3c39285410a8a 0x85a17cc7090ab6))) (q (q (w 0x184434242178eba 0xd4e05088628627 0xd4a1b0c1411329 0x5043384353891a) (w 0x1c1408343898eba 0x12ac2ac881c820f 0x12842038d6a8727 0x10ae2988141080f)) (q (w 0x6ca236c36b0cc9 0x89c0f6860104fe 0x22ac42b88a9116e 0x9fe1a7846d0736) (w 0x1cf413f832d1161 0x28449c87051622 0x44379889706a6 0x10ac2988141151a))))))) (q (q (q (q (q (q (w 0xdac56c427f85aa 0x2c4445d832d08df 0x9fc0e986f112ae 0x74e44b82d50856) (w 0x1e449b885501a1 0x23cc48a84f116ae 0x74c0a082d5120a 0x74e37885310de6)) (q (w 0xe74184832d0561 0x24e4588873d069e 0x9fe37b8e530eda 0x1e144ed880512dd) (w 0x22a41b186810cf2 0x161c45b88ad1156 0x2d34588873d0e72 0x1fda215c6f712b2))) (q (q (w 0x11de2ae8d0306ba 0x17e447f8911117a 0x10ac435892d123e 0x10ae37b8959039a) (w 0x9fe16a86f104fd 0x9fc196836b1bf1 0xdfc1ff86f30856 0x74c44b80a10146)) (q (w 0x10ae5558c5284ff 0x10ac47887dd1225 0xadc079812088f7 0x24ac65989bf0726) (w 0x11ec48e890f11fa 0x394c101873d06c6 0x1bc437b8959039a 0x24e435280a306fe)))) (q (q (q (w 0x74c44b827f0de6 0xade3fe83ec84ff 0x23f40e787050855 0xf1a23dc8ed11e2) (w 0x16bc52483af19de 0x2f5c3cc87ef1c06 0x118c1e343af9552 0x612243c4c5075a)) (q (w 0x121c2578be9011e 0xebc42e890f1b1e 0x1e744b587ef0f62 0x6165548bd70f32) (w 0x1c9439090011db5 0x240c495882711c2 0xbfa0c2caa9030a 0x9dc1d7d00d1e16))) (q (q (w 0x94c26388b100a2 0x123678381850dca 0x1e643d28c1700bd 0x209c554825d0202) (w 0x12de80286f712b2 0x263a25cc08917e9 0xeb64138aa9075a 0x9544b584cf0bf9)) (q (w 0x132423083ad04ae 0x209c55484a9096e 0x1bdc4ac848d200a 0x1f0c5fe43ad87fe) (w 0x12de3d287a90f32 0x263c553812708d9 0x12dc02f84c918e2 0x15a42b681cf0112))))) (q (q (q (q (w 0x1c144908f311bc6 0x123480284a9075a 0xdfc37b895904ba 0xf2c40a43ad87fe) (w 0x39d41808f5b040e 0x1cf480c834f2186 0x23f423d8b110e0a 0x1bdc4ac837f075a)) (q (w 0xeb65889018840f 0x1c940c282531175 0xcb479883ad08f6 0xdfc1ff82070612) (w 0x22ea103c6f712b2 0xeb6184832d0e4a 0xeb413b83af1161 0x1b9412984c700a2))) (q (q (w 0x25641bf847b030a 0x137a0c2cf290dee 0x2564372873d04f6 0x9ee8028f290dee) (w 0x1e743fe84b90ef9 0x12a42e685c50f0a 0xeb65548e03104e 0x1a1c684812120b9)) (q (w 0x29ac54585710ade 0x102c1d688f111fa 0x40147cf8aa904f6 0x1bc41038f29030a) (w 0xffc37b89591272 0x28416a80a306fe 0x9fc0e9889706a6 0x41a448541858de6)))) (q (q (q (w 0x81e196880083a7 0x23f41ae83d71f19 0x2474434890f1c2a 0x94c2ab86e70e4a) (w 0xcf424d82b1080a 0x81c85f80650612 0xb541ff81410eba 0x3437981cd0142)) (q (w 0x23f423b892a80cb 0x73448e8869121e 0x81e10186f712b2 0xac41038b170e49) (w 0x121c478427b8406 0x194c0138b5f0fea 0x1fd4243427f89be 0x194c13f88ed004e))) (q (q (w 0x213458b8c870632 0x1bdc4ac81cd040e 0xbac13d82530406 0xe6c09382a2839b) (w 0xcb41b682ff0422 0xdfc11b81cd1162 0x1bdc4ac800d0406 0x243568e9a839b)) (q (w 0x1e6c1ce824701da 0xb5419689b306da 0x244a11bc75b001a 0x81c2d888f105de) (w 0x25641cf81271162 0x1d6c35282030dee 0x28c006827b0612 0x73411b837306fe)))))) (q (q (q (q (q (w 0xb5405183ff00ca 0x225c0c286f30142 0xcb45f740658de2 0x736006825a830b) (w 0x1db444b82d5030a 0x61600686f10dee 0x2ca417f81e11eb5 0x81e19683ef06d6)) (q (w 0x3a6c7ad80c71d9d 0xbfc0eb81e12196 0x28416a836b1652 0x225a0ebc207065a) (w 0x46c0eb81cd839a 0x46e0c280650dee 0xb540e6832d08d9 0x1ab471780d0830b))) (q (q (w 0x46e08d8184839b 0x24e43b688410e79 0x1b341cd41858dee 0x61479581d7873e) (w 0x84c7b341859ca6 0xe7c1cd81d70e86 0xb5437b818506e6 0x61608d86f10142)) (q (w 0x3ee41b986bf0ed9 0x8e40ba839b074a 0x73406b806d005e 0x1bdc0c283ef0842) (w 0x1bc4032852305aa 0x9dc05c84e882eb 0x61608d85a48173 0x25d40c190710509)))) (q (q (q (w 0x7fc03c804d044a 0x4ec29180b909d2 0x1d0c53b823905aa 0x8e41b9839d0eb6) (w 0xbc05082d50dee 0xd4c0ba81850276 0x5d608d8065112e 0x139c2168dbb02f5)) (q (w 0xbc03680d104ee 0xe6c3ad8239094a 0x1bcc05082d5073e 0x435a0c2c3730a46) (w 0x2fe29184e9017e 0x36e20ffcf9704ed 0x161407781ff018e 0x129405f83ef09ce))) (q (q (w 0xbc11c839d0eb6 0xb541b981850276 0x5d42d285230de6 0x17ba063c0650236) (w 0x28c436340ef8d42 0xe6411241758dc2 0x5d4345869f2146 0x13a473d83db125e)) (q (w 0xdcc29180d116a2 0x89c0da886281a3 0x2fc86b839b0022 0x1bdc2918e7b0c3a) (w 0x94c06884e701de 0xc141b982731162 0x28416a80090b4a 0x194379889706a6))))) (q (q (q (q (w 0x9d4063802b0236 0x5ec0b2815f02ba 0x46063802d0142 0xb61e58ecd085d) (w 0x18743b687431665 0x86c0b140bfa17e 0x37ec05f81d7043e 0x13a405d802d039a)) (q (w 0x148c05086f70172 0x31c03286f30de2 0xb616a801104ee 0x78c322846b1529) (w 0x24bc12981750d16 0x245948b351162 0x1ab473d83db0056 0x9dc01683f307de))) (q (q (w 0x28416a80c70022 0x46c03286f3112e 0x1bcc378811b0466 0x442cf825a8023) (w 0x42fa015c89700ca 0x101a016c14105aa 0x1dda05cc1410a46 0x24e443a873d03ca)) (q (w 0xb43ae8e530177 0xb5405c802b065a 0x166c00886f100ca 0x50a015c0650022) (w 0x1ce433a85ef043e 0xb54008814107e6 0x394c49c802b00ca 0x194008859b0de2)))) (q (q (q (w 0x24e44f782b0805b 0xc24196859b07e6 0x1bcc44b8353005a 0x194008802b0de2) (w 0x194008859f0057 0xb6308906a8023 0x22e445588291151 0x13ec1f2881280cb)) (q (w 0x2fe28388de8173 0x24da063c83d0e41 0x34643e88c919ba 0xa630a85350051) (w 0x21e2068c49701a1 0x1b9a077c8770962 0x2aa43ce411b8962 0xfec08d85c90efa))) (q (q (w 0x46e5ed89d50496 0x1e720a1c71d09c1 0x1c820aec2a7110a 0x59649b815f807e) (w 0x2ca20bac103183d 0x13fc482417b9afa 0x2e344314185908a 0x211458e8a50836b)) (q (w 0x1e642e741d79242 0xddc85389ca83ff 0x8966408d80840f 0x8ce4cf860907d1) (w 0x26ba11cc9ad0c71 0x1a044b5425b8db6 0x1da40a08dfc84e7 0x9ee8078c9684eb)))))))) (q (q (q (q (q (q (w 0x24fa0e5c6170395 0x2c6c392427f8cfa 0x3b7c71780d28547 0xbbe27e8a7c8563) (w 0x132182c05512f5 0x1d4c4da404d8212 0xfc410c862a86a7 0x3434d85e70bca)) (q (w 0xdce401896a86bb 0x2dda1ccccab1161 0x9bc45843a58632 0xeb670d84bd04df) (w 0x109a1d7c6190d09 0xd3c70388751a92 0x81439c873d0cea 0x24e425e83ad0e36))) (q (q (w 0x24ba1d7c3af0a42 0x225c48284ed0236 0x386c38d82050ad6 0x12f41d68c7d122a) (w 0x46e1d789211272 0x15ac08d807f02bd 0x248438d84bd040a 0xeb671388588237)) (q (w 0xebe3238d47007d 0x57a1d6c3db075a 0x22c463e83ad1762 0x8142b586ed0f3e) (w 0x46c490871b097a 0x12cc2f243ad8c1a 0x19d40f2862a8797 0x31f41e583f10e72)))) (q (q (q (w 0xeb45db86ed2126 0x24e438d84bd040a 0x46e1f3860d0236 0x1c6c29a86ed01a1) (w 0x407449c84bd05ba 0x211437686bc81a3 0x12ac2b580d1075b 0x46c25e82dd122a)) (q (w 0x12f40e140d19242 0x1fc208dc9390e36 0xb74376879f00fe 0x70e25e8c7d1162) (w 0x21f45548af11305 0x7f4340819f112e 0x24cc2b587251512 0x1c6c25e82050e72))) (q (q (w 0x32f21e5c6ed1272 0x2a240af86470d12 0x15ac1e587670c0e 0x46c38d84bd040a) (w 0x150208dc9211272 0x25ac1e087d50886 0x14046ce89d5098a 0x2aa425588df125e)) (q (w 0x81439c8f010c4a 0x15ac49c871b097a 0x245408d88971242 0x382068c0d10386) (w 0x32ca070c03901e6 0x1bb46938eab01b2 0x24542b587250612 0x386c5f888b118fa))))) (q (q (q (q (w 0x1c6c25e8205097a 0x2032068c92101a2 0x15ac1d640d985a2 0x3448a84ab1242) (w 0x347206cc0d901a2 0x5da079c6ed1e8a 0x2d9470b40d981b2 0x298a08dc4ed18ce)) (q (w 0xfc6f941c38ad6 0x248425e860d06ba 0x34400689150e12 0x2a3409385b086bb) (w 0x8452b86fd0df6 0x2e0406c89210ad6 0x295a093c35d097a 0x57a093c1270c1e))) (q (q (w 0x87c10d8ead0c56 0x24842b581270d42 0x34400689150e12 0x24cc0e188de824f) (w 0x34449083530387 0x3432093c35d024e 0x1cc06c81270dda 0x3344422407381a2)) (q (w 0x3644908905112e 0x341c0cf80b4824f 0x12ac2b5823b098a 0x285205ac4ed0e12) (w 0x3448a87090ad6 0x8ee70d892101a2 0x13d446f85351191 0x34400689151242)))) (q (q (q (w 0x8ec093893300e6 0x334c05a4127920a 0x49c482887d125e 0x34400689151242) (w 0xaac01f40b580e6 0x40bc45883150e4e 0x1c24490856b142a 0x21f4068800d122a)) (q (w 0x1ce039892e824f 0x22c411dc69f1531 0x24c421488c90fda 0x225c4e7886313da) (w 0x3448a87090956 0x1ce03980d901a2 0x148485790911a19 0x70c03980b501b2))) (q (q (w 0x14da039c1271242 0x245403987570ad6 0x1bb449080d1001a 0x20c10280ba80e7) (w 0x295425e871b00e6 0x158438d8083040a 0x1cc25e8c7d122a 0x11d485440b587ce)) (q (w 0x42bc00e8ccb018a 0x12843b2861301e6 0x1cc29780b50052 0x7625e8c7d122a) (w 0xa663e80830b51 0x349a05ac5610b31 0x24542b0871b040a 0x1cc04184bd18fa)))))) (q (q (q (q (w 0x12f400e80288177 0x21f425e826f00e6 0x1fc3ed401d8dda 0x258c1da402985ba) (w 0x339c6558647007e 0xb7463e88b10912 0x1cc0418939097a 0x26c438d859d1c36)) (q (w 0x211402d801d097a 0x26c450c407f9c36 0x24542558561108a 0x7425e807f0052) (w 0x1da45f7407f9c36 0x1c9469388b10612 0x1c6c041820514f2 0x1fc03982e11c36))) (q (q (w 0x12f401489150ac2 0x187c50581d48053 0x1cc041820505ba 0xa400e871b097a) (w 0xcc403b40c580fe 0xda413a8cad0346 0xb4455280bb1cfe 0x1cc0418939097a)) (q (w 0x1fc00e80290042 0x252c05d4077818a 0x1cc70d80830192 0x1fc00e80290042) (w 0xc1c08b40bb80ee 0x1e5c51c87690a66 0x32b406a8ad509ce 0x32601085330282)))) (q (q (q (w 0x8141be8c7d03a9 0x2ec06480770106 0x7403f8029018a 0x34638d84bd00e6) (w 0x19d434e803f1fd9 0x2f4c7f640d58c06 0xa430189331272 0x3660398083003a)) (q (w 0x34406c8e070731 0x31405d80c901aa 0x386c03f80291266 0x24e438d84bd003a) (w 0xfa079c0730106 0x35407986470c7e 0x31405d80c91266 0x1cc00e807f0052))) (q (w 0x27aa079c71b097a 0x18fc46488970cea 0x36208bc647007e 0x740649013007e) (w 0xa40bc871b097a 0x2ec06280f30432 0x93c07300fe 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,14757800630218742456355),(3,224854557343762),(4,119857707450523),(5,954870335467126933),(6,2089179),(7,873787398689071253),(8,7416460412427028340857),(10,213307940339721),(14,136902687563861),(19,224855228514332),(20,1121495274604175445),(21,76774206005941379622183033),(22,129208120058025),(24,3680006817038777234305951219926092193789607957),(25,27179728926),(26,13020446739),(31,15704498285),(32,2535603294400072310737178918051916),(33,314474553411855059360237936693),(34,8389091381),(35,3357690259822614855699),(36,2535603294400219907202268770345015),(37,116558635663509),(38,119859452272791),(39,4868365159487937339417254643966105),(41,36573843326437971049390105),(43,12483289143),(44,3394597273064513445913),(49,1135035760232996921),(50,9150548947440910254138),(51,70125630596977421876273305),(52,105561236906039),(53,105565331071033),(55,1071961176059289643),(56,140200014848150),(57,136904231067733),(58,53332018438169),(59,9187559513235320184917),(63,136899399229525),(64,4685725226541284319257),(65,17114800353),(73,123159530381401),(74,4706051403019945320412269933437017),(76,9150625508634240680025),(77,8855392002072592121945),(78,1071983718397690025),(79,136352864542825),(80,905329640121639065),(83,141303419330737),(84,136355549610089),(85,67707668182699881750790240),(88,140204713009345),(89,9445818464107210014951),(90,7084360442064772227157),(91,3246901707338422624264),(92,4464575984432985858089),(93,9187559530277750415445),(94,855784545655660693),(95,109959283679317),(97,136350717059177),(98,9187559539073843437653),(99,67707668182699878059556972),(100,2810232854638334223371674820125531519963168921),(101,103366643867818),(102,126457259958377),(104,75264487568454742688374869),(106,594283460698001093588446847089),(108,616566683747237271239207518293),(112,1270046982769172501),(113,1058449279075852442),(114,855777396077862965),(116,136355549347945),(117,1785067471473966157942107423391772),(118,119859854934171),(119,981902378591215668),(120,1270046982970499095),(121,75264487536927345602437205),(123,3136275284443231682585),(124,8523702334),(130,36876702074230623619702834),(131,38388007003771790749769792),(134,4501446954583073415221),(135,77380144794892226937675928),(136,37781809897341970301567004),(139,58035154722026794693640301),(141,29924493118193571063308341),(144,2877980324018797117464),(145,968380035039043737),(146,4612235510914348392493),(147,75264487536927345132675157),(148,12886425727),(150,4611978783192714027033),(151,544997683828957216),(161,2474711494307130964098493463445559),(162,153825908923963983400827662629241190858780),(163,554662426678361923099286470792),(164,77379554359468630784417945),(165,9408924972109151125670),(166,563017029737947165),(168,12214853691),(169,8892235973167320187033),(170,270246767524896803),(172,77380587593328782959190185),(173,819754096416014418),(174,299612622999764285873554006046),(175,128651250057308),(176,869297544702107805),(178,138554169573468),(184,1747465382480486459),(186,29017651170518961222033452),(187,1835222),(189,112162736873626),(190,117655865073749),(192,7890166852870213050042148180213786),(194,117657945710681),(195,4132421988469535244318),(197,117661972242521),(200,557138307568792106867916873881),(203,1040449724912836771),(205,1117010368755073113),(207,563017031214604365),(208,127558852313251),(211,71939646596686239668559922),(213,1080992561818976348),(214,77380144848953015792959657),(216,1080933733517140009),(218,6198651006448090726460),(219,31133492661713756173426718),(220,127558852731075),(221,7084306412612870471737),(222,140200014798998),(223,9445881516150522192041),(224,7896161332229927804992),(227,72846303896839356083912868),(229,596755108429326495972593049753),(230,534855083892254027521979580569),(231,572005537026596895),(233,8855401042257195696217),(235,1008889887535628353),(236,37177715971966720587243549),(237,36573585126074031523700757),(238,71335294173754012357468323),(243,1058449279075770522),(244,130305819451548),(245,71939609631197679930515607),(246,66526292647958),(248,1144052860529270996),(249,2398355983549021437997),(251,65893836686335787596841019),(255,3542139696608105267230),(256,22972025817643301749407765),(257,1135030266031145053),(258,1144052860529049723),(259,77076917053675704140742808),(260,103915929796773),(261,61662338072320388378099860),(263,8892389092256921264297),(267,1148541612991111321),(274,968380584862081186),(276,2271870062575854517165920159498265),(281,1085494518219448521),(283,77077913200373682459181209),(284,9335115474518916300993),(285,140754603040955),(290,9371810782835945480300),(301,4538394495273078022217),(303,36573585126070731244216371),(308,77380144857966262361792681),(313,1765480880501809182),(317,970581564975209553458253602846),(318,61662338058802992224895112),(319,38387564200829984893755433),(320,4464607518427409997865),(323,4464404833902042333206),(329,17047175350),(333,123153691680859),(334,69826572410959),(335,7896026202248659484742),(336,1040442027794571417),(337,1008926171688026172),(340,100065759666233),(342,963886881912594521),(344,534855084593275339968483631240),(345,8671010163818579353783),(347,15053002574194771812418),(357,7896161326732369666102),(359,1751970082223644737),(364,12175328513094859710533),(366,136904634491092),(370,549497983914663971),(374,69822882502625414641688712),(375,2474709014799869061074692616937522),(377,132506655056073),(379,9445881516150924902601),(380,4612190479866279977042),(382,3800358080991910412306),(385,436899197472923673),(386,25692477869176789232009237),(389,100064081485887),(390,76170148920004485466980501),(393,127008023060649),(404,22971952030670855738851356),(411,562999986905235482),(412,140200686051497),(414,112163139592373),(415,34155991790794803000041513),(416,633901773564549400996802396320),(418,918840439607877786),(419,1153054011329142992),(420,9298113881829974696000),(421,117661972283475),(422,116556621914203),(427,9445818463007429894349),(432,8892344074403931758745),(434,140203907621051),(435,4648930821984250937374),(441,1765480881105518657),(449,38388007003771790749769793),(450,314470926191642827008131072065),(452,9408924968810079256729),(453,34156249946124945812029472),(455,102266796671027),(457,544988887333380116),(458,1144019870952112191),(466,314474551788383930695167729708),(467,508960090381549647),(471,127006143389805),(475,9371765736944067092537),(476,4685869359322553049113),(481,2454411748102025082672288276660252),(484,9298167936026592124982),(487,109959283810407),(488,2089050),(489,1032282),(490,127006546526391),(494,48384350691395),(497,4612100399626589478931),(507,72846340961481333786484887),(510,9372081013107238641757),(512,3394583760616297144391),(513,119990389066221776745676818),(516,1040449723704877209),(517,549497984250306610),(518,2271887396154625095608252043083784),(519,77380144857966264375058601),(520,1139541563380555949),(521,140203504967873),(523,8892402623947866644649),(524,8892344063958369771673),(525,449192997212735241412521385329267501907986),(526,481941791085051954),(527,3579082729849587646541),(529,2576175541549768973236843009376286),(530,572025879333871661),(533,2576175541549400069886063700852760),(536,981902378725998680),(537,7896161295946111270962),(538,562999986905112629),(540,71939756799802109189644370),(544,1486237360290619461),(547,1144014368292954166),(551,463920795237392457),(552,544988887400505376),(555,4021836106215918444572),(558,29017651170518961557438492),(563,8892389116999288594608),(564,140204713058539),(567,129205569814715),(569,968342645603254357),(575,1040442578087477443),(576,1148550411903049921),(577,1148547113099731137),(588,810731503931039785),(601,16040059005),(605,14499483147946537852953),(607,26901735806749787940102194),(609,36876259370393850639769682),(614,67707778903700019390783641),(616,968378385771700377),(617,963872587053187123),(618,1071983719337238697),(621,544985588395778121),(631,3837314627233580130374),(633,1117010369560379481),(638,549495785495486514),(642,4686017989107922690089),(658,140203236532417),(659,4685941425714898853967),(667,864790092890996827),(669,8892393620595224207441),(677,302084875673646369434570801170),(678,1085496718316200105),(700,37480242601799905119141916),(712,139103322218668),(713,553975743273934884),(721,382836208453320729),(723,1182071540368395342386426508947694912069132306),(733,1085496717913628833),(735,596758434229893701691321483425),(736,15571148998),(746,69826572509275),(747,3800475174583698645014),(753,8892402627246200119465),(756,4706090989896275897149655771136022),(757,117653650448454),(766,117661971972166),(767,129205167120538),(788,8486466154185934880866),(789,1071985918561763498),(797,34155733486843121021190169),(800,77379554481075717200412825),(801,77379554481075717200683161),(804,139654084771951),(816,1085498367852109997),(817,9445818439364708327584),(818,7121298999747731194016),(820,1139543211641413805),(821,138554573168874),(822,130857655681133),(827,8855491124150112944236),(829,72846082535912671599263897),(834,127558852731081),(836,1153054011597586599),(838,4649079464414407147550),(854,873797844385079445),(861,14227824723),(866,9371900854832250650687),(868,9335137999664952508609),(892,8043645209532481642588),(896,127006345199799),(906,38388006967746843094941741),(908,5608247098154798432309),(916,9298240005718479995048),(919,76473450493249244509110465),(931,1153061709319463095),(933,15704481883),(952,1144042960293158964),(954,213859441066002),(956,216058464321554),(957,309514329703853378509383991324),(958,218257487577106),(961,220457182003228),(962,27448164382),(965,3252489),(966,213310356422684),(968,217708402933788),(969,26911293470),(970,222656205258780),(972,26105987102),(974,26575749150),(975,1144037462735388731),(976,1144046262452486330),(977,77380144655277889508679840),(979,3219733),(984,3252503),(986,3350807),(988,3219739),(996,3219749),(1000,3252519),(1002,3219787),(1006,4612190471619338739736),(1010,174277693636636),(1012,1085498367583641769),(1013,963886880704323638),(1017,382838957366747161),(1021,3252551),(1025,69827176177695),(1028,1035945576268103768),(1030,118209849516185),(1035,104465954169009),(1036,1153060605781303480),(1041,4464548965584805978132),(1042,4132570630350539702302),(1043,4686022500403057958991),(1044,66526292648006),(1045,139646366236734),(1047,8892344059559383851161),(1048,756688308402659385),(1052,9372081019710080008285),(1065,69520614145209362337685586),(1069,544983389372342303),(1071,1148547112696815799),(1074,3579078226249960136735),(1090,119989688071935325381255209),(1091,8855473088860211110010),(1092,76170960720871007364030524),(1100,544992185868279881),(1106,38388006895682650980704284),(1113,1148557008972816567),(1114,382836758209134611),(1119,77379554359467530467483801),(1127,4686022487209253994527),(1131,8523364127243297087610),(1136,4686036011201940070477),(1140,77380071012419531995218077),(1143,12483289211),(1152,7896044199604805869626),(1156,70730646913616595026649194),(1163,572019281995767863),(1169,77379554359468630448930969),(1172,33249297426074484129325097),(1186,8892375605650247983297),(1188,118210453495961),(1189,75263934269720270768119944),(1197,123159664599129),(1198,136355549855849),(1199,8634112159975964926074),(1200,8892344059559786389657),(1202,864791195288543289),(1203,87047345034739958197526556),(1204,1044962119492493478),(1205,26307313694),(1206,351317057100562450),(1208,563017030878896181),(1209,69826370822199),(1210,869299194237984922),(1211,139104127639708),(1214,72846082585455016682127541),(1216,216059135492124),(1217,351322555329789980),(1218,9371999958214516793416),(1219,1071985916682657962),(1220,139101912670395),(1221,1139541013624758459),(1224,968380035039142041),(1227,7527140881267734954138),(1228,132506722295991),(1229,8634112177563251892320),(1232,8892393620598916128961),(1233,463920795304517711),(1234,21945237534),(1236,837738256677953596),(1237,572024230469492798),(1238,139101912703165),(1239,4058752127208774099017),(1240,116561655562329),(1241,1148524020402397338),(1243,68725651284027),(1244,1080992568865448058),(1246,69827176570959),(1247,4686022482261116076111),(1248,139104396091548),(1249,69827176308815),(1250,4686022487208985485344),(1251,572024230066643006),(1252,1071984270166909129),(1254,1071984270166646953),(1255,12215287859),(1257,77380587593332631518388400),(1258,69827176489039),(1260,252231819259576340),(1262,549489738181697562),(1266,2877980340513350795294),(1267,69827176177719),(1268,130857454854183),(1270,549497985324171314),(1276,968391031162069145),(1277,75263934278727468076679304),(1279,26599061508380724706877460),(1281,9445818460808339390640),(1282,1008922878186299481),(1285,1121523865665151129),(1294,1040435979809530006),(1296,105565599539308),(1298,265743167897444377),(1299,544969643463712790),(1302,3579019672856392204321),(1303,25692736168629817238134812),(1306,213860850753570),(1307,77378373745326066475860128),(1309,4169450606599229481008),(1312,16040059002),(1316,414379550068875332),(1317,8892393620597372223599),(1318,4169459615997977174057),(1321,279805884750127966435708051464),(1322,103912238432348),(1323,15571148991),(1326,4464526443738177118233),(1327,8302003213204337139848),(1328,508960090045882397),(1329,508960090381525065),(1330,4058752127208773836841),(1331,3136198723250170396697),(1332,436899747094601753),(1333,8523751531),(1335,544968543952085028),(1336,544997683829112905),(1343,69827176570983),(1344,69826370871355),(1346,8523726939),(1347,69826169856062),(1348,69827377856604),(1349,8523849838),(1351,270248416993779748),(1352,2877935286372853276690),(1357,140754603090107),(1358,549493036716564530),(1359,292766415130648614),(1360,77380144857964064882098352),(1364,69827176095775),(1365,563017030140887069),(1368,27506198676028004617256994),(1370,1040437629546848425),(1371,1040435979876753577),(1372,20468842526),(1373,855785096552431639),(1374,72846562326919315621159088),(1376,9371999958215322099796),(1379,1058450378654703779),(1380,495453140528062499),(1383,68726725288027),(1388,129205368488123),(1389,69827377856572),(1390,9445818464106941358256),(1394,50033685356614),(1395,117661368910023),(1400,563017030140600349),(1403,1058450378654703789),(1404,132507057873052),(1405,963886874597425235),(1410,77378373745326615895974041),(1411,1135019818925662388),(1414,69827377872958),(1415,572025879401078837),(1416,8523309111),(1420,7896161332234021961792),(1421,123159933067357),(1422,123155503849561),(1428,12617998490),(1432,8892402629444485013660),(1435,4464440855001540362265),(1436,819747501359702073),(1439,4169401054355387564060),(1441,1071985916682657955),(1442,4611978784842518552624),(1443,9445818464107209818283),(1445,105565600006271),(1447,105565599555647),(1450,29017208394613598349262876),(1451,50033685356566),(1452,3911061066183835402270),(1457,1744480363300588662870824861237266),(1460,1139541013624791229),(1461,549493036112371765),(1462,18777576763039185889032050067512737820),(1463,123159665344601),(1464,6166129849513340479509106300059656),(1466,27505866598602031528951835),(1467,38386272807148185243189276),(1469,72543814282109653066383472),(1470,571989592027619350),(1475,292763116193030185),(1482,58829979541554),(1483,109962438058089),(1484,4575283480918569091100),(1485,130305014317181),(1486,3579082728200118640665),(1487,130857655943355),(1489,2072696),(1490,436899197338689561),(1491,1053968769125630079),(1493,544967994061987881),(1494,1769967986112372780),(1495,572019282264154167),(1498,36876037896863427749724178),(1499,16108044415),(1501,2072660),(1503,69827176521807),(1504,968380035106267289),(1506,3136239257296285614109),(1507,382838407678042141),(1510,48384350789654),(1511,1008922877649961085),(1513,131957099847791),(1515,4686022487209253994575),(1517,414379549934395411),(1519,36875632095519254342295602),(1527,1153027620096925880),(1536,48384350314515),(1537,22972025781609006702493714),(1539,38388007008280888606105630),(1540,4132561623149539852316),(1543,21104029974472962734739579431907721240),(1545,1144046262452437174),(1546,77380144848956864553558189),(1552,445889352217042980),(1553,3246910714537811582984),(1556,123159329726664),(1560,1765480878152605755),(1564,544964694721716244),(1566,3579087231799477501982),(1569,130857454583910),(1570,104465954168995),(1572,1080992568865448047),(1573,5571313057815496654856),(1574,130857387475127),(1575,15704998011),(1576,53332220157984),(1579,441402796966109239),(1580,9445872499603271016617),(1581,116556353511513),(1583,92367097372725),(1585,17047617770),(1586,12027736557651680100423),(1587,48384350789702),(1588,67707815756651370103619720),(1589,126452360945775),(1590,131956831412335),(1591,4612194985665399988265),(1592,48384350658627),(1593,3136216737648679919641),(1594,414381199403425860),(1595,4169459613798484254789),(1600,968380584794800279),(1602,563017031214440493),(1603,68727060521005),(1605,68725986779165),(1606,1747465382480584763),(1609,391859901389250585),(1611,4464621033074113126441),(1613,127006345191574),(1614,1040449724174753945),(1615,1139534415615500477),(1620,572025879736836155),(1621,1080956278068961333),(1622,75263934175139728844816520),(1625,549489738181681178),(1627,72846082657525256110481568),(1631,436896997308817433),(1636,3800421131386693599250),(1642,7896161328935487078458),(1643,963870387896254526),(1647,1085496718316462281),(1648,4685765759488022167590),(1651,68726724976693),(1653,2292184663456931934276724996972607),(1654,396364601669165085),(1656,544986138285875220),(1657,414381199403425812),(1658,4464494904794943995929),(1659,8523309087),(1660,869299194237984938),(1661,1139516821349032106),(1664,653658939767295677173799763988),(1667,563017031214342189),(1668,1751970081485447198),(1671,69826572542014),(1672,396364601467985993),(1675,563000537063628853),(1676,3578961118364319547421),(1677,562999987106652180),(1678,68725584339004),(1680,549493036313665555),(1685,968380035307593881),(1686,69827175915551),(1689,8523571262),(1690,314474552046647362073450242092),(1691,1153061708312830135),(1693,3579051192005664382998),(1694,9445818439364976795808),(1695,15839617191),(1696,563017029738045469),(1697,1148557009375576254),(1699,129758144553147),(1701,1040437629345521833),(1703,69826370871327),(1704,15571148971),(1707,34155032438498081972142108),(1711,436897548071346205),(1712,508960090113089613),(1715,4132561623149070090268),(1717,72846082657525255842046112),(1720,140204712976577),(1722,16175128745),(1725,54168616996348928938222796650121330754),(1726,112162871140533),(1727,4501501009324950741034),(1730,15571148977),(1731,4685981949864469717065),(1735,572025879401341013),(1737,490928097672495149),(1740,68726725025851),(1743,4612235493319813472288),(1745,563017029335392285),(1746,4686022482261116076063),(1748,4612235493320216215581),(1750,126457461932231),(1751,53332153114646),(1753,490945691603542048),(1760,855785096552456355),(1761,1071986469458370723),(1762,105565599031351),(1764,544988887333396502),(1765,3837197517698202148902),(1767,69827377504311),(1768,132506990764219),(1769,445906946550833172),(1770,968374537346662553),(1771,1148520721666203814),(1773,563003285842886736),(1775,571989592027619366),(1779,117658147291287),(1780,1148547113099509926),(1781,69825901322319),(1782,131957099831356),(1783,8523358267),(1792,140754603040951),(1793,549493036448129074),(1795,130857655845051),(1797,102816686727337),(1799,129758144200891),(1803,436899197473169488),(1805,2039860),(1809,314470623812604960813328515102),(1813,106115624263849),(1814,9445881514501926084833),(1815,968380583385440407),(1821,72846562344937564031951017),(1823,8634112153374935605300),(1825,100066833408057),(1826,572025879401291861),(1827,77077544364573049471942818),(1832,15839617226),(1834,69826370871351),(1837,127558852534438),(1839,140754603065527),(1844,1153061705091571862),(1845,292766964684890131),(1846,968378385771602073),(1852,32946032777861764011687964),(1853,126455112474729),(1856,481939041701814325),(1857,112163139592379),(1859,140754603008190),(1862,1139539911093215405),(1863,129208120066218),(1865,7932915187347213328423),(1869,56826302738952798155849876),(1872,1040432131384615062),(1873,1040435979809628329),(1875,1153054011597390015),(1876,1085494516742807721),(1878,1071983719337189542),(1879,8523702375),(1882,83571004612693),(1886,7932969250889076621465),(1889,140203236450487),(1890,5030517960476306921193488325591202),(1893,544988887333396550),(1902,32946217245302501107204124),(1903,959373384130699413),(1907,123159530414173),(1908,1053968764829843506),(1913,136354475982937),(1916,15705358435),(1919,9445818439365111021728),(1920,128658296529007),(1921,76473450493255290950525104),(1927,8855301948775836131449),(1933,102262970875957),(1939,72846562344933714600403120),(1943,15839617215),(1945,1053968769528283263),(1948,864759856120037429),(1949,138554573144173),(1951,105564391481393),(1952,72846082585455016682102953),(1953,98964435640381),(1954,105565196886077),(1955,864790092891242604),(1956,128107333345477),(1960,123153423212629),(1962,1080992561818976316),(1965,986394983572717723),(1966,8634085149369223168093),(1968,15704514683),(1969,15704514622),(1978,100067638714425),(1983,72543445194081598597414971),(1993,1071985367463542883),(1994,873787398487720084),(1996,138551350755387),(1997,105565599539292),(2001,7896044216645155479575),(2004,76775644937549720843518036),(2007,1067459227311104173),(2013,1062978718233223341),(2015,8744815148463807750298),(2016,140203907358903),(2018,918840439406518426),(2021,1117015867118518361),(2022,7121289988698977624212),(2024,495453140528324675),(2025,8892393620048757522625),(2030,1144053408606929064),(2034,9445872506202152771771),(2035,105561505374267),(2037,12483289153),(2038,7084306391171655893096),(2040,102266796236910),(2041,8855473085561676226682),(2042,1080966177365155952),(2043,139650460467310),(2045,139654017269942),(2046,130857387475115),(2048,4612235505966277894173),(2049,633893007081312119729128022171),(2053,126452361019505),(2054,11476992165),(2055,1765473183786131486),(2058,4686022487208985493535),(2061,106663500800151),(2064,1144016568322850876),(2067,8486466160783004581977),(2069,2072628),(2075,102816619462819),(2076,105565196853305),(2077,6715371508047794724962),(2079,8486367065098930667583),(2081,554661217383715512833328955446),(2082,100064081952833),(2084,9371999958215457046632),(2086,8523726955),(2088,15705358463),(2089,17047568614),(2090,436897547735801887),(2092,105565331120250),(2093,77380144844449415628816571),(2096,572011034249224245),(2097,3136320327037581959197),(2101,129208187412649),(2102,139653682085999),(2106,107214598766743),(2107,15704514673),(2108,139654083764327),(2109,17046675579),(2118,140204713058491),(2122,3394597273064513642525),(2123,3579064713801609158685),(2127,17114734785),(2137,819703516532195353),(2139,1044936279962452104),(2145,1058448727709048954),(2146,17114685627),(2154,1747420847360221218),(2157,2804229396314603225116),(2159,918840439607877802),(2160,132506923262135)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2444153 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc3448a84351161 0x49c0f580d30b36 0x3440798219043a 0x386c25e871b0192) (w 0x7401480210a66 0x1cc03f80bb018a 0x3642cd862a8193 0x6e46a8811701aa)) (q (w 0x2ec06482df0dfa 0x24e449980c500ee 0x1c6c25e8083040a 0xa4039807f003a) (w 0x33c1868f1a80ef 0xd1c34485b90c8e 0x170452b85e707ee 0x1c6c30386971416))) (q (q (w 0x842998e1b097a 0x1dc3b2801d0052 0x2d205dc07300fe 0x14cc041893913f6) (w 0x1fc00e80290042 0x2ec16e891500e6 0x2c71740c5897a 0x44c10f821b02c6)) (q (w 0x90433d83a30412 0x2d416f8cad0282 0x2ec16e8915018a 0x1fc25e80831272) (w 0x1d9400e80290042 0x252a005c07300ee 0xb7c0a087650cc6 0xb7405a89148177)))) (q (q (q (w 0x2c05d80831272 0x1fc014802100ee 0x2e25e8073003a 0x20c25e871b03e1) (w 0x394391401d80e6 0x179c323821f0432 0x2c303801d0166 0x81470d80770eca)) (q (w 0x1c6c25e80730106 0x7601b82828017 0x2a014c22d0e29 0x1e62005c8f30dda) (w 0x2a01bc8031bd6 0x92445f400b8dd6 0x12843978d6a80e7 0x1fe1b7897c80ef))) (q (q (w 0x2c12041c2c1093e 0x157c2a040b385b6 0xda433240b58876 0x2ee0a082c5065a) (w 0x9f2062c1370719 0xcf43d1813f043e 0x32624f876b1e82 0x33e1c3811f0719)) (q (w 0x176a068c6ab201e 0x98c610824f031a 0x359a069c5f314de 0xc86d40d583fa) (w 0x39641881ba81b3 0x3b72079c3f30295 0x16bc3908725114a 0x29c2089c7051556))))) (q (q (q (q (w 0x130c02041178ab6 0x106389855b159e 0x279208fc8cf0855 0x1b4a093c8cf17ae) (w 0xa2c72d41378d1e 0x26fc47089828297 0x7ec56d41638e0a 0x25c20bcc32504c6)) (q (w 0x117c4c0418d807e 0x68e35986b103f6 0xca20ddc74f0e8d 0x92433d41c381fe) (w 0x5c63cc817083ab 0x7ae12482d30739 0x199c4e089ad11d1 0x1b9a0f8c6b90ed6))) (q (q (w 0x1341834205896a 0x60c037404d8196 0xc3c54f8b4505ea 0x27fa037c35104a6) (w 0x5420640cb8a26 0x6dc2ef40158f32 0x19f44de83e5135e 0x5b20dbc67d04b6)) (q (w 0x1dd41c687c7045e 0x132426383c101fa 0x9ac372824f04a2 0x8c18e8bc500ba) (w 0xa32011c507055e 0xc5c39142538582 0x1f45da425b8ca2 0x177c2e383ea80fb)))) (q (q (q (w 0xdbc55a426f8bb6 0x9f6128877c84eb 0xa2e0fd8bc51731 0x2d8a155c37b09a1) (w 0x140c2638823095e 0x7601d801c855f 0x7402f80ff1a31 0x1e3200ec7990f4a)) (q (w 0x39aa01dcaab18a2 0x34ec5d680910636 0x3324128820480bf 0x4c459f827a840b) (w 0x946117838d019e 0xa641c6831b1305 0x37ac1b9427b9aae 0x1ba400589368533))) (q (q (w 0x21ec18f88c68017 0x24c2168cacf0e46 0x2b9448242dd8c62 0x23042ac88c685bf) (w 0x10e0218a8a85c3 0x24da17ac55914c5 0x24da186c00d20f6 0xc3618689150e12)) (q (w 0x24d2187c00f1f29 0xfc16843158016 0xb7677c82dc85a3 0x34dc734821d0099) (w 0x59218ec377001a 0x105426b4165861a 0x167c1fc81470b2a 0x51e00689f90a32)))))) (q (q (q (q (q (w 0x51c0bb83650e51 0x2c1c37a80ed1dbe 0xe44136810905d2 0x1c410c82ff060e) (w 0xa54006831d037a 0x1c60058377051e 0x4264908acf126d 0xddc14a81a500e1)) (q (w 0xc743ad82d080e3 0x24dc1b2800d122a 0x80c0b24147861a 0x341b281470de6) (w 0x1c842ad899a828f 0x167c49b893305ba 0x3cec48a830d1c8e 0x8640f081d1028e))) (q (q (w 0x340388377009a 0x3cec1868f4682cb 0x5940bb875d028e 0x81a0a3c937063a) (w 0x5940a382c504da 0x3402682191bae 0x3802026c07106ee 0x1a418a40718eb2)) (q (w 0xf940a14069912e 0x134c373414389f6 0x7dc4534147861a 0x50e18681470286) (w 0x13ec0a3c9a305dd 0xc34371890511be 0x1bcc02280ee82cb 0x12c41a5890f1156)))) (q (q (q (w 0x225c1e781650286 0x245439a8069126a 0x1a62cf800b001a 0x170c09e8af91d4d) (w 0x3be25087590a62 0x3bc00681850861 0x1a42cf8f990aae 0x12041a7837908d2)) (q (w 0x24d41bc88b100e2 0xeec31540698016 0x87c10d8de91d1e 0x1a4348892f001a) (w 0xa9403788b080d3 0x1a41b28897061a 0xc54348807108d2 0x12044648469126e))) (q (q (w 0x1be84f88c880d3 0xc52038c74515b1 0x80c7cd40ef83ae 0x50e1bf800d0de6) (w 0x24dc0a18b1b0df1 0x1a4037837f001a 0x2954038414388d2 0x3f2c2668a0480e3)) (q (w 0x3d0c15141658016 0x1bc1868937001a 0x24da037c46900d2 0x34101830d00e2) (w 0x50c54d846900d2 0x16c2006c06f0de6 0x200c3cc40698262 0x72416d801e80df))))) (q (q (q (q (w 0x4c6005895c80e3 0x188a0a1c00b0c41 0x2c30d41bd8016 0x75e005877283a3) (w 0x1bd20f0c00b12a5 0x2c3b741f78016 0x81e005876c8407 0x227a10dc00b1299)) (q (w 0x2c173426d8016 0xb4600582e28547 0x234216ec00b128d 0x2c17442e38016) (w 0xba60058ec485cf 0x3bca177c00b09e5 0x2c061431d8016 0x27e005809e8187))) (q (q (w 0x26218fc00b1f95 0x2c0cd40998016 0x2a600580a88337 0x3a2032c00b00c9) (w 0x38bc187400b8016 0x253c53f894081d3 0xb34148430f861a 0x2ada148c199012e)) (q (w 0xbb600d82ed042a 0xc521a3cb1d0629 0x70417143519eea 0x26e04d821a8383) (w 0xc5210dc2cb04d9 0xb4c1054185830a 0x5663b181588417 0x38aa0dfc75b037d)))) (q (q (q (w 0x17dc19f426d86de 0xb8e3b183408597 0x200a0e5c2c50395 0x1814029433f8e1e) (w 0x32e15e80ca80a7 0x2dba05ac4ab0169 0x242416e416582ca 0xd06787831485bb)) (q (w 0x4921a9c6290629 0x18244cc41258e12 0x96e383825a86bb 0xe9201bc70f006d) (w 0x1c3c14c4373862e 0xde6627895e8533 0x17f21bec71b1111 0x15841f1431d863a))) (q (q (w 0xb3e38682ce871b 0x6420c2c185053d 0x1c1c02141918a5a 0x25616b80948087) (w 0x46a018c5610061 0x1c3c20d411b8ab2 0xe463528130853f 0xe6638d830d0e49)) (q (w 0xe9638d830d15e1 0x24521d6c4491229 0x15f448a43b58896 0xf062bf89148777) (w 0x24521e5c5811229 0x162448a43d78b36 0xf9e222891487c7 0x2452073c0e71229))))))) (q (q (q (q (q (q (w 0x154c48a43e98a9e 0xfbe2a8891487d7 0x24521fbc58b1229 0x3d6c48a43f98b06) (w 0x10162aa891487f7 0x3b2203c53d0899 0x14f400440ed8a7a 0x2d638980b48013)) (q (w 0x1a2206c7110e71 0xb0440b40698ae2 0x375410f84d0882b 0x1ac422f86b28837) (w 0x109e30489688843 0x33c44df8da51879 0x2b3a214c5030952 0x10625880410c9e))) (q (q (w 0x10e2045c08b02b9 0xb620aec5610956 0x16b44b585410faa 0x110a16cc45b0256) (w 0x15142a1871308aa 0x1f543da808d1802 0x12c41f687f90ffa 0x1d3c716408d88fa)) (q (w 0x6d418a43ed8d36 0x20a447e442b9192 0x23b20f0c90f03c2 0x3f9c27087250ac2) (w 0xbbc186834b03c2 0xf6c379807900ca 0xa540bb82c50e9e 0x7940f182531c8e)))) (q (q (q (w 0xdec3808e01189a 0x1cd434d863f034a 0x196323887d07a2 0x196032803f126d) (w 0x1920f0c6951a85 0x3a1a032c87d0de2 0x1d847f241e38e9e 0x694173828c885b)) (q (w 0xc02217cd7506ea 0xfa6199842d07d2 0x2607680090d59 0x71a076cd35150d) (w 0x3af2038c24900e2 0x1d441b88e5f0442 0xeec1e5802e838f 0xef61fa83bc8777))) (q (q (w 0x19021e5c6971899 0xa5414682e70182 0x306250875f0de2 0x1284753823f0426) (w 0x88406044318ebe 0x3a9c21881ad0daa 0xf02060c75f0942 0x482218c55719e6)) (q (w 0x4bc6c38bcd023a 0x101208ec4f714c2 0x16442e1412f81ce 0x8840a944358ec6) (w 0x48669681208873 0xd0c4e0849f1d4d 0x2ca21dc76b135a 0x83445f44438686))))) (q (q (q (q (w 0xed4202420d8486 0x39c0f38119001e 0x19bc2388434801f 0x3a08cc763041a) (w 0x19aa09dc13b07ee 0x2ca08cc1410232 0x25dc5b480b3847a 0x1d8422141e78ec6)) (q (w 0x303a106c2491382 0x14ec2d7423d86c6 0x2aa44b544358e72 0xf043994443904e) (w 0x10e413444458ec6 0x11261d6802e8873 0x22fc39982430b21 0x112431e444b8ec6))) (q (q (w 0x2aa413987388893 0x171c1ef85d8889b 0x1e448078ac90efa 0x37406d80df1302) (w 0xbf42ec40db8bea 0x1f9419540dd9592 0x265a06fc56d0ad2 0x77c7dd836b07de)) (q (w 0x190c24d89ac83bf 0xbf63b1844b193e 0x18f21efc43b12c1 0x2cc41fd43ef876a) (w 0x11fa21dc0e707de 0x8540e243cd879a 0x5ce0b981951b82 0x6560e882190391)))) (q (q (q (w 0x22c20e2c3591a1d 0xf8457241c98e2e 0x85614e88eb1222 0x41621f0cb4f1271) (w 0x1f5414f44558e1e 0xb3616682ec853f 0x1014176c6930875 0x674173443b875a)) (q (w 0xec42a5445b852a 0xed41e640038006 0xe9c2488a2c8763 0x43521e6c5b10b5e) (w 0x9463bc877504a2 0x182c26a823f1541 0x11a63a6869502ee 0x225a13ec24f04f9))) (q (q (w 0x24c449c8933038a 0x7cc07541c59192 0x1c4c12582e5172a 0x1662b1805881d7) (w 0x3a235c33f07ad 0xdd44c3400f827a 0x1122236c1e5027b 0x3c422444992ee)) (q (w 0xf04224833b0772 0x241444b8d330822 0x1bbc7f582ad0cea 0xee61598ea2801f) (w 0x310c2f7819d0379 0x11b47f54471925e 0x318c33a800f08eb 0x8c0f98980801f)))))) (q (q (q (q (q (w 0x136c378887d139e 0x19d423a827307ae 0x318c479800f11be 0x225a011c9330dde) (w 0xa9443188450522 0x8a0f9c2b90576 0x3e00781f308d6 0x1cfa011cb550d65)) (q (w 0x11b4458400f801e 0x225a148c675112e 0x2e1c43e42bb88da 0x293427786590de2) (w 0xd4c0db83e50dc6 0xcc40f869d125e 0x189438d89051b0e 0x1bbc46f82bb055a))) (q (q (w 0xd6c1488bbb1162 0x6de054835906aa 0x32043808c9d08b5 0x24bc23883f50de2) (w 0x19d433e8b43112e 0x3c1a78359036e 0xd544588c631266 0x2a141eb42bb801e)) (q (w 0x24cc63182bb036e 0x3e49c88c9001e 0xcec0dbc0e71651 0x1a7420884490577) (w 0xd4e4c58ad88677 0x312a007c00f0629 0x211450e801900b6 0x661ff81a9059a)))) (q (q (q (w 0x1e2c00c800b1fd9 0x714687879d069e 0x13c481c88271a9e 0x23cc324887d0e1a) (w 0x241446489331262 0x55200cc3151272 0x176c81c82050702 0x353c3868d0f0bb2)) (q (w 0x2324498892f10fa 0x4c477c89330d62 0xc5449c89051892 0x325c0b640198032) (w 0x201c135824f092a 0x33b45e2805d0f92 0x209c4c1896b0f32 0x1c34326864b1a9e))) (q (q (w 0xc5427889310c92 0x23cc46483ff1266 0x6418a887d2072 0x1bc437785ab001e) (w 0xc1a00cc9051272 0x27480d821d0446 0x65c30881b909d2 0x3fb202ec3f30a36)) (q (w 0x2c49989310cf2 0x1acc4e181fe813b 0x192c6878f3f06b6 0x24cc498870d0cf2) (w 0x174005809d1192 0x413202ec3ff0b56 0x6402e89311892 0x663d08939001e))))) (q (q (q (q (w 0x34cc3c28003056d 0xcec3878829067e 0x2eec482892f0952 0x3c1ff867d0d02) (w 0xe49982eb0032 0xa2a02ec3ad08f1 0x1de445a8bdb08ca 0x1b9c5e285c9028a)) (q (w 0x209c4b5879d04fa 0x13c47e88d4f0952 0x118c2328a48813b 0xc6c0fd859282ab) (w 0x149c0a281551732 0x24bc04e86db03b2 0x2a146a7833b0262 0x241443e84f12072))) (q (q (w 0x24cc0018bbb0de2 0x232400c86250e36 0x8e21080228007 0x63a001c0030629) (w 0x37bc464409d82ae 0xe0018128828b 0x18440aac19d12d1 0xe001893882af)) (q (w 0x63e2f889c90261 0x65e2f886850261 0x766001845507ad 0x76434e83f31899) (w 0x6600c8003001e 0x76644b8917125d 0x142c02d81a91a01 0x1e404b884505ce)))) (q (q (q (w 0x1bc4146829510fa 0x26ac137834f0306 0x764479892f20f2 0x1e743c587fb0032) (w 0xffc387829d067e 0x65c377893309b2 0x24e400183d7001e 0x7cc001400f9192)) (q (w 0xe18a88c9001e 0x2f1427880b501d5 0xc2c7b1400f8496 0xc1200cc9391192) (w 0x23bc39e40eb8abe 0x7661ca8939032f 0x223c449844f1121 0x7fe32e8dd083e7))) (q (q (w 0x65a00cc0030032 0x640ec4205872a 0x270439881b68033 0xba41f38478836f) (w 0xf2c75385e11e92 0x82424f8357206e 0x1fa40db87331312 0x1d7c37783c10d2e)) (q (w 0x1e464d41d98de2 0x34cc1a7890503da 0x10ba104c1d91776 0x34cc1a78209193a) (w 0x23247f581d90de2 0x9f20ecc0190006 0x26143ce890707ba 0x21fc70186870d06)))))))) (q (q (q (q (q (q (q (w 0xb7439c8eaf120e 0xab47b0873d06b6 0x8fc0d642099df2 0x6dc06041ad8412) (w 0x50c1ab40c18782 0x23240d688f28287 0x1ccc4c480c10286 0x643af86ef036e)) (q (w 0xf0400186f103b2 0x640ec83788033 0x158c84a401987ae 0x41b454240c18956) (w 0x413200cc1d90032 0x1b9a0a1c93120da 0x6449c41ad897e 0x640ff8fea8033))) (q (q (w 0xc5449c88c90006 0x357c6b0878c8007 0x76600189208033 0x7fe2f889cd0015) (w 0x4152043c0870f31 0x1e6439b812b0716 0x381a037c68100de 0x8b418d8387069e)) (q (w 0x37bc458806f0032 0x19d4378903910fa 0x140c4998c631272 0x225a00cc1d91776) (w 0x1a7409e406f9caa 0x2a04458806f03ca 0x232463189390032 0x1be49c8c6d0033)))) (q (q (q (w 0x4ae2b4849119d5 0x34a09ed063212d 0x355c0d187d30636 0x25ac0198b3f170e) (w 0x1b7c1ad812b0916 0x4f439c873f070a 0x23cc281892f10fa 0x40e4490806f1266)) (q (w 0xc49c86ef0de2 0x6646480190262 0xc52019cfbf025d 0x17c53440198032) (w 0xa3c2f182e680bf 0x36bc633807907b6 0x21dc02f883e80df 0xf0a037c27900de))) (q (q (w 0x445a886302d6 0x28c1ed8a910bc6 0x2414037831d1b5e 0x25ac2818d5f04f2) (w 0x21f481c87930f66 0x17c64e884480df 0x1ecc43e806f09b2 0x1a1c3c986f112d6)) (q (w 0x1ce4401834f0cea 0x9e400c86ef01f2 0x2eec498870d20b2 0x4144464800303b2) (w 0x131c0708cb280bf 0xc5402f893880df 0x23dc281892480bf 0x1be255806e81a7))))) (q (q (q (q (w 0xa6419f80f98f72 0x1eea095c5590e1e 0x1504037843f04fa 0x107a097c7130956) (w 0x2624594413d8ad2 0x14426385570876 0x19d41f78dc31f2a 0xbb414180790e7e)) (q (w 0x225c02f80190cba 0x1b7437890391776 0x232418590450dbe 0x2eea028c939040a) (w 0xc02880799ea2 0x2244281889480a3 0x197417685fe82d7 0x17c02881970347))) (q (q (w 0x1440d18b4f0032 0xc5449c801900be 0x4ae0958e2280a3 0x4aa047c7b3011d) (w 0x1564255870f119e 0x37ac1d58b588257 0x388c09e84c50a82 0x65e255870f119e)) (q (w 0x1a946f7812b11e5 0xb840cb412b8c4a 0x1a94490812b1182 0x15640cb412b8c4a) (w 0x64095805e8347 0x24e4377800300a2 0xc5400186ef0126 0x661bd81e28007)))) (q (q (q (w 0x76c63884010119 0x131c7658dc91c2e 0x2194028c559098a 0x236377818a80bf) (w 0x24c4482800f112d 0xf44255887d2072 0x1bc40f1834f1192 0x167c0018bbb07da)) (q (w 0x1d2c373400f8006 0xd2c77c812b939e 0xc1e887350dde 0x4aa0ecc00f0de2) (w 0x167c0ec412b8956 0x2a7447941d98006 0x24bc6e2814683b7 0x7242cf8905112e))) (q (q (w 0xf440ec90c5071e 0x3c37880032072 0x3c2cf818a801f 0x76a007c0030dde) (w 0x3be462783d10dde 0x6ec458824d0032 0x1bc443e800f1166 0x224a007c3150006)) (q (w 0x92c446889500be 0x46c49040198dce 0x6600c805f920a 0x1bbc1a588f30e96) (w 0xc43e83d10e6a 0x46e2e886f1001e 0xb941d38bdb12d9 0x24cc2ac8865172a)))))) (q (q (q (q (q (w 0x12ac4908931112e 0x1c620a3c9cf1192 0x139c63480ab0ab2 0x843738f9309ca) (w 0xe3c168821f01e6 0x78434a908d08d2 0x3c43e86ef028e 0x46c5dd84ab0de2)) (q (w 0xf443a5800307a2 0x1e600780790006 0x1b9c0a3908d071d 0x1e45dd84ab1df2) (w 0xf44378887d001e 0xc1e8874b0006 0x1c4c03c8ee88157 0x5ac12583d101a6))) (q (q (w 0x21f4377800f0156 0x1bbc35d80030de2 0x1aca03cc00307a2 0x31dc6ab827b05b2) (w 0x2ac0c7809e8157 0x219426283a70d1a 0x248444b89330ab2 0x6446480c10c4a)) (q (w 0x431445840198ba2 0x23cc00c83d10e2e 0x3443e83d10e6a 0x661e886bb0d36) (w 0x150a055c4fd0805 0x164c0b487790756 0x1c5c07083cd0636 0x1e4c4b587bd0156)))) (q (q (q (w 0xe9c5ed84c50f3a 0x24bc2ac839310ca 0x232449089cf1266 0xf4400c88f30956) (w 0x24c006903910fa 0x3c00186ef00f2 0x3b0c1a540198de2 0x3b0c48240798e6a)) (q (w 0x2324490886500a2 0x1bbc2e880791776 0x9e4007800307a2 0x4bc4f640518032) (w 0x24bc4988ef91d02 0x150203cc4ab0ab2 0x31c45b5813d0b4e 0x304482805f13ba))) (q (q (w 0x12ac4908559098a 0xd9c73681b480bf 0x2dac12f88b106ee 0x12ac13c87350dce) (w 0xf445d288450ab2 0x31dc5b683c681a7 0x1de4003900f0fea 0x17a003c5c70b92)) (q (w 0x1c03c80d30c4a 0x13144998131074e 0x21942ac8bdb0956 0xf440608921125e) (w 0xe9c5488dc880bf 0x98412840798ab2 0x17740d783a902ce 0x218c79f8183170e))))) (q (q (q (q (w 0x241404b8e6d052a 0x1c5c458837700f2 0xe9c003805f0dbe 0x30413c89330262) (w 0x2f6c4328393125e 0x21142558559098a 0x1e1e88921174a 0x3be4740812f0839)) (q (w 0x2194003800d1262 0x21f4490892f0ab2 0x1445dd84ab0032 0xf4400786f12072) (w 0x1bbc04988c90006 0x22c2001c315001e 0x3e19d800782a2 0x111a00cc08916ad))) (q (q (w 0x136c14f40518522 0x237c2218d330032 0xbac02888f3120a 0x1bbc10a870f0c4a) (w 0x318c499800f000e 0x12ac57d400f9272 0x19d430881a68033 0x22c47fb835f1956)) (q (w 0x26946324051912e 0x1c3c5728827021a 0x273c42d80510676 0x23cc44b890510fa) (w 0x1bc41a885d10dde 0x24e4631800f07fe 0x1461368caa801f 0x21f45db833b1162)))) (q (q (q (w 0x17e00786f10006 0xd3c4f28ab51955 0x9e41bf8da51a66 0x241443e89bf0e1e) (w 0x6400786f10006 0x24e402f870f0dde 0x17e08c82fc801f 0x11144bb80e70065)) (q (w 0x17547f883c10666 0xc499892f0cfa 0xda40f28cfa8067 0x14443e40798006) (w 0x3c01980791162 0x24e40018c630de2 0x9940fc832a801f 0xdfc38d8055116a))) (q (q (w 0xd4c39940338006 0x2746ef40518666 0xccc23740938362 0x1f4404988b1012f) (w 0xa743738aa90f3a 0x17441a889cf112e 0x1bc443e83d70e1e 0x142049c9330006)) (q (w 0x16c1b788b10862 0x252413a88451956 0x23cc43e84ab0126 0x1bc4377876307ae) (w 0x1460078c630006 0x402c049c70f07ad 0x24e400780511266 0x18bc61882fa801f))))))) (q (q (q (q (q (q (w 0x2ac44c08b75087a 0x3045d580b50b9a 0x14612690610816 0xc156805f05dd) (w 0x464225405f89d6 0x142c422809d8006 0x13ac001833311e6 0x141c18988de816b)) (q (w 0x1bbc02f88f301a7 0x79c17e405f801e 0xc37782ad05de 0x25e04b800281c3) (w 0x25c06986c50e79 0x17c37780e10126 0x13c47bf405f801e 0x21b2069cfa91162))) (q (q (w 0x25c4588cab1622 0x17e02f8bb70de2 0x20d2046c08d001d 0x142c41b8849175e) (w 0xbf447240e191e6 0x23e404d85070232 0x38204dc4eb0006 0x3c377809b016a)) (q (w 0xe3c0d688f28137 0xc24199887d11de 0x1bc41a8809b013a 0x3be400784eb0006) (w 0x24ea04dc6ef00be 0x413444d886714ca 0x4c477c8c490136 0x25c7f9409b80be)))) (q (q (q (w 0x26c046809300be 0x23624c886280bf 0x34a049c26d0005 0xbbc16486f11032) (w 0x26e00780030ec6 0x22c42858cab1065 0xa2446b409d9f52 0xfcc04e881909d2)) (q (w 0x1c3c00187630132 0x17c049809b07ae 0x3c37789b109d6 0x26c1eb870f1372) (w 0x2d6377805f0126 0xdbc49182131d79 0x1bbc049809b016a 0x2d602f80030ec6))) (q (q (w 0x26c4a480970139 0x2d437886ef0126 0x3e02f800f0006 0x17e47c850711c9) (w 0x22aa007c00f1271 0x26e5888fa30bd2 0x21ca04ecba51241 0x2d643d888305ea)) (q (w 0x212c42182f51075 0x27647980b5013a 0xf8c4bb81df005d 0x383a05ac00307ee) (w 0xc19982bb12ee 0xc3958c5881a7 0x42dc1cb819481c3 0x2b1c7468cfb02fe))))) (q (q (q (q (w 0xdac0e880030666 0x2d407087331a8e 0x7c00380030666 0x27600786ef013a) (w 0x27205acb1119a9 0x9ca04ecbb70de2 0x65c03787390f72 0x1c3c4908559119e)) (q (w 0x384707406f863e 0x3c070c0030666 0x1ce433a84d481e7 0x3cc04e88ef1fe6) (w 0x24cc6358ff6821b 0x324c6388d7a8233 0x21b441a88930fd6 0x1e743fd80b51122))) (q (q (w 0x103467b89bd0cfa 0x4345bd8cd50e22 0x2741ff80f31242 0x276377800f063e) (w 0x1d40fc80df0c75 0x22041258cf514ce 0x1c6c535889b1092 0x1d61a8800306fe)) (q (w 0xbac47989211266 0x274377800f063e 0x276378809d1826 0x1894175806f11e5) (w 0x40ea037c00f0dde 0x34a05ac92f0cfa 0x1d4479406f80de 0x248417586ef063e)))) (q (q (q (w 0x1bc4499800f00de 0x2aa407c844c80df 0x3f7203ac70f0ab2 0x1be037809d001e) (w 0x4ea03ac50300e9 0x351a04ec0030666 0x1d447940d392ee 0x3c49082eb0dde)) (q (w 0x1e643f1803280eb 0xd8c4ea909712da 0x2b2436d86e10b8e 0x2d4281867d1252) (w 0x27406988f3125e 0x273c43e80750dde 0x3c49082eb00de 0x3cc43182a70016))) (q (q (w 0x4132019c6f1112e 0x24cc01989310c92 0x3402019c89700ae 0x42658091078a) (w 0x5b44c18bad0852 0x1f243c387b10622 0x1e643ce8cf514ce 0x289412689bd12d6)) (q (w 0x16c38881b119ee 0x1e483b4001856a 0x21f447980011162 0x1bbc18f8921108a) (w 0x60198279001e 0x237a02bc0790065 0x10240ab8905023a 0x402c47989210146)))))) (q (q (q (q (q (w 0x22c4388879f0dde 0xb24007837f00ae 0x41dc00180330002 0x18ca000c9330de2) (w 0x53c22080250cb6 0x206c3be88050656 0x1e643ce87850fc6 0x2f5c26586e1095a)) (q (w 0x1c6c06f8b9d17b6 0x2e94386800306fe 0x24e2007c1f900b6 0x35c400140018002) (w 0x2c400140258002 0xf4409588f28067 0x9400080331df2 0x156452e40338dde))) (q (q (w 0x15e49088f3108a 0x401987511c01 0x12ac02b406f8006 0x5dc0e386ef11e6) (w 0x4019887d07a2 0x1bbc21940578006 0x15c2cf88b1049a 0x1bc77c8747189e)) (q (w 0x1d4439a8033004a 0x6000800310fa 0x265a012c3150de2 0x1974207403381ce) (w 0x15e00187610d1e 0x13a2037cd750049 0x36b411c90750b7a 0x3c0c31e849f080e)))) (q (q (q (w 0xf5c001865d0d26 0x56403782490126 0x56a03ac0250006 0xf5c38788f30956) (w 0x1d603780751df2 0x1d203cc8190005 0x427c00140758126 0x24403a89388123)) (q (w 0x32dc11c4075804a 0x83416d851f05c6 0x1d204ec0030282 0x1d6012809d0dde) (w 0x1a4c7288c290d91 0x9404ec65d0006 0x25cc00740b180ea 0x3c042d187f30102))) (q (q (w 0x225c4988845139e 0x1d401286a51242 0x372007c06f06a2 0x21fc71f8d211552) (w 0x3c3b8887310da 0x33477c80250122 0xb1c087400f80de 0x23ca069c0030ec2)) (q (w 0x2c418a80d3001e 0x24e403a831f004a 0x9a2007c0250122 0xc3b0865d0d26) (w 0x34e62c80028163 0x1d84069826d174d 0x1d400780b10006 0x24449c802500de))))) (q (q (q (q (w 0x2c404e400f804a 0xfa203ac02500ea 0x24c47fb8a87069e 0x3c040488a85125e) (w 0x1bc03a81230006 0xc012800f041a 0x1bbc01280911272 0xf7c039400f8de2)) (q (w 0x1ce58887ea80df 0x410a03ac95b1011 0x1ccc2ab8cd706be 0x185c4e98439135a) (w 0x1974124876100ea 0xc5400786ef00ae 0x22c404980030de2 0x22c403980e1004a))) (q (q (w 0x3c04986ef01c2 0xd0c349844880e7 0x19741e084450cd2 0x41448240758006) (w 0x25c387838f11e6 0x1cc0ac807503e6 0x1bc43778315001e 0x24bc0498003004a)) (q (w 0x1a02bc02500ae 0x24c001876118b2 0x2b043a04007804a 0x1b9c3f584a906be) (w 0x1ba039c7351df2 0x1ca037c0030ec2 0x1bbc1c788b11aea 0x94049800f0de2)))) (q (q (q (w 0x3c4828057189e 0xccc0db844480af 0x66c42940738006 0x1cc6ba8019120a) (w 0x56403780570dde 0x3c0018093000e 0x427c49c4007804a 0x940018007001f)) (q (w 0x664a4831e800f 0xb9401c843f12d9 0x49c6598541119e 0x34cc2ac84ab0726) (w 0x23cc38787390d0e 0x23da01cc00306fe 0x435280390346 0x18fc0f288b08073))) (q (q (w 0x1ce433a80390cba 0x244003870f0f3e 0x24449c89210002 0xe64908c5b0002) (w 0xfa418080e71381 0x22c41b580030666 0xf4400080030f3e 0x637780070072)) (q (w 0x13242628bab01d5 0xe625582e5172a 0x2812000c0010629 0x202bc31f0056) (w 0x4fc69e40018de2 0x29742ab842d1382 0x23cc00183330ec6 0x211443e88f30956))))))))) (q (q (q (q (q (q (q (q (w 0x1ec09c80f680df 0x300c3e0804701b2 0x13245d582670976 0x29742b1855f172a) (w 0x93402d850b0956 0x21f447988b1008f 0x2342d5800306fe 0x2114000806f000e)) (q (w 0x16e00388631262 0x241402880791161 0x8446f8a5f0a0e 0xb2425582e306c2) (w 0x21f4498889711e6 0x5043878763000e 0x218c000800300b6 0x7c460a4051800e))) (q (q (w 0x128430480770b22 0xc0a0876306c2 0xdfc023884480b7 0x11e00180010b56) (w 0x1df202dc53100b5 0x2df43c8878d010e 0x3045d583c5138e 0x17342e5835f0072)) (q (w 0x237c283870f153a 0x1414497804700b6 0xa8c5f740398002 0xccc13c8763000e) (w 0x34f2023c0010006 0xccc023805b8282 0x273c47980391162 0x43b1887d1262)))) (q (q (q (w 0x14413c83510006 0xa01cc00710c6 0xab2007c039001e 0xc1eb82ef06c2) (w 0x317c81540398782 0xdbc77f4047800e 0x1d8c22289c1027e 0x28bc5ef40518006)) (q (w 0x9940b38579060a 0x9345d58bc704c6 0x1c6c18489ad08a6 0x1cc45885ab0006) (w 0x13942f5406f8002 0x1b042f785c307b6 0x9041d08a57043e 0x225c09f8505125e))) (q (q (w 0x111402881f11382 0x21f449888f300de 0x313c1e080030ec6 0x3c023803900e6) (w 0x218c00783d30002 0x32da007c315000e 0x197400182390b76 0x147c1d982de8073)) (q (w 0x59c02a88450efa 0x2eac1328c730f22 0x93483080c1151e 0xc2422984eb0956) (w 0x197439982390072 0x25c4588ba300ea 0x424089390ec6 0x3cbc1d040398006))))) (q (q (q (q (w 0x327c2c882470b7e 0x197443e88f30072 0x1d8c0078ba3008e 0x1c43180030002) (w 0x637886ef004a 0x449b4003861a 0x3e00081f6800f 0xc464818d126d)) (q (w 0xed41de40258002 0xc6d281628073 0x39c57c82ec808f 0x156254804680a3) (w 0x2aa037c00312cd 0x2112039c0030956 0x182436740759a56 0x18244a240778942))) (q (q (w 0x1ee19f879880f3 0x105a043c0fb1cf1 0x1dac82d408d8d2e 0x1146a388b08123) (w 0x24dc01f80938c8e 0x233c71140978002 0x24dc490895b0ab6 0x400189050962)) (q (w 0x2c63b5805a813b 0x4c065826116e1 0x1f0403780b1108a 0x237c3ca89810fbe) (w 0x1c8c03c8309064a 0x156c2b285671242 0x24dc02287211162 0xc1bf88631266)))) (q (q (q (w 0x2b3c490406f8002 0x24dc0378b9700f2 0x2322037c0011266 0x24e404b806f161e) (w 0x1be000887d126e 0x191c01f868f1c75 0x191c21a40c18c16 0x34e0018acf0ab6)) (q (w 0xfc09b84670945 0x182c83540d98c8e 0x15945df898281bb 0x53439084251552) (w 0x24c40008003126e 0x225c49b80c101ba 0x27206fc0011d52 0x248449b89050082))) (q (q (w 0x143406940418002 0x2484020868511be 0x21f42e8824901be 0x24cc3058939126e) (w 0x4162020c00100de 0x24cc00180250a9a 0x21f403789390082 0xdac0f280328083)) (q (w 0xce6a3865f15f2 0x1184029805b1089 0xc94193817508ba 0xebc39087230612) (w 0x1e446f80451162 0x24dc25e85ab0ed6 0x16e000800310c6 0xc6d289bf1305)))))) (q (q (q (q (q (w 0x271459b822880df 0x30e40308b71015e 0x1bc51a84b502ce 0x2484482895b046a) (w 0x1eac3ca87df0f1a 0x225a04ec0030f06 0x34b455480cb00ea 0x301c49b40af8006)) (q (w 0x1d206fc0010006 0x8d444b8261166e 0x24c406f8aa9015e 0x27411988df0066) (w 0x1c8c19287950fbe 0x12f4390856f0ae2 0x24cc1d7892106fe 0x1d60008003126e))) (q (q (w 0x271424280a509c5 0x1eac61c80610452 0x1e343c18a35096a 0xc9c544856f00de) (w 0x256c5458723064a 0xc4908937120a 0x2e5c30282330002 0x1e7c45883af00ea)) (q (w 0x24dc499886300b6 0x3c020887d097a 0xed4322405b8002 0x2a2c150809a80df) (w 0x4dc1c7888b0946 0x191c01f83af08ce 0x256c75482490c16 0x4fc0f4807080eb)))) (q (q (q (w 0xa141d081831342 0x5d4042834f08a6 0x22fc544884519ae 0x24143918309064a) (w 0x225c124860b097a 0x1dac2d58ea9139e 0x3c04689370182 0x1c61eb80010006)) (q (w 0x15bc11e8485197d 0xc94544873d104a 0x1c8c0e780431556 0x256c0a88a8b00ea) (w 0x24dc1bf85d1120a 0x1c44908ea9112e 0x10e00080031266 0x2aa40198c071261))) (q (q (w 0x8cc06c8ce71162 0x225c03889210086 0x24cc30582491d52 0x21f4007805b126e) (w 0xce00080030082 0x128403b80a70da5 0x1b42020c68f0c12 0x2d1a021c63f0422)) (q (w 0x18f402186091852 0x191c01f868f0c7e 0x16e02288b08087 0x24dc464809712e1) (w 0x4001803310fa 0x191c6a340339272 0x1d61b58e0680e3 0xc32985650e41))))) (q (q (q (q (w 0xc520807480ef 0x1d403d88c880eb 0x1dc458878d20ee 0x1c022814d1a0e) (w 0xc019887d053a 0x117432486ae80eb 0x3cec7aa815f064e 0x341c352800f097a)) (q (w 0x1ee00080030186 0x114c339836b1f5d 0x1c8439188c902ea 0x22c46a3864712e2) (w 0x16ac68386a51956 0x16ac03d80030002 0x1d4019887d097a 0x405203dc007001e))) (q (q (w 0xca04bc4930a1a 0x1c4391409ba0ee 0xfec1808309013b 0xec439e90c3069e) (w 0x25c4c140a78006 0x237c0388a890ade 0x22c41d289bd014e 0x341c03d809b1242)) (q (w 0x1a9443e800f1956 0xc00380750066 0x8c45548ab880f7 0x225c35786b50d02) (w 0x23241938d4b08ba 0x191c39089710e46 0x11468388b11a8e 0x1c019887d097a)))) (q (q (q (w 0x1d42d5807b0352 0x25e001809b001e 0x26c04b802d013d 0x2a2a04bc07b0066) (w 0x28ea04dc6a50c92 0x1c439089710ef6 0xe9445880a711be 0xc49080451a0e)) (q (w 0x15bc4c0844c80e3 0x7fc5448d07112e 0x2a2c33a86a71556 0x17c404f868512b6) (w 0x25c04d892100e2 0x1d4003807b0352 0xcc352887d001e 0x92019c9390006))) (q (q (w 0x1c6019887d0a4a 0x24dc022809d1161 0x120c7a280030002 0x24dc019887d00e2) (w 0x156c0af40718002 0xf4449b80711242 0x1d600080030066 0x156c43e80930e41)) (q (w 0xf4449b80711242 0x4001803300ea 0xdc6a0878c8067 0xcc404840378006) (w 0x79486f407195f2 0x289a03acf27093e 0xed45cf407b869e 0x1ce48618675006a))))))) (q (q (q (q (q (q (w 0x64c15840358006 0x24e02885fe8123 0x10ea04bc0511651 0x4d204dc3f90cbe) (w 0x16cc2d78285015a 0x16ba04ec1890366 0x276401e80610a22 0x2a2422f809d02da)) (q (w 0xe944c181870ade 0x1efc4b587c90f4e 0x2aa43c980050f32 0x449b86e713aa) (w 0x7ec537409d8006 0x273c04e832515b6 0x21f400784bd112e 0x449b8033125e))) (q (q (w 0x26c0288fc4813b 0x25ac01a8778813f 0x27455485c70b92 0x1a94829809f112e) (w 0x22c400784d906fe 0x24bc4ea887d008a 0xc49c89370066 0x144409040358002)) (q (w 0x302422f8ddb0b66 0x156c56781251d5e 0x21f41d289d5006a 0x24e43528033125e) (w 0x4001837f126e 0x29403d8300806b 0xf403085111b66 0x15bc0b68a8913b2)))) (q (q (q (w 0x260c3d387c9000a 0x2754554896b0f26 0x40018937074a 0x225c4e786e702f2) (w 0x26c028809f1d06 0x3c25e80451162 0x24dc019892f10fa 0x1600080031242)) (q (w 0xb6c0a980670121 0xa1201ec5170036 0x174c44b808100fa 0x1404f86e10dc6) (w 0x21142fd84d920a6 0x275443e80451162 0x17c473d83cf007a 0x24bc490800f006a))) (q (q (w 0xc49c89370066 0xf41a380d30002 0x17c473d83cf0492 0xcc497800f006a) (w 0x449089371272 0x26c0288344800b 0xd425882f8806b 0x114458873d069e)) (q (w 0x24145458f010d06 0x24bc43e800f000a 0x24dc49c86a50066 0x1600080031242) (w 0x279c4588093112d 0xc49c90531bde 0xd600280331192 0x232401a855b1a2d))))) (q (q (q (q (w 0x24dc43e8921000a 0x90403a40058002 0x1ce439e8675069e 0x114458800300e2) (w 0x1449b893910fa 0xc39c40058002 0xcc0028142806b 0x438444b40059272)) (q (w 0x1446489391b9e 0x24dc43e80451162 0x1443e80250002 0x422012d09f000b) (w 0x9479c403d8002 0x24dc002800d007e 0x16000800310fa 0x1449c90790e71))) (q (q (w 0x960018033125e 0x1c941b6830915b1 0xf42ad803f0a6e 0x21f402288b11242) (w 0xc49b802507a2 0x6440c2403d8002 0x22443188df0bae 0x1b9c05588851132)) (q (w 0x1e440078897139e 0x12c46838077029a 0x24cc01e859f120a 0x21f4019892f000a) (w 0xc01283d1126e 0x217c026400f8002 0x21f402288b1001e 0x401e8025126e)))) (q (q (q (w 0x942cf803c801f 0x8bc06780c4808b 0x98c05584571cd6 0x12c47e8827d0dce) (w 0x25c40688045120a 0x16ac00788c91e8a 0x1e0c4c087c5007a 0xf4403b814d0f22)) (q (w 0x24cc0988d07004a 0x24dc43e892f000a 0x1600080030066 0x1c8a007c00110d1) (w 0xc39040258006 0xf600081d68067 0x2282022c00111a5 0x410140618002))) (q (q (w 0x1c6000820680cf 0x150203ac0030e79 0xc39d407b8006 0x20600189c480fb) (w 0x1b9a044c00313cd 0xc5eb40918006 0x27600189d48137 0x321204fc003137d)) (q (w 0xc6d140a58006 0x2ae00189bc814f 0x221a056c0011e75 0xc6d440af8006) (w 0x31600190588183 0x6aa067c0031afd 0xc02440d18006 0x34e001819e8093)))))) (q (q (q (q (q (w 0xff206cc0010791 0xc53f40df8002 0x39e000834881c3 0x209a075c0030845) (w 0xc40140f38006 0x3e6000883881ef 0x18a07dc0031b49 0xc80040638002)) (q (w 0x42600189aa820b 0x57a063c003018d 0xc6cf410d8006 0x46e001811e821f) (w 0x301a08ec003119d 0xc01d411f8006 0x136000804c8077 0x572000c001061d))) (q (q (w 0xc4ee41218006 0xe00184428247 0xbfa092c0050629 0x47c089412786d2) (w 0xd408e809b104a 0x41c461411f8ab6 0x364c5438c088257 0x4d675788f6825f)) (q (w 0x4082097c12f1b31 0x2384699809d06e6 0x116403d41378ac2 0x156c4784139806e) (w 0x4f614b8bc08277 0x49609282b51089 0x21f4705805b000d 0xd44002405b85b6)))) (q (q (q (w 0x317c002405b80b6 0x21f4092805b10fa 0x2d5c078845080b7 0x7d401240f18246) (w 0xa12092c6550d62 0xa04048867f0116 0x1dc4c1408b8312 0x41c4484077853a)) (q (w 0x158447840919126 0x1d20a1cacf0066 0x118402941479846 0x14e329848f0066) (w 0x8ac01281f9166d 0x51c4c1414d8caa 0x14e055801300a6 0xe6407e81010195))) (q (q (w 0x5340098053016e 0x16c18a401389fe 0x16e1978af680a7 0x4e009812d0045) (w 0xc5402990390009 0x12011c25d000b 0x156c08940538de6 0x24e449083470157)) (q (w 0x1e6401d40b78046 0x3b9c28181128077 0xdfc49c892111e6 0x14c5e7802300a6) (w 0x1a4c36a40cb800e 0x20c3b58647007e 0x118c4c140fd800a 0x158418c8317098a))))) (q (q (q (q (w 0x34746f584ab19ee 0xf5a080c92f07ae 0x211428581011c8a 0x40600282c1105e) (w 0x23cc08090790069 0x14c49789391162 0x15cc09740358196 0x23cc08489b70182)) (q (w 0x24e446488b1169e 0x1c0298035125e 0x34740e18d1a806b 0xd414940cb8046) (w 0x4061a78074806b 0x4b62ba83190731 0x1fc1d686930c79 0x24cc01289310c8e))) (q (q (w 0x11c0b8831704b6 0x248404e812d19ee 0x41c09b84f10952 0x22c4482805311e6) (w 0xd4160892f1272 0x1c149800506fe 0x11e1aa80c0806b 0x2a1c6c984651811)) (q (w 0x23240238f9b1b32 0x2d3c0848b4f1162 0x1c49c8035125e 0x11e33e8124806b) (w 0xf4203fc0230155 0x30601f80ab8286 0xb4c1c44109801a 0x315c479412f800a)))) (q (q (q (w 0xf4409bc8b1112e 0x340298fc11df2 0x14c0844147806a 0x53601f8a208213) (w 0x1c01a8147001a 0x53e1558004828f 0x156c4798a630fb9 0x237c490803507a2)) (q (w 0x3e6a0a8c053140a 0x53c0bb41538536 0x5440a7c0050022 0x28c01a83d102a6) (w 0x54e3ee88f882a3 0xcda0a8c151000d 0x96410082f10756 0x118c3c8838d00e6))) (q (q (w 0x7f42558d1b098a 0x156c64589a911e6 0xc7c49781431242 0xd41e880531162) (w 0x37b2039c00702a2 0x380420a839d0612 0x5463ae82c106e2 0x56600282170021)) (q (w 0x175a0a8c1510009 0x4dc4828185010a 0xd2c4978845112e 0x1cd40ac81510b3e) (w 0x14c039803507a2 0x22644974085828e 0xf442cf890511be 0x1ce0428073006a)))))))) (q (q (q (q (q (q (w 0x1cc042c34d1f35 0xd6029803507a2 0x54a039c1d30fb9 0xd4003405f80be) (w 0xd41798176806b 0x228c0488894828f 0x5661ae80348123 0x23fc4548b111121)) (q (w 0x51a0adc0330ac2 0x109a0aec03500f2 0x57e002819d0586 0x58a0b3c0f301d5) (w 0x230c4608cf70952 0x40c4588d99062e 0xfc7cd8245004a 0x5ae48088a882d3))) (q (q (w 0x24e41138a4b1619 0x70410d816b168a 0x1824179839502d2 0x10402981590942) (w 0x5a601a814702ba 0x5ae3238b4b0489 0x5a20b6c34d0065 0x5660ae815902d6)) (q (w 0x12840ac875905ed 0x24e20a3c035028e 0xb041ea41599952 0xa4c01a815d800a) (w 0x22bc654892682d3 0x4320b5c93900fe 0x158408641759dce 0x14c0a8814282f3)))) (q (q (q (w 0x19601183d100ca 0x21144828303112d 0x86433641519242 0x1a6c6f4817f8286) (w 0x50a0c1c3d10906 0x60c0c2c03f0a4a 0x4320c1c3d107e6 0x5442418187869a)) (q (w 0x4402983d10306 0xd40a3816900ca 0xb0c0ab4011800a 0x51c4994065800a) (w 0x5441f0842a82a3 0x19400888b11fce 0x52c7504151806a 0x51c1a0414b956e))) (q (q (w 0x2120a3c01102a2 0xf44008815180a6 0xf441494011828e 0x3ff20a3c03502ba) (w 0x1a3c31e863f15ce 0x31a0abc011006a 0xf5c1e880670086 0x55c01a8053028e)) (q (w 0x1ab2063c1471736 0xbc105824303ba 0x2cc017c005067a 0x1c4253805d067a) (w 0x1761eb800507a2 0x12059cb111139 0x23220abc3410772 0x3f9c4998b4f036a))))) (q (q (q (q (w 0x2f3a0c1c8b11272 0x51c0ab805307ae 0x60c01a8011018e 0x31e1e880c7028e) (w 0x23c209dc5610275 0x2da08fc8ff023e 0x281408f87dd0146 0x47e00880350ba2)) (q (w 0x31c08f80831fa5 0x14c84f86a506fe 0x427c1498005006a 0x28dc36189988107) (w 0x31c08f876b027e 0xd484f86a506fe 0x197c19e8af900a6 0x191c0ad80050106))) (q (q (w 0x427c06380530106 0x22c465480b28107 0x2542059c0c71272 0x47e06381591fea) (w 0x47c34d812111e5 0x31c13a80531162 0x2ca08fc0350106 0x2ce01a808302ba)) (q (w 0x120c379817f0bcd 0x47c0de80b30d36 0x440418035018e 0x14c4794011800a) (w 0x542059c5610107 0x92008c0c70022 0x342403e40c78612 0x47e1eb8ee680fb)))) (q (q (q (w 0x4fe00881690299 0xd20a3c03f0285 0x4fc1e88011030a 0x440a6403580a6) (w 0x2ddc03e4011806a 0x4400340358f1a 0x7c0b98c808023 0x67475084091d5a)) (q (w 0x6203ec0050586 0x14c02b401980a6 0xd200cc019000a 0x3d742b7831719ee) (w 0x322c086802501be 0x106c0024035807e 0x15ac04e88f481bf 0x1bc086803501f2))) (q (q (w 0x8646228221044a 0x210a01ac36f04a6 0xd2037c861057a 0x37c037800500a6) (w 0x9b44588011052e 0xd3c69988fe806b 0x28c02984d10fba 0x1a9401a8005016e)) (q (w 0x36201ac01906fe 0x24e4037c11b1622 0x28c02988b106fe 0xaa44908019006a) (w 0x225200cc0350022 0x5da01ac861054e 0xaf443140198032 0xdbc0f540b7908a)))))) (q (q (q (q (q (w 0x3f43b580250612 0x36600c80050492 0x3f61a780751271 0x364154801912c2) (w 0x20bc05b40d98022 0x4406c82970032 0x90408083a28237 0x2ce41db8141027f)) (q (w 0x1dac00882970236 0x6600380d90032 0x11602282b9001d 0x6600c81291271) (w 0x1420c86170129 0x1f7403f88f0812b 0x4414b83d480ff 0x23ca08dc01901b3))) (q (q (w 0x88c03e41298fba 0x1f6002815f1d46 0x4403e841b01c9 0x1f6002811b0032) (w 0x140a5c60b0295 0x534159870082a3 0x1f40a8804506ba 0x4408d82970032)) (q (w 0x1f66ba8018808b 0x3e00782a700c1 0xdfc029805700dd 0x2ce405183b71162) (w 0x11403e8035001e 0x1a030c0050022 0x6402980dd02ea 0xcf434b8adc80fb)))) (q (q (q (w 0x1dac124860b03aa 0x32450140dd800a 0x1dac06e808d003e 0xa5c305824900fa) (w 0x6600280190022 0x3c00fcb110121 0xa5c09f407d876e 0x1840a0876b076e)) (q (w 0x11400880191672 0x66008804500d6 0x9b400c81191271 0x33dc0b88932808b) (w 0x24e40808ea280c3 0x112035c005008a 0x3f34074408d8626 0x17401781150216))) (q (q (w 0xcf41ec804f0072 0x3fec31e402f800a 0x31c0274039875a 0x5d401780390c8e) (w 0x1ac02b837f02d6 0x64046804500a6 0x441548007000a 0x7c458402f80d6)) (q (w 0xbc02980071272 0x18200fc37f00d6 0xbe003893901e6 0x24bc49c907912e5) (w 0x2fc0414039912e 0x17600280a1008b 0x7c47c87dd07ad 0x14c00c805d0146))))) (q (q (q (w 0x18465483d680c3 0x7e49c801f1162 0x1f8415f80031209 0x34c09687951302) (w 0x8c4998c8711e6 0x4445889390007 0x7c00340618032 0x7c0308006803f)) (q (w 0x14c0d4837f0146 0x7e008826d0552 0x18600289910055 0xd2035c13d0021) (w 0x2814035800f00de 0x7c1bf801100c2 0x28c02988b11272 0x23cc0838000806b))) (q (w 0xf5449c8921120a 0x22c400f807d052e 0xd41bf80530032 0x7c00880b70022) (w 0xbe01788f28003 0xbc48289490071 0xbe02980191162 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1144037463607951481),(1,326706633393173481951968679725816623726616),(2,180),(3,124),(4,6678424001447147511899),(5,16107503721),(6,17114734827),(7,819747499480653881),(8,12483239992),(9,778601281918526991992998981229389146971277493676840132633),(10,18611301549298688783222800737613627416),(12,139654151487609),(14,16118471637792135312838253804884525077),(15,1144020420707819641),(17,53),(18,8389492796),(19,224855228514332),(20,38388006967746843095081005),(21,76774206005941379622183033),(22,129208120058025),(23,9371981923474103017593),(24,449219582158053861307160329655697751113749),(25,8389492828),(27,38388006922703698183856172),(29,37782510927667112477720606),(30,141303352131776),(31,15704498285),(32,8892393622248183570633),(33,9445818460258113134701),(34,13422764121),(35,4686036006805034557485),(36,309521583996816490511754338359),(37,116558635663509),(38,140203437547703),(39,4868365159487937339417254643966105),(40,1085496715363180634),(41,213),(42,314474553374857977425467637788),(43,628941247625160380931176865881),(44,3357703784917094342681),(45,1058452028056363181),(46,869287647083700313),(47,594275299304682753263051431960),(49,128654135631929),(50,127007083389097),(51,141304291655872),(52,563003285641371677),(56,141304291786976),(57,4868308207290895715095904451731480),(58,1040446),(59,38388006967739692309790748),(60,1085494518890438849),(61,50583642456138),(63,4543784676182638139436837152227352),(64,572010484896227360),(65,84),(66,954868686602084443),(67,32946032777861764011687969),(68,8523358263),(69,2454451367623780575111230779703337),(71,14757782585029880373266),(73,1085496715363410010),(74,72846082634999009220173913),(75,1085496715430551642),(76,1040448074303078489),(77,572010485164736591),(78,8523669583),(79,572005537026818127),(80,905329640121639065),(82,68727060570157),(83,68725181521949),(84,16107765865),(85,1148541064509890668),(86,16108044397),(87,1080990367292506239),(88,8892344059559652319385),(89,8389369947),(90,69519949999358571793154146),(91,92369178271801),(92,4464575984432985858089),(93,8301904130714000335001),(94,855784545655660693),(95,109959283679317),(96,1148546562874048637),(97,11275214953),(98,12886392959),(101,309512516130751106265450496044),(102,126457259958377),(103,495455339820146730),(104,131957099831388),(105,68727060734029),(106,4132561623149070229532),(108,1040437629278412921),(109,2292167328366598176369898273734683),(111,14429905049),(112,8523751527),(113,1058449279075852442),(114,864783497633407033),(115,954868680360681536),(117,314474552858335627613573578782),(118,2576175537016149575729394666184748),(119,123155503611969),(120,698234755742080549074697379898),(121,572023678968701007),(123,8523358239),(124,1144037464882528349),(125,572005537026818079),(126,2080959),(128,1564799),(130,562998337772101661),(132,140203907612797),(134,15704498268),(135,562985691307679776),(136,37781809897341970301567004),(137,38388006895682650980745268),(139,4612231016111217008713),(142,572010485164736543),(143,968390476506570842),(144,1071985912319795285),(145,50583642497050),(146,563012083211108397),(147,869298094726373546),(148,7821982498785029980184),(149,529896369939520271059822223424),(151,9408924968810079133849),(152,16108011625),(154,1053958869560909908),(155,954865387798544475),(156,2576175537620612517069053873365036),(157,1008922873152905307),(161,1008922873153028187),(162,12885942331),(163,1053965472335110235),(164,77379554359468630784417945),(165,8892371076209278623913),(167,9408848394422274171001),(169,72543371159376535512350744),(170,1044962119492493481),(176,869297544702107805),(177,21104030033894085026360798732511068188),(178,67707668182698231744897113),(179,2576175541247537527344233261137950),(182,116556622037083),(184,4612194971919759925278),(186,128657894572157),(188,128651249803349),(189,112162736873626),(190,117655865073749),(192,7890166852870213050042148180213786),(195,128657088553051),(208,127558852313251),(220,127558852731075),(222,131957033337000),(223,9408924968810616201385),(224,963886881375461440),(226,1144046262452486326),(229,72846082571938719637774489),(230,534855083892254027521979580569),(234,72846082535912671599206553),(245,77380144655278989490167977),(246,66526292647958),(263,8892389092256921264297),(267,1148541612991111321),(283,77077913200373682459181209),(285,140754603040955),(319,38387564200829984893755433),(323,4464404833902042333206),(340,100065759666233),(342,963886881912594521),(343,1349327129357334473412564346538779013470683156),(357,4169428074855586521129),(359,213863535304769),(375,117661972496473),(377,132506655056073),(393,127008023060649),(394,120),(404,22971952030670855738851356),(412,140200686051497),(415,69825095802911),(422,116556621914203),(430,132506654941367),(434,140203907621051),(446,8634085149369357541436),(449,38388007003771790749769793),(456,15435964521),(460,8389361724),(467,508960090381549647),(470,129206375243866),(475,9371765736944067092537),(477,123709890592858),(488,2089050),(489,1032282),(491,15101255770),(501,13624369242),(509,873801142919979098),(514,120959836307546),(521,140203504967873),(525,118209782390937),(541,72846488553451071154380890),(554,105565331120219),(569,968342645603254357),(601,16040059005),(658,140203236532417),(736,15571148998),(816,1085498367852109997),(827,8855491124150112944236),(961,220457182003228),(966,213310356422684),(969,26911293470),(996,3219749),(1006,4612190471619338739736),(1030,118209849516185),(1045,139646366236734),(1069,544983389372342303),(1136,4686036011201940070477),(1197,123159664599129),(1202,864791195288543289),(1210,869299194237984922),(1217,351322555329789980),(1241,1148524020402397338),(1268,130857454854183),(1282,1008922878186299481),(1321,279805884750127966435708051464),(1323,15571148991),(1373,855785096552431639),(1374,72846562326919315621159088),(1379,1058450378654703779),(1383,68726725288027),(1404,132507057873052),(1414,69827377872958),(1420,7896161332234021961792),(1428,12617998490),(1435,4464440855001540362265),(1436,819747501359702073),(1483,109962438058089),(1513,131957099847791),(1585,17047617770),(1591,4612194985665399988265),(1594,414381199403425860),(1606,1747465382480584763),(1647,1085496718316462281),(1648,4685765759488022167590),(1654,396364601669165085),(1659,8523309087),(1660,869299194237984938),(1672,396364601467985993),(1677,562999987106652180),(1678,68725584339004),(1695,15839617191),(1699,129758144553147),(1704,15571148971),(1715,4132561623149070090268),(1722,16175128745),(1726,112162871140533),(1730,15571148977),(1731,4685981949864469717065),(1735,572025879401341013),(1765,3837197517698202148902),(1769,445906946550833172),(1771,1148520721666203814),(1779,117658147291287),(1781,69825901322319),(1782,131957099831356),(1797,102816686727337),(1825,100066833408057),(1826,572025879401291861),(1852,32946032777861764011687964),(1853,126455112474729),(1865,7932915187347213328423),(1869,56826302738952798155849876),(1882,83571004612693),(1907,123159530414173),(1920,128658296529007),(1945,1053968769528283263),(1951,105564391481393),(2022,7121289988698977624212),(2049,633893007081312119729128022171),(2054,11476992165),(2067,8486466160783004581977),(2079,8486367065098930667583),(2084,9371999958215457046632),(2108,139654083764327),(2137,819703516532195353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2444153 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xba01accf702e1 0x9c41cd403981b2 0x1452b8d850342 0x147c0dc80d7039a) (w 0xa5c01780010282 0xac0de80210022 0x1400c801f0072 0x224c6c380348003)) (q (w 0xa9c448889d111e 0xac0008003055a 0xe445883b7001e 0x14c1bf80110146) (w 0x2dc0028019003e 0x24e2000c01f0022 0x64588001028a 0x2001c13b01a1))) (q (q (w 0x304000400f8672 0x4006812f000e 0xe9c0c0401980a6 0x4dc06d8c8d0b8e) (w 0x2484497889711be 0x23cc31286530caa 0x281409d80030286 0x41e889331162)) (q (w 0x158420980d08007 0x41e8800311e6 0x28400c8053001e 0x45c46f4003800a) (w 0x41e8805f1242 0x40018525003f 0x28400c80a300a6 0x3c1548007000a)))) (q (q (q (w 0x2ac00040038022 0xc008800d00c6 0x7a007c00100a6 0x14c051800f029e) (w 0x85c721400f8002 0xc0008011001e 0x4400180b7000e 0x1bcc04283d08007)) (q (w 0x1c00280030002 0x1419680968003 0x14407e89748007 0x1f74007c0050002) (w 0x23cc50286a502ea 0xdb43ad90028023 0x14124832d1366 0x6400880068033))) (q (q (w 0xcb405180a103aa 0x1400086f305aa 0x3a6c69f80bc8023 0x5d402d8ac715f2) (w 0xac1b481610176 0x8dc16a86f3065a 0x7e00280010022 0x1bcc19680b11409)) (q (w 0x23fa010c0050002 0x5d400787dd00fe 0xe7a007c6a506fe 0x3c0a0876b01fa) (w 0xcb4051801f0042 0x4411b86f305aa 0x3e00380050002 0x14196804f1a8d))))) (q (q (q (q (w 0x24842b581128023 0x284502893911e6 0x14011837f0de6 0xf940708014803f) (w 0x24e404f80fb125e 0x237c1eb89050952 0x23cc0d480a30022 0x7c02e85ab0152)) (q (w 0x28400780010de6 0x4944994011800a 0x15d42b9832917a6 0x4449c810d1bda) (w 0x1bcc479837f05d6 0x3c05080a90002 0x3912008c0050046 0x237c1e280cb0caa))) (q (q (w 0x417584c51272 0x17c05f85610956 0x23cc1bf80a30022 0x1400780a10de6) (w 0x194c32a80ca8023 0xbac502814300be 0x1d740a440158002 0x441e8836d002a)) (q (w 0x3c196837f0146 0x437988f30142 0x49a008c007000a 0xcb41b4839d0422) (w 0x16da00ac00505aa 0x124c1cc80d3010e 0x248477389331b1e 0x237c011800105d6)))) (q (q (q (w 0x54015805711e6 0x1bcc1bf893900e2 0x56002800f0002 0x405d802b017d) (w 0xd8c4c1401f800a 0x351c497827f0596 0x24ba010c6470caa 0x11c6e5867513d2)) (q (w 0x84012832918de 0x237c00581bd05d6 0x24cc0698863054e 0x15d444b802b1272) (w 0x4400a80bb11e6 0xdfc00086f3001e 0xca2010c023000a 0x846f68bd3024a))) (q (q (w 0x24e400582eb0aea 0xdfc479893301a6 0x44000800f0de6 0x2d2010c0050046) (w 0x39e46a380ff1ba6 0xe64019810d0c8e 0x24e449980d30042 0xdfc17588f3003e)) (q (w 0x2ec007800b0de6 0x140088001002a 0x1b4004400f8046 0xdb467c900d04ee) (w 0xb5419683d11366 0x3c0034009800a 0x2600080110012 0xdf432f85570875)))))) (q (q (q (q (q (w 0x41848d7d0732 0x404180400f800a 0x1b3a008c00100a2 0x35f424e865f0966) (w 0x14459480050002 0x3c00840158002 0x17c40aa80cc801f 0x5d200fc00505ae)) (q (w 0x14c49c8021801e 0x1416b814a8057 0x72c00f80932092 0x14000802b07ae) (w 0x23cc04a817c803f 0x5ea015c0050de6 0xeec017c405075a 0xd6002820f00a2))) (q (q (w 0xc842548d1101d5 0x24c446f890501ee 0x31201cc8f31192 0x13e49c80478012) (w 0x4a200fc007003e 0x1bcc35280a302ca 0x15e002801f0012 0x24e402dc00908a9)) (q (w 0x4a202bc01f00ae 0x158463a405d8146 0xefc37988f30056 0x1284298801b086e) (w 0x15c00f80050c2e 0x1a94022805c8037 0x7c00d80050de6 0x4ac463401b800e)))) (q (q (q (w 0x860298020803f 0x14162880d12b5 0x1a9402980a30252 0x8649c802100b6) (w 0x3ccc015c051005d 0x25a017c0050aae 0xbc1cc810d0612 0x274076402f8002)) (q (w 0x232449789310642 0x944798573008b 0x15e0008093007e 0xe6408683090021) (w 0xd7449c801180ae 0x1202bc0530012 0x3dc075402b8056 0x216c0b3405b81e6))) (q (q (w 0x225c48289310642 0x9400488f31192 0x42ab802b007e 0x434323804080bb) (w 0xbcc02e80418066 0x24e40048053005e 0x241202bc02100ae 0x7f401b88f311c2)) (q (w 0x70481380330732 0x240518129069a 0x23fc27887dc806f 0x14c06f80371222) (w 0x15c35280a306ba 0x1e4c12b808e80bb 0x37ac1ac8ce1050e 0x24bc44b8e93067e))))) (q (q (q (q (w 0xdc26c88c910c6 0x1400489650146 0xdc1a68040806f 0x17402989390d4a) (w 0x6e010801b00ae 0x24c01f80390049 0x14c49c82ad0002 0x6c010800907ae)) (q (w 0x1420d82ac8043 0x8402980a30252 0x24e4023801b0d4a 0xeec015401b800e) (w 0x158409c903e8043 0x391468e81fd0956 0xe60298146806f 0xd9400381090035))) (q (q (w 0x1200dc01b0002 0xb14002404185ae 0x15e1618004808f 0x1202ec32d0009) (w 0x8c0b7405f866a 0x18e011832880c3 0x12035cfcd0009 0x33e4002406d8132)) (q (w 0x160f5800480df 0xd6415780230039 0x225a00ec0a3054a 0x47404d801d01be) (w 0x2484464856b0a06 0x241e8893911e6 0x1da00ec05309b2 0x54c08e81430caa)))) (q (q (q (w 0x2484464850300d2 0x24051893911e6 0x51a011c13b0036 0x14c00e80230476) (w 0x2400d803d0002 0x1ec22c8782803b 0x12c407a87bd03fa 0x2b3c09180f10732)) (q (w 0x4175855b120a 0x24141c188c88047 0x14c00e88f31242 0xf61e880091272) (w 0x744ad80231241 0x351c056401d807a 0xf5c00e40238c8e 0x37c00480ae807b))) (q (q (w 0x742cf89390036 0x6c0118000803b 0x2cc01e401d803a 0x200ec01d0066) (w 0x24ba01ec0411c16 0x24e427887dd01c2 0x23cc00e80a3120a 0x13e01e804e8083)) (q (w 0x7400d80a300e5 0x225c024892e80d3 0xf4403488c9120a 0x14c479803d009e) (w 0x58a01ec01d0012 0x29c07b89330caa 0x24e427884a91192 0xf44029890511e6))))))) (q (q (q (q (q (q (w 0x12600e80090036 0x10602480530081 0x9543c487c900c1 0x6240458017035e) (w 0x218c25880b914a6 0x23244828897125e 0x259449986551e7e 0x74004801b0146)) (q (w 0x375a00bc049007a 0x10400b80471a7e 0x191c00d8001015a 0xf600d8130802f) (w 0x442020c01b1265 0x12a446480f301f6 0x5c278802519da 0xf4c004803d01a6))) (q (q (w 0x14c00e890511e6 0x5c0b640478082 0x5e0238053007a 0x232201ec01d1209) (w 0x34c07d81110012 0x12a401280f319da 0x20c1e9803d09e2 0x13c402a403d8082)) (q (w 0x19544648905014e 0x241e888f31272 0x10401e801d00a6 0x23cc34e81208013) (w 0x14c004801b015a 0x24029816d002e 0x118c0654009800e 0xbac1cc84c503fa)))) (q (q (q (w 0x5e25585610002 0x41b581e500dd 0x24c478080ce8037 0x18c0f7892f1272) (w 0xcc2ba8573004a 0x7601f800105d6 0x5e2b080170065 0xdfc479801b0039)) (q (w 0x3c49c403d80a6 0xd60008053006a 0x5c63a80a71acd 0x11e0048eb48083) (w 0x7f4020804991e6 0x23cc2b08d1d0066 0x189402986a5006a 0x402b8e0a806b))) (q (q (w 0x24cc35485b68083 0x24847738b0d0266 0x24e41eb88c906b2 0x2442288f30a16) (w 0x11cc019404f912e 0xd402988f3009e 0x1d201ac041007a 0xd400b8939006e)) (q (w 0x2114479850b0082 0xd601e80530012 0x7b41ba81991575 0x12a4859800100ae) (w 0xbbc422890511e6 0xd60298009006a 0x23cc2b980451271 0xf40298025021a))))) (q (q (q (q (w 0xc201ac035007e 0x20143de807b0756 0xcc23180270f06 0x131419183211a36) (w 0x417580170732 0x11c00bc4ab0ac2 0x9e1e886250106 0x61c1e84031806a)) (q (w 0xc602980350062 0x3a01ac01711e5 0x38a01bc93900a6 0xf5c01b403d80be) (w 0x11e0248034808b 0x1160298625008a 0xdc015803d0775 0xd2015c00100a2))) (q (q (w 0x114015800905de 0xea015c62500a6 0x4cc07b810f0102 0x2442289211272) (w 0x3941eb80379192 0x14c479850b0036 0xee00488450062 0x41e411780290025)) (q (w 0x4e04e88631266 0x4c49e80a500a9 0x211427f8031020a 0xdc2d589390012) (w 0x23cc00d80e51192 0xec48284ff00a6 0x2401588450062 0x23cc28580168027)))) (q (q (q (w 0x1894422801300a6 0x4d447a40138012 0x14c1bf801d11fe 0x44017401d8026) (w 0x4649c801d00a6 0x5b200ec0530091 0x4c01f801100a6 0x372a008c01318c6)) (q (w 0x218c49788970312 0x159c2b282eb00c6 0x2ce401283d10066 0x240008011009a) (w 0x61a009c03f0062 0x441e8800d00a6 0x4601380108053 0x19dc008837f0025))) (q (q (w 0xc40148011007e 0x23cc00b80028023 0x44029806d0002 0x1ba001c6250012) (w 0x1a5c6a885e7043e 0x4e00880010c16 0x5e029800302e9 0x21144318b3711bd)) (q (w 0x18c0fa81f900f2 0xbac00b88f30ae6 0x434081837f0002 0x4c008803f004a) (w 0xe00480530006 0x10c019800f01f1 0x1984001802100ce 0x4402980010d1e)))))) (q (q (q (q (q (w 0x1894029806d006a 0x5d2007c0110012 0xf5c007801380a6 0x24c402d8904802f) (w 0x24e401f80250642 0x14c47980031192 0x1e3200bc017001e 0xc8447f88f7059e)) (q (w 0x5c2b280e70ac2 0x14c012810d0206 0xe001800f007e 0x24e44998bd30d61) (w 0x40c2b9806303ea 0x6c01f8ded021a 0x4175837f11e6 0x8a007c00300a6))) (q (q (w 0x5e00080110006 0x79459483eb0c89 0x5c01283090d3a 0x189402380010022) (w 0xdd414a401780a6 0x245948de7034a 0x712011c11f0002 0x37b41848023001e)) (q (w 0x14c00b810d0006 0x5c086834d0022 0x189401a400380a6 0x14c036800307a2) (w 0x14c0c380090022 0xe003800307a2 0x3e010805f012d 0x46255850b00b1)))) (q (q (q (w 0x1a00bc01f1181 0xd3c41540138026 0x1dac55e80050cea 0x3342f8801b0026) (w 0x924000805d000e 0x160018e7b0262 0x400281bf0031 0xc0668e7b0262)) (q (w 0x10422a8014800b 0x33409885f100ce 0x1400180071cf6 0x14c773810d1272) (w 0x4406a4013800e 0x1f7463a8d1d1c8a 0x4312800f0ac2 0x232419080ea801f))) (q (q (w 0x12a407980fb1262 0x391401283d7120a 0x24e4009800f007e 0x14c47983910262) (w 0x740028003000e 0xf440068178800b 0x1c02988f3000a 0x35d4002c0030262)) (q (w 0xd9400680388023 0x22458c400d87a2 0x2400280650626 0x225c029801b1272) (w 0xc054800500ca 0xfc42e040138022 0x2ca4025806b07f6 0x402e810d0ac2))))) (q (q (q (w 0x1400980a90be2 0xc02988f30012 0x1940e240158022 0xc0548013002a) (w 0x12009c011000a 0x23cc2b0810d005a 0x4400180a900a6 0x3ba008c01307a2)) (q (w 0x6c00780171dce 0x337c029806d11e6 0x2e5c00580050012 0x4400189390186) (w 0x363c03c8920801f 0xfc49c8b970016 0x14c4798005001e 0x2412009c0110006))) (q (w 0xf5c464832100aa 0x43449081030ac2 0x23cc0098d8f004a 0x3c01f805300da) (w 0x3400280091272 0x4400180010016 0x315000e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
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
  intro h50 h58 h59 h64 h87 h111 h114 h122 h123 h125 h188
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u72 := (R u87 (R u71 Z302 71) 87)
  have u67 := (R u87 (R u71 Z309 71) 87)
  have u79 := (R u87 (R u71 Z311 71) 87)
  have u103 := (R u87 (R u71 Z313 71) 87)
  have u23 := (R u87 Z1110 87)
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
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
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3663,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1091 70),Z1800,Z2665⟩,⟨⟨Z480,Z4058,Z480,Z480⟩,(R (R Z1344 u59 59) u155 155),(R u7 Z1971 7),Z2814⟩,⟨⟨(R u6 Z651 6),Z4123,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1477 u89 89) u125 125),Z2234,Z3096⟩,⟨(R (R Z897 u66 66) u114 114),Z1589,Z2359,Z3325⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3817,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u87 (R u71 Z1155 71) 87),Z1835,(R Z2697 u114 114)⟩,⟨⟨(R (R Z526 u67 67) u79 79),Z4075,(R (R Z526 u67 67) u79 79),(R (R Z526 u67 67) u79 79)⟩,Z1380,Z2054,(R u87 Z2850 87)⟩,⟨⟨(R u7 Z697 7),(R (R Z4140 u50 50) u114 114),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1496,Z2257,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u87 Z937 87),Z1637,(R u111 Z2420 111),Z3388⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4023,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u87 Z1198 87),(R Z1874 u5 5),(R Z2750 u125 125)⟩,⟨⟨Z559,Z4091,Z559,Z559⟩,Z1402,Z2124,Z2897⟩,⟨⟨Z784,Z4156,Z784,Z784⟩,Z1522,(R (R Z2297 u47 47) u173 173),(R (R (R Z3237 u47 47) u59 59) u191 191)⟩,⟨Z995,Z1695,Z2479,Z3470⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4040,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1286,(R u6 Z1923 6),Z2783⟩,⟨⟨(R Z601 u5 5),Z4107,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1421,(R (R Z2194 u59 59) u171 171),(R u57 Z2926 57)⟩,⟨(R u65 Z830 65),Z1550,Z2335,Z3305⟩,⟨(R u87 Z1041 87),Z1751,Z2630,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3690,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1100 70),Z1806,Z2679⟩,⟨⟨Z490,Z4062,Z490,Z490⟩,Z1356,Z2016,Z2823⟩,⟨⟨(R u70 Z667 70),Z4127,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1481,Z2238,(R u57 Z3111 57)⟩,⟨Z907,(R (R Z1610 u64 64) u160 160),Z2363,Z3352⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3854,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1174,Z1841,Z2704⟩,⟨⟨Z532,Z4079,Z532,Z532⟩,Z1385,(R u57 Z2067 57),Z2862⟩,⟨⟨Z746,Z4144,Z746,Z746⟩,Z1502,Z2261,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z951,(R u1 Z1644 1),(R u111 (R (R Z2434 u79 79) u103 103) 111),Z3415⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4027,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1207,Z1886,Z2755⟩,⟨⟨Z567,(R (R Z4095 u50 50) u114 114),Z567,Z567⟩,Z1407,(R (R Z2141 u58 58) u170 170),Z2901⟩,⟨⟨(R (R Z790 u72 72) u79 79),Z4160,(R (R Z790 u72 72) u79 79),(R (R Z790 u72 72) u79 79)⟩,Z1530,(R Z2301 u173 173),(R (R Z3259 u123 123) u125 125)⟩,⟨Z1000,(R (R Z1718 u2 2) u50 50),(R u57 Z2503 57),Z3489⟩⟩,⟨⟨⟨Z453,Z4046,Z453,Z453⟩,(R (R Z1294 u58 58) u154 154),(R u70 Z1938 70),Z2794⟩,⟨⟨Z625,Z4111,Z625,Z625⟩,Z1427,(R (R Z2220 u105 105) u123 123),(R u122 (R u121 Z2973 121) 122)⟩,⟨Z850,Z1561,Z2340,Z3309⟩,⟨(R Z1055 u69 69),Z1763,(R Z2643 u113 113),Z3610⟩⟩⟩,⟨⟨⟨⟨Z141,Z3746,Z141,Z141⟩,(R u87 (R u71 Z1139 71) 87),(R Z1825 u164 164),Z2683⟩,⟨⟨(R Z500 u3 3),Z4066,(R Z500 u3 3),(R Z500 u3 3)⟩,(R (R Z1372 u89 89) u123 123),Z2025,Z2834⟩,⟨⟨(R u70 Z674 70),Z4131,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1486,Z2242,(R u57 Z3118 57)⟩,⟨(R (R Z924 u3 3) u23 23),Z1626,Z2369,Z3375⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4015,(R u7 Z296 7),(R u7 Z296 7)⟩,(R (R Z1184 u8 8) u23 23),Z1848,(R Z2722 u181 181)⟩,⟨⟨(R Z550 u140 140),(R (R Z4083 u50 50) u114 114),(R Z550 u140 140),(R Z550 u140 140)⟩,Z1389,(R u57 Z2076 57),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z755,(R (R Z4148 u50 50) u114 114),Z755,Z755⟩,Z1510,Z2267,(R u122 Z3202 122)⟩,⟨(R Z975 u148 148),(R u1 Z1653 1),(R (R (R Z2458 u47 47) u64 64) u176 176),Z3425⟩⟩,⟨⟨⟨Z421,Z4031,Z421,Z421⟩,(R u57 Z1226 57),(R (R Z1902 u69 69) u103 103),Z2762⟩,⟨⟨Z576,Z4099,Z576,Z576⟩,Z1411,(R u122 Z2160 122),Z2907⟩,⟨⟨(R u1 Z802 1),Z4164,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1535,Z2311,Z3294⟩,⟨Z1004,Z1730,Z2594,Z3501⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4050,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1312,(R u70 Z1947 70),(R Z2804 u114 114)⟩,⟨⟨(R u6 Z635 6),Z4115,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1434,Z2226,(R u122 (R u121 Z2979 121) 122)⟩,⟨Z872,Z1567,Z2345,Z3315⟩,⟨(R u6 Z1067 6),Z1775,Z2647,Z3633⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3773,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u87 (R u71 Z1148 71) 87),Z1831,Z2693⟩,⟨⟨Z516,Z4071,Z516,Z516⟩,Z1376,(R Z2035 u8 8),(R u87 Z2841 87)⟩,⟨⟨Z682,Z4136,Z682,Z682⟩,Z1491,Z2253,Z3129⟩,⟨(R u87 Z929 87),Z1633,Z2381,Z3382⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4019,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u87 Z1191 87),Z1852,Z2730⟩,⟨⟨Z554,Z4087,Z554,Z554⟩,Z1393,(R u57 Z2083 57),Z2889⟩,⟨⟨(R Z763 u8 8),(R (R Z4152 u50 50) u114 114),(R Z763 u8 8),(R Z763 u8 8)⟩,Z1516,Z2272,(R (R (R (R Z3232 u47 47) u59 59) u64 64) u191 191)⟩,⟨Z981,(R u65 Z1673 65),(R u111 Z2470 111),Z3443⟩⟩,⟨⟨⟨Z434,Z4035,Z434,Z434⟩,(R u57 Z1234 57),(R u6 Z1915 6),(R Z2778 u50 50)⟩,⟨⟨Z580,Z4103,Z580,Z580⟩,Z1417,Z2170,Z2911⟩,⟨(R u1 Z811 1),Z1541,Z2330,Z3298⟩,⟨(R u87 Z1034 87),(R (R Z1745 u66 66) u114 114),(R (R Z2615 u59 59) u179 179),Z3524⟩⟩,⟨⟨⟨Z474,Z4054,Z474,Z474⟩,Z1322,Z1952,Z2808⟩,⟨⟨(R u6 Z644 6),Z4119,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1453 u157 157),Z2230,(R u122 Z3089 122)⟩,⟨(R Z892 u66 66),(R u87 Z1575 87),Z2353,Z3319⟩,⟨(R u6 Z1074 6),(R (R Z1795 u67 67) u103 103),Z2655,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3666,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1093 70),Z1801,Z2666⟩,⟨⟨Z481,Z4059,Z481,Z481⟩,(R (R Z1345 u59 59) u155 155),(R u7 Z1974 7),Z2817⟩,⟨⟨(R u6 Z653 6),Z4124,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1478 u125 125),Z2235,(R Z3103 u123 123)⟩,⟨Z898,Z1590,Z2360,Z3327⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3823,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u87 (R u71 Z1156 71) 87),Z1837,(R Z2699 u114 114)⟩,⟨⟨Z527,Z4076,Z527,Z527⟩,Z1381,(R (R Z2059 u72 72) u103 103),(R Z2853 u103 103)⟩,⟨⟨(R u7 Z700 7),Z4141,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1497,Z2258,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z939,Z1638,(R u111 (R (R Z2430 u79 79) u103 103) 111),Z3390⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4024,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1200,(R Z1875 u5 5),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z560,Z4092,Z560,Z560⟩,Z1403,Z2135,Z2898⟩,⟨⟨(R (R Z786 u72 72) u79 79),Z4157,(R (R Z786 u72 72) u79 79),(R (R Z786 u72 72) u79 79)⟩,Z1523,(R (R Z2298 u47 47) u173 173),(R u111 Z3245 111)⟩,⟨Z996,Z1698,Z2487,Z3471⟩⟩,⟨⟨⟨Z448,(R (R Z4041 u50 50) u114 114),Z448,Z448⟩,(R (R Z1291 u58 58) u154 154),(R u6 Z1924 6),Z2787⟩,⟨⟨(R Z602 u5 5),Z4108,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1423,(R (R (R Z2195 u47 47) u59 59) u171 171),(R u57 Z2927 57)⟩,⟨(R (R Z840 u89 89) u113 113),Z1553,Z2336,Z3306⟩,⟨(R u87 Z1043 87),Z1752,Z2639,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3696,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1102 70),(R Z1820 u164 164),Z2680⟩,⟨⟨Z493,Z4063,Z493,Z493⟩,Z1365,Z2019,(R Z2829 u23 23)⟩,⟨⟨(R u70 Z668 70),Z4128,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1482,Z2239,(R u57 Z3112 57)⟩,⟨Z913,(R (R Z1612 u64 64) u160 160),Z2365,Z3353⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3866,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1176,Z1844,Z2706⟩,⟨⟨Z535,Z4080,Z535,Z535⟩,Z1386,(R u57 Z2070 57),Z2863⟩,⟨⟨Z749,Z4145,Z749,Z749⟩,Z1505,Z2262,(R u122 Z3195 122)⟩,⟨Z957,(R u1 Z1647 1),Z2435,Z3417⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4028,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1220 57),Z1895,Z2756⟩,⟨⟨Z570,Z4096,Z570,Z570⟩,Z1408,(R (R Z2143 u58 58) u170 170),Z2902⟩,⟨⟨Z792,Z4161,Z792,Z792⟩,Z1532,(R (R Z2302 u47 47) u173 173),Z3291⟩,⟨Z1001,Z1720,(R u57 Z2505 57),Z3491⟩⟩,⟨⟨⟨Z454,Z4047,Z454,Z454⟩,(R (R Z1295 u58 58) u154 154),(R u70 Z1941 70),(R Z2800 u114 114)⟩,⟨⟨(R (R Z627 u69 69) u79 79),Z4112,(R (R Z627 u69 69) u79 79),(R (R Z627 u69 69) u79 79)⟩,Z1428,Z2223,(R u122 (R u121 Z2975 121) 122)⟩,⟨Z856,(R u87 Z1562 87),Z2341,Z3310⟩,⟨Z1057,(R Z1768 u3 3),(R (R Z2644 u113 113) u123 123),Z3611⟩⟩⟩,⟨⟨⟨⟨Z161,Z3749,Z161,Z161⟩,(R u87 (R u71 Z1142 71) 87),Z1828,Z2690⟩,⟨⟨Z503,Z4067,Z503,Z503⟩,(R Z1373 u123 123),Z2028,(R u87 Z2836 87)⟩,⟨⟨(R u70 Z676 70),Z4132,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1487,Z2243,(R u57 Z3122 57)⟩,⟨(R u87 Z925 87),Z1628,Z2371,Z3376⟩⟩,⟨⟨⟨(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u23 23),Z4016,(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u23 23),(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u23 23)⟩,(R (R Z1186 u8 8) u23 23),Z1849,(R Z2725 u181 181)⟩,⟨⟨(R Z551 u140 140),Z4084,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1390,(R u57 Z2078 57),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z758,(R (R Z4149 u50 50) u114 114),Z758,Z758⟩,Z1511,Z2268,(R Z3208 u125 125)⟩,⟨(R Z976 u148 148),(R u1 Z1656 1),(R (R (R Z2459 u47 47) u64 64) u176 176),Z3427⟩⟩,⟨⟨⟨Z424,Z4032,Z424,Z424⟩,(R u57 Z1229 57),Z1905,Z2767⟩,⟨⟨Z577,Z4100,Z577,Z577⟩,Z1412,Z2161,Z2908⟩,⟨⟨(R u1 Z804 1),Z4165,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1537,(R u111 Z2317 111),Z3295⟩,⟨Z1022,(R (R Z1742 u66 66) u114 114),Z2598,Z3505⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4051,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u122 Z1313 122),(R u70 Z1949 70),(R Z2805 u114 114)⟩,⟨⟨(R u6 Z638 6),(R (R Z4116 u50 50) u114 114),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1437,Z2227,(R u122 (R u121 Z2982 121) 122)⟩,⟨Z873,(R u87 Z1569 87),Z2346,Z3316⟩,⟨(R u6 Z1069 6),Z1780,Z2652,Z3635⟩⟩⟩,⟨⟨⟨⟨Z187,Z3810,Z187,Z187⟩,(R u87 (R u71 Z1150 71) 87),Z1832,(R Z2694 u114 114)⟩,⟨⟨(R (R Z521 u67 67) u79 79),Z4072,(R (R Z521 u67 67) u79 79),(R (R Z521 u67 67) u79 79)⟩,Z1377,Z2048,Z2843⟩,⟨⟨(R u7 Z688 7),Z4137,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1492,Z2254,Z3158⟩,⟨(R u87 Z931 87),Z1634,(R u111 Z2409 111),Z3384⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4020,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u87 Z1193 87),Z1860,Z2736⟩,⟨⟨Z555,Z4088,Z555,Z555⟩,Z1394,Z2086,Z2890⟩,⟨⟨Z777,Z4153,Z777,Z777⟩,Z1517,Z2274,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z986,(R u65 Z1679 65),(R u111 Z2471 111),Z3445⟩⟩,⟨⟨⟨Z437,Z4037,Z437,Z437⟩,(R u57 Z1235 57),(R u6 Z1918 6),(R Z2779 u50 50)⟩,⟨⟨Z590,Z4104,Z590,Z590⟩,Z1418,Z2185,(R u57 Z2923 57)⟩,⟨(R Z814 u145 145),Z1544,Z2332,Z3299⟩,⟨Z1035,Z1746,(R (R Z2616 u59 59) u179 179),Z3545⟩⟩,⟨⟨⟨Z475,Z4055,Z475,Z475⟩,Z1334,(R u7 Z1962 7),Z2809⟩,⟨⟨(R u6 Z647 6),Z4120,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1454 u157 157),Z2231,(R u122 Z3092 122)⟩,⟨(R (R Z894 u66 66) u114 114),(R u87 Z1578 87),Z2356,Z3320⟩,⟨(R u6 Z1076 6),(R (R Z1797 u67 67) u103 103),Z2656,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3670,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1097 70),Z1804,Z2667⟩,⟨⟨Z484,Z4060,Z484,Z484⟩,(R (R Z1346 u59 59) u155 155),(R u7 Z1977 7),Z2818⟩,⟨⟨(R u70 Z661 70),(R (R Z4125 u50 50) u114 114),(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1479 u89 89) u125 125),Z2236,(R u57 Z3106 57)⟩,⟨Z900,Z1595,Z2361,Z3328⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3824,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u87 Z1158 87),Z1838,Z2700⟩,⟨⟨Z528,Z4077,Z528,Z528⟩,Z1382,(R (R Z2061 u72 72) u103 103),Z2859⟩,⟨⟨(R u7 Z703 7),Z4142,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1499,Z2259,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u87 Z942 87),Z1639,(R u111 (R (R Z2432 u79 79) u103 103) 111),Z3412⟩⟩,⟨⟨⟨(R u1 Z386 1),(R (R Z4025 u50 50) u114 114),(R u1 Z386 1),(R u1 Z386 1)⟩,Z1202,Z1883,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z561,Z4093,Z561,Z561⟩,Z1404,(R (R Z2138 u58 58) u170 170),Z2899⟩,⟨⟨(R (R Z787 u72 72) u79 79),Z4158,(R (R Z787 u72 72) u79 79),(R (R Z787 u72 72) u79 79)⟩,Z1528,(R (R Z2299 u47 47) u173 173),(R u111 Z3247 111)⟩,⟨Z998,Z1704,(R u57 Z2499 57),Z3472⟩⟩,⟨⟨⟨Z450,Z4042,Z450,Z450⟩,(R (R Z1292 u58 58) u154 154),(R u6 Z1925 6),Z2788⟩,⟨⟨Z613,Z4109,Z613,Z613⟩,Z1424,(R u111 Z2201 111),(R u57 Z2928 57)⟩,⟨Z845,(R Z1555 u23 23),Z2337,Z3307⟩,⟨(R u87 Z1045 87),Z1754,(R (R Z2641 u113 113) u123 123),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3701,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1103 70),(R Z1823 u164 164),Z2681⟩,⟨⟨(R Z495 u3 3),Z4064,(R Z495 u3 3),(R Z495 u3 3)⟩,(R (R Z1370 u89 89) u123 123),Z2022,(R Z2832 u23 23)⟩,⟨⟨(R u70 Z670 70),Z4129,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1483,Z2240,(R u57 Z3116 57)⟩,⟨(R (R Z919 u3 3) u23 23),(R (R Z1613 u64 64) u160 160),Z2366,Z3372⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3867,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1178,Z1846,Z2707⟩,⟨⟨Z536,Z4081,Z536,Z536⟩,Z1387,(R u57 Z2072 57),Z2869⟩,⟨⟨Z751,Z4146,Z751,Z751⟩,Z1508,Z2264,(R u122 Z3197 122)⟩,⟨Z963,(R u1 Z1649 1),Z2450,Z3422⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4029,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1223 57),(R (R Z1900 u69 69) u103 103),Z2757⟩,⟨⟨Z574,Z4097,Z574,Z574⟩,Z1409,(R u122 Z2157 122),Z2903⟩,⟨⟨(R u1 Z795 1),Z4162,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1533,(R u111 Z2304 111),Z3292⟩,⟨Z1002,Z1721,(R u57 Z2506 57),Z3495⟩⟩,⟨⟨⟨Z459,Z4048,Z459,Z459⟩,(R u122 Z1308 122),(R u70 Z1944 70),(R Z2801 u114 114)⟩,⟨⟨(R (R Z628 u69 69) u79 79),Z4113,(R (R Z628 u69 69) u79 79),(R (R Z628 u69 69) u79 79)⟩,Z1430,Z2224,(R u122 (R u121 Z2976 121) 122)⟩,⟨(R (R Z868 u2 2) u50 50),Z1564,Z2342,Z3311⟩,⟨(R u6 Z1063 6),(R Z1769 u3 3),(R Z2645 u123 123),Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3756,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u87 (R u71 Z1144 71) 87),Z1829,Z2691⟩,⟨⟨Z504,Z4069,Z504,Z504⟩,(R (R Z1374 u89 89) u123 123),(R Z2033 u8 8),Z2837⟩,⟨⟨(R u70 Z677 70),(R (R Z4133 u50 50) u114 114),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1488,Z2250,(R u57 Z3123 57)⟩,⟨Z926,Z1629,Z2379,Z3378⟩⟩,⟨⟨⟨Z368,Z4017,Z368,Z368⟩,(R (R Z1187 u8 8) u23 23),Z1850,(R Z2726 u181 181)⟩,⟨⟨(R Z552 u140 140),Z4085,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1391,(R u57 Z2080 57),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R Z760 u8 8),(R (R Z4150 u50 50) u114 114),(R Z760 u8 8),(R Z760 u8 8)⟩,Z1512,Z2269,Z3211⟩,⟨(R Z977 u148 148),(R u1 Z1658 1),(R (R (R Z2460 u47 47) u64 64) u176 176),Z3430⟩⟩,⟨⟨⟨Z431,Z4033,Z431,Z431⟩,(R u57 Z1231 57),(R u6 Z1909 6),Z2768⟩,⟨⟨Z578,Z4101,Z578,Z578⟩,Z1413,(R u122 Z2163 122),Z2909⟩,⟨⟨(R u1 Z806 1),Z4166,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1538,(R (R Z2327 u105 105) u125 125),Z3296⟩,⟨(R (R Z1027 u5 5) u23 23),(R (R Z1743 u66 66) u114 114),Z2606,Z3517⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4052,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u122 Z1315 122),(R u70 Z1950 70),Z2806⟩,⟨⟨(R u6 Z641 6),Z4117,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1450 u157 157),Z2228,(R u122 (R Z2998 u114 114) 122)⟩,⟨Z876,(R u87 Z1571 87),Z2348,Z3317⟩,⟨(R u6 Z1071 6),Z1786,Z2653,Z3641⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3811,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u87 (R u71 Z1152 71) 87),Z1833,(R Z2695 u114 114)⟩,⟨⟨(R (R Z522 u67 67) u79 79),Z4073,(R (R Z522 u67 67) u79 79),(R (R Z522 u67 67) u79 79)⟩,Z1378,Z2049,(R u87 Z2845 87)⟩,⟨⟨(R u7 Z691 7),Z4138,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1493,Z2255,Z3166⟩,⟨Z933,Z1635,(R u111 Z2411 111),Z3385⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4021,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u87 Z1194 87),Z1866,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z556,Z4089,Z556,Z556⟩,Z1395,Z2117,Z2891⟩,⟨⟨Z778,Z4154,Z778,Z778⟩,Z1518,Z2276,(R (R (R (R Z3234 u47 47) u59 59) u64 64) u191 191)⟩,⟨Z987,(R (R Z1687 u105 105) u113 113),Z2472,Z3446⟩⟩,⟨⟨⟨Z440,Z4038,Z440,Z440⟩,Z1269,(R u6 Z1920 6),Z2781⟩,⟨⟨Z596,Z4105,Z596,Z596⟩,Z1419,(R (R (R Z2191 u47 47) u59 59) u171 171),(R u57 Z2924 57)⟩,⟨(R u65 Z821 65),Z1546,Z2333,Z3300⟩,⟨Z1037,Z1748,(R (R Z2618 u59 59) u179 179),Z3546⟩⟩,⟨⟨⟨Z477,(R (R Z4056 u50 50) u114 114),Z477,Z477⟩,Z1336,(R u7 Z1965 7),Z2811⟩,⟨⟨(R u6 Z648 6),Z4121,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1462,Z2232,(R u122 Z3093 122)⟩,⟨(R (R Z895 u66 66) u114 114),(R Z1583 u79 79),Z2357,Z3321⟩,⟨(R u6 Z1077 6),(R (R Z1798 u67 67) u103 103),Z2657,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3689,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1099 70),Z1805,Z2678⟩,⟨⟨Z486,Z4061,Z486,Z486⟩,(R (R Z1347 u59 59) u155 155),Z2011,Z2820⟩,⟨⟨(R u70 Z664 70),Z4126,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1480 u89 89) u125 125),Z2237,(R u57 Z3110 57)⟩,⟨Z902,(R (R Z1609 u64 64) u160 160),Z2362,Z3351⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3825,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1163,Z1839,Z2703⟩,⟨⟨Z529,Z4078,Z529,Z529⟩,Z1384,(R (R Z2062 u72 72) u103 103),Z2860⟩,⟨⟨Z739,Z4143,Z739,Z739⟩,Z1500,Z2260,(R (R Z3183 u58 58) u190 190)⟩,⟨(R Z948 u67 67),Z1640,(R u111 (R (R Z2433 u79 79) u103 103) 111),Z3413⟩⟩,⟨⟨⟨(R Z391 u137 137),Z4026,(R Z391 u137 137),(R Z391 u137 137)⟩,Z1204,Z1884,Z2753⟩,⟨⟨Z564,Z4094,Z564,Z564⟩,Z1406,(R (R Z2140 u58 58) u170 170),Z2900⟩,⟨⟨(R (R Z789 u72 72) u79 79),Z4159,(R (R Z789 u72 72) u79 79),(R (R Z789 u72 72) u79 79)⟩,Z1529,(R (R Z2300 u47 47) u173 173),(R u111 Z3257 111)⟩,⟨Z999,(R (R Z1716 u2 2) u50 50),(R u57 Z2502 57),Z3488⟩⟩,⟨⟨⟨Z451,Z4043,Z451,Z451⟩,(R (R Z1293 u58 58) u154 154),(R u70 Z1935 70),Z2793⟩,⟨⟨Z616,Z4110,Z616,Z616⟩,Z1425,(R u111 Z2214 111),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z847,(R Z1560 u23 23),Z2339,Z3308⟩,⟨Z1048,Z1760,(R (R Z2642 u113 113) u123 123),Z3609⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3703,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1105,(R Z1824 u164 164),Z2682⟩,⟨⟨(R Z496 u3 3),Z4065,(R Z496 u3 3),(R Z496 u3 3)⟩,(R (R Z1371 u89 89) u123 123),Z2023,Z2833⟩,⟨⟨(R u70 Z673 70),Z4130,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1485,Z2241,(R u57 Z3117 57)⟩,⟨(R (R Z921 u3 3) u23 23),Z1625,Z2368,Z3373⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3868,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1181,Z1847,Z2719⟩,⟨⟨Z538,Z4082,Z538,Z538⟩,Z1388,(R u57 Z2074 57),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z752,(R (R Z4147 u50 50) u114 114),Z752,Z752⟩,Z1509,Z2266,(R u122 Z3201 122)⟩,⟨(R Z973 u148 148),(R u1 Z1650 1),(R (R (R Z2456 u47 47) u64 64) u176 176),Z3424⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4030,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 Z1225 57),(R (R Z1901 u69 69) u103 103),Z2761⟩,⟨⟨Z575,Z4098,Z575,Z575⟩,Z1410,(R u122 Z2159 122),Z2906⟩,⟨⟨(R u1 Z798 1),Z4163,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1534,(R u111 Z2306 111),Z3293⟩,⟨Z1003,Z1724,(R Z2511 u50 50),Z3500⟩⟩,⟨⟨⟨Z460,Z4049,Z460,Z460⟩,(R u122 Z1310 122),(R u70 Z1946 70),(R Z2802 u114 114)⟩,⟨⟨(R (R Z630 u69 69) u79 79),Z4114,(R (R Z630 u69 69) u79 79),(R (R Z630 u69 69) u79 79)⟩,Z1432,Z2225,(R u122 (R u121 Z2978 121) 122)⟩,⟨(R (R Z870 u2 2) u50 50),(R u87 Z1565 87),Z2343,Z3313⟩,⟨(R u6 Z1065 6),Z1774,(R (R Z2646 u113 113) u123 123),Z3632⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3767,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u87 (R u71 Z1146 71) 87),Z1830,Z2692⟩,⟨⟨Z510,(R (R Z4070 u50 50) u114 114),Z510,Z510⟩,Z1375,(R Z2034 u8 8),(R u87 Z2839 87)⟩,⟨⟨(R u70 Z679 70),Z4135,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1490,Z2251,(R u57 Z3124 57)⟩,⟨Z928,Z1631,Z2380,Z3380⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4018,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u87 Z1190 87),Z1851,Z2729⟩,⟨⟨(R Z553 u140 140),Z4086,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1392,(R u57 Z2081 57),Z2886⟩,⟨⟨(R Z761 u8 8),(R (R Z4151 u50 50) u114 114),(R Z761 u8 8),(R Z761 u8 8)⟩,Z1513,Z2270,Z3226⟩,⟨Z978,(R u65 Z1670 65),(R (R Z2461 u64 64) u176 176),Z3441⟩⟩,⟨⟨⟨Z433,Z4034,Z433,Z433⟩,(R u57 Z1232 57),(R u6 Z1912 6),(R Z2776 u50 50)⟩,⟨⟨Z579,Z4102,Z579,Z579⟩,Z1415,(R Z2165 u105 105),Z2910⟩,⟨⟨(R u1 Z808 1),Z4167,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1540,Z2329,Z3297⟩,⟨(R u87 Z1032 87),(R (R Z1744 u66 66) u114 114),Z2610,Z3521⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4053,(R Z473 u66 66),(R Z473 u66 66)⟩,(R Z1316 u89 89),(R u70 Z1951 70),Z2807⟩,⟨⟨(R u6 Z642 6),Z4118,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1451 u157 157),Z2229,Z3052⟩,⟨Z882,Z1573,Z2351,Z3318⟩,⟨(R u6 Z1073 6),(R (R Z1794 u67 67) u103 103),Z2654,Z3642⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3816,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u87 (R u71 Z1153 71) 87),Z1834,(R Z2696 u114 114)⟩,⟨⟨(R (R Z525 u67 67) u79 79),Z4074,(R (R Z525 u67 67) u79 79),(R (R Z525 u67 67) u79 79)⟩,Z1379,Z2051,(R u87 Z2847 87)⟩,⟨⟨(R u7 Z694 7),Z4139,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1494,Z2256,Z3178⟩,⟨(R u87 Z935 87),Z1636,(R u111 Z2414 111),Z3386⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4022,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u87 Z1196 87),Z1869,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z558,Z4090,Z558,Z558⟩,Z1396,Z2121,Z2896⟩,⟨⟨Z781,Z4155,Z781,Z781⟩,Z1519,Z2283,(R (R (R (R Z3236 u47 47) u59 59) u64 64) u191 191)⟩,⟨Z993,Z1693,Z2476,Z3469⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4039,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1275,(R u6 Z1921 6),Z2782⟩,⟨⟨Z599,(R (R Z4106 u50 50) u114 114),Z599,Z599⟩,Z1420,(R (R (R Z2193 u47 47) u59 59) u171 171),(R u57 Z2925 57)⟩,⟨(R u65 Z824 65),Z1547,Z2334,Z3304⟩,⟨Z1039,Z1749,(R (R Z2619 u59 59) u179 179),Z3550⟩⟩,⟨⟨⟨Z478,Z4057,Z478,Z478⟩,Z1339,(R u7 Z1968 7),Z2812⟩,⟨⟨(R u6 Z650 6),Z4122,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1476 u89 89) u125 125),Z2233,(R u122 Z3094 122)⟩,⟨(R (R Z896 u66 66) u114 114),Z1587,Z2358,Z3323⟩,⟨(R u70 Z1089 70),Z1799,Z2664,Z3661⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
