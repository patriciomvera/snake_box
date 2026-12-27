import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2302602 : Store4 := (node (node (node (node (node (lf 286739) (lf 140200686117047) (lf 1974385) (lf 286739)) (node (lf 4093911069) (lf 13758980293) (lf 3326221) (lf 4093911069)) (node (lf 89464347826477860678582308) (lf 122610245001371) (lf 3211625) (lf 89464347826477860678582308)) (node (lf 105015777091751) (lf 127558852591782) (lf 126456722931776) (lf 105015777091751))) (node (node (lf 1679517) (lf 7121298999747529801888) (lf 7047159865) (lf 1679517)) (node (lf 4228112411) (lf 1513271052884082760) (lf 3211553) (lf 4228112411)) (node (lf 4094009387) (lf 15101304989) (lf 3424627) (lf 4094009387)) (node (lf 466969) (lf 132506789159081) (lf 128658296356966) (lf 466969))) (node (node (lf 10268876947) (lf 14430052551) (lf 208915397443644) (lf 10268876947)) (node (lf 2885984291) (lf 52232775721031) (lf 3424565) (lf 2885984291)) (node (lf 8707709976289488486564) (lf 140202699612375) (lf 3473791) (lf 8707709976289488486564)) (node (lf 105015911211163) (lf 130857655943338) (lf 105015911211163) (lf 105015911211163))) (node (node (lf 7969822186296669536392) (lf 8560262138234951729288) (lf 141303352131776) (lf 7969822186296669536392)) (node (lf 1368103) (lf 15101272279) (lf 3178833) (lf 1368103)) (node (lf 105564995944616) (lf 9445746397715736690848) (lf 102266795671606) (lf 105564995944616)) (node (lf 106115557187757) (lf 69826572574823) (lf 106115557187757) (lf 106115557187757)))) (node (node (node (lf 1597587) (lf 139650863194294) (lf 141303419363561) (lf 1597587)) (node (lf 10805813403) (lf 1712327) (lf 3260687) (lf 10805813403)) (node (lf 8560118009301034123400) (lf 122060489179290) (lf 3178861) (lf 8560118009301034123400)) (node (lf 104465954168982) (lf 7584161895) (lf 126457259802696) (lf 104465954168982))) (node (node (lf 18119770142) (lf 5033746499) (lf 6980042808) (lf 18119770142)) (node (lf 35736342749209) (lf 16175079633) (lf 3309861) (lf 35736342749209)) (node (lf 7315267629) (lf 69825498701911) (lf 3219847) (lf 7315267629)) (node (lf 106115288719529) (lf 131957033337000) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 100615582834835) (lf 15503909063) (lf 1720444884832075838) (lf 100615582834835)) (node (lf 6644097059) (lf 122060287959238) (lf 3424567) (lf 6644097059)) (node (lf 4228243499) (lf 53332690051161) (lf 109961363914776) (lf 4228243499)) (node (lf 1548349) (lf 7315742765) (lf 1548349) (lf 1548349))) (node (node (lf 50031738707987) (lf 58829979623499) (lf 3260675) (lf 50031738707987)) (node (lf 100616656707747) (lf 119311441666201) (lf 3424599) (lf 100616656707747)) (node (lf 417827) (lf 6913024035) (lf 123157516910646) (lf 417827)) (node (lf 103916332482716) (lf 69826438291503) (lf 103916332482716) (lf 103916332482716)))) (node (node (node (lf 145140366901257) (lf 35738222010417) (lf 9445818464107210014896) (lf 145140366901257)) (node (lf 10805813397) (lf 1827019) (lf 3195157) (lf 10805813397)) (node (lf 129205167038635) (lf 6241869853) (lf 3285391) (lf 129205167038635)) (node (lf 4362543159) (lf 7047274537) (lf 126458199326806) (lf 4362543159))) (node (node (lf 10134659219) (lf 13490495683) (lf 1007707) (lf 10134659219)) (node (lf 10625756950164884652056) (lf 6107586627) (lf 3457321) (lf 10625756950164884652056)) (node (lf 12684992683) (lf 69825364418591) (lf 3441021) (lf 12684992683)) (node (lf 105565532897448) (lf 58830516477995) (lf 105565532897448) (lf 105565532897448))) (node (node (lf 100065759912082) (lf 128106595147973) (lf 140754602934462) (lf 100065759912082)) (node (lf 2751766563) (lf 1777753) (lf 3350935) (lf 2751766563)) (node (lf 7449600047) (lf 12986944728738600517712) (lf 126454038577176) (lf 7449600047)) (node (lf 4094124061) (lf 132507057873069) (lf 4094124061) (lf 4094124061))) (node (node (lf 120409073885339) (lf 15772377291) (lf 3547567) (lf 120409073885339)) (node (lf 100066833784994) (lf 123709622395033) (lf 3318163) (lf 100066833784994)) (node (lf 1387141674337452052) (lf 1892455) (lf 119859250413626) (lf 1387141674337452052)) (node (lf 35738356211743) (lf 16175194347) (lf 35738356211743) (lf 35738356211743)))) (node (node (node (lf 368669) (lf 11806208974138999439392) (lf 9445818463007429755056) (lf 368669)) (node (lf 2214846487) (lf 1958111) (lf 3162395) (lf 2214846487)) (node (lf 128655344107691) (lf 15101305051) (lf 3457393) (lf 128655344107691)) (node (lf 4362543145) (lf 13282160193960348811304) (lf 1884262) (lf 4362543145))) (node (node (lf 1220629) (lf 1468220762355195970) (lf 8523833403) (lf 1220629)) (node (lf 105563922071704) (lf 1810629) (lf 3309867) (lf 105563922071704)) (node (lf 15906250925) (lf 15101321431) (lf 3359103) (lf 15906250925)) (node (lf 94905178124558541550665754) (lf 130857723322570) (lf 94905178124558541550665754) (lf 94905178124558541550665754))) (node (node (lf 84628054252200188107210760) (lf 128107668906181) (lf 141304358772929) (lf 84628054252200188107210760)) (node (lf 95119098552483) (lf 6510288969) (lf 3522881) (lf 95119098552483)) (node (lf 11215908654132681343016) (lf 141302345441441) (lf 117659019165736) (lf 11215908654132681343016)) (node (lf 532541) (lf 131957301805228) (lf 532541) (lf 532541))) (node (node (lf 2214830107) (lf 6241787981) (lf 3195149) (lf 2214830107)) (node (lf 26940786663461) (lf 104576584825608357357961290) (lf 3309923) (lf 26940786663461)) (node (lf 34638441930791) (lf 13208364209916567371814) (lf 128655343566906) (lf 34638441930791)) (node (lf 69823216705583) (lf 140203773485287) (lf 69823216705583) (lf 69823216705583))))) (node (node (node (node (lf 548883) (lf 140200551866551) (lf 13577312605488510992464) (lf 548883)) (node (lf 6241394717) (lf 14832738501) (lf 3162383) (lf 6241394717)) (node (lf 128105521160357) (lf 122060556427466) (lf 3391851) (lf 128105521160357)) (node (lf 105015777091735) (lf 1071984270166769830) (lf 117661166649416) (lf 105015777091735))) (node (node (lf 1679533) (lf 9445602264933595545760) (lf 852056) (lf 1679533)) (node (lf 6375596055) (lf 14027432137) (lf 3178789) (lf 6375596055)) (node (lf 7315234859) (lf 1826911) (lf 3252619) (lf 7315234859)) (node (lf 4362543145) (lf 131957033582792) (lf 131956831289446) (lf 4362543145))) (node (node (lf 10537345173) (lf 15503794375) (lf 208915397312572) (lf 10537345173)) (node (lf 6644080675) (lf 52232775720983) (lf 3473717) (lf 6644080675)) (node (lf 3288719399) (lf 17114587355) (lf 3506559) (lf 3288719399)) (node (lf 104466222637226) (lf 1941613) (lf 104466222637226) (lf 104466222637226))) (node (node (lf 7969822190145161576584) (lf 8560262142083443769480) (lf 3162371) (lf 7969822190145161576584)) (node (lf 56628540137507) (lf 14564384969) (lf 3211601) (lf 56628540137507)) (node (lf 131954281685164) (lf 9445746396616225063072) (lf 105565330604086) (lf 131954281685164)) (node (lf 106115557187741) (lf 69826572574767) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 1597603) (lf 139650796044470) (lf 141303419347177) (lf 1597603)) (node (lf 10537361557) (lf 1827025) (lf 3293455) (lf 10537361557)) (node (lf 8560118009301034107016) (lf 1810525) (lf 3309933) (lf 8560118009301034107016)) (node (lf 101167352037526) (lf 62129454243913) (lf 131954818023496) (lf 101167352037526))) (node (node (lf 1812111379) (lf 13624713411) (lf 6980042808) (lf 1812111379)) (node (lf 53330676293663) (lf 123709085556937) (lf 3162407) (lf 53330676293663)) (node (lf 7315234853) (lf 69825498701855) (lf 3375485) (lf 7315234853)) (node (lf 106115288719513) (lf 1925227) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 118207768879251) (lf 1646665) (lf 1720444884831944766) (lf 118207768879251)) (node (lf 11208532131) (lf 122060287959190) (lf 3359035) (lf 11208532131)) (node (lf 7449468971) (lf 53332690018385) (lf 117657945423896) (lf 7449468971)) (node (lf 4362575931) (lf 7584194605) (lf 4362575931) (lf 4362575931))) (node (node (lf 10404224882845128286226) (lf 58829979607107) (lf 3350935) (lf 10404224882845128286226)) (node (lf 127004935774371) (lf 15101272265) (lf 3359067) (lf 127004935774371)) (node (lf 417811) (lf 7181459523) (lf 1490998) (lf 417811)) (node (lf 1564735) (lf 13503521126143666995246) (lf 1564735) (lf 1564735)))) (node (node (node (lf 110512261243017) (lf 11806208975238779568176) (lf 8892402629997261095088) (lf 110512261243017)) (node (lf 12684861589) (lf 1958091) (lf 3227925) (lf 12684861589)) (node (lf 129205167022243) (lf 6510321741) (lf 3309935) (lf 129205167022243)) (node (lf 466999) (lf 7584161865) (lf 1785946) (lf 466999))) (node (node (lf 10403094675) (lf 13758963909) (lf 1007675) (lf 10403094675)) (node (lf 106113677893785) (lf 6107586579) (lf 3162411) (lf 106113677893785)) (node (lf 15906218155) (lf 123710025195735) (lf 3473789) (lf 15906218155)) (node (lf 1531963) (lf 109412288176133265261609034) (lf 1531963) (lf 1531963))) (node (node (lf 117657945956498) (lf 110514274869385) (lf 140203706269886) (lf 117657945956498)) (node (lf 3020202019) (lf 6510288983) (lf 3375425) (lf 3020202019)) (node (lf 1450033) (lf 12986944728738600517664) (lf 100066832859176) (lf 1450033)) (node (lf 499771) (lf 131957302051020) (lf 499771) (lf 499771))) (node (node (lf 120409073868947) (lf 5436448843) (lf 3383707) (lf 120409073868947)) (node (lf 126455112851618) (lf 1794139) (lf 3408225) (lf 126455112851618)) (node (lf 1387141673934684180) (lf 61029942616103) (lf 123157785346106) (lf 1387141673934684180)) (node (lf 69823350956087) (lf 140203907735783) (lf 69823350956087) (lf 69823350956087)))) (node (node (node (lf 630813) (lf 141300197744825) (lf 811091) (lf 630813)) (node (lf 4228128799) (lf 1071978771065159878) (lf 3195163) (lf 4228128799)) (node (lf 128655344099490) (lf 14832853197) (lf 3482023) (lf 128655344099490)) (node (lf 532537) (lf 132506789404873) (lf 1917034) (lf 532537))) (node (node (lf 1677893651) (lf 13490512067) (lf 8255266907) (lf 1677893651)) (node (lf 123158188531868) (lf 14832672917) (lf 3326257) (lf 123158188531868)) (node (lf 12684992677) (lf 140202833862871) (lf 3383707) (lf 12684992677)) (node (lf 94905178115550791936065562) (lf 130857723322538) (lf 94905178115550791936065562) (lf 94905178115550791936065562))) (node (node (lf 88520954912905) (lf 128106595131529) (lf 141303419248833) (lf 88520954912905)) (node (lf 11275640994) (lf 53332287234073) (lf 3342661) (lf 11275640994)) (node (lf 132503030833321) (lf 9445746397716005191888) (lf 123156577386536) (lf 132503030833321)) (node (lf 4362575901) (lf 1957999) (lf 4362575901) (lf 4362575901))) (node (node (lf 1946378261) (lf 7315529805) (lf 3244301) (lf 1946378261)) (node (lf 31339370061863) (lf 104576584825608357357961242) (lf 3408231) (lf 31339370061863)) (node (lf 11437260579666835947558) (lf 13208364209916567142438) (lf 109964048269376) (lf 11437260579666835947558)) (node (lf 69823216705567) (lf 16040943847) (lf 69823216705567) (lf 69823216705567))))) (node (node (node (node (lf 141841429446674) (lf 105565935583414) (lf 13577312605488510992432) (lf 141841429446674)) (node (lf 6241361941) (lf 15906611405) (lf 3211535) (lf 6241361941)) (node (lf 128105521225897) (lf 122060556427418) (lf 3441003) (lf 128105521225897)) (node (lf 105015642742935) (lf 130857387475110) (lf 123158724870216) (lf 105015642742935))) (node (node (lf 13691617436) (lf 9445602264933327044768) (lf 852024) (lf 13691617436)) (node (lf 6375858207) (lf 15101206729) (lf 3195173) (lf 6375858207)) (node (lf 3288703013) (lf 53332690034775) (lf 3449251) (lf 3288703013)) (node (lf 4362543129) (lf 131957033582760) (lf 131957099724906) (lf 4362543129))) (node (node (lf 85772108734610) (lf 127008023060679) (lf 2089087) (lf 85772108734610)) (node (lf 2886000675) (lf 12617996333166656897046) (lf 3359031) (lf 2886000675)) (node (lf 4228259887) (lf 17114587351) (lf 3539327) (lf 4228259887)) (node (lf 104466222637210) (lf 7584194667) (lf 104466222637210) (lf 104466222637210))) (node (node (lf 7969822190145161560200) (lf 8560262142083443753096) (lf 3219847) (lf 7969822190145161560200)) (node (lf 10846928735012546469922) (lf 14564384921) (lf 3342673) (lf 10846928735012546469922)) (node (lf 450611) (lf 7181492323) (lf 109963377180726) (lf 450611)) (node (lf 105565801365676) (lf 69826438324327) (lf 105565801365676) (lf 105565801365676)))) (node (node (node (lf 13020446866) (lf 1581121) (lf 141303419314353) (lf 13020446866)) (node (lf 12684861595) (lf 1958097) (lf 3326223) (lf 12684861595)) (node (lf 10994736874783114616866) (lf 6510321755) (lf 3342701) (lf 10994736874783114616866)) (node (lf 104465886920854) (lf 62129454243881) (lf 123159664394326) (lf 104465886920854))) (node (node (lf 5570207763) (lf 111063963566275) (lf 1040507) (lf 5570207763)) (node (lf 53330676293661) (lf 132506252353737) (lf 3227943) (lf 53330676293661)) (node (lf 7315365933) (lf 69825364451415) (lf 3391869) (lf 7315365933)) (node (lf 101717107875993) (lf 59930565173291) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 118209782161559) (lf 48933703852103) (lf 140754603065566) (lf 118209782161559)) (node (lf 11476983971) (lf 118761685827734) (lf 3391803) (lf 11476983971)) (node (lf 4228243495) (lf 53332690018337) (lf 123155503644696) (lf 4228243495)) (node (lf 4362575931) (lf 13429734148749316948012) (lf 4362575931) (lf 4362575931))) (node (node (lf 10404368998033204142098) (lf 14698520779) (lf 3449251) (lf 10404368998033204142098)) (node (lf 127005875314855) (lf 15101272217) (lf 3391835) (lf 127005875314855)) (node (lf 3959873587) (lf 7181459491) (lf 126456051843126) (lf 3959873587)) (node (lf 35738356244535) (lf 132507192090855) (lf 35738356244535) (lf 35738356244535)))) (node (node (node (lf 11275534473) (lf 11806208975238779568160) (lf 9445818464107209818288) (lf 11275534473)) (node (lf 14832607389) (lf 1827015) (lf 3277077) (lf 14832607389)) (node (lf 102266125508770) (lf 6510321693) (lf 3375473) (lf 102266125508770)) (node (lf 4362543159) (lf 7584161833) (lf 1835104) (lf 4362543159))) (node (node (lf 10403111059) (lf 112163609419970) (lf 8523833451) (lf 10403111059)) (node (lf 123705863938201) (lf 14832836805) (lf 3195179) (lf 123705863938201)) (node (lf 11879686309) (lf 15101321435) (lf 3506557) (lf 11879686309)) (node (lf 33539064487963) (lf 109412288176133265261609002) (lf 33539064487963) (lf 33539064487963))) (node (node (lf 117659959222418) (lf 128107132035269) (lf 141304358904033) (lf 117659959222418)) (node (lf 3020234789) (lf 5973401673) (lf 3408193) (lf 3020234789)) (node (lf 35737416605737) (lf 12986944728738600452128) (lf 105564391079976) (lf 35737416605737)) (node (lf 4094124077) (lf 131957302050988) (lf 4094124077) (lf 4094124077))) (node (node (lf 102265051635858) (lf 6241755211) (lf 3227913) (lf 102265051635858)) (node (lf 126456052375714) (lf 51133398278219) (lf 3490145) (lf 126456052375714)) (node (lf 1387141674337337364) (lf 61029808365607) (lf 1523770) (lf 1387141674337337364)) (node (lf 69823350956063) (lf 16175194343) (lf 69823350956063) (lf 69823350956063)))) (node (node (node (lf 147339658756124) (lf 141300197744801) (lf 679987) (lf 147339658756124)) (node (lf 6375612447) (lf 1712209) (lf 3244315) (lf 6375612447)) (node (lf 1417261) (lf 14832853149) (lf 3359091) (lf 1417261)) (node (lf 3825541145) (lf 132506789404841) (lf 1966192) (lf 3825541145))) (node (node (lf 1946361877) (lf 118210990497987) (lf 7315628093) (lf 1946361877)) (node (lf 123158188531864) (lf 1613973) (lf 3375413) (lf 123158188531864)) (node (lf 15906218149) (lf 17114603743) (lf 3408255) (lf 15906218149)) (node (lf 105016045559963) (lf 1071986469458493610) (lf 105016045559963) (lf 105016045559963))) (node (node (lf 6789122479188201341064) (lf 8560262142083443769540) (lf 141304291786944) (lf 6789122479188201341064)) (node (lf 11544076450) (lf 6510288921) (lf 3162439) (lf 11544076450)) (node (lf 132504104607917) (lf 8302034753247350751392) (lf 1376296) (lf 132504104607917)) (node (lf 499757) (lf 62129856929895) (lf 499757) (lf 499757))) (node (node (lf 6241361947) (lf 7315628109) (lf 3260685) (lf 6241361947)) (node (lf 57727649128485) (lf 104576584825608357357895706) (lf 3424615) (lf 57727649128485)) (node (lf 11437260579666835947542) (lf 130857454854342) (lf 123158187999296) (lf 11437260579666835947542)) (node (lf 106115691405495) (lf 17114718443) (lf 106115691405495) (lf 106115691405495))))) (node (node (node (node (lf 1335443) (lf 139650863194298) (lf 13577312605488242360368) (lf 1335443)) (node (lf 6241624093) (lf 1712331) (lf 3244303) (lf 6241624093)) (node (lf 8560118005452542083208) (lf 120960977551514) (lf 3457387) (lf 8560118005452542083208)) (node (lf 104465954168998) (lf 1908841) (lf 1638472) (lf 104465954168998))) (node (node (lf 385055) (lf 9445602263833815416992) (lf 720952) (lf 385055)) (node (lf 1318945) (lf 16174948553) (lf 3227941) (lf 1318945)) (node (lf 4094042157) (lf 69825498701915) (lf 3187075) (lf 4094042157)) (node (lf 3825541145) (lf 128108541313192) (lf 139653681234026) (lf 3825541145))) (node (node (lf 1237015) (lf 14430036163) (lf 1720444884832075870) (lf 1237015)) (node (lf 3422871587) (lf 12617996332616565440534) (lf 3408183) (lf 3422871587)) (node (lf 7449485359) (lf 1843297) (lf 92369177608216) (lf 7449485359)) (node (lf 104466155389082) (lf 7315742797) (lf 104466155389082) (lf 104466155389082))) (node (node (lf 50031738724379) (lf 1663051) (lf 3227907) (lf 50031738724379)) (node (lf 10847144907794660253730) (lf 123709622509769) (lf 3408215) (lf 10847144907794660253730)) (node (lf 483379) (lf 6913024067) (lf 117659958689846) (lf 483379)) (node (lf 105565801365660) (lf 69826438324271) (lf 105565801365660) (lf 105565801365660)))) (node (node (node (lf 40134926082057) (lf 35738356228129) (lf 9445818464107210014928) (lf 40134926082057)) (node (lf 14832345243) (lf 1663175) (lf 3178773) (lf 14832345243)) (node (lf 102815948431523) (lf 6241869901) (lf 3162479) (lf 102815948431523)) (node (lf 1515577) (lf 7047274569) (lf 1753174) (lf 1515577))) (node (node (lf 5570256915) (lf 178125716103234) (lf 1007723) (lf 5570256915)) (node (lf 53330676293657) (lf 6107619411) (lf 3309863) (lf 53330676293657)) (node (lf 11879686315) (lf 69825364451359) (lf 3416479) (lf 11879686315)) (node (lf 106115288604825) (lf 61030076801067) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 118209782145171) (lf 57730333745161) (lf 140754603065534) (lf 118209782145171)) (node (lf 93469629776035) (lf 122060220711062) (lf 3440955) (lf 93469629776035)) (node (lf 7449468967) (lf 53332555800657) (lf 1245208) (lf 7449468967)) (node (lf 4094124077) (lf 132507057873101) (lf 4094124077) (lf 4094124077))) (node (node (lf 120407060603027) (lf 14698504387) (lf 3482023) (lf 120407060603027)) (node (lf 127005875298467) (lf 14564270233) (lf 3277149) (lf 127005875298467)) (node (lf 1387141674337452068) (lf 13060772241828601151522) (lf 117660227125306) (lf 1387141674337452068)) (node (lf 69823350956091) (lf 140203907735787) (lf 69823350956091) (lf 69823350956091)))) (node (node (node (lf 13423149193) (lf 11806208975238511067168) (lf 9445818464106941382832) (lf 13423149193)) (node (lf 2214846491) (lf 1958087) (lf 3424537) (lf 2214846491)) (node (lf 128654404575394) (lf 12839366271999406604316) (lf 3408241) (lf 128654404575394)) (node (lf 3825655833) (lf 7047028777) (lf 126458870415456) (lf 3825655833))) (node (node (lf 84672462880915) (lf 1630279) (lf 8523833435) (lf 84672462880915)) (node (lf 123708011454617) (lf 1810649) (lf 3244331) (lf 123708011454617)) (node (lf 12685025453) (lf 140202833862875) (lf 3539325) (lf 12685025453)) (node (lf 94905178124558541550665770) (lf 131407546245323) (lf 94905178124558541550665770) (lf 94905178124558541550665770))) (node (node (lf 1253401) (lf 114912455598217) (lf 141304358904001) (lf 1253401)) (node (lf 1315075283132653602) (lf 5973401625) (lf 3440961) (lf 1315075283132653602)) (node (lf 62126769446953) (lf 12986944728738332016672) (lf 109962437656616) (lf 62126769446953)) (node (lf 4362575917) (lf 130307833036972) (lf 4362575917) (lf 4362575917))) (node (node (lf 119857237680274) (lf 7315497035) (lf 3178765) (lf 119857237680274)) (node (lf 1384489) (lf 51133398278171) (lf 3514795) (lf 1384489)) (node (lf 1499191) (lf 13208364209916567371846) (lf 126456320278586) (lf 1499191)) (node (lf 69823216705591) (lf 17114734831) (lf 69823216705591) (lf 69823216705591)))) (node (node (node (lf 1417373) (lf 141300197695649) (lf 1666398938913718322) (lf 1417373)) (node (lf 2080595991) (lf 1513262256791060552) (lf 3277083) (lf 2080595991)) (node (lf 3020251173) (lf 15101305037) (lf 3391859) (lf 3020251173)) (node (lf 466985) (lf 128108608430249) (lf 2080894) (lf 466985))) (node (node (lf 1243008891927830546) (lf 127007083520195) (lf 208915397443676) (lf 1243008891927830546)) (node (lf 2617548835) (lf 120960776175764) (lf 3391797) (lf 2617548835)) (node (lf 15906349229) (lf 14967070935) (lf 3441023) (lf 15906349229)) (node (lf 103916399583387) (lf 129758144315562) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 7969714099905612644488) (lf 7969930299079227113608) (lf 141304291655872) (lf 7969714099905612644488)) (node (lf 11544101029) (lf 5973286937) (lf 3457357) (lf 11544101029)) (node (lf 132504104607913) (lf 9445746397716005126304) (lf 126455112319016) (lf 132504104607913)) (node (lf 499741) (lf 69826572574827) (lf 499741) (lf 499741))) (node (node (lf 2214830101) (lf 100344827939109294114947140) (lf 3293453) (lf 2214830101)) (node (lf 89462576903014139050622984) (lf 121510733373595) (lf 3457383) (lf 89462576903014139050622984)) (node (lf 11437260579666835849238) (lf 130857454854310) (lf 1572928) (lf 11437260579666835849238)) (node (lf 140200686117051) (lf 17114718439) (lf 140200686117051) (lf 140200686117051))))))
set_option maxRecDepth 65536 in
private def p2302602 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16522d4c08b0049 0x16722d5c58f05a6 0x158a2d6c5990712 0x16122d7c1930336) (w 0x160a2d8c2d305aa 0x160e2d8858d05b2 0x14c22d8c3890849 0x1214014446d88da)) (q (w 0x8ec137822c8b67 0x8ee12282c8845b 0x11222dac1d90881 0xd0c18145b783ee) (w 0x13822ddc2710b73 0x11da2dec4830a4e 0x1400e84630a4e 0x74232847888c7))) (q (q (w 0xc122dfc48508cb 0x146c27f45c180e6 0x170e136802489ff 0xf022e2c3ed0781) (w 0x74c0b745c78226 0x9141c045c982ce 0x11ce23984ca8b97 0x148c25644cb836e)) (q (w 0x17361868442895b 0xc122e7c53b0a71 0xc8c16545d18632 0x14b6297852c8ba7) (w 0x110a237c46f0961 0x57c11241cd839a 0x126e294849a8963 0x1756014806d090a)))) (q (q (q (w 0x134a24cc5270931 0x12fa262c4c50a76 0x9141be44bf8a5e 0x17661ff844c8baf) (w 0xdfa2edc3290895 0x7f40c445dd81da 0x11b623684c08bbf 0x74c0dc45e18886)) (q (w 0xa4235848c8bc7 0x123629284e888d7 0x14aa274c1f30895 0x179e21f85e58b9e) (w 0xdf22f4c1f30891 0x90416645eb87ea 0x17be0ca84268bdb 0xb322f8c19b084d))) (q (q (w 0x90c1be45f385ca 0x17de17883608beb 0x105a2fcc20108a1 0xf5a2fdc3f7054e) (w 0x9242f545fd850a 0x180614b844c8bff 0x422301c1a9030d 0x7c0f2460581da)) (q (w 0xbc03641e583ce 0x122c278851283cf 0x110a289c02907d6 0xb44211460783b2) (w 0x182e0d084268c13 0x5ba23bc4770039 0x18360cd81670396 0x17a2307c1cb0429))))) (q (q (q (q (w 0x5f22f4c43507ca 0x16fc014461182ca 0xde61f283788b7f 0xdda309c16d02f9) (w 0x11c426c461587ca 0xe1226cc21508e3 0xf7c223461781de 0x186e0d284268c33)) (q (w 0x13f230ec04d00c5 0x187e29f84fd8a4a 0x1862264c5250991 0xb7430d4619886a) (w 0x110c29684f28c37 0x1794223462186a6 0x17942214623887e 0x14e429d85148c4b))) (q (q (w 0x73621981cc8a2b 0x14e621981d30885 0x189e21783c5087d 0xa227ac4f709e9) (w 0x146c28c4487890e 0x146630f844689ef 0x8ea314c4350891 0x149424b462b85c6)) (q (w 0x18b61fc844c892f 0x18c032803100a9 0x18be0b3816e8063 0x1182287c5270a1d) (w 0x18c6229844d03fe 0x1582241c5270905 0x107a2b0c16702ca 0xe3c211451f8a3e)))) (q (q (q (w 0x137629384dc8c67 0xf4e1e9802307a9 0x1014220852d0a2d 0x116c156841687ab) (w 0x18de1a084528c6b 0xa206ec0cb01b9 0x111a2dec2a10b7a 0xc3421f463987ca)) (q (w 0x1454202463b8862 0x18f606681c28a2b 0x110231fc42d0881 0x190e2178641878a) (w 0x11fe00e84f108fd 0x5c2322c08502e1 0x7201ec03d03be 0x10fc0ef81dd0626))) (q (q (w 0x77c22146478882 0xa2324c31503bf 0xf4401244838906 0xf1c00e43cf879e) (w 0x14a423c86470792 0x10b43248029090a 0x1216297850288f3 0x5bc260c5250981)) (q (w 0x191e00980648a07 0x98a283c51b0a0d 0xa3420c464b8026 0x9c41dc464d8822) (w 0x42409e80dc8c9f 0x32c07a40dd8216 0x18e00980628197 0x16d207ac42d0891)))))) (q (q (q (q (q (w 0x10e42db4651885a 0x194e16985f08b6f 0x1232ac2d50c65 0x11a4002446788ce) (w 0x11a623e801c800b 0x7223dc47b0039 0x1224014401d8902 0xa6245802888fb)) (q (w 0xdba13fc4df04fd 0x147420f436f89f2 0x107e290841e8903 0x13aa13fc51b04fd) (w 0x14ec24044898a76 0x122e29784cc8903 0x147a266c52f09d9 0x149420f44df8a5e))) (q (q (w 0x12ae29384aa883f 0x1242259c5270965 0x14a425244918a52 0x12d629484b4894b) (w 0x124a23ac52308e9 0x148c25344938a46 0x119e2918466894f 0x11a2002c5110009)) (q (w 0x144423e44698a22 0xa6278802888fb 0x7225dc4d10975 0x4cc1e0401d89a2) (w 0xe5421244d18772 0xee426883d889d7 0xb4c16e854a87b3 0x10c4219857089db)))) (q (q (q (w 0x13e6027818889e3 0x13b42c682d70a99 0x165416e854e89db 0x146e1e2859a8a23) (w 0x152228ec23304bd 0x153228fc58505ba 0x147e28f82d905be 0x1672290c1f70895)) (q (w 0xf741d9451b8a36 0xde61b283788a47 0x15e2292c0af06a9 0xdf2293c433085e) (w 0x134408a45298736 0x155a1e0c2910782 0x98a297c55b05b2 0x5ea29dc28b052a))) (q (q (w 0x64c2a9416d82da 0x7bc2bf4549833e 0x66c0cf85548a97 0xb1615782c48a9b) (w 0x16ca2abc19f0ab9 0xc942c7455b8936 0x118a192c5930b2a 0x13240b6406980d2)) (q (w 0x118e06a816e82db 0x1340c441cf839e 0x15e60cf84268ae3 0x161631582990bad) (w 0xdae1b582b109bd 0xb942c6c04d0595 0x19661cb85868caf 0x73a159c2b308cd))))) (q (q (q (q (w 0xfb41be41cf82ce 0x52e0a585d48cb7 0x4340dd802b00d9 0x6e225ac49b096a) (w 0x35a2eac17100f6 0x914166465d894e 0xb2a166c04d05d2 0x174a32fc04d067e)) (q (w 0x14f40be844b008e 0x33408a45d3898e 0x175e1cd85d6822b 0x12f22b8c5710ab1) (w 0x132e0e781230996 0x119409181e70375 0x7ec0b3855b0b66 0x420f3c4cf03f2))) (q (q (w 0x4608080ff049e 0x74c220864903cd 0x1b207fc5390626 0x5c4234802b093e) (w 0x42080c167039e 0x121c1b7847506ea 0x1b400080030052 0x16fc06a81290ab6)) (q (w 0x130c25e846f0902 0x7ec0b381d30202 0x16fa008c44703f2 0x11e400881bb0246) (w 0x59c07f84270692 0x19240fc81fb05e6 0x14e418981d30882 0x109a008c53f099e)))) (q (q (q (w 0xb7421340ff85a6 0x16fa008c01103cf 0xc4c00884c1039e 0x7e40fd85390c92) (w 0x6ec1d8827e8023 0xb4015822f083e 0x12d401f83c70006 0x11ac2d9849509b6)) (q (w 0x59c0e9834b08fa 0xb6416e81f903f6 0x107c1d781ba8007 0x12d401f802d0056) (w 0x111c23e85b3092a 0x7ec0b381d30006 0x7ec2df82dd03f2 0xc4c2df400383f2))) (q (q (w 0x14cc0fc81fb0006 0x73c29585cf08e6 0x18bc068816702e2 0xe0e985310982) (w 0x195c28f862b0aa1 0xb4c191856b0b1e 0x16f41aa41cf85ba 0xc5403f82d9039e)) (q (w 0xc1c883950036 0x7ec1798427084a 0x14d427a81f903ee 0x4429884c102e2) (w 0xf32001c1d302ce 0x1062008c47f0a16 0xb4c2b8401b82ba 0x15542a381ab084e))))))) (q (q (q (q (q (q (w 0x154c0f781eb03ce 0x59c265407f83ee 0xf9c1f183cc839f 0x122c08081b883cf) (w 0x112429f853d0982 0x11fc2d9850b03ce 0x110418981cf08ca 0xcac0b381d30a72)) (q (w 0x112401d814a83cf 0x173c0b881b9036e 0x14c429584c108e6 0xcac0b381d303ce) (w 0x130423985d48077 0x52e32485310a56 0xd5c02c800f0541 0xfc08683c505ba))) (q (q (w 0x1254013809f012e 0xac08084e30966 0x119423b846901a2 0x18bc0b881b9036e) (w 0x125c260848b09ea 0x112c29f853d0a86 0x110418981cf03ce 0xbcc0b381d30a72)) (q (w 0x124c01d803e801f 0xac195806d093a 0x173c0b881b90896 0x14c429584c108e6) (w 0xbcc0b381d3001e 0xee16e860a801f 0x1660b381d30295 0x13ba04bc65d08f5)))) (q (q (q (w 0x166204fc31708d2 0x15ac2c78587059a 0xb7416c83910a9e 0x346213842505a6) (w 0x6da080c3910849 0x52e0ea84410246 0x109a0e7c54d084d 0x9f423241d58a92)) (q (w 0x59c0e8864483cf 0x22c019804483a3 0x10e429080d0808b 0x10e4001800e81a3) (w 0x164c21c800300b2 0x3e06883270007 0x157c298837302d9 0x163431585390aa6))) (q (q (w 0xb4429783490a8e 0xc8c213803b084a 0x176c224844b0ab2 0x3e007843900fe) (w 0x14b429c830d0005 0x155c2ae800f0a7a 0x7bc22540038b2a 0x1661868538801f)) (q (w 0x14e203fc46d02e1 0xc2cf40d188da 0x13414a85f282db 0x8ac1408234845f) (w 0x9fe1e58440849f 0x8ea189c19f09d5 0xe5c212423b85ce 0xa7c00e84e4862f))))) (q (q (q (q (w 0xc4e189859c8657 0x88e05b81ab0445 0xbe21abc3e30891 0x108a1b7c52b0912) (w 0x30c06b437385aa 0x30408f810c8187 0xdd6189855c823f 0x15fc2b582230a9d)) (q (w 0x19415680168447 0x7a404a809306c6 0x2dc0d58225026e 0x24e1688578802f) (w 0x98c2cc82450b1d 0x109c1c3839105ae 0x161a09bc19d084a 0xab409b41e9862e))) (q (q (w 0x15c0ce801503d2 0x5b422d822300af 0x7bc0fb81eb06ea 0xdfa09bc1ef0afe) (w 0x24c09b419d87da 0xdd402b816c826f 0x15c00b854e80af 0x116c0fb81eb0ad6)) (q (w 0x5b40d9813703ca 0x70a00bc09306ea 0x4c40e340578406 0x69c2134093838a) (w 0x4de14883068263 0x175a0d3c42d0c0d 0x20410941ef87da 0x9341bb41f7842e)))) (q (q (q (w 0x9fa111c4030846 0xa3c1c2427f83ba 0xe5e1ef862886eb 0xebe0c881ed0c1d) (w 0x84a1d8c0a700bd 0xe741bf43cb83b2 0x5bc092821287c7 0x75c231412583ae)) (q (w 0xec602383b083af 0x5ba1f3c1430425 0xf9a05fc0c7017e 0x2dc11040c7829a) (w 0x14b426a414d8356 0x6ac02685de8443 0x114c204845087cf 0x118e0c282ce8813))) (q (q (w 0x26e04d809d0895 0x18a204ec2a9081d 0xe742ee446b87ca 0x34606885c888df) (w 0x17a239c32906a1 0xcb4223447585de 0x6440bd4477886e 0x4dc182417b82ca)) (q (w 0xab422d8362826f 0x26c0a385b288f3 0xd3410a41478892 0xd3629b8471084e) (w 0xd342218349084d 0xd360af84188693 0x11f615682eb06b5 0x91417383390591)))))) (q (q (q (q (q (w 0xac615882b28903 0x25614280950049 0xefa0a2c14506ad 0x57c20842b38226) (w 0xa425780e486af 0x88611082148053 0x84a208c4e30541 0xf0c1dc44938252)) (q (w 0x6540bf449784ce 0x1276312844882ff 0x113a257c2010c05 0x12ce1f7845703fe) (w 0x61a25ac1ed0c25 0x74c22044bd81d2 0x61e10181868987 0x99201bc041006d))) (q (q (w 0x142130c2610512 0x10cc2614051806a 0x132e1b286148987 0xdaa1e0c2990781) (w 0xb5c098436b8876 0x6660cc81d68263 0x52a007c439001d 0x3dc00b414b8866)) (q (w 0x75e0098108802f 0xb2221dc0130215 0x90416444cf852e 0x13be1fe844c89b7) (w 0x2f4048801300c1 0xa3c16440918176 0x142e01a8074817b 0xc24181808f00e9)))) (q (q (q (w 0x111c0a885128a43 0x3a289c5cf0896 0x4bc0b0400f8bca 0x14e621686228a5f) (w 0x113220cc3a10831 0x2dc1b0455387ee 0x128e25584a28aab 0x17b20ebc3a103ad)) (q (w 0xadc18244ab809a 0x156e1cf85ca8ab3 0xc7e18f83210049 0x108a047c08f0a15) (w 0xa5c1bf455f8b5a 0x124425043818702 0x15e616b84268ae3 0x114a2c6c1950849))) (q (q (w 0x133e19d82e1099e 0x922dec19b0b61 0x18722e5c31d0636 0x90c1c145d5835a) (w 0x176e1cd83f50707 0x16622efc0710049 0x17321c8c55d0722 0x124a2e6c2f309e2)) (q (w 0x784012412d825a 0xcf422641e383c6 0xc8619083ce8927 0x14661f2851906f1) (w 0x4522f6c0b906c5 0x20c0f345f389a2 0x19443038129028e 0x14c429f83cb042a))))) (q (q (q (q (w 0x4a60ec842d09ae 0x3e407384a301ad 0x31c109816f024a 0x102c0a040c783b2) (w 0x3b40c540e7881a 0x496101845281f3 0x22405d83590899 0x113202ec06100ba)) (q (w 0x4d40b1414788c2 0x129c23d4163820e 0xa7614e841683cf 0xe021acc04f059d) (w 0x852251c0ed073a 0xfcc1f1421583b2 0xe0e1ff838287c7 0x1572253c2e309b5))) (q (q (w 0x19c03444db8cb2 0x1a612482c880cf 0x15522fbc2ad0bed 0x49c04f455588b6) (w 0x4140818140824f 0x9405c80610362 0x704038835d00aa 0xbac16482bd04b6)) (q (w 0xa3c1438235026e 0x1c230830304da 0xd0c0ff82030016 0xc0c149844c8207) (w 0x4da081c1030686 0x1652081c103037a 0x16ac21141058652 0xcd4194c387037b)))) (q (q (q (w 0x108a301c303067e 0xb24194460f870e 0x2c136823504b2 0x4dc301828f0602) (w 0xd7410e845c8c27 0x8d412c861306b6 0x180c1368301050e 0x40e081800b026e)) (q (w 0x169e216842f0b4d 0x180e2cd83650b31 0x105228cc4350a31 0x10aa309c16108be) (w 0x152408046158a9a 0x40610185990aba 0x40230ec45506b5 0x9b411a839b0742))) (q (q (w 0x1662080c00b0b72 0x10922dcc59b07ca 0x13b430a45498a92 0x1856067818508ea) (w 0x117c05d8415026a 0x7f42a442098412 0x129c15e82090a93 0x188e012800b046a)) (q (w 0x116c322c54d0849 0x96c1d0862306b6 0xa4c143823504b2 0x2c1c3830304da) (w 0x4dc08080710382 0xaf410446238206 0x184c011823504b6 0x7042a4800b070e)))))))) (q (q (q (q (q (q (q (w 0xcd4145829900e2 0xe1c0818101067e 0x108a011c1370c46 0x8c1d081018b06) (w 0xe1c311833f066a 0x94416440238206 0x8040a3410384b2 0xd6c10e835c828f)) (q (w 0x82600582348383 0x11d42a4c4ed0845 0x1c1c3861700aa 0x178e0b385e28c27) (w 0x115c06f86150409 0x37e08c83870742 0xe9410d86470a91 0x113430980df08c2))) (q (q (w 0x96412d82c906ba 0x7c04580890412 0xa3c149828700ea 0x16ec181813704da) (w 0x8c00383870686 0x8403a813681bf 0x8c0058007046a 0x8604580748017)) (q (w 0x15d2045c16d0ae9 0x14c0c541198006 0x46407481a90c8e 0xb241ae818b8b3e) (w 0xcd40c54209800e 0x840448209067e 0x81c003813700ea 0x96412882550416)))) (q (q (q (w 0x2e01180df0016 0x15d2011c45b0829 0x7642bf40df83a6 0x82628d84408317) (w 0x32010c0330041 0x184e183803380e6 0x115c06d81e50281 0xe920a0c40d0742)) (q (w 0x1740c081ad070a 0x8040a3835d0172 0x1942a4405d8042 0x81422c821b043a) (w 0x94226814100ba 0x96c01a806f0592 0x8d4006811b04b2 0xa4c1158287051e))) (q (q (w 0x2c1c383030502 0x1761a181370042 0x91c0064141840e 0xb2c164804f0303) (w 0x81e1278302809f 0xc0c08c83a1049d 0xe8408c421b8b3e 0xe1c2cf84230b06)) (q (w 0x17410d8119867e 0x8760c9856a8437 0x86c22d847d040d 0x86e10d83350282) (w 0xc0c127839f02d9 0x9641d1440d8aea 0xe1c20681bd009e 0xc0c14381c0809f))))) (q (q (q (q (w 0x70412c82068383 0xcfc194404f809e 0x13c19a804f0383 0x1740a0821b0416) (w 0x8ac006404f8016 0x34118858280bb 0xe1c19a833f0846 0x4dc039805d0606)) (q (w 0x13e02781418016 0x19602f818300c9 0xc0a05fc0bf018d 0x11aa02ec5c100ba) (w 0x65c2a740c78c3e 0x9c418141838ad6 0x2c02783c1032f 0xd04164400b8282))) (q (q (w 0x5061a08601009f 0x1092103c33f0c55 0x10bc291420b843a 0x141c2cd859d0b32) (w 0x2a10dc6030a66 0xf942d2400b8572 0xf7c2d0440d8b46 0x15fa206c40d07c2)) (q (w 0x7b62ba856b03da 0xc0c19b83410201 0xe1c12782350506 0x115418c835a8a93) (w 0x13c19445a1866e 0x96412a85a104a2 0xa0c181404f8a92 0x22a11ac24f046a)))) (q (q (q (w 0x94611a83a1009e 0x39a141c54b0ae9 0x1d400380db0236 0xd7404481e5004a) (w 0xa1c12c83a108fa 0xc0c18282350502 0xd6a06dc2510632 0xc64073c25904aa)) (q (w 0x8d41d0808b08b6 0x402045c04f01b6 0x13c08c40db867e 0x13e04583350116) (w 0x13e02783f10c9d 0xb22045c1d30375 0xa4c18141198666 0x7520f2c4530237))) (q (q (w 0xd0c0f2425189da 0x82a2a4c2b90653 0x22410f850b0312 0x6f4073835d08ba) (w 0x40c182825904aa 0x152415c8387046a 0x39c19a81c101cf 0x33a027c04f0016)) (q (w 0x64c0b840d981b2 0x16bc21240e78ad6 0x15d42db856a8207 0x19542b341c18b3e) (w 0x22a10fc5650ada 0x524086408b8866 0x1b2086c1bb0372 0xc0a050c1b70142)))))) (q (q (q (q (q (w 0x32285c271066a 0x9e40934035806a 0xf7c2028403010e 0x49e1e286410c4e) (w 0xc0a2a4c3c50809 0x67c212454b8666 0x3e00781cc8acb 0x18720e6c021026d)) (q (w 0xb542c84567866e 0x7cc2bf45918b12 0x44c0e345a18ad6 0x168e24283b48227) (w 0x33a2d2c1650ad5 0x17b412840cf821e 0x81c15e805500c2 0x117406780ef0362))) (q (q (w 0x43c0e181e10276 0x96c12a8233004a 0x1c403983a904b2 0xa641c24055826e) (w 0x4ee07580cf852a 0x6c630c83df0a29 0x1541cf813b0469 0x4dc0398329001a)) (q (w 0x36a02ac04f0016 0x4de1c380db866a 0x15602a839b046a 0xc0c18282810bbd) (w 0x81e14886128277 0x79202ec04f00ba 0x40a0f2c3430016 0xe941c380d901d2)))) (q (q (q (w 0x4ec08781c303c2 0x167c206844681b3 0x92128c52b0b9e 0x70c08782558466) (w 0x94410481c904b3 0xc1c03883230b4e 0x17400580d90522 0x1541d181e5009e)) (q (w 0x70c0f0864481b3 0x8d409d83a1021e 0x13c02e800b070e 0x78412a413b81b2) (w 0x1914148830700e2 0x2c1c383a704b2 0xc1c038805500ba 0x156027813b0522))) (q (q (w 0xe1c02a83a101b5 0x65c02ac13b01b2 0xc1c0df83be80bb 0xc04089820680e3) (w 0xc040e2407180e2 0xacc180811281b3 0x13c06c805c81b7 0x17406d86130016)) (q (w 0x1c4005804f00aa 0x154027800b00ba 0xa2c14c84148017 0x15fc274856a809f) (w 0x2c118813680ab 0x1c62c1860e80bb 0x2c115805d0605 0x43c0c0400b8572))))) (q (q (q (q (w 0x3202ec30900e6 0x24c2e540d9845a 0x1122039c0730b82 0xd0c2a940db8bce) (w 0x4ce09981c28227 0x4de0e98167036d 0x1502024c0490019 0x6942a3413b8a0e)) (q (w 0xc6423e41818346 0xab4173835a832f 0x69604480b88347 0x320dfc0b70bed) (w 0xe1c2b240418082 0x2ac1aa41c58aba 0x2ae27185b30542 0x16540e4c2d90845))) (q (q (w 0x6bc05b822683cb 0xb8405e854a840f 0x163a05ec3190666 0x161c2cc80bd0caa) (w 0xe841c3858703ca 0x66c10940bd838a 0x13e400641cb8396 0x18e20d4c1a9097a)) (q (w 0x66c21241e5886a 0x1092109c3870afe 0xd72113c54f0342 0x2dc1918319054a) (w 0xc64285422b85e2 0x14b427b81270b36 0x89a093c53d0a82 0xe8c10983870456)))) (q (q (q (w 0x49c2234213817a 0x16641f0842d0426 0xe1c17983470b3a 0x197c10e4127817a) (w 0x108c21282d10a22 0x49c0de8127070e 0x1602093c59f070e 0x26405842138336)) (q (w 0x12e025800c8133 0x161a113c3410899 0x10cc09b422b86e6 0x1be03785c2826f) (w 0x9c409383fd0771 0xf641428302845b 0x49c1fe8271045a 0x8415f4127817a))) (q (q (w 0x8b618c85d105d6 0xe1c11684a70379 0x49c1e9800b0746 0x18241644127817a) (w 0x8430482be837b 0x8d60a38452845b 0x148a128c27109a1 0x11642fc425586ca)) (q (w 0x96e32e84b684b3 0xc22140c19b0afd 0xc0a047c303011e 0x16e42cf426d84da) (w 0xb24147808e850b 0x6442e9428b8596 0xace20f81288543 0x43215ec20508a5))))))) (q (q (q (q (q (q (w 0x6bc21d410d8056 0x25609f809485cf 0x178a09fc2e90955 0xb8408c42f38866) (w 0x22e0b3808a8233 0x732180c203099d 0x111400b41cd8576 0x86e28d821a802f)) (q (w 0xa15dc4370a25 0xab43254329868e 0x115c089435585e2 0x7cc0c882b28227) (w 0x45a159c42d02ca 0x10b42cf40938126 0x10bc1ee83d48747 0x15742cd838d02ae))) (q (q (w 0x110a0abc5990afe 0xa3c181407f80fe 0x144184438d8592 0xe960c886108613) (w 0x1142063c0c70995 0x55c2ce43bf83fe 0x64403f41578a36 0x10b406d43d582ca)) (q (w 0x4ce04a813281b7 0x18fa1ecc42d0939 0xf76216844b0bca 0xdf21dac3650769) (w 0x18a21efc293051e 0x4ee21a83b30276 0x1036149828f0c2d 0x44608883d10775)))) (q (q (q (w 0xdf2049c093038d 0x111a217c2950532 0xe0221dc42d0c4a 0xd0c2ec438181da) (w 0x5f4262821488bb 0x55e0c5815682fb 0xf521d8c0390761 0x103400643d583b2)) (q (w 0xaf224ec52104de 0x62c07342bd87fe 0x12ae1ff863081cf 0xf7c18144b78686) (w 0xffc09244bd8632 0xd0c25e84b6898b 0x133e2d784268997 0x113422a84570b06))) (q (q (w 0xd0c26284cb07e6 0x3ac1ff83748997 0xc0c2e0826f001a 0xea41a184b70632) (w 0xe1c322400d8996 0x132c20481ff073a 0x15ca006c00d0686 0x3b41ba40eb8986)) (q (w 0x9be1818453040a 0x1c422e845907fe 0xdd61d48343001a 0x1c61ba831900e1) (w 0xe7422684570c89 0xe1c1a1807107e6 0x51c10e842680e3 0x1774102414788a6))))) (q (q (q (q (w 0xd0c2298071001a 0x11340a38457039e 0x161a006c5830686 0x73e2ce81478726) (w 0x341f983758846 0x1c41a184bd0b06 0x1c61a084aa801b 0x9241728051059d)) (q (w 0x9bc1008021057e 0xffc1a083050c6e 0xd04181824f00e2 0xb22038c3a9001a) (w 0x341a08249056e 0x92408c407180e2 0x1c4124837c8403 0x1c61ff800d0402))) (q (q (w 0xb2417280510ab1 0xd042628249059e 0xd6424e4051801a 0x115c1a08249057a) (w 0x14403883f3044e 0x64c213400d801a 0x42c09e841280a3 0x18cc2c3407182b6)) (q (w 0xe3c2c3410b8b32 0x8062c1810a827b 0x115c2284227801a 0xe34168810a84df) (w 0x42e1a1800d044e 0x9ba15ec3f70249 0x66c2bd426f83fe 0x108c2138213071e)))) (q (q (q (w 0xb3c17283088683 0x80c14b81410526 0x506230863108a2 0x4f42c482d90b2d) (w 0xaf42d784cf084a 0x89c1a1800d0282 0xa2c16883408283 0x89c1a1800d0282)) (q (w 0xa3c02e81c28283 0x9bc2af82d10592 0xd0c00681ff03c2 0x50408582270b96) (w 0xb44089855e80bb 0x340a0805d0516 0x109a02ec2270686 0xe3c212410b8b22))) (q (q (w 0x492089c5af0216 0x3408941418526 0x17418c83030282 0x16f42bd41138686) (w 0x3408581130b16 0xc6418181410b5e 0xafa089c34300ba 0x6920f0c319049e)) (q (w 0xc642b3835f05da 0x44c15484550ba2 0x782089c34300ba 0xc6418185d10042) (w 0x84c08541e18686 0x17c42bd410b8c66 0x340f082d10216 0xefa085c05d0226)))))) (q (q (q (q (q (w 0x14410f411388b2 0x3408981e105a2 0x1741a1810b04b2 0xc64181828f0232) (w 0x104a006c34300ba 0x157a028c3bd025e 0x60c213405d8b56 0xc0c14986308217)) (q (w 0x16b410541198686 0x7861a1863107fe 0x78c02b810f01b1 0x80c039845108c2) (w 0x172c18d82b903c2 0x15e1a1800d0232 0x42a031c1af00c5 0x9b2039c2d105de))) (q (q (w 0x1034039410f8686 0x36408785a9057e 0x341a183050606 0xd0c182830300de) (w 0xe141cf80f080df 0xa3c1ef8007046a 0x1bc00f80750526 0xd0c182830300ae)) (q (w 0x16b4116406f801a 0xd0c182805700de 0xe7c2d581d480df 0x18ac1ff82350bea) (w 0x172039c00d0686 0xd0c04782b70596 0x176039806f00ae 0xa1c147860904b9)))) (q (q (q (w 0x1cc2d6812700ba 0x17602b8343001a 0xa4c1e9800b06f9 0xd0c181805d051e) (w 0xb4c0e9856e80df 0x86c211820901d6 0x99c253806f0b5a 0x3428d83430606)) (q (w 0x17415c80570a4e 0xd7402d825e80af 0xafc02282a50486 0x174400682eb0632) (w 0x5040814045866e 0xc0c02281130b5a 0x8402b8319066e 0x342e882eb057e))) (q (q (w 0x8602b83370632 0x2e400983df02ad 0xd7413184590112 0x2c152828f06b6) (w 0x174418183d30042 0x15c18c833705d6 0x862dd800b801a 0x172c1fe82510015)) (q (w 0x1912005c00b0042 0xe4421240218722 0x15e1cd80bc808b 0xaf426784a70b55) (w 0x16e1a1800b001a 0x8202ec60b0a9d 0x99412e80130486 0xbbc0058057054e))))) (q (q (q (q (w 0x13b402e406f801a 0x3403ac4a700e7 0x1132037c06f0686 0x1bc1fb800b08ae) (w 0x82037c3430016 0xbbc13180130bea 0x2c153828f00ae 0x1cc00683430606)) (q (w 0x1ce0068343094e 0xe0c24e8185006d 0x4c14d802105fe 0x814032825304ae) (w 0x2c02b84530176 0x16c0e6800d0686 0x1bc03982b5063a 0xde006834300ea))) (q (q (w 0xda02dc01308e9 0xf5a01bc00b07ee 0xa9c2fd840f02ba 0x17ea032c4570526) (w 0x19418185cb02ba 0x1bc119803708ae 0xd0c006800b00ae 0x142032c5bb006f)) (q (w 0xc741e782a704e2 0x15c03283ef0b96 0xde01b800d0016 0xdc19b8455032d) (w 0x15fa005c00d0016 0x362ca858f0ca6 0x166201bc61b0a9d 0x17bc2b54051827a)))) (q (q (q (w 0x1961ca855c80af 0xffc2fa406f8b3a 0x32c1734073873e 0x56425d84e480eb) (w 0x80c2284089853e 0xf1c1e4847a811f 0x2ee26481288173 0x2f6146829906c1)) (q (w 0x32e23d82b1013d 0x422059c0b30c8d 0x1d60d7801300ea 0xdfa06cc0ed0ab5) (w 0xc9c00740eb81de 0x3be0058592801f 0xfd42eb41038b3e 0x44e21782c8821f))) (q (q (w 0x147208cc49705f1 0x2d402f41278556 0xe8431a405f8086 0xe84131414182be) (w 0x66c0944157855a 0xf240ee863e830b 0x113c14c8450832f 0xcf427741cd840a)) (q (w 0x776169835283ab 0x112a0f0c1af0961 0x17520a8c44702a2 0x246009804d0122) (w 0x55e178801302ad 0x17120ffc2430a51 0x12cc14880cf0be6 0x33e1fa84570c5a))))))))) (q (q (q (q (q (q (q (q (w 0x82e076839d0339 0x18e05b82f100c5 0x42a109c3b706f9 0xa3c109410b8a22) (w 0x86e1c384248427 0x8fc10fc23104b9 0xfa40fc8448844f 0x8b6193853883f3)) (q (w 0x104a11ac36f087d 0xcf42fc423f82c2 0xf0414a8616849f 0x7361fc862d039a) (w 0x140a128c3450aa5 0x5ba094c12903b2 0x9c1f542538bc2 0x2ee05d817a84af))) (q (q (w 0x7720bdc30d0459 0x17d2040c081010e 0xec2a841dd87f6 0x13c421f422d8b2e) (w 0x93e22c824e84b3 0x1da029c00700a5 0x2403b4007800e 0x1de1fc83b88013)) (q (w 0x5f20fcc43903f1 0x64405d417d82ca 0x6b417480908177 0x2dc0d582248323) (w 0x7c405482168357 0x2dc22d81e08153 0xcbc0fa844a83e3 0x6160f98184844b)))) (q (q (q (w 0xd2034c2e100d1 0x11e2003c0070012 0xf242df400985e2 0xb5421340358b36) (w 0x3e602680f884bb 0x109a12fc3f50825 0x6b407c426d85b2 0x9be124811281f3)) (q (w 0xa2e22d83f50139 0x15fc2b585a10175 0xe1c1a683908527 0xa962ab80448537) (w 0x163c07fc0ff0b29 0x161c1fa81fe8557 0xfd428d41ff8a36 0xade1e3859a856b))) (q (q (w 0x11bc2ae8557062d 0x7fe28d81ff056a 0x71215ac2d50851 0x10920e2c51b073a) (w 0x64c07f42b98aae 0x17fc2c740ff8ad6 0x71414581ff01fe 0x161a07fc3c30a36)) (q (w 0xb4c16c858f0bae 0x17bc28d83f50a36 0x3fc2bf81ff0ad6 0x15ac0a780ba838b) (w 0x7fc2d080f50afe 0x28c0be414f81fe 0xadc0a780350136 0x15ac21684e9032a))))) (q (q (q (q (w 0x3fc0ff85a10afe 0xd615b80348137 0x2640bf80e10bb5 0x104c0a980a9042e) (w 0x7142ca83c3055a 0x14fc2c683870992 0xadc09684650942 0x65404d854508e2)) (q (w 0x15fc0ff85a10ad6 0x146c01a83f501fe 0xb54137858e806b 0x17bc051c2d10133) (w 0x7fc2b5858d070e 0x852054c0ff0afe 0x4b423284a10162 0x7fc2b58195056e))) (q (q (w 0x9c0e280ff0afe 0x386240858e804f 0x161c01a80270af2 0x26c2a284710152) (w 0x16542bf856b032a 0x3fc0ff85a1038a 0xd612285ea804f 0xf642a2808309b1)) (q (w 0xe92041c1db01ea 0x13242e784e90586 0x54c0fb84d709a6 0x163c04183db0826) (w 0xe1c2c382ad006a 0x9c2f7858d0152 0x146c1e1842d0b42 0x15fc0ff856b032a)))) (q (q (q (w 0x9e0e2859501fe 0x146c22a83c30139 0x26e22a8492806b 0x16540ca821b0069) (w 0xfcc0ff856b0afe 0x146c0e280270b3e 0xa341ab402781fe 0xd61c383910536)) (q (w 0x146c22d815f009d 0x116c01a82b90786 0xd61e1851b004e 0xbb401a82a90aa9) (w 0x9c2cc40358a36 0x27618881de809f 0xd42a782df0845 0x2a61568418806b))) (q (q (w 0x2a42c3813d0069 0x116c02783c302be 0xc7c23e40358a36 0x9c01a82a481eb) (w 0x116c0af80a8806b 0x3fe22b82508153 0xa9c14d412d8a36 0x4b42c782d30846)) (q (w 0x9c28d83c308ae 0x146a096c0350b2a 0xa6408d414f854e 0xc342c9814f0826) (w 0x169c1e184430616 0x14b428d815f070e 0x4142cd81e50a7a 0x13c096859f0b2a)))))) (q (q (q (q (q (w 0x46e01380350722 0x20423984650821 0x150c27a811b087a 0x10042cd83c903ca) (w 0x92c02782b70a36 0x167c082859505a6 0xb4c2118035025a 0x195a040c0350b2a)) (q (w 0x64c2b581058a76 0xb741d0854f0026 0x1094211855705a2 0x163c01a85950a36) (w 0x4c082411b8102 0xd41688511020b 0xe441c380810b1e 0x412096c11b004e))) (q (q (w 0x163c096805d05d2 0x46c1c883870102 0x104030405d804e 0x17403a810a80c3) (w 0xe440af8387006a 0x176013811b0a36 0x1742c3813d0391 0xd602780350b2a)) (q (w 0xa0202ec2210885 0x144040c425006a 0x1c2028c0270496 0x191c05a8025052e) (w 0x161c1aa8013055a 0x32a038c51b00a2 0xacc1ec808301c6 0xadc2b585a10526)))) (q (q (q (w 0x16e42bf804f0c06 0x62c2cd83c9004e 0x56c0eb4083806a 0x10c020802501d2) (w 0x8cc04181ad00e2 0xd1c00982650462 0x1442c3851b055a 0x1c619c84a68083)) (q (w 0x163a041c23d043d 0x1042a782d700e2 0xe1c028858705a2 0x10621080270722) (w 0xf2a05ac29704c5 0x1514238864d02a6 0xf0c2b585a10bd2 0xd42bf804f0a36))) (q (q (w 0x13c0d68090809f 0x10422f85110b56 0x11140288587006a 0x9c2cd8391070e) (w 0x17c4040842105a2 0x103a020c0350afe 0x115415683c307ee 0x146c02885870742)) (q (w 0x15fa027c0410b3e 0x129a01ac0350be2 0x2462c78081868a 0x13c2ca803505a6) (w 0x1042cf80510b0e 0x26a013c027054a 0xc4423d403587ee 0x13e1c583728083))))) (q (q (q (q (w 0x14601f80010219 0x181204dc3390cad 0x119405540cb873e 0xcb421d40ab85b6) (w 0x4161f8849281c7 0x43609581e70185 0x1662ca80590b25 0x22a033c0670375)) (q (w 0x46e17b82b10182 0x122c1b583ad00cd 0x2c296805880cf 0x41622a810480b3) (w 0xf24033412d80b2 0x9a033c43306da 0x4b629684c3025a 0x59c033811b09bd))) (q (q (w 0x9f4245843303a6 0x130c22183110172 0x19e296843303a6 0x10cc296812d0411) (w 0x11640ea40b983a6 0x137a05cc0590172 0x52408f412d821a 0x74c0b381b90116)) (q (w 0x13ac061411f8866 0x190c08f82f709be 0x11fc25c84a90916 0x17240958347013e) (w 0x7440b384c304fa 0x110c25f80590502 0x14b421981d30172 0x53c03383cc829f)))) (q (q (q (w 0x742868347013e 0x130c13e85c90256 0x10cc0e9844303a2 0x14b402c80b90502) (w 0x46c096401d897e 0x130c13e848b02ce 0x10cc0e984430622 0x12e402840678a5a)) (q (w 0x214234847f092a 0x59c31781730342 0x9fc321848b097e 0x74c22184c304fa) (w 0x28205cc52d0866 0x35c08f802f0182 0x127c25484b909be 0x59c234847f021a))) (q (q (w 0x9f413f86430916 0x130c21981d30886 0x30412d402f8a5a 0xbc03e808b023e) (w 0x110c13f86430916 0x2e4296843303a6 0x7441a3809e805f 0xbc07b819f02da)) (q (w 0x130c13e827f097e 0x10cc0e9801d0886 0xc4c061402f8a5a 0xbdc254816709be) (w 0xc4423f84b9023e 0x9fc22184c304fa 0x74c20086430866 0x22e017848b0a5a))))))) (q (q (q (q (q (q (w 0x125425c81a100a1 0x18bc0b9846908fe 0x9f401783110116 0x130c221864304fe) (w 0x14b421981d302ce 0x1674017c48b097e 0x1424a803e80a3 0x1664015836906ce)) (q (w 0x48c2ae820b0376 0x122c008819f043a 0x9f4028862f005e 0x74c0b98443010a) (w 0x130c01383ab097e 0x10cc0b384df0a5a 0x12fc0e9862f0342 0x7ec17b806c800b))) (q (q (w 0x48c0a5859f0376 0x123c24a849908d2 0x9f400e848b02ce 0x10cc0e984430986) (w 0x68401f408b8a5a 0x18bc002802d0116 0x14b42198443010a 0x12fc0b381d302e6)) (q (w 0xb622d81aa800b 0x15a42b181f10305 0x2160cf855d0326 0x137c00b83ad026d) (w 0x130c245843302ce 0xbdc04f408b8a5a 0x9f403380408143 0x4ac21981d30886)))) (q (q (q (w 0x106002852d0986 0x74400880a10115 0x12fc00b819f05e6 0x110c13e802f0916) (w 0x130c095843303a6 0x27a00bc0050a5a 0x9f409583470082 0x14b40e984430986)) (q (w 0x19e0e88433000a 0x59c0d0803d0021 0x14095802f097e 0x10cc0e9844304fa) (w 0xeac2a7852d0986 0xbe29684c3004e 0x7840f580a105e5 0x5c08684df0aba))) (q (q (w 0x59c1a3845b016e 0x4ac028802f0916 0x10cc0e9844304fa 0xf6002852d0986) (w 0x74c221827d012d 0x14b4261812b0866 0x7ec036408b800a 0x406081b70376)) (q (w 0x3dc020c0410116 0x11a424f803d0006 0x14095848b02ce 0x10cc0e9844304fa) (w 0x165201ec52d0986 0x7ac0af8085005a 0x74400b81b90aba 0x14401e831500fa))))) (q (q (q (q (w 0x10cc0e981670886 0x83424584bf0a5a 0x127c020402d805e 0x4ac245816708d2) (w 0x74c221827d000a 0x1629684c30866 0x1403e82830371 0x122c0b381b301ee)) (q (w 0x10cc0e9802d0886 0x5c03340058a5a 0x12fc194854d0006 0x10cc0e9802d0886) (w 0x742cf80050a5a 0x161fb81408007 0xf9406382290275 0x9141748112802f))) (q (q (w 0x2dc004401d873e 0x116419e81be8013 0xbe13c829e805b 0x145a01ec39f03b9) (w 0x9c21f40418b46 0x153c16b858e80a3 0x10140a1837880cf 0x1b61f084f709fe)) (q (w 0x5140a480410a91 0xf840368541072e 0x8e2020c365086a 0x29419880c7002e) (w 0x5e1b284dd0906 0x84407d824d0111 0x1014201834f0242 0xde4211863f076a)))) (q (q (q (w 0x13f4296848509ee 0x14fc29e854104ea 0x36c06385b10276 0xd9421a83e10892) (w 0xed2036c3890082 0x12140ac863f0242 0x7d429e80fb0a5a 0x111c21285190362)) (q (w 0x139400b84830976 0x10421a83e109c2 0xa7a00bc06d0712 0x9542018275069e) (w 0x121427b8423087e 0xe2429e85410a5a 0x48413a846480fb 0x21631f843f010e))) (q (q (w 0x5e406280fb01c9 0x13dc1bc8425080a 0x214298853309fa 0x10d41f08255076a) (w 0x29424384ad0b66 0x1061c4804100da 0x10fc201834b005d 0x121429985170846)) (q (w 0x1f430c80410a0e 0x10d41c483e1002e 0x13f427b8222802f 0xbe1c4853f0a82) (w 0x121427e85170445 0xbc30c80410a0a 0xe241b283e1002e 0xbe16c842a802f)))))) (q (q (q (q (q (w 0x14941a982730155 0xfdc11f4041815e 0x8cc151826480db 0x41c09a810880fb) (w 0x3a40248060810b 0x941308231010a 0x9600981ad00fa 0x12612182a704c5)) (q (w 0x161a030c1af0165 0x10c030407d85aa 0x18604680068087 0x21611281510b65) (w 0x1aa043c2af0b1d 0xa82015c02b00f6 0x1052044c16503e6 0x1aa045c3bb0a5e))) (q (q (w 0xbec015807f02d6 0x214243849b0562 0x112c0fa815103b2 0x69c2958489085a) (w 0xfc06980408057 0x1ac0b8816f05fa 0x764015800102d2 0x130422581f502a2)) (q (w 0x13d429584890a62 0x124424d81a70a6a 0x81a000c42d010a 0x46412c404182be) (w 0x1ae20d852d099a 0x5a417d807b0055 0x94c0688175083a 0x10dc303846d03b2)))) (q (q (q (w 0x1ee1f684128057 0x70a03fc0270b69 0xcf4230408580c2 0xbbc1d08024811b) (w 0xbbc0218024812f 0x2ec0b280be813f 0x1840e340a183b2 0x2961a2812480c3)) (q (w 0x112a055c16b08cd 0x2b42e78001041e 0x76430386210a56 0x7642be40018862) (w 0x18f2056c63b0882 0xe8a030c0cd00c2 0x10c42c940af8016 0x23422940af815e))) (q (q (w 0x7c003408d889e 0x109a003c093022e 0x6b40c7801f8a22 0x2ce01a82030312) (w 0x1e04980070109 0x3cc05985ad0849 0x80c0c4818f031a 0x2140748044810b)) (q (w 0x80c0c4818f031a 0x24e31d8594810b 0x63c059c06f0849 0x80c0c680ed0312) (w 0xd1415540b9810a 0xd41f980bb824a 0x6240c780850172 0xd405d40858406))))) (q (q (q (q (w 0x1c0308187031e 0xfdc0058203010a 0x2ce25780b2806b 0x1160c783ff0089) (w 0xa641808461011d 0x23402281ad00a6 0x1c0308187006a 0x2cc0058203010a)) (q (w 0x1840c3818f006a 0x2c1018085000e 0xd609e8424800f 0x1ac2e681b509bd) (w 0x11626682fb0a5a 0xe441a8815f0539 0x11421184f3070e 0x2bc0058593061a))) (q (q (w 0x3fc2d583ef08ae 0x2c19280cf020a 0x164c043810501fe 0x15fc2ba80ff0016) (w 0x15fc25981050b2a 0x14e05780ac808b 0x62402382c50b1d 0x14c42468427031e)) (q (w 0x494101832300a6 0x8341f7800b0b26 0x4142d583c3008a 0x4142d5804500ae) (w 0x91c2e3804a80a7 0xb24165851f051e 0x15c1688345094e 0x4141f78053014a)))) (q (q (q (w 0xdc2ca404b808a 0x195a01bc105008a 0x20409e4053868a 0x16bc212859900af) (w 0x11401b8053041a 0x14e2d585f0806f 0xde0828045006e 0x84c0ce81150b89)) (q (w 0x12c01b81cd0816 0xde022820d07a2 0x6741c3820d0c89 0x114a025c04507c6) (w 0x15ca030c34508c6 0x164c06f85cd00b2 0x40202cc52d0016 0xe1c1ce80f100c2))) (q (q (w 0x334147865b0a52 0xfbc1dd81050096 0x6f2025c03700ee 0x1092030c387068a) (w 0x13602683910302 0xb3a035c28700d9 0x8140258045009a 0xd142298045041a)) (q (w 0x444035404d87de 0x11410683ef0772 0x136030804d006e 0xef4209812f00d9) (w 0x9041478289074e 0xdc022820d07de 0x29201bc04d0096 0x64401a404d87de)))))))) (q (q (q (q (q (q (q (w 0x186c2cc854f0336 0x16a01ac595041a 0x17401c8047014e 0x15ac08580e7096a) (w 0x158409e857503da 0x16bc05780df084a 0x4c1d84039841a 0x162425a83d5075e)) (q (w 0xe42bb856d045a 0x109c26082d105b2 0x173426384d50a62 0x164c06f8059061a) (w 0x16bc2ca80af0016 0x4140228035041a 0x1622005c0370096 0x109c2cb82d90102))) (q (q (w 0x12c005804d0b5e 0x15c0828045041a 0x11410685af084a 0x112005c00b009a) (w 0x2e005810500a6 0x32a01ac4390895 0x4c1cf80ed02c6 0xe609580c2806f)) (q (w 0x49a022c2ed00bd 0xb8c041404b85d6 0x15e1cf8380809b 0x10a024c39b0091) (w 0x10dc112404385de 0xbe1c9802e80b3 0x3a012c2ef0049 0x10c411a400f861a)))) (q (q (q (w 0x176057860680b7 0x164a02fc33f0b25 0xc642c9406184e2 0x1b6199859280d7) (w 0x164a03bc3350b25 0xc142c940338066 0x20e18185928103 0x1a2042c3070b25)) (q (w 0xf1400b40698672 0x21e1218156802f 0x236202827b080d 0x57c153825f00e9) (w 0x1dc041408f8742 0xe8406e40a580c2 0xc8c04140a78026 0x4c05b8030815b))) (q (q (w 0x20a018c2ef003a 0x8bc32b406180c2 0x2e60f983968167 0x21604282910101) (w 0xda05dc067084d 0x5a40554037835a 0x167405c856a8157 0x2e62bf859b0b3e)) (q (w 0x236046832b080d 0x11da040c1a50101 0x153a05fc58f050a 0x161a060c56b01f2) (w 0x161200ec54f003a 0x17c03040c3873e 0xb6409f858680bf 0x2bc03f857e80c3))))) (q (q (q (q (w 0x316036823a80ff 0xcf409c85fd06b5 0xbc41568417081e 0x11541f9800b0736) (w 0x32e19c81a2818f 0x16940b380070ae9 0x57c0d780a6800f 0x23a066c0a9014f)) (q (w 0x155a047c057014e 0x153a053c21d00ae 0x5402440cf87ce 0xc7a004c2eb0012) (w 0xe6c00482ad0036 0x95c15d401588b6 0x142429580e30a1e 0x441e6809d0622))) (q (q (w 0x582008c0af065a 0x17200dc07b023a 0x4413e827706de 0xab42bf818b0036) (w 0xabc19682ab002a 0xe1c26d81ef0b1e 0xf0c01383ab084a 0x46057859d06e2)) (q (w 0xc7c0ae83f50c69 0x175c2d540158012 0x16540bd83db084e 0x10941c384db002a) (w 0x1642df40158b3a 0x6e057832d02a2 0xbec07e80790431 0xcb400d83110056)))) (q (q (q (w 0x2bc212857f055e 0x2c42b8803e8037 0x6640ba821902d6 0x6600c80d502aa) (w 0xc3c02d82690575 0xcb409880190036 0xdc41a380e1055e 0x14dc23884890982)) (q (w 0x14c429585cf00b2 0x16aa00cc57f0ca2 0x109426d8019021e 0x4400a818b084e) (w 0x462ce859f0aba 0x561ce82490cb5 0x6bc02180250061 0x6e2bc854e8033))) (q (q (w 0x9742c34025811e 0xb841374025804a 0x961ce80250b1e 0x1614015c26d0b0d) (w 0xe7401285950556 0xc600880258b3a 0xacc1ee80390251 0x12942b585a503e6)) (q (w 0x92c1cc850100ae 0x109c03e80f706e2 0x163c157832d084a 0x30201cc18b0afe) (w 0x109c29682df0112 0x120400a858700fe 0x15fc2ce803905c2 0xb6400e4015815e)))))) (q (q (q (q (q (w 0x165415585f10c36 0x167c018857f002a 0x240f440118022 0xaaa004c55d00d6) (w 0x2421284db021e 0x73a004c0110b3a 0x109405d83870032 0x66087802a802b)) (q (w 0x104a004c0250011 0xeec1cd82ad0a5e 0xfd4075402587da 0x22a015c0850066) (w 0x9c1f683b9050e 0x136c2b240318786 0x9c1e1855d004a 0x9422f8030804b))) (q (q (w 0x72c07e860c804b 0xc62bf85750506 0x282015c06b0055 0x89c015403383e6) (w 0xb34288402b855a 0xcc2b5802b0b56 0x10941c384db0062 0x14dc16884c108e2)) (q (w 0x942da84270a62 0xdc42ce855d0afe 0x9605780090022 0x1dc035808106b9) (w 0xae04382eb055a 0x161c213839d0145 0x64006402b8056 0x942ce802b0b2a)))) (q (q (q (w 0x262cf80110012 0x24006c0650849 0x100403480148023 0x28200cc0090022) (w 0x7cc2a284c108e2 0xdc2b58055030a 0xdc42c7832d0176 0x2bc2bf80090802)) (q (w 0x66008801900d2 0x100400c81cf0849 0x30c15540198012 0x962ca802f0b0e) (w 0x660048019001a 0x2ec00a80370171 0x51c06280090802 0x2400c8011084a))) (q (q (w 0x14b400a807e8057 0x51c062802b0a7a 0x640048401084a 0xf40a340158022) (w 0x440048015084a 0x167c0048011004a 0x19c19d862a8013 0x2642c34011818e)) (q (w 0xb4421283870022 0x1cc0a34011884e 0x442ce800d084a 0x43c03740098012) (w 0x16ac16c801d0b0e 0x165421284270076 0xfc40a040098012 0x32c19080a8801b))))) (q (q (q (q (w 0x27c03a401188b6 0xe4409e801f02be 0x242cc8425070e 0x174185805e802b) (w 0x7cc1a440198a5a 0x14440c8856b00aa 0x15fc2ca853d084e 0x6403f401d815e)) (q (w 0xe4409e801d0a5a 0x15fc2cf8599084a 0x62c2bf800900a6 0x7409e4019802a) (w 0x10942d5852d0722 0xc340078001034e 0x15fc0c58019064e 0x242cc8595002a))) (q (q (w 0xd6a000c59f0802 0x116c170806d0552 0x33400d400f80d6 0x163c2128391027a) (w 0x40048599001e 0xe44008813c801f 0x40048599084a 0xbd405584de8023)) (q (w 0xecc187847b04d6 0x121404e8051032e 0x5605780270a5a 0x11f407a81330381) (w 0x7940f583230352 0x13400a853d08d6 0xe4409e80a9055a 0x180c2cd8425070e)))) (q (q (q (w 0x242cc8011050a 0x3c000845b0b3e 0xe44006813c8023 0x40048599084a) (w 0x2fc00a853c801b 0x3414286030b36 0x167c004800f0022 0x1094038813c801b)) (q (w 0x3e00080090b32 0x4c05a828f0771 0xb4403382ad02ae 0x842138387027a) (w 0x14b432883c3084a 0x42cf80090b32 0x46007800d0afe 0x11200ac06b0105))) (q (q (w 0x1541638097008e 0xa3c00a832d055e 0x55c0098237052a 0x84213813d00ce) (w 0x44273853d084a 0x42cf80090b32 0x2bc007858f001a 0x99c03580ac8023)) (q (w 0x173c1d980bf03ca 0x1fc299852b0a0e 0xa14301859b004e 0x4006800f0022) (w 0x2bc00485990b3e 0x19a006c0ff0003 0xad42148587005a 0xabc20f85310126))))))) (q (q (q (q (w 0x3bc00580270b1e 0x1409e400f815e 0x14c4049800f0722 0x342c782af083e) (w 0x180c00380ef0b32 0x400580270012 0xabc0484005815e 0x15fc2da8531083e)) (q (w 0x2c0038603004e 0x109409e80af01de 0x242cc8001000a 0x42d8859c8003) (w 0x111a000c0090b32 0x2bc13f4005815e 0x26057809c800f 0x2e00080b30439))) (q (q (w 0x3600081a10a9d 0x26c10e400b8016 0x153c1d0809e801f 0x2c140821d0402) (w 0x2e00085570342 0x2f41b180950045 0x10405b82a905da 0xa042a7845b02be)) (q (w 0x2c00081a10aae 0x87425185568017 0x16aa005c0010016 0x16542d6842300c2) (w 0x87400040118016 0xd2006c00d0022 0x1672008c33103f6 0x32401440158016)))) (q (q (q (w 0x44160837b06ee 0x14f4211800503f2 0x15d42c7800309f6 0x292001c3e10712) (w 0x5c006859b00d6 0xa002c103002a 0x8740bb854f001e 0x5400681a1033e)) (q (w 0x93c2cf40038002 0x410e8003001f 0x33c10e4003801a 0x54c0a640118002) (w 0x8dc025808d03c6 0x1c0048047058e 0x14b427b80630026 0x14f42a08587091a))) (q (q (w 0xcb4157804f0a7e 0xd1c2a7858f08ee 0xf8410e81fd001a 0x68400280030022) (w 0x541c480010aae 0x410e800d001e 0x147c1ba40038b32 0x410e80f901b2)) (q (w 0x2002c00b0006 0xdd2002c0050aae 0x2c05380050b56 0xc03480010006) (w 0x2c0e7822a800b 0x1400180a70b1e 0xa0400040038002 0x6))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2302602 : (runProg 5 (evenMask 217) (s2302602,get4 s2302602 0) p2302602).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  intro h50 h58 h59 h64 h103 h106 h114 h122 h123 h125 h188
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u72 := (R u103 (R u71 Z303 71) 103)
  have u67 := (R u103 (R u71 Z310 71) 103)
  have u79 := (R u103 (R u71 Z312 71) 103)
  have u87 := (R u103 (R u71 Z313 71) 103)
  have u39 := (R u103 Z1958 103)
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u26 := (R (R (R Z4056 u50 50) u90 90) u114 114)
  have u60 := (R (R (R Z4150 u50 50) u114 114) u124 124)
  have u62 := (R (R (R Z4151 u50 50) u114 114) u126 126)
  have good : Claims4 f s2302602 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1567,Z2859,(R u1 Z15 1)⟩,⟨(R u6 Z647 6),(R u70 Z1938 70),Z3380,(R u6 Z647 6)⟩,⟨Z973,Z2317,Z3794,Z973⟩,⟨Z1353,(R (R Z2644 u113 113) u123 123),Z4096,Z1353⟩⟩,⟨⟨(R u70 Z278 70),Z1634,(R u60 Z3072 60),(R u70 Z278 70)⟩,⟨(R u7 Z700 7),(R (R Z2034 u8 8) u39 39),Z3470,(R u7 Z700 7)⟩,⟨(R u6 Z1065 6),(R u106 Z2368 106),Z3837,(R u6 Z1065 6)⟩,⟨(R u60 (R u26 Z1391 26) 60),Z2692,Z4153,(R u60 (R u26 Z1391 26) 60)⟩⟩,⟨⟨(R u106 Z451 106),(R u103 Z1777 103),(R (R u62 (R Z3180 u58 58) 62) u64 64),(R u106 Z451 106)⟩,⟨(R u1 Z798 1),Z2175,Z3566,(R u1 Z798 1)⟩,⟨Z1105,Z2420,Z3884,Z1105⟩,⟨Z1468,(R (R Z2752 u113 113) u125 125),Z1468,Z1468⟩⟩,⟨⟨Z577,Z1849,(R (R Z3316 u124 124) u126 126),Z577⟩,⟨Z898,(R u106 Z2250 106),Z3689,Z898⟩,⟨(R (R Z1210 u72 72) u87 87),Z2486,Z4063,(R (R Z1210 u72 72) u87 87)⟩,⟨Z1509,Z2811,Z1509,Z1509⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1585 u79 79) u87 87),Z2890,(R u65 Z32 65)⟩,⟨(R u70 Z661 70),(R u103 (R u71 Z1991 71) 103),Z3386,(R u70 Z661 70)⟩,⟨Z1002,(R (R Z2328 u105 105) u125 125),Z3810,Z1002⟩,⟨(R (R Z1371 u89 89) u123 123),(R u60 Z2652 60),Z4107,(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u39 39),(R u1 Z1653 1),(R (R u60 (R (R Z3076 u58 58) u59 59) 60) u188 188),(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u39 39)⟩,⟨Z745,(R u103 Z2045 103),Z3495,Z745⟩,⟨(R u6 Z1073 6),Z2388,Z3868,(R u6 Z1073 6)⟩,⟨Z1406,(R (R Z2699 u114 114) u124 124),Z1406,Z1406⟩⟩,⟨⟨Z503,(R u103 Z1789 103),(R (R Z3233 u59 59) u64 64),Z503⟩,⟨(R u1 Z808 1),(R (R Z2217 u105 105) u123 123),Z3575,(R u1 Z808 1)⟩,⟨(R u7 Z1124 7),Z2436,Z4020,(R u7 Z1124 7)⟩,⟨Z1481,(R u62 Z2762 62),Z1481,Z1481⟩⟩,⟨⟨Z599,Z1860,Z3323,Z599⟩,⟨Z926,Z2258,Z3719,Z926⟩,⟨(R u57 (R u26 Z1225 26) 57),(R u57 Z2503 57),Z4069,(R u57 (R u26 Z1225 26) 57)⟩,⟨(R (R Z1532 u90 90) u126 126),Z2824,(R (R Z1532 u90 90) u126 126),(R (R Z1532 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z1598,Z2907,(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R u70 Z670 70),(R u103 (R u71 Z1999 71) 103),Z3413,(R u70 Z670 70)⟩,⟨Z1039,(R u62 Z2339 62),Z3823,Z1039⟩,⟨(R u26 Z1376 26),(R u60 Z2656 60),Z4126,(R u26 Z1376 26)⟩⟩,⟨⟨(R u65 Z396 65),(R u106 Z1721 106),(R u62 (R u57 Z3111 57) 62),(R u65 Z396 65)⟩,⟨(R Z761 u8 8),(R u57 Z2081 57),Z3512,(R Z761 u8 8)⟩,⟨(R u70 Z1091 70),Z2401,Z3876,(R u70 Z1091 70)⟩,⟨(R (R Z1423 u90 90) u124 124),Z2719,(R (R Z1423 u90 90) u124 124),(R (R Z1423 u90 90) u124 124)⟩⟩,⟨⟨(R (R Z521 u67 67) u79 79),Z1828,(R (R Z3260 u123 123) u125 125),(R (R Z521 u67 67) u79 79)⟩,⟨(R u26 Z847 26),Z2223,Z3613,(R u26 Z847 26)⟩,⟨(R u7 Z1130 7),(R Z2456 u64 64),Z4026,(R u7 Z1130 7)⟩,⟨(R u26 Z1487 26),Z2783,(R u26 Z1487 26),(R u26 Z1487 26)⟩⟩,⟨⟨Z616,(R u103 Z1892 103),Z3339,Z616⟩,⟨(R (R Z945 u67 67) u87 87),Z2267,Z3756,(R (R Z945 u67 67) u87 87)⟩,⟨(R (R u26 Z1292 26) u58 58),Z2594,Z4081,(R (R u26 Z1292 26) u58 58)⟩,⟨Z1540,(R u103 Z2835 103),Z1540,Z1540⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z1613 u64 64),Z2911,(R u6 Z261 6)⟩,⟨(R u7 Z691 7),(R u103 (R u71 Z2004 71) 103),Z3441,(R u7 Z691 7)⟩,⟨(R (R Z1054 u69 69) u87 87),(R u106 Z2356 106),Z3829,(R (R Z1054 u69 69) u87 87)⟩,⟨(R u26 Z1386 26),(R Z2670 u50 50),(R (R Z4147 u50 50) u114 114),(R u26 Z1386 26)⟩⟩,⟨⟨Z421,(R (R Z1768 u3 3) u39 39),(R u57 Z3118 57),Z421⟩,⟨(R (R Z786 u72 72) u79 79),(R u122 (R u106 Z2160 106) 122),Z3524,(R (R Z786 u72 72) u79 79)⟩,⟨(R u70 Z1099 70),(R u103 Z2413 103),Z3880,(R u70 Z1099 70)⟩,⟨Z1451,(R (R Z2747 u113 113) u125 125),Z1451,Z1451⟩⟩,⟨⟨Z552,Z1839,Z3300,Z552⟩,⟨Z872,(R u60 Z2240 60),Z3619,Z872⟩,⟨(R Z1184 u8 8),Z2480,Z4038,(R Z1184 u8 8)⟩,⟨(R u62 (R u26 Z1494 26) 62),(R (R Z2805 u114 114) u126 126),(R u62 (R u26 Z1494 26) 62),(R u62 (R u26 Z1494 26) 62)⟩⟩,⟨⟨(R u6 Z635 6),(R u6 Z1920 6),Z3373,(R u6 Z635 6)⟩,⟨Z952,Z2297,Z3773,Z952⟩,⟨Z1327,(R Z2616 u59 59),Z4085,Z1327⟩,⟨Z1549,Z2843,Z1549,Z1549⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1573,(R Z2880 u64 64),(R u1 Z16 1)⟩,⟨(R u6 Z648 6),(R u70 Z1949 70),Z3382,(R u6 Z648 6)⟩,⟨Z992,(R (R Z2323 u105 105) u125 125),Z3803,Z992⟩,⟨Z1354,(R Z2645 u123 123),Z4103,Z1354⟩⟩,⟨⟨(R u70 Z279 70),Z1636,(R (R (R u60 (R (R Z3073 u58 58) u59 59) 60) u64 64) u188 188),(R u70 Z279 70)⟩,⟨(R u7 Z704 7),(R u103 Z2038 103),Z3488,(R u7 Z704 7)⟩,⟨(R u6 Z1067 6),Z2382,Z3854,(R u6 Z1067 6)⟩,⟨(R u60 Z1393 60),(R (R Z2694 u114 114) u124 124),Z4154,(R u60 Z1393 60)⟩⟩,⟨⟨(R u106 Z460 106),(R u103 Z1778 103),(R (R u62 (R Z3181 u58 58) 62) u64 64),(R u106 Z460 106)⟩,⟨(R u1 Z802 1),Z2177,Z3568,(R u1 Z802 1)⟩,⟨(R u7 Z1116 7),(R u103 Z2422 103),Z3885,(R u7 Z1116 7)⟩,⟨(R (R Z1476 u89 89) u125 125),Z2753,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩⟩,⟨⟨Z578,Z1850,Z3317,Z578⟩,⟨Z913,(R u106 Z2251 106),Z3690,Z913⟩,⟨(R (R Z1213 u72 72) u87 87),Z2487,Z4064,(R (R Z1213 u72 72) u87 87)⟩,⟨Z1510,Z2815,Z1510,Z1510⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1586 u79 79) u87 87),Z2896,(R u65 Z33 65)⟩,⟨(R u70 Z664 70),(R u103 (R u71 Z1993 71) 103),Z3388,(R u70 Z664 70)⟩,⟨Z1003,Z2329,Z3816,Z1003⟩,⟨(R (R Z1372 u89 89) u123 123),Z2653,Z4109,(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨(R u1 Z373 1),(R u65 Z1673 65),(R (R (R u60 (R Z3078 u58 58) 60) u64 64) u188 188),(R u1 Z373 1)⟩,⟨Z749,Z2048,Z3498,Z749⟩,⟨(R u6 Z1076 6),Z2392,Z3873,(R u6 Z1076 6)⟩,⟨Z1407,Z2700,Z1407,Z1407⟩⟩,⟨⟨Z504,Z1799,(R (R Z3234 u59 59) u64 64),Z504⟩,⟨(R u65 Z821 65),(R (R Z2219 u105 105) u123 123),Z3589,(R u65 Z821 65)⟩,⟨(R u7 Z1126 7),Z2440,Z4022,(R u7 Z1126 7)⟩,⟨(R u26 Z1482 26),(R u62 Z2768 62),(R u26 Z1482 26),(R u26 Z1482 26)⟩⟩,⟨⟨(R Z601 u5 5),Z1869,Z3328,(R Z601 u5 5)⟩,⟨Z928,(R u106 Z2260 106),Z3733,Z928⟩,⟨(R u57 (R u26 Z1226 26) 57),(R u57 Z2505 57),(R (R Z4070 u50 50) u114 114),(R u57 (R u26 Z1226 26) 57)⟩,⟨Z1534,(R Z2829 u39 39),Z1534,Z1534⟩⟩⟩,⟨⟨⟨Z187,(R Z1609 u64 64),Z2908,Z187⟩,⟨(R u70 Z676 70),(R u103 (R u71 Z2000 71) 103),Z3415,(R u70 Z676 70)⟩,⟨Z1048,(R u62 Z2343 62),Z3824,Z1048⟩,⟨(R u60 (R u26 Z1379 26) 60),(R u60 Z2664 60),(R (R Z4133 u50 50) u114 114),(R u60 (R u26 Z1379 26) 60)⟩⟩,⟨⟨(R u65 Z399 65),(R u106 Z1730 106),(R u62 (R u57 Z3112 57) 62),(R u65 Z399 65)⟩,⟨Z777,(R u57 Z2083 57),Z3517,Z777⟩,⟨(R u70 Z1093 70),Z2409,Z3877,(R u70 Z1093 70)⟩,⟨Z1428,Z2721,Z1428,Z1428⟩⟩,⟨⟨(R (R Z522 u67 67) u79 79),Z1829,(R (R Z3263 u123 123) u125 125),(R (R Z522 u67 67) u79 79)⟩,⟨(R u26 Z850 26),(R u60 Z2229 60),Z3614,(R u26 Z850 26)⟩,⟨Z1163,(R Z2458 u64 64),Z4033,Z1163⟩,⟨(R u62 (R u26 Z1488 26) 62),(R (R Z2800 u114 114) u126 126),(R u62 (R u26 Z1488 26) 62),(R u62 (R u26 Z1488 26) 62)⟩⟩,⟨⟨Z625,(R u6 Z1909 6),Z3341,Z625⟩,⟨(R (R Z947 u67 67) u87 87),Z2276,Z3759,(R (R Z947 u67 67) u87 87)⟩,⟨(R (R u26 Z1294 26) u58 58),Z2601,Z4082,(R (R u26 Z1294 26) u58 58)⟩,⟨Z1541,Z2837,Z1541,Z1541⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),Z1620,(R u57 Z2926 57),(R u6 Z262 6)⟩,⟨(R u7 Z694 7),(R u103 Z2005 103),Z3443,(R u7 Z694 7)⟩,⟨(R (R Z1056 u69 69) u87 87),(R u106 Z2360 106),Z3830,(R (R Z1056 u69 69) u87 87)⟩,⟨(R u60 (R u26 Z1388 26) 60),Z2679,(R (R Z4148 u50 50) u114 114),(R u60 (R u26 Z1388 26) 60)⟩⟩,⟨⟨(R u26 Z424 26),(R u103 Z1773 103),(R u57 Z3122 57),(R u26 Z424 26)⟩,⟨(R (R Z789 u72 72) u79 79),(R u106 Z2161 106),Z3551,(R (R Z789 u72 72) u79 79)⟩,⟨(R u70 Z1100 70),Z2414,Z3881,(R u70 Z1100 70)⟩,⟨Z1453,(R (R Z2748 u113 113) u125 125),Z1453,Z1453⟩⟩,⟨⟨Z564,Z1841,Z3310,Z564⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),Z2241,Z3641,(R (R (R Z895 u66 66) u90 90) u114 114)⟩,⟨Z1202,Z2482,Z4040,Z1202⟩,⟨(R u62 Z1497 62),Z2806,(R u62 Z1497 62),(R u62 Z1497 62)⟩⟩,⟨⟨(R u6 Z638 6),(R u6 Z1921 6),Z3375,(R u6 Z638 6)⟩,⟨Z956,Z2299,Z3786,Z956⟩,⟨(R Z1344 u59 59),(R Z2619 u59 59),Z4090,(R Z1344 u59 59)⟩,⟨Z1550,(R u103 Z2844 103),Z1550,Z1550⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z1581 u79 79) u87 87),(R Z2881 u64 64),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u6 Z651 6),(R u70 Z1951 70),Z3384,(R u6 Z651 6)⟩,⟨Z995,(R (R Z2325 u105 105) u125 125),Z3805,Z995⟩,⟨Z1365,(R (R Z2646 u113 113) u123 123),Z4105,Z1365⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1638,(R (R (R u60 (R (R Z3074 u58 58) u59 59) 60) u64 64) u188 188),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u7 Z706 7),(R u103 Z2042 103),Z3489,(R u7 Z706 7)⟩,⟨(R u6 Z1069 6),Z2383,Z3861,(R u6 Z1069 6)⟩,⟨(R u60 Z1394 60),(R (R Z2695 u114 114) u124 124),Z4158,(R u60 Z1394 60)⟩⟩,⟨⟨(R (R Z468 u66 66) u90 90),Z1780,Z3211,(R (R Z468 u66 66) u90 90)⟩,⟨(R u1 Z804 1),(R Z2193 u59 59),Z3572,(R u1 Z804 1)⟩,⟨(R u7 Z1118 7),(R u103 Z2425 103),Z3886,(R u7 Z1118 7)⟩,⟨(R (R Z1477 u89 89) u125 125),(R u62 Z2755 62),(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩⟩,⟨⟨Z579,Z1851,Z3320,Z579⟩,⟨(R Z919 u3 3),(R u106 Z2253 106),Z3696,(R Z919 u3 3)⟩,⟨(R u57 (R u26 Z1220 26) 57),(R u57 Z2499 57),Z4065,(R u57 (R u26 Z1220 26) 57)⟩,⟨(R (R Z1529 u90 90) u126 126),Z2817,(R (R Z1529 u90 90) u126 126),(R (R Z1529 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1587,Z2903,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u70 Z667 70),(R u103 (R u71 Z1994 71) 103),Z3390,(R u70 Z667 70)⟩,⟨(R Z1027 u5 5),(R u62 Z2332 62),Z3817,(R Z1027 u5 5)⟩,⟨(R (R Z1374 u89 89) u123 123),Z2654,Z4124,(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨(R u1 Z377 1),(R (R Z1687 u105 105) u113 113),(R u62 (R u57 Z3106 57) 62),(R u1 Z377 1)⟩,⟨Z755,Z2054,Z3501,Z755⟩,⟨(R u6 Z1077 6),Z2394,Z3874,(R u6 Z1077 6)⟩,⟨Z1409,Z2707,Z1409,Z1409⟩⟩,⟨⟨Z510,Z1804,(R (R Z3258 u123 123) u125 125),Z510⟩,⟨(R u65 Z830 65),(R (R Z2220 u105 105) u123 123),Z3591,(R u65 Z830 65)⟩,⟨(R u7 Z1127 7),Z2442,Z4024,(R u7 Z1127 7)⟩,⟨(R u62 Z1485 62),(R Z2776 u50 50),(R u62 Z1485 62),(R u62 Z1485 62)⟩⟩,⟨⟨(R Z602 u5 5),(R u103 Z1880 103),Z3333,(R Z602 u5 5)⟩,⟨Z933,(R u106 Z2262 106),Z3735,Z933⟩,⟨(R u57 Z1229 57),(R u57 Z2506 57),Z4071,(R u57 Z1229 57)⟩,⟨Z1535,Z2833,Z1535,Z1535⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R Z1610 u64 64),Z2909,(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z679 70),(R u103 (R u71 Z2002 71) 103),Z3417,(R u70 Z679 70)⟩,⟨(R (R Z1051 u69 69) u87 87),(R u62 Z2345 62),Z3826,(R (R Z1051 u69 69) u87 87)⟩,⟨(R u60 Z1382 60),(R u60 Z2665 60),(R (R Z4140 u50 50) u114 114),(R u60 Z1382 60)⟩⟩,⟨⟨(R u65 Z405 65),(R (R Z1742 u66 66) u114 114),(R u57 Z3116 57),(R u65 Z405 65)⟩,⟨Z778,(R u106 Z2154 106),Z3519,Z778⟩,⟨(R u70 Z1095 70),(R u103 Z2410 103),Z3878,(R u70 Z1095 70)⟩,⟨Z1434,Z2722,Z1434,Z1434⟩⟩,⟨⟨(R (R Z526 u67 67) u79 79),Z1837,Z3298,(R (R Z526 u67 67) u79 79)⟩,⟨(R u26 Z856 26),(R u60 Z2231 60),Z3615,(R u26 Z856 26)⟩,⟨Z1174,(R Z2459 u64 64),Z4035,Z1174⟩,⟨(R u62 Z1490 62),(R (R Z2801 u114 114) u126 126),(R u62 Z1490 62),(R u62 Z1490 62)⟩⟩,⟨⟨(R (R Z627 u69 69) u79 79),(R u6 Z1914 6),Z3353,(R (R Z627 u69 69) u79 79)⟩,⟨(R (R Z950 u67 67) u87 87),Z2281,Z3762,(R (R Z950 u67 67) u87 87)⟩,⟨(R (R u26 Z1295 26) u58 58),Z2607,(R (R Z4083 u50 50) u114 114),(R (R u26 Z1295 26) u58 58)⟩,⟨Z1544,(R u103 Z2838 103),Z1544,Z1544⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1623,(R u57 Z2928 57),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u7 Z695 7),Z2011,Z3445,(R u7 Z695 7)⟩,⟨Z1057,(R u106 Z2362 106),Z3833,Z1057⟩,⟨(R u26 Z1389 26),Z2680,(R (R Z4149 u50 50) u114 114),(R u26 Z1389 26)⟩⟩,⟨⟨(R u26 Z433 26),Z1774,(R u62 Z3178 62),(R u26 Z433 26)⟩,⟨(R (R Z790 u72 72) u79 79),(R u122 (R u106 Z2163 106) 122),Z3563,(R (R Z790 u72 72) u79 79)⟩,⟨(R u70 Z1102 70),(R u103 Z2416 103),Z3882,(R u70 Z1102 70)⟩,⟨Z1457,(R Z2750 u125 125),Z1457,Z1457⟩⟩,⟨⟨Z574,Z1846,(R (R Z3312 u124 124) u126 126),Z574⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),(R u60 Z2242 60),Z3642,(R (R (R Z896 u66 66) u90 90) u114 114)⟩,⟨Z1204,Z2483,(R (R Z4041 u50 50) u114 114),Z1204⟩,⟨(R u62 (R u26 Z1499 26) 62),Z2807,(R u62 (R u26 Z1499 26) 62),(R u62 (R u26 Z1499 26) 62)⟩⟩,⟨⟨(R u6 Z642 6),(R u6 Z1925 6),Z3376,(R u6 Z642 6)⟩,⟨Z964,Z2300,Z3787,Z964⟩,⟨(R Z1345 u59 59),(R (R Z2641 u113 113) u123 123),Z4094,(R Z1345 u59 59)⟩,⟨Z1561,(R u103 Z2846 103),Z1561,Z1561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z1584 u79 79) u87 87),(R Z2884 u64 64),(R u65 Z31 65)⟩,⟨(R u6 Z653 6),(R u103 (R u71 Z1988 71) 103),Z3385,(R u6 Z653 6)⟩,⟨Z1001,(R (R Z2327 u105 105) u125 125),Z3806,Z1001⟩,⟨(R (R Z1370 u89 89) u123 123),Z2647,(R (R Z4106 u50 50) u114 114),(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨(R u7 Z295 7),Z1639,(R (R (R u60 (R (R Z3075 u58 58) u59 59) 60) u64 64) u188 188),(R u7 Z295 7)⟩,⟨Z739,(R u103 Z2043 103),Z3491,Z739⟩,⟨(R u6 Z1071 6),Z2385,Z3866,(R u6 Z1071 6)⟩,⟨(R u60 Z1395 60),(R (R Z2697 u114 114) u124 124),Z4161,(R u60 Z1395 60)⟩⟩,⟨⟨Z474,(R u103 Z1783 103),(R (R Z3232 u59 59) u64 64),Z474⟩,⟨(R u1 Z806 1),(R Z2196 u59 59),Z3574,(R u1 Z806 1)⟩,⟨(R u7 Z1120 7),Z2435,Z4015,(R u7 Z1120 7)⟩,⟨(R (R Z1480 u89 89) u125 125),(R u62 Z2761 62),(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩⟩,⟨⟨Z590,Z1852,Z3321,Z590⟩,⟨(R Z921 u3 3),Z2254,Z3718,(R Z921 u3 3)⟩,⟨(R u57 (R u26 Z1223 26) 57),(R u57 Z2502 57),Z4067,(R u57 (R u26 Z1223 26) 57)⟩,⟨(R (R Z1530 u90 90) u126 126),Z2821,(R (R Z1530 u90 90) u126 126),(R (R Z1530 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨Z161,Z1593,Z2906,Z161⟩,⟨(R u70 Z668 70),(R u103 (R u71 Z1997 71) 103),Z3412,(R u70 Z668 70)⟩,⟨Z1035,(R u62 Z2337 62),Z3818,Z1035⟩,⟨Z1375,(R u60 Z2655 60),(R (R Z4125 u50 50) u114 114),Z1375⟩⟩,⟨⟨(R u1 Z386 1),(R (R (R Z1717 u2 2) u42 42) u50 50),(R u62 (R u57 Z3110 57) 62),(R u1 Z386 1)⟩,⟨Z758,(R u57 Z2076 57),Z3505,Z758⟩,⟨(R u70 Z1086 70),Z2398,Z3875,(R u70 Z1086 70)⟩,⟨Z1418,Z2713,Z1418,Z1418⟩⟩,⟨⟨Z516,Z1819,(R (R Z3259 u123 123) u125 125),Z516⟩,⟨(R (R Z840 u89 89) u113 113),(R (R Z2222 u105 105) u123 123),Z3593,(R (R Z840 u89 89) u113 113)⟩,⟨(R u7 Z1129 7),Z2446,(R (R Z4025 u50 50) u114 114),(R u7 Z1129 7)⟩,⟨(R u26 Z1486 26),Z2782,(R u26 Z1486 26),(R u26 Z1486 26)⟩⟩,⟨⟨Z613,(R u103 Z1889 103),Z3335,Z613⟩,⟨Z939,(R u106 Z2264 106),Z3746,Z939⟩,⟨(R (R u26 Z1291 26) u58 58),(R Z2511 u50 50),Z4080,(R (R u26 Z1291 26) u58 58)⟩,⟨Z1538,Z2834,Z1538,Z1538⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R Z1612 u64 64),Z2910,(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R u7 Z688 7),(R u103 (R u71 Z2003 71) 103),Z3434,(R u7 Z688 7)⟩,⟨(R (R Z1053 u69 69) u87 87),(R Z2351 u42 42),Z3827,(R (R Z1053 u69 69) u87 87)⟩,⟨(R u60 Z1385 60),(R u60 Z2667 60),Z4141,(R u60 Z1385 60)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1746,(R u57 Z3117 57),(R (R Z417 u89 89) u105 105)⟩,⟨Z784,(R u122 (R u106 Z2155 106) 122),Z3521,Z784⟩,⟨(R u70 Z1097 70),Z2411,Z3879,(R u70 Z1097 70)⟩,⟨Z1450,Z2729,Z1450,Z1450⟩⟩,⟨⟨Z527,Z1838,Z3299,Z527⟩,⟨(R (R Z868 u2 2) u50 50),(R u60 Z2233 60),Z3616,(R (R Z868 u2 2) u50 50)⟩,⟨Z1181,(R Z2460 u64 64),Z4036,Z1181⟩,⟨(R u26 Z1492 26),(R (R Z2804 u114 114) u126 126),(R u26 Z1492 26),(R u26 Z1492 26)⟩⟩,⟨⟨(R (R Z628 u69 69) u79 79),(R u6 Z1915 6),Z3372,(R (R Z628 u69 69) u79 79)⟩,⟨Z951,Z2283,Z3763,Z951⟩,⟨Z1322,(R Z2615 u59 59),Z4084,Z1322⟩,⟨Z1547,(R u103 Z2840 103),Z1547,Z1547⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1632,(R (R (R u57 Z2929 57) u58 58) u59 59),(R u70 Z277 70)⟩,⟨(R u7 Z697 7),(R (R Z2033 u8 8) u39 39),Z3446,(R u7 Z697 7)⟩,⟨(R u6 Z1063 6),(R u106 Z2366 106),Z3835,(R u6 Z1063 6)⟩,⟨(R u60 (R u26 Z1390 26) 60),Z2683,(R (R Z4152 u50 50) u114 114),(R u60 (R u26 Z1390 26) 60)⟩⟩,⟨⟨(R (R Z443 u2 2) u42 42),Z1775,(R (R u62 (R Z3179 u58 58) 62) u64 64),(R (R Z443 u2 2) u42 42)⟩,⟨(R u1 Z795 1),(R u106 (R Z2165 u105 105) 106),Z3564,(R u1 Z795 1)⟩,⟨(R u70 Z1103 70),(R u103 Z2419 103),Z3883,(R u70 Z1103 70)⟩,⟨Z1462,(R (R Z2751 u113 113) u125 125),Z1462,Z1462⟩⟩,⟨⟨Z575,Z1847,(R (R Z3313 u124 124) u126 126),Z575⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),(R u60 Z2243 60),Z3675,(R (R (R Z897 u66 66) u90 90) u114 114)⟩,⟨Z1207,Z2485,Z4042,Z1207⟩,⟨(R u62 (R u26 Z1500 26) 62),Z2808,(R u62 (R u26 Z1500 26) 62),(R u62 (R u26 Z1500 26) 62)⟩⟩,⟨⟨(R u6 Z644 6),Z1926,Z3378,(R u6 Z644 6)⟩,⟨Z972,Z2311,Z3789,Z972⟩,⟨(R Z1347 u59 59),(R (R Z2642 u113 113) u123 123),(R (R Z4095 u50 50) u114 114),(R Z1347 u59 59)⟩,⟨Z1564,(R u103 Z2849 103),Z1564,Z1564⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2302602 ok2302602)
