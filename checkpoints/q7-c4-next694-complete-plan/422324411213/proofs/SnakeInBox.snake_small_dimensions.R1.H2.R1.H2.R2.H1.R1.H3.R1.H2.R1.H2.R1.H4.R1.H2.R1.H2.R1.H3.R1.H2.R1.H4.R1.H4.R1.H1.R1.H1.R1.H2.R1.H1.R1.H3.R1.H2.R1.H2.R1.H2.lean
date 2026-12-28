import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2438096 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (lf 8486322024707362447494) (lf 5167980613) (lf 136905372803241)) (node (node (lf 1433735) (lf 11275395112) (lf 1433735) (lf 1433735)) (lf 7449468971) (lf 5436448837) (lf 140203773485263)) (node (node (lf 88520954929301) (lf 126454038577176) (lf 88520954929301) (lf 88520954929301)) (lf 1499191) (lf 6376054855) (lf 2089209)) (node (node (lf 2214846489) (lf 15704342612) (lf 2214846489) (lf 2214846489)) (lf 1548349) (lf 14967038111) (lf 3309873))) (node (node (node (lf 172037) (lf 3424633) (lf 172037) (lf 172037)) (lf 6789194545579406164104) (lf 113812943986883) (lf 129207851638955)) (node (node (lf 1812127763) (lf 15436144742) (lf 1812127763) (lf 1812127763)) (lf 7583703087) (lf 5436465227) (lf 1657386792527724592)) (node (node (lf 102815008792731) (lf 136350717116456) (lf 102815008792731) (lf 102815008792731)) (lf 855784546461073558) (lf 5839167513) (lf 3449251)) (node (node (lf 15235063971) (lf 16913219674) (lf 15235063971) (lf 15235063971)) (lf 851282596235411612) (lf 1810593) (lf 3277117))) (node (node (node (lf 79790579942186610048679940) (lf 10201636888) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 102816082649251) (lf 128107132035271) (lf 132507057873069)) (node (node (lf 46732801187861) (lf 12080783412) (lf 46732801187861) (lf 46732801187861)) (lf 3691405347) (lf 1712209) (lf 16980582645)) (node (node (lf 2214830101) (lf 109963377180726) (lf 2214830101) (lf 2214830101)) (lf 3825541145) (lf 122610245066907) (lf 3244303)) (node (node (lf 99517145063587) (lf 17047715966) (lf 99517145063587) (lf 99517145063587)) (lf 105015911309487) (lf 1053968771877191842) (lf 3195211))) (node (node (node (lf 1417361) (lf 15436128358) (lf 1417361) (lf 1417361)) (lf 11611234469) (lf 120410416455883) (lf 69826572574767)) (node (node (lf 100615582834835) (lf 16107044881) (lf 100615582834835) (lf 100615582834835)) (lf 33538661834789) (lf 5839151123) (lf 1139544861982818492)) (node (node (lf 6375612447) (lf 131953878499386) (lf 6375612447) (lf 6375612447)) (lf 1116994424494424216) (lf 16980353181) (lf 3227941)) (node (lf 56628540203047) (lf 4765294659) (lf 131407277777063) (lf 3391845)))) (node (node (node (node (lf 1204357) (lf 3441009) (lf 1204357) (lf 1204357)) (lf 10920724715757726105608) (lf 918844288368394372) (lf 1117024664621465768)) (node (node (lf 1695919) (lf 12214919222) (lf 1695919) (lf 1695919)) (lf 11879702699) (lf 7315628109) (lf 9372026984762366017742)) (node (node (lf 828750302635278484) (lf 16912678936) (lf 828750302635278484) (lf 828750302635278484)) (lf 11437260579666835947558) (lf 47834326425623) (lf 2072817)) (node (node (lf 10805813401) (lf 17046683732) (lf 10805813401) (lf 10805813401)) (lf 33539064504365) (lf 140202699612375) (lf 3391797))) (node (node (node (lf 1220741) (lf 3187075) (lf 1220741) (lf 1220741)) (lf 8560118009301034123400) (lf 127007486189767) (lf 1062978719843958954)) (node (node (lf 10134659219) (lf 16107233392) (lf 10134659219) (lf 10134659219)) (lf 97318524526761) (lf 5302214727) (lf 8892402629997261095088)) (node (node (lf 120409073885339) (lf 102266661453876) (lf 120409073885339) (lf 120409073885339)) (lf 31339772813337) (lf 5704851481) (lf 3178761)) (node (node (lf 15235113123) (lf 136354877866086) (lf 15235113123) (lf 15235113123)) (lf 4228341815) (lf 843875) (lf 3440961))) (node (node (node (lf 7379382255801213173892) (lf 12214255621) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 837765199746654370) (lf 936859236700815496) (lf 1135039063399415980)) (node (node (lf 99516339626131) (lf 12483436602) (lf 99516339626131) (lf 99516339626131)) (lf 92484965266054652776169490) (lf 14027448525) (lf 2039929)) (node (node (lf 10537361557) (lf 126456051843126) (lf 10537361557) (lf 10537361557)) (lf 101717107974313) (lf 999920078253801626) (lf 3178773)) (node (lf 774711505958748292) (lf 140200551866527) (lf 195720318304292) (lf 3211601))) (node (node (node (lf 1679517) (lf 16107217008) (lf 1679517) (lf 1679517)) (lf 12685025453) (lf 129207314784459) (lf 110620845065368920025317422)) (node (node (lf 118209782161559) (lf 2064401) (lf 118209782161559) (lf 118209782161559)) (lf 11363464596172608782356) (lf 14430134467) (lf 210015244632126)) (node (node (lf 6375858207) (lf 13422461000) (lf 6375858207) (lf 6375858207)) (lf 11584834534455804051482) (lf 69825364451407) (lf 3211559)) (node (lf 96218610196643) (lf 97322144410151951708749891) (lf 1071984270166999238) (lf 3359079)))) (node (node (node (node (lf 1335431) (lf 3359091) (lf 1335431) (lf 1335431)) (lf 128104447402149) (lf 1630279) (lf 1925227)) (node (node (lf 401425) (lf 13422878792) (lf 401425) (lf 401425)) (lf 11745452199) (lf 15906480331) (lf 9372026984762097385646)) (node (node (lf 1269787) (lf 102265856147496) (lf 1269787) (lf 1269787)) (lf 11437260579116744491030) (lf 122609976533143) (lf 3187075)) (node (node (lf 2885984291) (lf 131955757547606) (lf 2885984291) (lf 2885984291)) (lf 11658617006051033448476) (lf 140202699579599) (lf 3359031))) (node (node (node (lf 188423) (lf 3383707) (lf 188423) (lf 188423)) (lf 58827831861283) (lf 127008023044291) (lf 62129722712109)) (node (node (lf 12013723795) (lf 2064519) (lf 12013723795) (lf 12013723795)) (lf 1080961229026295952) (lf 16040730831) (lf 203416228479026)) (node (node (lf 120409073868947) (lf 119858847760436) (lf 120409073868947) (lf 120409073868947)) (lf 8120639543) (lf 52233044189259) (lf 3178765)) (node (node (lf 2751766563) (lf 136355146301546) (lf 2751766563) (lf 2751766563)) (lf 8523341879) (lf 7181492323) (lf 3391811))) (node (node (node (lf 630801) (lf 13422862408) (lf 630801) (lf 630801)) (lf 3020251173) (lf 1044949476249731208) (lf 1957999)) (node (node (lf 810733705035423876) (lf 1187924) (lf 810733705035423876) (lf 810733705035423876)) (lf 12148170899) (lf 16174948553) (lf 136905641238713)) (node (node (lf 12684894365) (lf 16912924726) (lf 12684894365) (lf 12684894365)) (lf 136901614297257) (lf 51133398294605) (lf 3424537)) (node (lf 1368103) (lf 1144019321196298414) (lf 61029808365607) (lf 3424597))) (node (node (node (lf 385041) (lf 2064517) (lf 385041) (lf 385041)) (lf 8707709976289488486564) (lf 129207314768067) (lf 132507192090799)) (node (node (lf 6715326495144419672198) (lf 92369177608216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103916265447573) (lf 981902380672499858) (lf 1720444884026638398)) (node (node (lf 10671579287) (lf 128656283091016) (lf 10671579287) (lf 10671579287)) (lf 103916399648923) (lf 12913148743045081579550) (lf 3408169)) (node (lf 127005338443943) (lf 15235326147) (lf 1071983720075411622) (lf 3506535)))) (node (node (node (node (lf 1597603) (lf 3539315) (lf 1597603) (lf 1597603)) (lf 101716168319113) (lf 56630687948871) (lf 13355938164155175485482)) (node (node (lf 1450129) (lf 14362402902) (lf 1450129) (lf 1450129)) (lf 16040452263) (lf 15906480325) (lf 1657386792662171696)) (node (node (lf 50031738740763) (lf 119858042454056) (lf 50031738740763) (lf 50031738740763)) (lf 855785096552530086) (lf 122060220711062) (lf 3260675)) (node (node (lf 6644097059) (lf 126458467762266) (lf 6644097059) (lf 6644097059)) (lf 139100906021037) (lf 1827025) (lf 3522871))) (node (node (node (lf 1237127) (lf 3539327) (lf 1237127) (lf 1237127)) (lf 129204361732267) (lf 8486466157489704943750) (lf 7584194605)) (node (node (lf 7748434236364146507923) (lf 10201735192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959857203) (lf 14966972615) (lf 1859795)) (node (node (lf 981886983952621714) (lf 136351522422836) (lf 981886983952621714) (lf 981886983952621714)) (lf 3825639449) (lf 12765561280206010400794) (lf 3293453)) (node (node (lf 3557105701) (lf 16913399920) (lf 3557105701) (lf 3557105701)) (lf 69823216705583) (lf 15504007363) (lf 3293511))) (node (node (node (lf 630813) (lf 14362386518) (lf 630813) (lf 630813)) (lf 7315267629) (lf 58829979607107) (lf 69826572574823)) (node (node (lf 47832446984211) (lf 15435874321) (lf 47832446984211) (lf 47832446984211)) (lf 12550824099) (lf 6107603027) (lf 16980549821)) (node (node (lf 1302559) (lf 117660227125306) (lf 1302559) (lf 1302559)) (lf 136901614280857) (lf 14832853149) (lf 3211553)) (node (lf 56628003282983) (lf 1441185969646010416) (lf 1612349146650951718) (lf 3318163))) (node (node (node (lf 1302673) (lf 1187975) (lf 1302673) (lf 1302673)) (lf 4228259887) (lf 1679437) (lf 140203907735759)) (node (node (lf 1253401) (lf 109961363914776) (lf 1253401) (lf 1253401)) (lf 9002857885867424759956) (lf 5704818709) (lf 140203773386943)) (node (node (lf 14966579351) (lf 139651399532616) (lf 14966579351) (lf 14966579351)) (lf 855787295844221098) (lf 17114587355) (lf 3244331)) (node (lf 127005875298467) (lf 8338874188302428700867) (lf 136904835915977) (lf 3457387))))) (node (node (node (node (node (lf 548883) (lf 3342703) (lf 548883) (lf 548883)) (lf 1384489) (lf 5704851525) (lf 132506789159081)) (node (node (lf 1695879) (lf 12080021511) (lf 1695879) (lf 1695879)) (lf 4228243495) (lf 7315529805) (lf 140203773485231)) (node (node (lf 101715094462613) (lf 128653061865496) (lf 101715094462613) (lf 101715094462613)) (lf 31339772796967) (lf 6376054807) (lf 2089201)) (node (node (lf 2214830105) (lf 16107044948) (lf 2214830105) (lf 2214830105)) (lf 4094124085) (lf 17114587343) (lf 3195187))) (node (node (node (lf 303109) (lf 3449251) (lf 303109) (lf 303109)) (lf 8560118009301034123428) (lf 118210990497987) (lf 1071986469458690250)) (node (node (lf 5570224147) (lf 15704342535) (lf 5570224147) (lf 5570224147)) (lf 7583703085) (lf 5436465223) (lf 16175194345)) (node (node (lf 120407194837147) (lf 16912810024) (lf 120407194837147) (lf 120407194837147)) (lf 1515577) (lf 8120885321) (lf 3482023)) (node (node (lf 11476983971) (lf 139652607492186) (lf 11476983971) (lf 11476983971)) (lf 1135011022429847708) (lf 1712289) (lf 3350935))) (node (node (node (lf 79791760533807327459983364) (lf 11275378728) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 129204361715875) (lf 128107132035269) (lf 139104127639757)) (node (node (lf 83417800140907063963435012) (lf 12214255633) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3691405331) (lf 62127843434573) (lf 16712114357)) (node (node (lf 4093911069) (lf 12214501430) (lf 4093911069) (lf 4093911069)) (lf 8120639529) (lf 122610245001371) (lf 3260687)) (node (lf 99517413499043) (lf 105015911309471) (lf 7315677221) (lf 3244363))) (node (node (node (lf 1679505) (lf 15704342533) (lf 1679505) (lf 1679505)) (lf 12684992683) (lf 129206509478091) (lf 69826438324327)) (node (node (lf 118207768879251) (lf 16107315312) (lf 118207768879251) (lf 118207768879251)) (lf 33538661834773) (lf 6107586627) (lf 2089087)) (node (node (lf 2080595991) (lf 136351925076026) (lf 2080595991) (lf 2080595991)) (lf 1531963) (lf 1135028616763637916) (lf 3309861)) (node (lf 88858040197222780681601030) (lf 5033730115) (lf 128108608413863) (lf 3424613)))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 1335429) (lf 1335429)) (lf 10920724719606218145800) (lf 109964384813188) (lf 1080992019110232232)) (node (node (lf 927837191354318982) (lf 12482723847) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702695) (lf 14027432139) (lf 9372026984762366017710)) (node (node (lf 828746454143238280) (lf 139648178307096) (lf 828746454143238280) (lf 828746454143238280)) (lf 11437260579666835947542) (lf 12617996332616565440534) (lf 2040049)) (node (node (lf 725166411895472272) (lf 119861129461846) (lf 725166411895472272) (lf 725166411895472272)) (lf 33539064504349) (lf 122610245099679) (lf 3424565))) (node (node (node (lf 1351813) (lf 3219847) (lf 1351813) (lf 1351813)) (lf 8560118009301034107016) (lf 127008023060679) (lf 1071985919098699946)) (node (node (lf 10403094675) (lf 16643981319) (lf 10403094675) (lf 10403094675)) (lf 132503030849705) (lf 6375989323) (lf 811091)) (node (node (lf 102815008776339) (lf 109963242962996) (lf 102815008776339) (lf 102815008776339)) (lf 66524279136309) (lf 8120868889) (lf 3211529)) (node (node (lf 8338730055520019054755) (lf 16913317990) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8523341883) (lf 876643) (lf 3473729))) (node (node (node (lf 7379454313395251101828) (lf 12214902838) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1053937981860438178) (lf 8560226109437932765320) (lf 1080994218401956012)) (node (node (lf 99516339658901) (lf 13422362641) (lf 99516339658901) (lf 99516339658901)) (lf 12282405043) (lf 14027448521) (lf 25233924152)) (node (node (lf 12684861595) (lf 128655075131446) (lf 12684861595) (lf 12684861595)) (lf 101717107974297) (lf 990912328639266970) (lf 3211543)) (node (lf 810740302977712260) (lf 140200551833775) (lf 195719646969892) (lf 3244369))) (node (node (node (lf 1679533) (lf 16643981317) (lf 1679533) (lf 1679533)) (lf 12684992677) (lf 120410416439491) (lf 132507192090855)) (node (node (lf 118208171532435) (lf 2064529) (lf 118208171532435) (lf 118208171532435)) (lf 11363446580124630417428) (lf 14430134419) (lf 210015244501054)) (node (node (lf 10805829787) (lf 117661166649416) (lf 10805829787) (lf 10805829787)) (lf 11584834533905444192282) (lf 69825364451359) (lf 3227943)) (node (lf 100616656707747) (lf 13356277955) (lf 1071984270166999206) (lf 3408231)))) (node (node (node (node (lf 1597575) (lf 3391859) (lf 1597575) (lf 1597575)) (lf 101716168335497) (lf 56629748359235) (lf 61030076801067)) (node (node (lf 663569) (lf 688135) (lf 663569) (lf 663569)) (lf 12819226795) (lf 14027432133) (lf 1974385)) (node (node (lf 50029859676187) (lf 109962437656616) (lf 50029859676187) (lf 50029859676187)) (lf 105015777091751) (lf 122060220809414) (lf 3195139)) (node (node (lf 3422855203) (lf 136353804124246) (lf 3422855203) (lf 3422855203)) (lf 103916399665325) (lf 140202699579551) (lf 3408183))) (node (node (node (lf 319495) (lf 3408255) (lf 319495) (lf 319495)) (lf 10994520702001000833058) (lf 127008023109831) (lf 7315742797)) (node (node (lf 14161207443) (lf 17046683655) (lf 14161207443) (lf 14161207443)) (lf 1080961228892078224) (lf 13893198023) (lf 2007267)) (node (node (lf 837756402579759250) (lf 126455917625396) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279136297) (lf 50033349713947) (lf 3195149)) (node (node (lf 3557072931) (lf 16913350762) (lf 3557072931) (lf 3557072931)) (lf 8523341871) (lf 6913024067) (lf 3162439))) (node (node (node (lf 237573) (lf 688133) (lf 237573) (lf 237573)) (lf 4094009387) (lf 1663051) (lf 62129856929895)) (node (node (lf 1237015) (lf 14362001425) (lf 1237015) (lf 1237015)) (lf 12550856883) (lf 8855378520966094717072) (lf 16712016057)) (node (node (lf 12684861589) (lf 139650191573046) (lf 12684861589) (lf 12684861589)) (lf 136901614297241) (lf 51133398294557) (lf 3195163)) (node (lf 30239321546787) (lf 1144019321196298398) (lf 1612349146651181126) (lf 3490135))) (node (node (node (lf 647185) (lf 17046683653) (lf 647185) (lf 647185)) (lf 1433647) (lf 981897982156300482) (lf 140203907735783)) (node (node (lf 7895918115861830975622) (lf 98966247473176) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103915996881045) (lf 5704933445) (lf 17114718431)) (node (node (lf 12819095707) (lf 131954818023496) (lf 12819095707) (lf 12819095707)) (lf 103916399583387) (lf 12913288357382309134366) (lf 3424553)) (node (lf 127005875314855) (lf 13624729795) (lf 136905372803303) (lf 3359083)))) (node (node (node (node (lf 873787397950718084) (lf 3252619) (lf 873787397950718084) (lf 873787397950718084)) (lf 128105521160357) (lf 98530627489893313900199942) (lf 131407546245323)) (node (node (lf 1712273) (lf 14630469639) (lf 1712273) (lf 1712273)) (lf 16040583343) (lf 15906611405) (lf 13577312605488510795824)) (node (node (lf 50031738707987) (lf 126455112319016) (lf 50031738707987) (lf 50031738707987)) (lf 855785096552530070) (lf 999917328870719638) (lf 3293443)) (node (node (lf 11208532131) (lf 128657491050586) (lf 11208532131) (lf 11208532131)) (lf 139100906021021) (lf 14966988961) (lf 3391803))) (node (node (node (lf 1368199) (lf 1089543) (lf 1368199) (lf 1368199)) (lf 102815948431523) (lf 1646665) (lf 13429734148749316948012)) (node (node (lf 1220629) (lf 11274616849) (lf 1220629) (lf 1220629)) (lf 3557187619) (lf 16040714439) (lf 1859763)) (node (node (lf 1286173) (lf 16912908340) (lf 1286173) (lf 1286173)) (lf 8120639541) (lf 12765570287405265141786) (lf 3326221)) (node (node (lf 3557138469) (lf 139654083887216) (lf 3557138469) (lf 3557138469)) (lf 69823216705567) (lf 15504007331) (lf 3342663))) (node (node (node (lf 630829) (lf 14630469637) (lf 630829) (lf 630829)) (lf 4094009381) (lf 12175256455500821782594) (lf 62129856897103)) (node (node (lf 47832447049751) (lf 15436226662) (lf 47832447049751) (lf 47832447049751)) (lf 12550824083) (lf 5704933443) (lf 16980484317)) (node (node (lf 2214846491) (lf 119859250413626) (lf 2214846491) (lf 2214846491)) (lf 136901614182553) (lf 139103053766861) (lf 3277089)) (node (lf 56628540153895) (lf 1441185969646010400) (lf 128108608643271) (lf 3342687))) (node (node (node (lf 1433745) (lf 10200743943) (lf 1433745) (lf 1433745)) (lf 7449485359) (lf 5167996997) (lf 140203773485287)) (node (node (lf 2214797335) (lf 10201235480) (lf 2214797335) (lf 2214797335)) (lf 9002839869819446395028) (lf 12544200348022960848916) (lf 140203706269886)) (node (node (lf 14966841503) (lf 14362001492) (lf 14966841503) (lf 14966841503)) (lf 855787295844221082) (lf 14967070879) (lf 3260715)) (node (lf 127005875364007) (lf 1613893) (lf 136904835915945) (lf 3178861))))) (node (node (node (node (node (lf 548899) (lf 3375473) (lf 548899) (lf 548899)) (lf 26940786663461) (lf 5704884293) (lf 136904835670185)) (node (node (lf 1433759) (lf 12080701492) (lf 1433759) (lf 1433759)) (lf 7449468967) (lf 6241755205) (lf 140203773452495)) (node (node (lf 101715094462601) (lf 131951596797976) (lf 101715094462601) (lf 101715094462601)) (lf 34638307680295) (lf 52232641470535) (lf 16980582641)) (node (node (lf 10625473221738958618640) (lf 16643981396) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 4094124077) (lf 17114587295) (lf 3277107))) (node (node (node (lf 565253) (lf 3473785) (lf 565253) (lf 565253)) (lf 8560081976655523119240) (lf 127007083520195) (lf 1071986469458690218)) (node (node (lf 3422773267) (lf 15704580202) (lf 3422773267) (lf 3422773267)) (lf 7583703081) (lf 6376005711) (lf 16175177961)) (node (node (lf 102814874558611) (lf 139649252048936) (lf 102814874558611) (lf 102814874558611)) (lf 3825655861) (lf 8120885273) (lf 3547567)) (node (node (lf 12013854883) (lf 128658296356966) (lf 12013854883) (lf 12013854883)) (lf 1135011022027194524) (lf 122060556337312) (lf 3375425))) (node (node (node (lf 110512261243017) (lf 12080021509) (lf 110512261243017) (lf 110512261243017)) (lf 129205167055019) (lf 128106595131529) (lf 139104127639725)) (node (node (lf 86321931657363) (lf 12215001142) (lf 86321931657363) (lf 86321931657363)) (lf 3959840803) (lf 62127843418185) (lf 16980549813)) (node (node (lf 4093878293) (lf 117659958689846) (lf 4093878293) (lf 4093878293)) (lf 8120639513) (lf 999920078253867210) (lf 3293455)) (node (lf 99517413531813) (lf 140200551866551) (lf 6644342821) (lf 3293515))) (node (node (node (lf 1417349) (lf 15704563818) (lf 1417349) (lf 1417349)) (lf 15906218155) (lf 120410282221763) (lf 69826438291535)) (node (node (lf 100615985504407) (lf 16643981329) (lf 100615985504407) (lf 100615985504407)) (lf 29140480991253) (lf 6107586579) (lf 69826438225983)) (node (node (lf 6375596059) (lf 16912957498) (lf 6375596059) (lf 6375596059)) (lf 34638576115755) (lf 1826911) (lf 3326245)) (node (lf 88859811084653856798556166) (lf 5033746499) (lf 131407143526599) (lf 3457381)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (lf 10920724719606218129416) (lf 112163408068740) (lf 1117020816129196200)) (node (node (lf 139273) (lf 12483354682) (lf 139273) (lf 139273)) (lf 12819243183) (lf 13758980293) (lf 8855513644349823500462)) (node (node (lf 828750302635278472) (lf 98967321215016) (lf 828750302635278472) (lf 828750302635278472)) (lf 11437233557518980268054) (lf 122609976631495) (lf 139654890193136)) (node (node (lf 1335331) (lf 126458199326806) (lf 1335331) (lf 1335331)) (lf 4094074925) (lf 140202699612367) (lf 3473717))) (node (node (node (lf 1613957) (lf 3416479) (lf 1613957) (lf 1613957)) (lf 1400875) (lf 118211393151171) (lf 1941613)) (node (node (lf 14161191059) (lf 16644104312) (lf 14161191059) (lf 14161191059)) (lf 132503030833321) (lf 6375989319) (lf 811059)) (node (node (lf 120407194820755) (lf 12080283700) (lf 120407194820755) (lf 120407194820755)) (lf 3825655849) (lf 8120770585) (lf 3227913)) (node (node (lf 1351717) (lf 139653412798566) (lf 1351717) (lf 1351717)) (lf 4228309039) (lf 811075) (lf 3522881))) (node (node (node (lf 237585) (lf 12483338298) (lf 237585) (lf 237585)) (lf 1417261) (lf 1044945627757707400) (lf 1135037413930401964)) (node (node (lf 702645114753925252) (lf 13422960712) (lf 702645114753925252) (lf 702645114753925252)) (lf 12550840499) (lf 132505178595529) (lf 16712114409)) (node (node (lf 14832345243) (lf 131953610063926) (lf 14832345243) (lf 14832345243)) (lf 136901614297269) (lf 999919527894007962) (lf 3227927)) (node (lf 810742502000967812) (lf 140200551833759) (lf 195720318058532) (lf 3342673))) (node (node (node (lf 918828892453732484) (lf 16644087928) (lf 918828892453732484) (lf 918828892453732484)) (lf 15906218149) (lf 129206509461699) (lf 140203907735787)) (node (node (lf 118209782145171) (lf 17046683665) (lf 118209782145171) (lf 118209782145171)) (lf 11363464596172608667668) (lf 14698569923) (lf 1720444884026638398)) (node (node (lf 10805829783) (lf 119860189937736) (lf 10805829783) (lf 10805829783)) (lf 105016045559963) (lf 69825364418639) (lf 3309863)) (node (lf 127004935774371) (lf 13624713411) (lf 1044962122311188646) (lf 3424615)))) (node (node (node (node (lf 1335443) (lf 3424627) (lf 1335443) (lf 1335443)) (lf 128105521160359) (lf 56630151028807) (lf 13355938164705535475786)) (node (node (lf 1187977) (lf 1106004) (lf 1187977) (lf 1187977)) (lf 16040452267) (lf 15906513101) (lf 62129856946225)) (node (node (lf 32437539397651) (lf 11274977320) (lf 32437539397651) (lf 32437539397651)) (lf 105015777091735) (lf 122060220809366) (lf 3219847)) (node (node (lf 2886000675) (lf 16913186902) (lf 2886000675) (lf 2886000675)) (lf 103916399665309) (lf 9371950412022486253726) (lf 3424567))) (node (node (node (lf 581639) (lf 3441023) (lf 581639) (lf 581639)) (lf 10994736874783114616866) (lf 7896134315035445444742) (lf 7315742765)) (node (node (lf 12013756563) (lf 17046757502) (lf 12013756563) (lf 12013756563)) (lf 1466419) (lf 14966972619) (lf 2007251)) (node (node (lf 981871590655615122) (lf 128654940913716) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279136281) (lf 12765570287955625001034) (lf 3244301)) (node (node (lf 29140078370853) (lf 139653681234026) (lf 29140078370853) (lf 29140078370853)) (lf 8523341855) (lf 6913024035) (lf 3211591))) (node (node (node (lf 368645) (lf 1089620) (lf 368645) (lf 368645)) (lf 3288703013) (lf 58829979623499) (lf 69826572574827)) (node (node (lf 30238247673875) (lf 14362484822) (lf 30238247673875) (lf 30238247673875)) (lf 12282388643) (lf 1728595) (lf 136905574121656)) (node (node (lf 14832607389) (lf 109963645616186) (lf 14832607389) (lf 14832607389)) (lf 101716973658265) (lf 14832853197) (lf 3277083)) (node (lf 56627600613411) (lf 1144019321196232862) (lf 1612349146651181094) (lf 3391835))) (node (node (node (lf 647215) (lf 17046741118) (lf 647215) (lf 647215)) (lf 3288719403) (lf 1053955576194228418) (lf 132507192058063)) (node (node (lf 7896026205551489900678) (lf 100065759117336) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 6936804533563976614036) (lf 46734814781461) (lf 17114718399)) (node (node (lf 14966579355) (lf 136352864600136) (lf 14966579355) (lf 14966579355)) (lf 105015911276699) (lf 14967070935) (lf 3457321)) (node (lf 100617059360931) (lf 15235342531) (lf 132506789404873) (lf 3391851)))) (node (node (node (node (lf 1089541) (lf 3375481) (lf 1089541) (lf 1089541)) (lf 128104447385737) (lf 98531217821735768226848774) (lf 131407546245291)) (node (node (lf 1204243) (lf 14630838362) (lf 1204243) (lf 1204243)) (lf 8781505959783715651750) (lf 8707854109071898132676) (lf 13577312605488510795824)) (node (node (lf 10404224882845128286226) (lf 128654135607336) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 828762948696850582) (lf 5839167561) (lf 3350935)) (node (node (lf 11476967587) (lf 131956025983066) (lf 11476967587) (lf 11476967587)) (lf 139100905971885) (lf 1826977) (lf 3440955))) (node (node (node (lf 1630343) (lf 1089553) (lf 1630343) (lf 1630343)) (lf 129204227498147) (lf 12101424440460528091144) (lf 139104396091627)) (node (node (lf 46732801122323) (lf 11275477032) (lf 46732801122323) (lf 46732801122323)) (lf 3557187603) (lf 16040845519) (lf 1728691)) (node (node (lf 2214830107) (lf 139650057355316) (lf 2214830107) (lf 2214830107)) (lf 66524279119913) (lf 122610379350171) (lf 3162383)) (node (node (lf 88253503491431971867082756) (lf 16913465464) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823216672815) (lf 15772442819) (lf 3457353))) (node (node (node (lf 9887797121271134814212) (lf 14630821978) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7315365933) (lf 12175328513094859710530) (lf 62129856897071)) (node (node (lf 84023517438318590189256710) (lf 15704342545) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1482805) (lf 5704933395) (lf 16980484285)) (node (node (lf 2214846487) (lf 126456320278586) (lf 2214846487) (lf 2214846487)) (lf 1116994424628740264) (lf 139103053766813) (lf 3178789)) (node (lf 56628003266595) (lf 1441185969377509408) (lf 128108608643239) (lf 3514795))) (node (node (node (lf 1695889) (lf 10201653272) (lf 1695889) (lf 1695889)) (lf 3154468903) (lf 6241755211) (lf 131407411994831)) (node (node (lf 2214797333) (lf 117657945423896) (lf 2214797333) (lf 2214797333)) (lf 9002857884217955877012) (lf 1761367) (lf 17114833137)) (node (node (lf 8191210140627843104918) (lf 14630469716) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 846779546229620890) (lf 14967038159) (lf 3309867)) (node (lf 6715398561535624495238) (lf 4899512387) (lf 128108608430249) (lf 3195245))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408241) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920724719606218145828) (lf 112713432342723) (lf 1117024664621465800)) (node (node (lf 1695903) (lf 12214255623) (lf 1695903) (lf 1695903)) (lf 7449600047) (lf 7315497029) (lf 140203773452463)) (node (node (lf 720660063086346376) (lf 136349643374616) (lf 720660063086346376) (lf 720660063086346376)) (lf 34638307581975) (lf 52232641470487) (lf 2072825)) (node (node (lf 10805829785) (lf 2064468) (lf 10805829785) (lf 10805829785)) (lf 4094124061) (lf 122610245099727) (lf 3375413))) (node (node (node (lf 1122437) (lf 3539321) (lf 1122437) (lf 1122437)) (lf 8560118005452542083208) (lf 118211393167559) (lf 1071986469458493610)) (node (node (lf 5570256915) (lf 16107044871) (lf 5570256915) (lf 5570256915)) (lf 91882494582086001678942224) (lf 7449747535) (lf 16175145137)) (node (node (lf 120407060603027) (lf 100067638165556) (lf 120407060603027) (lf 120407060603027)) (lf 31339772813353) (lf 8120868937) (lf 3383707)) (node (node (lf 15235080355) (lf 131956831289446) (lf 15235080355) (lf 15235080355)) (lf 1564735) (lf 1859683) (lf 3408193))) (node (node (node (lf 6198790635083801870468) (lf 12080685108) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129205167022243) (lf 1044949476249747652) (lf 1135039063399416012)) (node (node (lf 99516071190675) (lf 12482723857) (lf 99516071190675) (lf 99516071190675)) (lf 3959840787) (lf 12396576851988690042896) (lf 138555110105268)) (node (node (lf 10805813403) (lf 119858981978166) (lf 10805813403) (lf 10805813403)) (lf 66524279021593) (lf 999920078253867162) (lf 3326223)) (node (lf 6641602578041397330052) (lf 140200551866543) (lf 195720318304324) (lf 3178833))) (node (node (node (lf 1417373) (lf 16107044869) (lf 1417373) (lf 1417373)) (lf 11879686309) (lf 129206375243971) (lf 69826438291503)) (node (node (lf 118208171548823) (lf 16644186232) (lf 118208171548823) (lf 118208171548823)) (lf 11363464596172608782372) (lf 14698602707) (lf 210015244632158)) (node (node (lf 6375596055) (lf 139650460008506) (lf 6375596055) (lf 6375596055)) (lf 11584834534455804051498) (lf 69825364451415) (lf 3162407)) (node (lf 88859811120685952352403462) (lf 5570617411) (lf 131407143297191) (lf 3539301)))) (node (node (node (node (lf 1204359) (lf 3539313) (lf 1204359) (lf 1204359)) (lf 92919941079177) (lf 112163609419908) (lf 1117024664621220008)) (node (node (lf 270353) (lf 13422362631) (lf 270353) (lf 270353)) (lf 16040468655) (lf 14832738507) (lf 9372026984762365821102)) (node (node (lf 828750302635262088) (lf 100066832859176) (lf 828750302635262088) (lf 828750302635262088)) (lf 11437260579666835849238) (lf 122609976631447) (lf 3162371)) (node (node (lf 2617548835) (lf 128657222615126) (lf 2617548835) (lf 2617548835)) (lf 4094074909) (lf 140202699612319) (lf 3522869))) (node (node (node (lf 73735) (lf 3359103) (lf 73735) (lf 73735)) (lf 58827831877675) (lf 127007486173379) (lf 7584194667)) (node (node (lf 10403111059) (lf 2064391) (lf 10403111059) (lf 10403111059)) (lf 1080961229026328720) (lf 7449862223) (lf 679987)) (node (node (lf 120409073901723) (lf 117659824472116) (lf 120409073901723) (lf 120409073901723)) (lf 3825655833) (lf 1794139) (lf 3293449)) (node (node (lf 29139809902627) (lf 131957099724906) (lf 29139809902627) (lf 29139809902627)) (lf 4228309023) (lf 811043) (lf 3547567))) (node (node (node (lf 368657) (lf 13422362629) (lf 368657) (lf 368657)) (lf 3288703019) (lf 1044949476249747592) (lf 1135039063399170220)) (node (node (lf 810733704834072708) (lf 688145) (lf 810733704834072708) (lf 810733704834072708)) (lf 12148170915) (lf 14027432137) (lf 16712114361)) (node (node (lf 10805813397) (lf 136351656640566) (lf 10805813397) (lf 10805813397)) (lf 101717107875993) (lf 1810525) (lf 3277079)) (node (lf 810742502202318980) (lf 860289795624386718) (lf 1892455) (lf 3391829))) (node (node (node (lf 253969) (lf 2064389) (lf 253969) (lf 253969)) (lf 15906349229) (lf 129207314800843) (lf 132507192090831)) (node (node (lf 118209782210711) (lf 17046839422) (lf 118209782210711) (lf 118209782210711)) (lf 103916265447589) (lf 14698569875) (lf 1720444884026638398)) (node (node (lf 12819112095) (lf 126457259802696) (lf 12819112095) (lf 12819112095)) (lf 103916399648939) (lf 69825364418591) (lf 3326247)) (node (lf 100617059377319) (lf 14161584323) (lf 1071984270166769830) (lf 3457383)))) (node (node (node (node (lf 1597587) (lf 3473779) (lf 1597587) (lf 1597587)) (lf 128104984289445) (lf 56630687883331) (lf 13355938164705535475754)) (node (node (lf 1319057) (lf 14362001415) (lf 1319057) (lf 1319057)) (lf 12819226791) (lf 14832738501) (lf 1657386792662171728)) (node (node (lf 50031738724379) (lf 117659019165736) (lf 50031738724379) (lf 50031738724379)) (lf 105015642742935) (lf 118211594469526) (lf 3227907)) (node (node (lf 3422871587) (lf 139652339056726) (lf 3422871587) (lf 3422871587)) (lf 139100906021045) (lf 1827037) (lf 3473719))) (node (node (node (lf 1122439) (lf 3473791) (lf 1122439) (lf 1122439)) (lf 102816082665643) (lf 8486430125394151096454) (lf 7584194637)) (node (node (lf 14161240211) (lf 10200743953) (lf 14161240211) (lf 14161240211)) (lf 3691421747) (lf 16040714443) (lf 2007219)) (node (node (lf 981886983818403986) (lf 131953475846196) (lf 981886983818403986) (lf 981886983818403986)) (lf 3825639465) (lf 12765570287955625000986) (lf 3260685)) (node (node (lf 3020234789) (lf 136355548954736) (lf 3020234789) (lf 3020234789)) (lf 69823216705591) (lf 15772475619) (lf 3227975))) (node (node (node (lf 368669) (lf 14362001413) (lf 368669) (lf 368669)) (lf 4094042157) (lf 58829979639883) (lf 62129856929871)) (node (node (lf 47832447000599) (lf 14630469649) (lf 47832447000599) (lf 47832447000599)) (lf 12282388627) (lf 5839167571) (lf 16980549869)) (node (node (lf 8117414157133615939732) (lf 12482936890) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614280873) (lf 16980353243) (lf 3178785)) (node (lf 30239724216359) (lf 1144019320927797406) (lf 1612345298024710182) (lf 3277151))) (node (node (node (lf 9961593105864873607174) (lf 1105937) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719399) (lf 1053962173263995074) (lf 132507192058031)) (node (node (lf 7896026205551422750854) (lf 102264782405656) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 9002857885867424759972) (lf 6241820741) (lf 17114587327)) (node (node (lf 12819095703) (lf 16913072200) (lf 12819095703) (lf 12819095703)) (lf 105015911211163) (lf 14967070927) (lf 3195179)) (node (lf 127005338427555) (lf 14161633475) (lf 132506789404841) (lf 3441003)))) (node (node (node (node (lf 73733) (lf 3408249) (lf 73733) (lf 73733)) (lf 128105521225897) (lf 98531217821735768159698950) (lf 130307900137643)) (node (node (lf 1812111379) (lf 15435874311) (lf 1812111379) (lf 1812111379)) (lf 1450033) (lf 1695823) (lf 1657386792661942320)) (node (node (lf 10404368998033204142098) (lf 131952670539816) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855785096552431766) (lf 8120885333) (lf 3416479)) (node (node (lf 12013838499) (lf 136354072559706) (lf 12013838499) (lf 12013838499)) (lf 139100905971869) (lf 1810641) (lf 3522875))) (node (node (node (lf 1122313) (lf 1187973) (lf 1122313) (lf 1122313)) (lf 129205167038635) (lf 128106595147973) (lf 132507057873101)) (node (node (lf 46732801155093) (lf 12080021521) (lf 46732801155093) (lf 46732801155093)) (lf 3959873587) (lf 8781650092566125297862) (lf 134155586912434)) (node (node (lf 1946378261) (lf 102266795671606) (lf 1946378261) (lf 1946378261)) (lf 66524279119897) (lf 121510733439131) (lf 3211535)) (node (node (lf 95119098552483) (lf 139654620758136) (lf 95119098552483) (lf 95119098552483)) (lf 69823216672799) (lf 15772442787) (lf 3162443))) (node (node (node (lf 1286289) (lf 15435874309) (lf 1286289) (lf 1286289)) (lf 11879686315) (lf 12175328519692063703115) (lf 69826572574799)) (node (node (lf 87421443301523) (lf 15704662122) (lf 87421443301523) (lf 87421443301523)) (lf 31339638579237) (lf 6107619411) (lf 16980353213)) (node (node (lf 4228128799) (lf 128655343566906) (lf 4228128799) (lf 4228128799)) (lf 1116994424628641944) (lf 16980353229) (lf 3195173)) (node (lf 56628540137507) (lf 1441184869865881632) (lf 131407277777095) (lf 3375461))) (node (node (node (lf 1302663) (lf 11274616839) (lf 1302663) (lf 1302663)) (lf 4228243499) (lf 7315497035) (lf 131407411994799)) (node (node (lf 84626873552489231146975240) (lf 119856968712216) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 9002857885867424645268) (lf 5839151175) (lf 2089213)) (node (node (lf 1318945) (lf 15435874388) (lf 1318945) (lf 1318945)) (lf 855786745484361882) (lf 17114587351) (lf 3178801)) (node (lf 8486285992611741450374) (lf 5704818755) (lf 136905372803273) (lf 3309933))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x270e198833b124d 0x243a4e2c32305ee 0x7cc2f649c78686 0x272e07485169393) (w 0x4324e6c1ed0bd9 0xfb431149cf869e 0x20c440e49d187e2 0x274e35886cb1022)) (q (w 0x1cfa4eac73f00ed 0x1c03b87131056 0x27660ef81e113af 0x144a4edc46b07f1) (w 0xedc37449dd8856 0x272635d89c893bf 0x2786322864300d9 0x20744f1c8310f21))) (q (q (w 0x1c3c414873093cb 0x27a600389e780ba 0x27ae2de84710c51 0x2f4387c70f000d) (w 0x194c2ea49ed8e22 0x17438a873293df 0x6aa4f8c73f0e67 0x124403649f3852e)) (q (w 0x27d6312862b04de 0x1b24fbc39b13c1 0x6ec4f3455b8ab6 0x16dc35f49e7800e) (w 0x1c7c3c482e893f3 0x27f60ed830893f7 0x1f924ffc0d70615 0x280e2e38a018e46)))) (q (q (q (w 0x4c42a34a05904a 0x1fbe40687ee940f 0x282606d80d913b1 0x1f84505c82d103d) (w 0x283e248854a941b 0x2846248826500d9 0x22a509c5ab0c31 0x20c43f94a158536)) (q (w 0x285e36186be8fe7 0x28660f685fb0bd9 0x286e2d5862f0c2d 0x285250ec2470c55) (w 0x9d41194a158976 0x1c4c2d68006943f 0x136435847158e2a 0x288e2d485c89443))) (q (q (w 0x1fa2512c4030b95 0x20043bd4a279062 0x1ae428b477b8eaa 0x28a621585f90bda) (w 0x28ae165834d0639 0x14d2505ca0b0f11 0x206c3db4a2d8a9e 0x28be21585ec8f6f)) (q (w 0x172a518c8231069 0x841754a338fc2 0x206c3b54a358046 0x28de40688248ed7) (w 0x1f8451cc5a90b95 0x174a51dc81f0e3e 0x162428d4a3d882a 0x20844118808947f))))) (q (q (q (q (w 0x290e513881c9483 0x2074522c831105d 0x1e32524c6e9148f 0xd5c36a478d9402) (w 0x20b43e74a4b8d86 0x28ce38f8a328f9f 0x293616583490639 0x207c416878905d5)) (q (w 0x1e3e392878e949f 0x145251bca370ee9 0x1c7c3f54a518aca 0x29562b286ea94a7) (w 0x146a52bc5810a29 0x11bc2a64a598862 0x1c8c3ba4a5b8b0e 0x1c9c402869894bb))) (q (q (w 0xe5c1bd4a5f905e 0x298e32f86e694c3 0x1d4a532ca470dd5 0x47c39f87539056) (w 0x12bc374473f80ee 0x18145254a678dd6 0x208441187a894d3 0x29b640e86ca94d7)) (q (w 0x29c64178a6f8e4e 0x29c43754a738dd2 0x29de390882094eb 0x1ba253cc42b0a31) (w 0x28c43744a7b8cb2 0x1b2c32c8a4894fb 0x2a0641687e094ff 0x1b9a541c5750a29)))) (q (q (q (w 0x20b43c44a8594e2 0x293e52786ca950f 0x1e9a544c4a70dcd 0x10442e94a8b950e) (w 0x2a3e14b808a951b 0x1dc2548c42b0bd1 0x7cc2f54a939502 0x16a432c85d4952b)) (q (w 0x2a662d485d6952f 0x196454dc5a90ba5 0x940118a38953b 0x1c9c3ef85ca953f) (w 0x29143ef4aa1905e 0x1dce41187729547 0x2a62552c6650dcd 0x1fa653687270fd2))) (q (q (w 0x217a536c13106fd 0x139c5414aa7953e 0x1dc38e87469507 0x2a223a3c7db0e3b) (w 0x7442ec47db894a 0x1ba439188368bb3 0x289c3ef47e58fca 0xd6436186d49513)) (q (w 0x2aae1d886ea9553 0x1b2a556c5b70bd1 0x17aa557c71f103e 0x1ba2558c5a703a2) (w 0x147c4294ab38762 0x2ade2ce810c956b 0x17c255cc1f90639 0x2abc3c44abb83a2)))))) (q (q (q (q (q (w 0x2abe3288a848f13 0x15f455ec4270a31 0x1ef640687bc957f 0xc72560c6bd0635) (w 0x7a41134ac383d6 0x2b1e32886e6958b 0x1dd439188250d95 0x1dd621485e88e47)) (q (w 0x10322adc55d0ab5 0x19dc0fe455d892e 0x6421885e90bda 0x2b2e0f982289593) (w 0x1032058c0b101e1 0x1efa566c3ed091a 0xeac37647bf9052 0x116422a89e88ddb))) (q (q (w 0x14dc29a81170236 0x296a117c22f0462 0x2fc174423189ce 0x1c3e388870e94b7) (w 0x1cc402e4711857a 0x2b3e0f983208e63 0xcec15c838305cd 0x2b4e1c183da95a3)) (q (w 0x116a56ac6631565 0x2b5e30c861708fe 0x1da56cc2b70615 0x20ac38949f193e2) (w 0x2b6e31785c68e27 0x29f43ca4add8b56 0x10142e34adf8612 0xc2a570c5ab0c66)))) (q (q (q (w 0xea41854ae393ca 0x2b9e2b2854495cb 0x1752574c4010b8d 0xb2c17b4aeb8cc6) (w 0xafc1854aed869a 0x1c843f185c895df 0x2bce33185d295e3 0x20bc39387df0b91)) (q (w 0x1c9639287ac95eb 0x17223d6c4750a99 0x1f842e44af78b56 0x1b9a38fc81f0e3e) (w 0x7e42f647e195ea 0x2be60fc85f095eb 0x4ca57dc3510639 0x19543734afd89de))) (q (q (w 0x2c06152869895ff 0x1e402f80b70269 0x2c1628f88d49607 0x2c1e1fd84110891) (w 0x28e2584c2a50415 0x43445c4b0b8372 0x25c04a8323068a 0x5400b85c0961b)) (q (w 0x1c9c40886b0961f 0x20461c183688e4f 0x77e2d481df0ba9 0x20fc07480ed0199) (w 0x3a40864b1180be 0x16dc3114b139172 0x195446d88df162b 0x1e345124b178cb2))))) (q (q (q (q (w 0x1fb23c6c1b905ce 0x2c6e41a8b199046 0x20d43cac8230f29 0xec45558309163b) (w 0x17545298812963f 0x1752529c1db0d62 0x2fc1754b2183b6 0x2c9631685c69647)) (q (w 0x1fb439088350dcd 0x2314169837a8e43 0x6e42e54b279192 0x2cae0dc8a229653) (w 0x2312596cb0f0d7d 0xc8c19883451626 0xb9a589c097012a 0x16fc50e4b2f856e))) (q (q (w 0x194c2d885d2943b 0x2cce0dc82e69663 0x188a59ac2cd06f5 0x20c44024b378d22) (w 0xcec365482f905e 0x5c09887ac9063 0x2c7658e830a9673 0xc223a0c74100ed)) (q (w 0x13c259dc30b1412 0x2bda278c0150032 0xeac3744b3d8c5e 0x202e406880a967f) (w 0x4d458180af0a29 0x231446482d306f6 0x1e402f83b10756 0x2d0621885129607)))) (q (q (q (w 0x2c9a581c3a71605 0x2c9e1d383b10756 0x2c5a5a1c7211539 0x28c440a4b178ca2) (w 0x16a432c86b10dce 0x11cc1fb8b409463 0x18c32c8b1711b6 0x2c444624b1780fa)) (q (w 0xc8c1988b0d021e 0x208429586cb1172 0x2c5c37488351046 0x239c28f88d51606) (w 0x1b7c36d88e311de 0x158c38486ff0e0e 0x25402f806311a2 0x1ba236fc597012e))) (q (q (w 0x155c36f4821874e 0x22e629388d08dbf 0x146a581c6510c49 0x2c3600b843101e2) (w 0x237a588c0b50265 0x196432a88db0b6e 0x2c5e310837e91bf 0x1eb600b80af0f59)) (q (w 0x1e423ccc7af0f31 0xf723c8c30f14de 0x18842a64a6f854a 0x1d4641187508c43) (w 0x1afa3f1c8230fc5 0x208c3e84b4585a6 0x2d1e15286a08fa3 0xb9a5a4c3c50641))))))) (q (q (q (q (q (q (w 0x147c4684b4b8572 0x2d3e198830a969b 0x2a262e98a890b8d 0x205a5a8c3ed08e9) (w 0x20a439e4a039406 0x16a42d589a48e7b 0x15241fb847496a7 0x5dc28d4b558a8e)) (q (w 0x100c5018a2096af 0xae415b893e9407 0x2a3e01d8a8e9443 0x1ac25acc1770a29) (w 0x20b426c88139026 0xafc1d4830896b7 0xbdc0a980cc96bb 0x5ec1ea4b5f85f6))) (q (q (w 0x1a403583a096c3 0x157c2b0806c96c7 0x2d9e50582e696cb 0x1fb25b4c3c31429) (w 0x16ec57a47ed94fa 0x2bd62b786ea94fb 0xf461e9808507a1 0xf4e03480670c95)) (q (w 0xda25b5c1f90641 0x1b525b6c2bf076e 0x7cc18c4b6f8d6e 0x1ece41487b296e3) (w 0x1922596c0b71659 0x27d2323c64700d6 0x19261bf83790296 0x113a4fac5a90ba9)))) (q (q (q (w 0x137c4be4b738982 0x2dde260844896eb 0x23ea5bcc22d1435 0x2dda5bdc97b0a4a) (w 0x139c35f4b778822 0xa7c0e8822096fb 0x2e062c486fa96ff 0x1a642ea81ad16fd)) (q (w 0x108c2894b7f8b92 0x2e1627385149707 0xde25c3c4950891 0x91c1bc4b89859a) (w 0x2e3633186e69717 0x4325c7c6510df5 0x68c1bc4b91808a 0x6740e641a5834a))) (q (q (w 0x2ac0a480ce9727 0x2e5e3178980972b 0xc225ccc24506f1 0x2ab25cdc27904ee) (w 0x104428c4b9d8856 0x1c4c0034b9f81a6 0x2e86291897a8e27 0x1ce602e87d90e71)) (q (w 0x2e8e14382850611 0x1da5d2c2650495 0x10cc25f473d8e7a 0x2ea611f8378974f) (w 0x190631f864100d9 0x1fd25d5c17506f5 0x2eb640f87f5905a 0x43a3c5c8230f15))))) (q (q (q (q (w 0x15942d24baf808a 0x2ece21584469763 0x27fa3fcc80d0ff1 0x139c289480d8652) (w 0x2ede23784be976b 0x188a5dcc045089d 0x2eee23785b70cfa 0x1ba25d0cba112d1)) (q (w 0x10cc2f84bbd905e 0x2f0603583a4977f 0xaba5e1c2d316e1 0x6f42e4425f84be) (w 0x2b325e2c6ad0582 0x12345a84acd805a 0x2e560148b9496a3 0x72a0e3c02b038d))) (q (q (w 0xac0e441cb8056 0x73601581cc8393 0x1022207c02d081d 0xb42064409805a) (w 0x7fe01d81fe881b 0xaba0e7c02b039d 0xa406842af8132 0x3de01c80f681a3)) (q (w 0x8020fec03b03f9 0xe407a42018076 0x3ce01c80f281eb 0x2852078c03901e1) (w 0x93c50f4a15807a 0x12601b8048849f 0x62a023c037008d 0x264159418b812e)))) (q (q (q (w 0xac604c82b08567 0x332067c029019d 0x26c26940cd8052 0x12e01b804a89a7) (w 0x10da205c02d0815 0xf421a4437807a 0x10e601e8438886b 0x1572058c0390161)) (q (w 0x26412f455d805a 0x97e1308b928133 0x102061c0210185 0x7c0214041803e) (w 0x28662dd8a188087 0x1072263c093098d 0xd420f441d806a 0x106e01a841a883f))) (q (q (w 0x78a0f3c03303cd 0xcc0f241e38066 0x6f601181bc83cb 0xa9a0c2c08f0309) (w 0xc406e42a78122 0x287e1668a6081bb 0x2daa530c35b1721 0xf45b44b6b85aa)) (q (w 0x2ce62778b3896d3 0x1eb2586c0131619 0x2d459647ad89de 0x276601989d8965b) (w 0x2b22504c0311411 0x16a45444ac98026 0x1c5e38b80069513 0x1a38cc719000d)))))) (q (q (q (q (q (w 0x1cdc02e40078e36 0x1cd639a805c8e37 0x1da02ec73b00b9 0x1d1403b47378e86) (w 0x1cee3c182c880ef 0xfa2164c7850591 0x205c35843e98f62 0x1d1640a86b08e87)) (q (w 0x1f4a358c8190d61 0x1ebc3cf47838fba 0x1e6e416879a8f0b 0xfa23cfc82d0fa9) (w 0x20b440943e9905a 0x1d1641187448f5f 0x1d7a3b3c8290ecd 0x20ac3bb475f9056))) (q (q (w 0x1ec641587c08eef 0x1cea3e0c82b0ff9 0x206c396473b9056 0x1d3640d874c8e5b) (w 0x1c5a3b0c81b0ec1 0x200438c47179036 0x1c6e400871a8e33 0x1cba39bc8010e6d)) (q (w 0x1f643dc472f8fb2 0x1f163ec87c48f73 0x1da003c7d9000d 0x1e8c3b740778fb2) (w 0x1d963d187648edf 0x6a02ec7a300b9 0x20c00d40398072 0xde01b801a8107)))) (q (q (q (w 0x6a01dc03b0035 0x1fc00d403d807a 0x206040801a80ff 0x6a3d1c8770035) (w 0x227400d47d390f2 0x1f66446801a8fab 0x6a3eec8810035 0x21f400d47fd9142)) (q (w 0x204e442801a9003 0x6a40ac8910035 0x22d400d4817914a 0x206e456801a9033) (w 0x6a411c8b10035 0x225400d48299112 0x20b644c801a9057 0x22a00dc8a90035))) (q (q (w 0x44045400f801e 0x4e009808a8023 0x10a020c02f0081 0x2340204043805e) (w 0x10e04680428083 0x11a024c0270091 0x9c0254047804e 0x22e14480988097)) (q (w 0xda04cc02b04bd 0x20f43d14037804e 0xa2641f87d284bf 0x1f623d1c85d0fa9) (w 0x210c3ee47d3909a 0x1f6643087fc8fab 0x204a3eec8411001 0x214440a47fd908e))))) (q (q (q (q (w 0x204e43288169003 0x206a40ac8751031 0x21c4411481790da 0x206e42588289033) (w 0x20b2411c8551055 0x21a400d482990b2 0x20ae2748b0c8037 0x2f12416c5b91591)) (q (w 0x6dc511483f856e 0x71e13081c6909b 0x99631182650c55 0x21761d4832d07b1) (w 0x219615c83371665 0x722438c5f90da9 0x21de17d82f904d6 0x193a0e3c19d038d))) (q (q (w 0xc3243cc62304ca 0x76c3d785d70a12 0xec2f845098b52 0x1a4099487d807a) (w 0x2216076831a9103 0x722025c0950095 0x222617c82ff059e 0xb3c35f81a105ed)) (q (w 0x22462dc85e8911b 0x188a44ac17901e5 0x1afa44cc6a30d4a 0xbea44ec5bf059e) (w 0x1baa450c02b0052 0x16ac2e348a5876e 0x22b6555893e9153 0x1852458c1750265)))) (q (q (q (w 0x2bfc4a548b58ca6 0x1baa564c8a5129a 0x22b64568b0d8756 0x10e2575c5b115d5) (w 0x5e407a4b338972 0xf401c851681eb 0x18ac13282489723 0x188a5c9c089096a)) (q (w 0x19043124bc58c82 0x7dc2f84bc7848e 0xa5414c81aa9793 0x2f360ba81349797) (w 0xcd619a833311e1 0xcd4487834711e9 0xd1e1238648866b 0x23c65c883f50a2d))) (q (q (w 0xc225e7c2390c4d 0xe0c4324bd1857e 0x2434195890e90cb 0xccc19e892697a7) (w 0x2f563658bd397a6 0x2f5e1a1833b1219 0x1eba5ecc5a91319 0x1f0a5edc81f0b52)) (q (w 0x16a44bf4bdd8e2e 0x294e2d48a5297bf 0x22945f0c7af1065 0x1d363a6874097c7) (w 0x27a25f2c2b90f5d 0x12ec21a411b8236 0x2fa61db830a97cf 0x2fae152833707b1)))))))) (q (q (q (q (q (q (q (w 0x1a7a5f6c7251071 0x76c5754bef854a 0x82c0c781e697e3 0x6d41734bf3841a) (w 0x3a418d43898712 0x2fde15283d897eb 0x2fe64908beb136d 0x275a5fdc6631509)) (q (w 0x14525fec1d903aa 0x227c4f84bff81d2 0x2f5c3654c0191b2 0x30161a18a749807) (w 0x1c3a603c4e50e2d 0x2a72604c4db09ba 0x19644ef4c0b8822 0x1aac27a85ca981b))) (q (q (w 0xae41c444f585d6 0x303e3c288388713 0x17a2608c65513bd 0x12d45a84c138cd6) (w 0x1cfe140873e982b 0x2d2a60bc1b90b99 0x81a3c4c1b90f12 0x3c01d4c1983a2)) (q (w 0x3041744c1b8026 0xe2e15c838b183b 0x189260fc4d70e89 0x263a610c5bf047a) (w 0x1dec11a4c238b56 0x1d3406e477b823e 0x1e723a6c30b1746 0x4441b44c2594ee)))) (q (q (q (w 0x9ec1428206984f 0x30ae08885469853 0x832616c5ab1361 0x145a617c08d0122) (w 0x30ce0748c318856 0x265a61ac3a912a5 0x34c5284c3789ae 0x1e4c419830b0dd6)) (q (w 0x30e60d1824894a3 0x30ee26d84dd0e25 0x2a4238ac5af0e29 0x34c58e4c3d8bea) (w 0x24dc32c8932963b 0x31062738bfe987f 0x1e22309c6130469 0x29741034789867a))) (q (q (w 0x31162db85ea9887 0x205a623c0e90215 0x443ea4c498022 0x25fc32c89829897) (w 0x4c00887fc989b 0x2fa2460c8c1001e 0x8b43124be9857e 0x31463bb8234989f)) (q (w 0x59439f4c5393aa 0xba41b48367017a 0x2b045ff473f8572 0x27945e84ac181d2) (w 0x1e9a4f2c1db0d96 0x7d418c4c558f36 0xcc0dc820898af 0x7ec2f84209805e))))) (q (q (q (q (w 0x316e39b875a98b3 0x14ea62ec1750a95 0x1afa23ec53708fa 0x318616a8c5f8b7e) (w 0x102262ecc5d0a89 0x152a631c3eb087e 0x16a43a24c659162 0xeac1c18bea98cf)) (q (w 0x275432a8c5097d7 0x1ba40d781650502 0x1e2c17441af94ce 0x316e62d818498a3) (w 0x31a61f6848d0811 0x31ae2da81d50ba9 0x1b5262bc2d518ad 0xe0c5fc4c6d8be6))) (q (q (w 0x31be28f898697f3 0x2fda638c62d0dc1 0x6bc1b34c738706 0x29141c48b4b06d2) (w 0x1e9c3d2878b0f36 0x1b2c5fc41af8f52 0x1e3c54388270f4e 0xe261d5833710ca)) (q (w 0x261a5a5c46909a5 0x1baa5fcc9770a4e 0xeac6398bed97da 0x101431b8c1698eb) (w 0x27b64f6873098ef 0x31e6263805d0f99 0x1eba63dc51f1305 0x19543744c7d8b62)))) (q (q (q (w 0x320635a851298ff 0x320e4b985271305 0x32164ba851d1309 0x2b72643c1b9185d) (w 0x19843744c898806 0x1a7a646c3b91917 0x1d0a647c0930122 0x6bc6394c919402)) (q (w 0x31ce28f8914835f 0x2b74649caa315fd 0x16042be8c1a992b 0x32663e384c6992f) (w 0x6cc0dd816518a5 0x1e6c568836706d2 0xae4365881f150e 0x1ba453386550706))) (q (q (w 0xeac53886eb191a 0x21fc490891f17ae 0x2cf21c4c3891176 0x14744ca4b3d8372) (w 0x26e419b8c7498a7 0x15c263ac3890e0e 0x1f8c59e45718e8e 0x326e28e89768e8f)) (q (w 0xeac1c18337035d 0x1c1c45788e91372 0x6be1c482b918ea 0x248a52dc33914b5) (w 0x6be1c481af0e0e 0x8d21c4cc73122d 0xba211ac19104a2 0x136429b42519416)))))) (q (q (q (q (q (w 0x31ce33585ea9417 0xe263ac5691549 0x27ba64ec0110026 0xd4411349ef8b62) (w 0xa0c1864c9f83e6 0x5a44ea4ca18616 0x16ec4094ca3895a 0x5c40784ca58b72)) (q (w 0x32a634286fa994f 0x1eba655c34d0631 0x304a656c5af0576 0x6cc4f34c138b6e) (w 0x16bc15d874493cf 0x554247806c995f 0x32c635a85470a9a 0x2c02648cc910b8d))) (q (q (w 0xb9a376c6ed105e 0x32d62e48cb38d5a 0x201a65bc7e30f16 0x32ee5808cb99502) (w 0x32f62d586550b8e 0x2cd41be82931749 0x9f40ca8232997f 0x330e0b585a49983)) (q (w 0x1b2a5e6c135179a 0x331e34b8cc59482 0x33261bd826306fd 0x1e4a4fdc9fb0f25) (w 0xfac21c4ccb8f5e 0x333e268844e999b 0x332e1d48ccb0615 0x33461ce839f00d9)))) (q (q (q (w 0x334e20b841913ad 0x27a266ac1bb15ed 0x10d266bc40507fe 0x33662f585f10bf2) (w 0x336e40d82cb108d 0xa9465b87a907b1 0x1c1c40c4cb78372 0x33760058009001a)) (q (w 0x1b5266fc17f0b49 0x9c6234ce18646 0xa941034ce38052 0x8ac14582ae99cb) (w 0x194013802b044e 0x339e3ae81bc80cb 0x20a242cc51f10b1 0x1c7c3654ce999c6))) (q (q (w 0x1142675c1b90e3f 0x1b2c40b4ced89a2 0x2c0048cdd19df 0xec41844cf1801a) (w 0x3ec083884099e7 0x5fc0698029004e 0x33d6122862481f7 0x2e8e1de8ba30dd1)) (q (w 0x205c19d833119b5 0x34005800919ba 0x33de28a882899b7 0x208a67cc59d020d) (w 0x337440b8cfb8a56 0x33f6006800b0012 0x24006800b1031 0x15fc42c885499ff))))) (q (q (q (q (w 0x2c0048cdd102e 0x29145554d01801a 0x159466d8cf1103a 0x33fa680cd0110ea) (w 0x33fe1d888750dfe 0x2152681c6bd0a29 0x2466e88170a3e 0x33dc682c00d0016)) (q (w 0x33fc18580d30d7a 0x336c678881d13c6 0xad4006800b0012 0x50c1ec4cdb9a02) (w 0x3ec1ed4cf187ba 0x3a467c8d0281f7 0x33f428f88411052 0x337440b8029004e))) (q (q (w 0x2154006800b0012 0x2c0048cdb1036 0xf8c22d4cdb801a 0x34005882299ef) (w 0x1c6c3d04cf98012 0x10f429680408f43 0xb40138cec8083 0x27c08e443d8c06)) (q (w 0xc2c0b386ea99db 0x195450d43bf877e 0x1bac53385709a03 0x341e2fd86d49a07) (w 0x2b4e19283a915a5 0xc2a60ec38f1839 0xadc19283af01b6 0x342e2b38b1e9a13)))) (q (q (q (w 0x343612283c706fd 0x792687c29b07ad 0x1d040cc8d118ed6 0x299c18483bf0ba2) (w 0x1ebc52289e30dd2 0x20f441d881f103a 0x344e14886248ba3 0x2e6c28a84d50ba1)) (q (w 0x5fc1ae83dd0406 0xc2c06981070216 0x207441389e30e4a 0x9c38388170d96) (w 0xadc19282dd0052 0x340058d051052 0xec467e88410012 0xd7642586ff10ea))) (q (q (w 0x16745558b1d020d 0x21d41d8835d0aca 0xc9401480270dfe 0x33f4420884b056e) (w 0x24005800d1032 0x174625685d286bb 0xb9c43ac25507b1 0x1c2c4344b1d871a)) (q (w 0xe043ea83d9054a 0x1b0c17d82fd06ae 0x2c004802b10d3 0x211c66d8029001a) (w 0xe0407d4b9b86ba 0x336c014802b05fa 0x212c185835d108e 0x2004618882881f7))))))) (q (q (q (q (q (q (w 0x16a4293851f10c2 0x2c00484d90f5e 0x2a0c42c4cfd801a 0x1b2c40f8cfd0f46) (w 0x1ad4425830b01a6 0x2154004800b001a 0x2e6c43640fb81f6 0x14a442a40fb81f6)) (q (w 0x21844148a2910a2 0x1f543ee81db01ae 0x1b0c17d835706b2 0x3400580090056) (w 0xd744238cdb0052 0xc240e8830b01a6 0x1ea453b8cef1096 0x34005800901f6))) (q (q (w 0x1b2c434886c81af 0x1e543cc87a9104e 0x2c004802b01ae 0x211c66d8029001a) (w 0x1b0c43640d786ba 0x336c19183311142 0x35c1ae88471096 0xbf206bc84b19fe)) (q (w 0xac36280fb872e 0x1f4c40c8cdb0052 0xd74423884b057e 0x35c004800b001a) (w 0x13ec29580c281af 0xd7626e87ae8187 0x9dc1ec47998586 0x65c0c782e68f47)))) (q (q (q (w 0xa0e14187a29097 0x7fa3d1c2bd0f5d 0x2140794851852e 0x21a60748a8290b3) (w 0xaba450c6a30df5 0x5843754a29851a 0x163437d4b9b82be 0x12f43114cef8d02)) (q (w 0x17ec64f4cfd8a8a 0xac36182fa993f 0x1baa015ccdb0052 0xaec3874cdb8ace) (w 0x20ee41d801d057a 0x344a67fc6630dd1 0xc82682c1ff0532 0x15ac3754d1381de))) (q (q (w 0xffc41d87309a2b 0xe3c41e801d090e 0x28e417682eb04ba 0x6e45408a871656) (w 0x20ee2c58514803b 0x20f61c681bb05d9 0x3ca68bc56715fd 0x19fc67a4d1982e2)) (q (w 0x33a44204cf58b6e 0x2c00485290a3a 0x192674c0d7001a 0x28e2032c43d0c0a) (w 0x207c540801d09f2 0xd3c3ea81b90d96 0x35c28f882919c6 0x205c67c852b1082))))) (q (q (q (q (w 0x34005800919ba 0x14642cd8448803b 0x41c00e88610856 0x2004420882901d2) (w 0x205c293852b0a3e 0x2c0048cf919ba 0xb40148027001a 0x194421401d81ae)) (q (w 0x21546748801066e 0x74191833b10da 0x76006800b0012 0x147c4208c471051) (w 0xac40b88550a56 0x9c006800b0012 0x7442380d70052 0x205c67d87dc804f))) (q (q (w 0x211c013834d0696 0x340058009003a 0x3bc18d400981ae 0x6cc15d82ea8017) (w 0x206c5a487d2801b 0xe415a82b70572 0x27a200ec0090076 0xa60db80278362)) (q (w 0xae0ec8c290ba9 0x275410382590e65 0x2134013402d97fa 0xac01640279446) (w 0x9e2d48029004e 0xa620283ff13cd 0xb62b783b50ddd 0x1f64032c5b70be1)))) (q (q (q (w 0x10f632880d78cb2 0x194432c887d0fb1 0x207452286e90adf 0x20541db83310d96) (w 0xb2c3e9881b0dfe 0x18f400d86bb059a 0x166e0048707102e 0xec01e80d71029)) (q (w 0x2431e801b0ca2 0xec453940d78dfe 0x205c40a833101ae 0x29343ea40d78e0e) (w 0xe4412880b1602 0x18b431e801b0076 0x35e00480d71036 0xd1417c80cb0fb9))) (q (q (w 0x10f406b47dd8646 0xec01e88150d96 0x166c31e801b0fba 0x27841cf8707102e) (w 0x1bfc00486c50512 0xadc5b386ca81af 0x242b742898656 0x15be1308248887b)) (q (w 0x1b9a2cdc14b0265 0x244fb463d8ace 0x210600489e08fbb 0x2842036c00900d9) (w 0x242ad48438012 0x211e0048b5e8ab7 0x1922320c0090c81 0x245b246498012)))))) (q (q (q (q (q (w 0x218600488f090ab 0xf2436c00910f9 0x245c8403d8012 0xee004803a90fb) (w 0xe2041c0090105 0x2403f40398012 0x23c60048bc480ff 0xd1a040c0090101)) (q (w 0x245e343478012 0x279e0048c1a93c3 0x325a4f4c0091939 0x2466849f78012) (w 0x260048cb09423 0x211a526c2a313e1 0x3ca056c2fb015a 0x1af418c831d02ee))) (q (q (w 0xadc19283089693 0x2ce059889496bf 0x277c18486511575 0x283456e4b65876e) (w 0x7e401e4b678d96 0x2e462f585e9084a 0x2f1601280230b99 0xbd617f86b705e9)) (q (w 0x4400780131035 0x7c42f542ff918a 0x1e2c65985ca978f 0x19dc4fb4c1b8fc6) (w 0xfc444885130bda 0x1574623c01909d2 0x17d421584d11766 0xa2c3544c97918a)))) (q (q (q (w 0x12fa64ec6770bde 0x1462658c6750afa 0xbfc2c085a502da 0x2b3424c8c9d1962) (w 0x2ecc64b8c47081a 0x13442fa88c50856 0x138e2718c06988f 0x55624d815500d9)) (q (w 0x301e27784ed1035 0xa943658a410d31 0xd5c1ac80469483 0x292e2fd8a4a992f) (w 0x192213cc2791915 0x16fc30d826d13e6 0x322e137806c93e7 0x32761c9839500d9))) (q (q (w 0xbec17b81531915 0x32c612386289917 0xafc42e8c5506cd 0x214418d485d8752) (w 0x18bc30a4851863a 0x2e261cb8b8898ab 0x1142659c76d03c5 0xbaa666c44f199a)) (q (w 0x2ec2668c5cb0d5a 0x3da66ec09b012e 0x338e087810d0152 0x336a164c7190591) (w 0x152a38cc4df17c2 0x1c1c4754ce98262 0x237e46f86e699f3 0x176c2088a9d11b5))))) (q (q (q (q (w 0x26c04a84510892 0x33ee1f8840c812b 0x2543f7883711bd 0x22e4473409599ba) (w 0xdf245cc8cd19f2 0x28342e548cd8262 0x1b841c083d891bf 0xf6266ec62d0d2a)) (q (w 0x2c14468425984b2 0x10da468ccf911ce 0x25c2d24b0587ea 0x33e647586df0136) (w 0x346e17d80a9108d 0x23bc47180951171 0x1b7c67c857f0e12 0x23440318cfb11d6))) (q (q (w 0x4d436c8b2680c7 0x17c28780ed0d7e 0x2324169806300f2 0x2ac5e640638756) (w 0xe5c50f86c505fa 0x230202fc09b00be 0xa94103805f0372 0x7440f988bd0392)) (q (w 0xb4c0318b6b0642 0xeac32c88c911b6 0x1bac37388c5074e 0x207452e8a451556) (w 0x15d458986cb104a 0x1f42d28b4d11aa 0x25c03d807900c2 0x31c202fc6df0136)))) (q (q (q (w 0x238a030c3970d8a 0x183a02fc8ef00be 0x18e2f885e9042a 0x27fa03cc4710a89) (w 0x2ec402f407b8762 0x1bfc04b86df0136 0x17e384870711ce 0x1a5a03ec655167d)) (q (w 0x1ba204ac4a5095e 0x281a04bc3b30cce 0x13b435f409b89de 0x1b660d1837e840f) (w 0xc3a36fc2a11499 0xd4c36a48b98662 0x17e02f88ea917b 0x1892462c0150265))) (q (q (w 0xb3435f48c98d22 0x235615b82e891a3 0x236e1d8833114e5 0x2c0221bc3f3086d) (w 0x1752471c655177a 0xec42d481db0fda 0x23ae31c873091cf 0x722477c3430d95)) (q (w 0xb2c6554a078336 0x29ce1a980f2949b 0x1baa589c1cf0355 0x95c1534b27876a) (w 0x203615b880c84af 0x2d3621585f51825 0x2ec62d7818f0b91 0x2ef600a819b108d))))))))) (q (q (q (q (q (q (q (q (w 0xc62577c3a915dd 0x139c51f4bcd83d6 0x1892609c0d3147f 0x2a342244c71848e) (w 0xe463d0839099f3 0x1e8636283970dc1 0x2d7a68ec19d0391 0xd5417d4d1f8762)) (q (w 0x2fc19482e89a43 0x346c00a88509a47 0xc72692c2cb108e 0x349e16580e90696) (w 0x2f42597c325165d 0x444f34d29876e 0x2a3e02f8a8e93cf 0x34ae4a886c1129d))) (q (q (w 0x3c009801110d9 0x2bc68c4d2d80be 0x1dd63ba8d2c9a33 0x4400780130fb1) (w 0x16dc6524d2f80be 0x329e0578ca6994b 0x10da2b7c19d0add 0xa4461c44378966)) (q (w 0x34c633d80649873 0x2f22658c5bf1961 0xd46514bc98b76 0x218635c88609947) (w 0x2e4a579c5b115e5 0x16ac62a4b93897a 0x300642f8c0098ab 0x2ff2675c33d19d5)))) (q (q (q (w 0xb740d74bfd8066 0x334e01a8cd29a67 0x32da014c0230051 0x2243454cb7866e) (w 0x52403646898d12 0xb5c442468b80be 0x335631a8cd4910b 0x32f203dc32f00f5)) (q (w 0x80c0d74cbd8c5e 0x2d9615f8b64835f 0x34d601d80390641 0x14524f3c05f13cd) (w 0xa644f34d3781de 0x34ee02282289a73 0x103269ec1771429 0x34fe226844f0926))) (q (q (w 0x44009800f1031 0x27ec4ff4d4180be 0x27fe2138c8093f7 0xd441bf81a303fd) (w 0x1acc12286489a87 0xc626a2c05f0d6e 0x16a42e34d4783de 0x17c00789e89a93)) (q (w 0x353605781329a97 0x15342a2814d0265 0xc945724d4f8d6a 0x3546247847495cb) (w 0x354e49482bf124d 0x2026aac66311cd 0x4a4098806d13e6 0x27ce02f847108d2))))) (q (q (q (q (w 0x1bc63d788330de1 0x2a226abc1fb0bd5 0x7b41134d598806 0x5e40bd831a9ab7) (w 0x37c03f4d5d8d6e 0xedc15f831081bf 0x357e26086968623 0x358636186c11275)) (q (w 0x151a6b1c35b175d 0x5dc05c4d658ab2 0x35a60918d649acf 0x23ca075c0eb00fd) (w 0x1142244d6b8a56 0x14d40b28cec9adb 0x147c4964ced8a72 0x109c2894d6f925e))) (q (q (w 0x35ce094837c9ae3 0x53c0c54d758d6e 0x35360b88d4c9aef 0x1ff26bcc6870df5) (w 0xc826bdc2db05b2 0x17f45174d7d81da 0x35fe2fd85ea945f 0x17c2348d6900d9)) (q (w 0x64236824a9ad3 0x359635a8d6488db 0x360625983f308e5 0x189c2df82930491) (w 0x4c3e94d838c46 0x1f4e02f8011001e 0x18a431182950491 0x3c00980d68493)))) (q (q (q (w 0xec43774d8580be 0x361e58d89f48ddf 0x28ac1a680a910ed 0x7f26c4c2d7002a) (w 0x5ec5d54d8b8532 0x15140a68d4c9757 0x12dc273854d147e 0x17b469e85ea9b1b)) (q (w 0x312a69ec05f063a 0x1892625c05f0026 0x1f526c7c05f1082 0xbd26c8c5b90b76) (w 0x32726c9c26f04da 0x144407a4c9d80be 0x36561d889ba81eb 0x312602f80131891))) (q (q (w 0x4d26cbc26d05f9 0x9ac0e64d998296 0xae419d89d29b37 0x4401e85ee9b3b) (w 0x17c4f3800f0026 0x19d421485ee9b3f 0x9741734da18bea 0x1cd26d1c1bb1446)) (q (w 0xbac2e58145090e 0x4a40364da585ce 0x1adc1bc837b047e 0x13744ec4da780be) (w 0x17c3ee44db89b6 0x210602f88408fbb 0x2852036c05f00d9 0x17c0244a1580be)))))) (q (q (q (q (q (w 0x11e02f80468093 0x156a421c05f1085 0x17c320455b80be 0x192602f86488c83) (w 0x2da242ac05f10a9 0x17c0094b6980be 0x3e02f800e8027 0x23c2008c05f0021)) (q (w 0x17c1a348f180be 0x278602f89e0868f 0x27da4f4c05f13d1 0x17c50849f780be) (w 0x2602f80089423 0x325a645c05f1915 0x17c0aa4c9780be 0x55635c89dc80bf))) (q (q (w 0x18a414a866f1895 0x16fc3ea4da98c46 0x3a6d4cda90b7a 0x2cfa6d5c66f0ce2) (w 0x36be3658dad948e 0xde26d8c6550fc9 0x96c43a4db38476 0x96612e825884b7)) (q (w 0x17c212ec5831951 0x1ae434286fb0972 0x9bc248864e90eb 0x1ae450e86250fba) (w 0xe6c1cc806c9953 0x1b2c61283669b6b 0x16c44e94c258756 0x20d453b883093a7)))) (q (q (q (w 0x36e612180109b6f 0x17b26ddc831125d 0x263a5f3c5eb17ce 0x313c1b34dbd8c5e) (w 0x264432c898c989f 0x198c3908aea9b7f 0x37061e58d788e43 0x370e1a2833111e9)) (q (w 0x371630283510da9 0xb9a5d4c3991751 0x1f62545c3d91516 0x1b26e3c4ed09de) (w 0x151c2a2812908d2 0x372e24c806c9b93 0x1a9635386a504e1 0xc726e6cabf151d))) (q (q (w 0xaac3544dcf83e6 0x35a62bd8d689ba3 0x11226e9c3c50df5 0x375626584bf159a) (w 0x375e34286871a95 0x7226ecc5fd0bdd 0x376e42380cd00ce 0x37762dd85b90071)) (q (w 0x377e16583491a8d 0x8a41138267055d 0x378e023844e9bc3 0x34b42ed86b90a35) (w 0xd246e74de59b3e 0x444144de78596 0x62a6f4c013001e 0x1a145df415182a2))))) (q (q (q (q (w 0x37ae0fc85bb0022 0x10c4219800f0079 0xb2c1a48b709bdb 0x1d863b087349bdf) (w 0x37c633a86771a95 0x37ce33f867d1a95 0x426facddd0be1 0x37de25e817b0536)) (q (w 0x37e63178cbb0b91 0x37ee00780131029 0x17b26fec4310be1 0xf0c6f24dff9a72) (w 0x37962198b690782 0x23e2689c3cd1a25 0xe2700c52b0a4e 0x35f46eb8ddd1bfa))) (q (q (w 0x375a689cd130642 0x10c401e4dfd81de 0x17f421289c89c07 0x38160f7831e9393) (w 0xb5c00781fb1af9 0x344c2888bc89afb 0x17c2689c1fb0642 0x344c35d82d51c06)) (q (w 0x164c2c88d7d03f6 0x2cf43178cba9a27 0x381e07083609afb 0x38262c9859113cd) (w 0x2fda6ecc42b1bb1 0x45c08d4bf78686 0x382e0738d4a8237 0x383628985150866)))) (q (q (q (w 0x383e16882cf1c05 0x384635986bb05f5 0x1c9a709c67b0df5 0x7046ad4e15858e) (w 0x1b1416680fa9ab7 0x37ee0088dfa81f7 0x1e270bc5810afa 0x15d44cb407989da)) (q (w 0x290c3654e198a3e 0x16ac6484e1b93ea 0x2bc07b4e1d8c5e 0xa5c1eb4e1f82e2) (w 0x5dc0b8837e9c43 0x35ce64e8d729c47 0x3896036846911e1 0xdf2713c9d90611))) (q (q (w 0xbfa714c12902a6 0x38ae191832b063a 0x196432a8ca50fb1 0xe6c036443d887a) (w 0x38be1988b669c5b 0x38c64938937126a 0x102c249843f097d 0x1bd45668e33881a)) (q (w 0x24e237ac58d0032 0x178c0d54e319c62 0x1ad41b686e09c6b 0x103271bc5450a92) (w 0x263a71cce3708c2 0x260a71dc99115ba 0x38f64c48981192a 0x26e44e08c951365))))))) (q (q (q (q (q (q (w 0x39062bb85449c7f 0x1bd400c8e390e19 0x2a8c2e34e398aee 0x20d43f185cc9547) (w 0x24dc2d58cea9c87 0x39164d7891f136e 0x391e6588689097d 0x27044d987211355)) (q (w 0x17e42bb8e468e43 0x2b342058493087e 0x38e437a8019081a 0x80610081aa8deb) (w 0x38ca71cc5bb0d7d 0x6437a8acd0d46 0x237c36546f58aee 0x39262bb85489c67))) (q (q (w 0x3922725c58d0a91 0x6420680690266 0x1bd40438acd002a 0x4340a780ce8deb) (w 0xd2c6bb414f8216 0x26ca6bbc2f705fa 0x33fa724c9b915ba 0x5240994e4d948a)) (q (w 0xf341e580109c9f 0x152c35e81aa9ca3 0x4454781330526 0x5cc2a44e53802a) (w 0x394e7298e5582f6 0x152272bc0190815 0x540998e598af2 0x1bac36589be9cb7)))) (q (q (q (w 0x1f7c5008a45104a 0x397e28f89bc9cbb 0x1bac49288ef137d 0x1f7c5008a45104a) (w 0x39865a985650b96 0x1bac70cce191311 0x15942e587df148a 0xe9c5a989bd1cc7)) (q (w 0x7045b14e65835a 0x399437087090c12 0x270455086ea9ccb 0x39943838b53074e) (w 0x396c2a586b51792 0xa6c2a486230aca 0x6b400a80110266 0x2b3472a80691ca6))) (q (q (w 0x10fc00c83fb081a 0x24e2550c6f51cae 0xa4c3124e53835e 0x14ac47b4e578536) (w 0x1a463285449cb7 0x2a8435c840d159a 0x2492550c019002a 0x23bc48b4c6591de)) (q (w 0x2604579897e9ccb 0x1bac7328e5f0a02 0x2914513882518ca 0x2d4c2e587df1402) (w 0x32f44d24c65937a 0x26aa733c91b134e 0x1f7c726c9b31c9a 0x6b44e08b530b96))))) (q (q (q (q (w 0xa6c1e381ab1792 0xddc35c8011151e 0x38dc2a48545025e 0x39a665882d9074e) (w 0x26dc4908cbd1361 0xc8c17b4cbd8a3e 0x29dc5ea86cb1cd7 0xdb44e086eb106a)) (q (w 0x6ac35986b90a96 0x159416c8e61035a 0x39b61d38cb1137a 0x26d44dd8e2f12a5) (w 0x8840d68e629c5f 0x20d453b86cb0646 0x39b43018e2f0dd6 0x2d4c2b283a7137a))) (q (q (w 0xdb42a54e2f9962 0x398e35986b90dc2 0x1b2a46fcb5311bd 0x14844834e6d9b86) (w 0x237c7368e6f9326 0x15d407b810b1c7a 0x6b40e7821b0c06 0x1e840678e630356)) (q (w 0x32c416c80151c5e 0xf1c1208a8f0aca 0x5ec00883c1051a 0x26cc31789b891bf) (w 0x20d43f18e489c5f 0x1594738c9c10dd6 0x1e847318b129ce7 0x237c30285ff1ce6)))) (q (q (q (w 0x2a3c12083c71792 0x39a40bd8df70022 0x1ac6588445087e 0x1034566840b00d2) (w 0x1bd400c83a707f6 0x4237acaa105b2 0x6aa46fc3c70792 0x15e42a24aa18482)) (q (w 0x25dc29189949627 0x29c61988a709cc7 0x2a8a446c6d31119 0x26cc4dc86eb0c5e) (w 0xfac2054e699382 0x1ac1d14e75887e 0x124c20743a380d2 0x5c44044938886))) (q (q (w 0x248a73bc40b081e 0x2a1c4b2893b10ca 0x26f45eb86cb103e 0x25c429389809cf3) (w 0x261c28f89949cf7 0x26cc56d89b89cfb 0x13b427780809cff 0x3cc727810e9d03)) (q (w 0x1b2c191831d015e 0x15d42ce883514ee 0x39e44e082cb0dd6 0x1bdc4de856507a2) (w 0xa5c30185ff074e 0x39e60428e77088a 0x1c342fc8b531cd1 0x39dc2b283a707f6)))))) (q (q (q (q (q (w 0x152c2a28579010a 0x37d2734cacd1d02 0x38fa6fac517015e 0x2ac7274e838aca) (w 0x151473c8e689c9f 0x2b3437a8e810a96 0x26d456e89ba9cd3 0x397471d8cbd1cf3)) (q (w 0x1b845b188770646 0x17c435986bb19f6 0x38f473a85fd1bea 0x52c6a64cbd87f6) (w 0x265c28f89be9beb 0x26c456d89b69cbb 0x20d43f18e3b0a3e 0x2d4c56dce5d0dd6))) (q (q (w 0x1c2471e8cbd0aea 0xa5c14d83a707f6 0x1bdc7278e770aca 0x3a042a58e690a8a) (w 0x32f60428acd0dea 0x1b04596859b0dc1 0x21473b8cbd0bf2 0x1bd4740854b1cd2)) (q (w 0x22042064b2d959a 0x20a440c013001e 0x151465ec4ed09de 0x220472c4e698b1a) (w 0x39541ea8acd1cd2 0x2cb637a8b2d159a 0x26f272cc6cd0d7d 0x1bac41a8a770d96)))) (q (q (q (w 0x149c4b54e859382 0xcc44a1496b8a3e 0x15d474289bd12d6 0x3982743c5651cb2) (w 0x3a0c2ff85f50c06 0x101c0368271035a 0x39861f883fb1d0e 0x3a2619d8325129d)) (q (w 0x1c242ba8adb1c79 0x1b8436085f116a6 0x159404083f11cc2 0x4c41b6812906ea) (w 0xf04740854b0a8a 0xa5c1e38293051a 0x1bd41d383fb0536 0x39865968acd1cea))) (q (q (w 0x3502745c1db13dd 0x3a365668e551cd2 0x205c747c51f1bd1 0x139c65e8e919046) (w 0x3a4e04d854509da 0xd0c6254e95959a 0x312420586031d0a 0x15942bb8013001e)) (q (w 0xc8c5b34e979d2a 0xec409801b063a 0x15142768039102e 0x6a74cc2d30136) (w 0x4c0078813192a 0x15942bb8dfb1d37 0xfec74b8e991d3b 0x3a345668e55074e))))) (q (q (q (q (w 0x180c1998c4a9d2f 0x312417f840b1d0a 0x15942bb8013001e 0x3a747494e959d2a) (w 0xe9c1fd8e971d2a 0x3a4e7468acd1caa 0xfc42a583751cb1 0x2b342ff840b09da)) (q (w 0x1bd45968e611d26 0x3a5627688189d27 0x3a5e566809b0a8a 0x6a74cc5770025) (w 0xfec7384e9d801e 0x3a347498e970aca 0x398459686f5074e 0x3972746c7091ce3))) (q (q (w 0x39542ba85771d36 0x38f471b86f70aca 0x398437a83fb1d1a 0x39c471b86f70aca) (w 0x39c43838b2d159a 0x38de1aa82f8965b 0x257c4b18b6712c1 0x39c633189aa9cc3)) (q (w 0x2bc0794e8d9366 0x3b4216803c9d27 0x4c007887c9d2f 0xb2c17d4e9b8b0e) (w 0x3a8670185169d3f 0x3a8e5a883ed0105 0x33fa752c089079d 0xae44084ea797c2)))) (q (q (q (w 0x256429288f69023 0xb2c68d831c9d53 0x25e428e89969d57 0x2564699892e9d5b) (w 0x24e415c83689d5f 0x6bc49d4eb192c6 0x25944e08eb39246 0x145474b8bb49d6b)) (q (w 0x3ab675689889d2f 0x2482759ceb312c9 0x394e4b189bf1ca6 0x208a75bc68f1a59) (w 0x4c0078de90a3e 0x2f547294eb98aee 0x26ac5f889229d77 0x145a5f8c9b312a2))) (q (q (w 0x13bc6744ebd8152 0x3afe00784b519d3 0x3a8e04d8ea30a89 0x205c411851f1051) (w 0x3b0e58d8cfe9d83 0x3b1614d8bcf1b05 0x103435c806b0491 0x2b3444080130a96)) (q (w 0x33ec0358d829d8f 0x32f42a28b93097a 0x2b3472a8ec51d8e 0x1b2c15c82509b07) (w 0x3b1e4b3893d1d8b 0x2cb2628cc511069 0x151a6c1c6f51b06 0x3b260b9807f09de)))))))) (q (q (q (q (q (q (q (w 0x3c62485891d71 0x3a6e2738e9a9d97 0x152435c83770c51 0x27440404ecd8a8a) (w 0xddc2a54ecf8536 0x3b4631186270d72 0x3b4e2ff85f90d21 0x20c76985751d81)) (q (w 0x1be425e80130816 0x33a47668ecf1da2 0x2cb437a8acd1caa 0xcc436546f59b06) (w 0x265c292890a8df3 0x5340b98132965b 0x39fe5408e7e9b07 0x13b400b8d830a99))) (q (q (w 0x360e56686f50aba 0x397e4c38e5f1329 0x3b364c0851f131d 0x360e37a85971b05) (w 0x21c0b98b510a99 0x169c2f88b529d9f 0x26f44f289229da3 0x27964b289511356)) (q (w 0x3a7a769c4bd0025 0x39bc4c24ed58696 0x3b5e1a582f69cdf 0x3b66295851f11f9) (w 0x3a7a76dc1ab0101 0x33fc4bf4edd8692 0xbdc1a580cc9dbf 0x3b7c4c44ee185fa)))) (q (q (q (w 0x34cc4964edf9302 0x3b2a771c9571312 0xb4443e4ecb8102 0x135c4ca4ee5859e) (w 0x15640364ee7930e 0x3abe75789969dd3 0x18a4775c46f0d21 0x395c11f8eed8c4a)) (q (w 0x3bc62ae86f49ddf 0x1b2a779c5891769 0x2eda502ce2f140a 0x24225dbc58d0d02) (w 0x265449d8951101a 0x3bd616c81ca901b 0x1afc16d82d910f9 0x3b3e0bd8ece9def))) (q (q (w 0x12fa77cc6030811 0xf24009858d0cf2 0x165c37a4679878e 0x3bf61ba86be9df7) (w 0x320435281ad18c9 0xdb403689eb1dfa 0x3bec2a6855906ee 0xfc427683a707f6)) (q (w 0xfac24986790c06 0x17d46c18ef107da 0x19e637a8497081e 0x19e633c85570de9) (w 0x4a632c23f0c51 0x26e277dc3c70b1a 0x171c54088070d32 0x9c414f8e2f1dfb))))) (q (q (q (q (w 0x18245a986c7038a 0x12fc32886850d7e 0xdb41bb83c70026 0x3bfe276854d06ea) (w 0x6b44e08e430dd1 0xac46ea82710ca2 0x38bc1d383c10026 0x20946378e649bab)) (q (w 0x6b471785cd1402 0x26f41eb828d04e2 0xddc2fe8dd50a26 0x3bfc276854d06da) (w 0x27044198a7a9403 0x2d4c73f89ab1372 0x15640368eff1402 0xfb41d383fb0b2e))) (q (q (w 0x124c33c83f107d6 0x1bd424b840f088a 0x360c77884ed1d9e 0x3b4a33cc6f50aae) (w 0x27441bb854d02f6 0xfb427686291cae 0x3bc433c89d187e2 0xa3413846799b06)) (q (w 0xb3477a4a018526 0x1afc36181ca94f7 0xdb41ba806d04e2 0xac42a6814d06ee) (w 0x13b400c83c71df6 0x4a4739854c829b 0xac61d3855b00da 0xf5c5008a7b1cb1)))) (q (q (q (w 0x2fc21bacb450732 0x27045a98e7f0fd6 0x29ee2bb84be9403 0xdd45004dd58026) (w 0x13b40a682b1168a 0x37541e08a008563 0x53434482b10d82 0x124c2ff86050bf2)) (q (w 0x1bd424b83fb081e 0xfc41f583ed0cf2 0x3bc44e884ed1d9e 0x198c4d7414d9b06) (w 0x19544d242b1934e 0x2c4a158c2b10cb2 0x27921bac55d159a 0x248c4a883330752))) (q (q (w 0x24ea33cc965137a 0x15e445046f58372 0xeac4af48a1829a 0x27961d5896493a3) (w 0x31a420484970a89 0x2c4e56685449403 0x198c4ef4d838aba 0x25944d589b312a2)) (q (w 0x25941db89509bab 0xcc474489269c87 0x27a44f383209ce7 0x7ec19049e9801e) (w 0x291473886e69d9f 0x3a1436589d1103a 0xc8c17a8bd69d0b 0x7241d18ed39d0a)))))) (q (q (q (q (q (w 0x15944588e4f002a 0x10342a5806b00d2 0x15ec2bb89c116a2 0x17d430189bd0aba) (w 0x3bc64508d830816 0x3bd635f85dd0641 0x26fa77dc1751c9d 0x1c247784e199c32)) (q (w 0x152466181329de3 0xe40fa8d4a9dff 0x3a12780c31b0632 0x15dc78089bd0646) (w 0x19e42b289c10af6 0x2ca742c0691dfe 0x1af419083190696 0x180c3848e849e07))) (q (q (w 0x102c2498acd0bea 0x1af4277855d081a 0x22860a688a11de2 0x1fa510ca211aa5) (w 0x30e41904d539842 0x2c446a68dab0c4e 0x15142a581751162 0x1034566806900d6)) (q (w 0x18343358b1482eb 0x3bec2a54b1598d2 0x16fc01c4dab8a8a 0x3a1628b86bf01da) (w 0x2a12778cb1b167d 0x5340ba4efb97ae 0x2c542fa86791142 0x381c01c41759142)))) (q (q (q (w 0x1b233cc3210632 0x354e091812d1aa6 0x5d60ba86030815 0x381e2df823d0c51) (w 0x18920bac55d02e9 0x2262782c5bf1b72 0x22840ba86b9159a 0x22661d8893e82eb)) (q (w 0x2d420bac70902e9 0x2a8c37348a1896e 0x38f472e8aa38562 0x38c67448e309e0f) (w 0x15e437d88a10a89 0x3b3e35b8ece9e13 0xc64190834f1d25 0x15747844e9383de))) (q (q (w 0x3c361fd8e3e9e17 0x3c324f4ce9313d1 0x3c2c6c18f0d8aca 0x38ea785c175029a) (w 0x20d43f189bd0a3e 0x2f2472e86510dce 0x15dc75b8e3d1d02 0x3bfc2b285790af6)) (q (w 0x13bc27386b90c12 0x15942bc8f069c77 0x38ec2fe8b531dfe 0x124c5668e7500d2) (w 0x13bc2ae840d0816 0xfec7178f0b09ce 0x36e41244e3b82ea 0x2b34035862918ba))))) (q (q (q (q (w 0x16dc5dd855d081a 0x3c2e11c8c389e0f 0x34c431282911a59 0x16dc5dd858f0de6) (w 0x2143484f0f9c26 0x2143488d529e23 0x3c4e0df81aa9aa7 0x8e404081e90355)) (q (w 0x291437389c09e2b 0x22944a44f17903a 0x22944b04f1992ba 0x270478c8659129a) (w 0x3c5e40e8f17148a 0x38ea78cc2910be1 0xa543144f1b9e0e 0x35045668f1d8c46))) (q (q (w 0x42c76c89869e3f 0x3a4c78b86cb0646 0x1a42a58dab1a9a 0x1aec2b2840d159a) (w 0x26f46a084451e3e 0x15d478d86070c12 0x15740a68d830aee 0x360e0ba8e3b06ea)) (q (w 0x28042a384431985 0x360e2ae8d830af6 0x4cc6dc84bd0a91 0x3c6e2bd8efe9e2f) (w 0x18a41248f1f9e2e 0x2b34034806b0c46 0x13bc2ae840d0926 0x360e71d8d830d72)))) (q (q (q (w 0x38ee4a58c951299 0x41c790c35f10ed 0x1b8477a859d0742 0x29145648e609deb) (w 0x3aec729881d17a6 0x3bd43628ecf1cba 0x2c440998d4d002a 0x1a403584450bfa)) (q (w 0x10342058e3d1102 0x2582440c56507f6 0x38ec1db895f192a 0x27a456dce5d15b6) (w 0x18245a98b1117a7 0x103471e888100d2 0x15d45a8854b1b56 0x2c4c2b285790aee))) (q (q (w 0x15740ba814d07f6 0x2a401c48819b06 0x3aa45868b2c9c77 0x20747364b2d948a) (w 0x41c596ce6f165a 0x15dc2ba89e90b3a 0x18245888d4d0aca 0x11142a2854b1b56)) (q (w 0x102c5668f0700d2 0x15740ba814d081a 0x1b2a1bac88106ea 0x330c2a3425184a2) (w 0x317463484430af6 0x21b21bac55d06ea 0x253a221cd2d1792 0x338c5964881857e))))))) (q (q (q (q (q (q (w 0x3a045e58f0305de 0x1ae42218eb71a72 0x139c2b284ef0d7a 0x2b6c1a48f009987) (w 0x2d8c661860916a6 0x15e42ce85771c7a 0x1af40ba814d07f6 0x1ad473a86e109ce)) (q (w 0x15242b2840b088a 0x13bc20680690266 0x360c1ba8acd0aba 0x18a478b824882eb) (w 0x1ae42ae81750c46 0x1ac0348acd09de 0x1a478d8375081a 0x13bc2498acd081a))) (q (q (w 0x6f20bac55d06ea 0x163476543758ec2 0x1af45e58e808ec3 0x1af40fa832095b7) (w 0x211651a88449987 0x28d67378ed916f5 0x228637d88a10a91 0xc844f38cc30075)) (q (w 0x3b6c3484b7b8d7a 0x3902661c6251a72 0x354c2a34d8388de 0x14626a9cd830af6) (w 0x15d427385471bea 0x39060a58b109beb 0xbda6bbc2cb1aed 0x24f2737c2cb0692)))) (q (q (q (w 0x36e40d54ea98676 0x33f62378cfc9d77 0x2622765caff12c1 0x5c42a44c37986e) (w 0xeac4ae4ed982f2 0x30d661a89669db7 0xe277ac1f513cd 0x34cc49a4f07815e)) (q (w 0x34cc49b4f1792be 0xcec5424d3392c2 0x2b24765895e9e47 0x3b2e1d589549593) (w 0x37565f88b1b1ba9 0x3c9627385750a89 0x2cfa793c51f12b1 0x31745884f298cb2))) (q (q (w 0x332588c6bd0a96 0x3cae17e82f706b2 0x3a7c35f81a110ed 0x5d2796c2cb069a) (w 0x13bc6d54f2f8e02 0x2c4479582fd1e63 0x3c7467e8b369e67 0x15dc14e8d40966f)) (q (w 0x18a478d8eff0d12 0x7240ce819b002a 0xe8c15986c31e66 0x2b34206806b00d2) (w 0x6840e44eff8aba 0xe8c77f86c31e66 0x124c2ae8f2f029a 0x10340358069159a))))) (q (q (q (q (w 0x102c2fc86050bfe 0x13bc7804eff82ea 0x35342a4854b0aee 0x1b4c588831b1db2) (w 0x18a42778f1e9e67 0x3c7e59b86230492 0x3cd67998dd51381 0x15943a288351159)) (q (w 0x1ae4757854509ae 0x3c7c7718f250b4e 0x3ccc79a8a211382 0x124c2ae8f2f029a) (w 0x10340358069159a 0x102c2fc86050bfe 0xc62757ceff02ea 0x3c7e3698eff83f6))) (q (q (w 0x2544797c65911cd 0x3cce4d589b91246 0x3aba76cced901e5 0x1a420bac1750e0e) (w 0x20c757c6231e3a 0x19b47124f359962 0x3ce61a18a849e6f 0x15246bc812f1a81)) (q (w 0x4212ec57904ba 0x2b6c75b4f3b8b1e 0x2a840084f3d8886 0x3cfe740824a9543) (w 0x9044508e4b1e75 0x32c47484e4b86e6 0x26325dbcbb71e3a 0x3cee4bf8e918a3e)))) (q (q (q (w 0x1f7c51389f51352 0xabc11081d10b8e 0xd5432886b915b6 0x1a3256dcb531c5e) (w 0x2b6c0e08e811cd2 0x4bc37d818b176e 0x15142a485a50d72 0x3c9467487a10af2)) (q (w 0x2a840f48d4095b7 0x4bc2bd8548976f 0x1ae474185449cd3 0x7043448a7b176e) (w 0x182456d88191962 0x124c67482cd07f6 0x1ac03487a11cea 0x39a42058445081a))) (q (q (w 0x2b6e0ba814d159a 0x3bd25dbccb11d81 0xdcc35181ab14f6 0x3c0a740ce690a92) (w 0xb3474085410db2 0xec44a746d99e4a 0x26046aa89429d03 0x2512741c97f122a)) (q (w 0x263448b898f1aaa 0x35564de8e830a3e 0x355477086d91a69 0x33a479282cd0d6a) (w 0x355236cc7031382 0x3b040088aa103ea 0x270436c85450aee 0x39a47928ce9059a)))))) (q (q (q (q (q (w 0x2edc0348e750e06 0x2b6c20586030926 0x1e84674840d1e4a 0x1b660ba814d159a) (w 0x247269ac3191aa9 0x2702741c9b111de 0x6741bc82ef1a6a 0x34d616681c9140e)) (q (w 0x3c04190834b1db1 0x69c4e085771aaa 0x1b6435c85c10a8a 0x180c3818bb71a6a) (w 0xb347928e6915b6 0x102c0a68acd19d2 0x103403581750f42 0x440fa8aa08db3))) (q (q (w 0x26ac3318f3895b7 0x1c3269ac9bd1246 0x534566825d0bea 0x102c36c81750f42) (w 0xa740fa8f328db3 0x350412089c10566 0x2064658868914f6 0x33a43d087011cd2)) (q (w 0x4bc2c788a08567 0x35563298b009143 0x17fc30285f90565 0x124c73a806b0db2) (w 0x534566840d0816 0x7a455042b382ea 0x157415946d98022 0x3b862bc8ea28567)))) (q (q (q (w 0xdfa77aca851029 0x1ae436c4f03848e 0x1a8c53d46d98d7a 0x1af435c81a51542) (w 0x178437d4f399cd2 0x392c1bf81ab0a82 0x2a82725c6bd0d72 0x228472581a510ea)) (q (w 0x152243ac6bd0d72 0x12f40d58e4b86e6 0x3d0635e86b90bc2 0x152425f83731c69) (w 0x38d67a086bd0d72 0x25327a0c3b11291 0x19544e04f439b2a 0x53412e4f459372))) (q (q (w 0x3ada12ecacd02ea 0x3d1e040808300fe 0x102c2fa825d0e19 0x204c3288d7c84bb) (w 0x1ff4436801b0faa 0x5d40a68f0f10ea 0x39d456684ef0d72 0x102c2fe81cf0bea)) (q (w 0x21d6206806b0566 0x3d1c79e85771c69 0x38d673484ef0d72 0x19e40dc8289180d) (w 0x312c40b87fd0076 0x38d45dd8cb119ea 0x1b841c088751cd2 0x17d42fe81cf04ba))))) (q (q (q (q (w 0x1ad40ba82b3029a 0x124c20584ef0d7a 0x10340358e75159a 0x204c71589d284bb) (w 0x2040418dc7003a 0x205c3fe803b0072 0x7627786bd09aa 0x1af404c83a506f1)) (q (w 0x8841918a048cf3 0x26f41d282af034a 0x2d4c33c86d90112 0x1a41fd88a1003a) (w 0x13bc5db840d00d6 0xa7200ec4e7159a 0x1b6412081e9042e 0x1a247348a7b1a82))) (q (q (w 0x182400e88191e6a 0x1ae41598175029a 0x39d4566849309de 0x7612e840b088a) (w 0xabe27784e71d81 0x248a33cc3a51e71 0x19e415746f58dea 0x1a473a8acd0926)) (q (w 0xacc2058603039e 0x5d400e840d00d6 0x38ac5b3401d829a 0x1fc157c01b1026) (w 0xec01c80810106 0x7233cc8170ffa 0x84414e48758dfe 0x1b640088099042e)))) (q (q (q (w 0x21d43448e6914f6 0xacc0a683fb0cf2 0x2b3424984ef0d7a 0x97430481751cea) (w 0x3cd43798e4a8cf3 0x1ae433c86230c52 0x1b8412e8acd09de 0x1c2435a8175003a)) (q (w 0x17e4205401d803a 0x15047238aa084bb 0x1af435c837b034a 0x1b66380801c8cf3) (w 0x53473483a50cf1 0x39d4566849302ea 0xacc30281cf00d2 0x17fc40c840d00d6))) (q (q (w 0x13bc00e825d0816 0x7600e87070db2 0x97635f82d90ec1 0xec01c8081055d) (w 0x110a157c8170ffa 0xabc2dd8aa10bc2 0x1aec35b825c855f 0x205212ec58d055e)) (q (w 0xabe00d8813192a 0x2a842c6c1f70021 0x15dc33cc2d90b76 0x159412e82af0db3) (w 0x33a462e8545039e 0x2b3473a806b0bfa 0xacc1fd840d0816 0x17c212ec01d02ea)))))))))) (q (q (q (q (q (w 0x297a157c4b9097a 0x38ca3b0caff0caa 0x1f542d581b9067a 0xfec40b87fd1026) (w 0x1ac0e786d890eb 0x17dc67488750812 0x28046348c5d0566 0x740ba825d0bea)) (q (w 0x102621e8a8484bb 0x19ec21f8b810869 0x10fe5dd814d1e1e 0x10f436cc33d1509) (w 0x1ff400d88150faa 0x2b346744875902e 0x102a43ac8751143 0x1234206440b8bfa))) (q (q (w 0x21d24e9c01d0a8a 0xacc4e985650816 0x102e12e843f02ea 0x10fe2fa85f71629) (w 0x4443ac12f06fd 0x10fc20582d9048e 0x53412e8bbb19ea 0xc7c40d425d82ea)) (q (w 0xe401d83230656 0x10fe1d8894a8817 0x151c246812900d9 0x14ac4854a058a8a) (w 0x3b8258ac98914bf 0x20525dbc175003a 0x204c2058bb717f6 0x33a440b87fd0fb2)))) (q (q (q (w 0x5347518565182a 0x97400e81750566 0x740a68f08976f 0xde41cc870c97f7) (w 0x301e16c8a050476 0x42634c2b10dcd 0x371e1bc82410aee 0xa7410f814f1469)) (q (w 0x444f481e91c3e 0xb6400a85770aea 0xdcc22286890c12 0x30542a5860718ba) (w 0x9745db8bfb180e 0x5d400e814d0566 0x2642bb8aa0843f 0x1b841bc81a50d66))) (q (q (w 0x305462e8f0d043e 0x74159814d180e 0x2fec0ba8bb705b2 0x111637a85ca843f) (w 0x300c40f8a8116a6 0xde41cc8aa1937a 0x280450286030476 0x74159814d07f6)) (q (w 0x9740ba8bb705b2 0xfec5504a01843e 0xe92550c2b304ba 0x30542a58bfb8252) (w 0xacc0ba801d1402 0x87c5508ef900d6 0x2edc16c814d1b8e 0x5d45008c1518ba))))) (q (q (q (q (w 0x1c2410f4a01803a 0x6e451d421f9402 0x1ff43ec87d51806 0x343475f4a01902e) (w 0x28ee2c782db0262 0x3c0a550c1790171 0xdcc3144bb785b2 0x194436c4c078a96)) (q (w 0x36a440b87fd102a 0x1b666748c5d0c46 0x6c40a840b0811 0xdec16d8d7b102e) (w 0x10262b28eaf0a86 0xb6c1b780811191 0x102c32c8a8486df 0x1ff43ec801b102a))) (q (q (w 0x2a8475f47d9902e 0x91403681530fb2 0x15941b7837f047e 0x301c2a18bb719fa) (w 0xdec16d8a0086df 0x15941fd86d90a86 0x1b6451d8a008db3 0x5d4159814d07f6)) (q (w 0x9744e9821f003a 0x205c43e8eb88db3 0xdec5d582450262 0x53436c86bb06f2) (w 0x274c10f801d02ea 0x232616c8b8a8db3 0x3cdc7128ac71bf5 0x2aac2bc88149403)))) (q (q (q (w 0x280435d83211036 0x102c365881d148a 0xec01c80810106 0x33a462e88170ffa) (w 0x3be4034806b091a 0xacc0a688c90db2 0x159410f801d02ea 0x2b3460346d993a6)) (q (w 0x1aec2a18b169403 0x6e4144881a9477 0xec01c87d50642 0x28ec67488170ffa) (w 0xa261c08a010d76 0x1f566588543176d 0x1f5400e82b30511 0x5340ba821f13a6))) (q (w 0x19b477a42898db2 0xdcc20586270ca2 0x33a42a588170ffa 0x1b641448ef9091a) (w 0x1f542b2801d0566 0x5340ba821f13a6 0x513 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14942159955973048942596),(4,9039904515644164767898),(5,7932955736791659724959),(6,1387139475112747028),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,71335220530913798665052354),(19,2194800032385321308686015562851482927395126465505192361988),(20,210470662604424519479910858758),(21,886454532439454422123831173156),(22,1720444884026581023),(27,106663500726409),(28,106663500767378),(29,106663836401810),(30,109414427410578),(32,812168459339776419804129820712),(33,145140366901257),(35,11275534473),(36,13423018121),(37,13423149193),(46,15089778950057228369924),(47,130306960498860),(48,1139531664554631277),(49,614090803816416128958354473145),(50,1071985919434211494),(54,13691617436),(59,14942214005766452543494),(60,1058467972988494019),(61,11437553330685045260313),(62,1720444884228071483),(63,106663500832914),(64,106664373272722),(65,113812473921682),(69,16107577515),(74,1657386792527847503),(75,210015244574767),(76,12080996517),(77,999920078253678739),(86,73752260351253334273065112),(88,819753549076562071),(89,1004420378809008279),(97,56497788065518830396677797586829279250),(102,85772108734610),(103,98966516703378),(104,98966516727957),(107,76473302905768810835624082),(110,10256777031044749778962),(111,873787398823288983),(117,968380583385489559),(120,819742003801809042),(121,963857191877664914),(122,1004412130525642903),(123,963870386419851410),(125,1139513522209980564),(141,15121510078609214046209153087049875460),(166,1062977619862528191),(167,6789212551180748734600),(168,103914654646424),(170,1040456323392266441),(186,8707912661913830965434),(194,1297054836638056472),(197,88521290514584),(210,855787295844130979),(215,8855247873136459685929),(222,10773132750418941878306),(227,98967523492005),(228,94569275629730),(229,98967322140834),(230,98967590576290),(231,98967590600869),(239,1612349146650828835),(241,10846928735012546469922),(242,10847144907794660253730),(243,10847144912193109418018),(254,819750800968704162),(255,1035923583082487970),(256,4665513812750333806467795175899299),(259,1099002568590778546),(260,1333096279584350215),(271,614089594743031565641498271938),(279,470968576149796767899684002923542193684484),(280,1058466323385409690),(282,1342130966160039973),(292,71335294344902343740719266),(295,1342104578082299938),(296,4464382312605236477972),(299,11216124833512066236456),(300,1441211808303480877),(301,1441185969377484837),(302,614089594706129070294824427714),(303,106663500726289),(306,1071985919098699949),(316,1720444884227596335),(321,1441184869865873447),(324,614091105974093060222804861122),(339,11216124826914795126824),(343,1040455773703495846),(344,1080992568865448047),(345,8707912661913830965429),(356,1338782651207984607975840436764676),(378,846777897163456660),(383,927841590474686518),(392,11437553315291882373142),(410,819747501359702073),(419,71939757254703061325463715),(430,1878054926387920915),(439,104501994631111927716941456631816957147743970401519895498144047284),(442,1541591888941272553707278082113540),(452,117659019452456),(453,11363577187812761837597),(456,188185324230183448801647394820),(465,138552223965370),(479,115463853326510728799469599),(488,139650796044470),(489,131957302050973),(500,126034132625999394608021571),(516,12756591141493155238884455155251090922014537293532137277259938),(518,13691822274),(519,13691846853),(525,12027664488512367419458),(526,12027736550504854519879),(527,12027736550504854511682),(538,963883583378350274),(539,126457461932231),(540,1035945575865442498),(542,7158066364011812626543),(543,1053942376886517823),(545,589329282504779927391449628818),(546,13135216786554619707460),(566,7637866384454172639403),(574,12765570287405265166362),(585,15638077637),(611,1513254010252525640),(617,1080978823360118984),(621,2089298664070889265111775794298884),(625,14647124667723489001476),(632,119861130453155),(634,881506398395621404264207106084),(644,8458651263486426340319734364782633),(685,139103053766828),(686,14832672962),(695,102266259726501),(696,235235811468354868127023104006),(710,1040444774828761246),(717,851282594758877330),(744,13208364209366475989071),(748,1612380483202375750),(777,90069069184355891866329122),(784,71032767724088456044175514),(798,1720444884026613847),(800,132507057873052),(803,138554573168874),(804,71939757254703061325463722),(828,8523323606392395554974),(836,1144046262788374758),(837,112161730027669),(850,8892380085606885441700),(856,237501088940082),(879,2292105426830165765949484571869188),(886,38387564232380473602957353),(887,1720444884026638391),(888,38387453497865138430525490),(890,138550546071589),(892,25233924151),(903,14351864145614343290884),(904,117570471166459236979884036),(905,14499438098204019703812),(906,1769969080590188548),(907,14647012050793696116740),(908,4685914397519326462002),(909,14794631044877875544068),(910,15089787958356128956422),(911,544994935116857380),(912,9372081025208845844518),(913,19932323896),(914,3547457),(915,227055728476210),(918,3252489),(919,3318025),(920,14315015698961427202052),(921,14499483139698522718212),(922,14610163604140780027908),(923,14794640053176776130566),(924,14942204997467551956996),(925,118779101842672837326028818),(926,14351918195407746891782),(927,1925044882429983957060518835195988198909772343714011807750),(928,14610172612439680614406),(929,233103042428978),(930,231453774987314),(931,1896077572711030825),(934,28317832031714857941190544562782150670487830790150),(936,3449113),(937,3219739),(943,3219749),(944,4685981960860928294960),(946,3350821),(947,3186983),(949,3252519),(951,3350823),(953,3449129),(954,71939646596776409353797790),(955,3219755),(957,17614096474918247351157474233877225490),(961,3514711),(962,3547451),(964,544968544220520489),(965,3449141),(966,242661940067096226279310377001),(967,3547445),(968,4464391319804625338390),(970,3449143),(972,1878054926387961875),(973,3416379),(975,3416411),(976,1139540462862295221),(977,1878054926186618899),(982,70730351788226115544473747),(983,229254751731762),(984,3219787),(985,3187015),(987,3252551),(988,3318087),(990,3481929),(991,3187019),(992,3219821),(994,3318091),(999,3416405),(1000,3449173),(1001,927843789497942074),(1002,71335294331400890976002211),(1004,42208019498033523828763869706770858078),(1005,210015244394575),(1006,1139541013624758459),(1008,4685968450061442203684),(1009,3449189),(1010,196271349284926),(1012,544992184458739750),(1014,197370860912702),(1015,3481959),(1017,3383659),(1018,3416427),(1020,3481963),(1024,900826588974825544),(1029,3481969),(1030,93701049143017298549997630),(1032,1414164371814653978),(1033,1053948976305422442),(1034,1144020968852832382),(1036,138551485546642),(1037,873798394140835894),(1040,210019539738734),(1041,106663500726356),(1044,963876983758012502),(1045,69823657405494696363671704),(1046,72846340961481333518287016),(1047,3137905),(1048,25233924149),(1053,986406529988288662),(1054,1387139475112828948),(1055,881501563540767069599198150660),(1056,139104127639708),(1057,130305752391836),(1058,1387207645035118597),(1059,73751264213560904868102290),(1061,11363464596172608692259),(1062,1603340847884378153),(1064,69520023853916902279889046),(1066,16980353196),(1068,963866537726501010),(1070,2213875031462952386601),(1072,1022435323785953426),(1074,169328750534697),(1076,120410953146521),(1078,8781690634857503539346),(1080,1121530463137636536),(1082,8080529691030267969695),(1083,73751264213560905136619668),(1084,76171182144862937689981130),(1086,968389381626019986),(1088,1116992771199557683),(1090,968378385838825619),(1092,73751411801025943231070356),(1094,75264635331572810902839459),(1096,1071984270166769859),(1098,1004420374849577106),(1100,837769594772381754),(1102,1099007515789009059),(1104,990912327766728851),(1106,1720444882952609847),(1108,195720318378052),(1110,1720477324451766366),(1112,1004404981955256466),(1114,109411956125732189210689610),(1116,11437526295343385591830),(1118,1121530463204597913),(1120,927840490963058740),(1122,837759151493054619),(1124,1058450378654703779),(1126,8080520683831013228691),(1128,1099002567986733237),(1130,11363464596172743024660),(1133,69827109437495),(1135,1148531167496462499),(1137,4685981960860928032809),(1139,572017632728244265),(1141,117269973957713831009583108),(1143,25233924137),(1144,8892402629447102578844),(1205,117661166936149),(1249,100067638714425),(1250,73751411792017094171631673),(1251,819747499278802998),(1252,8523301092793580413097),(1253,968389381894627481),(1254,8560329705973257412771),(1255,6752269527285920612488),(1256,1053944575909773375),(1257,71335220539921548212478146),(1258,14462598659850004201478),(1259,1582191371073917402547305542893572),(1260,2089281327771555914135819929124868),(1261,68312389428000567644946627),(1262,1040453574143393993),(1263,1720444884026351671),(1264,72846562340430663319314588),(1265,3383607),(1266,138550948388927),(1267,113261375971486),(1268,529900603504439915668638515355),(1269,1062978719374139562),(1270,115708633757849303062952971453800430747652),(1271,1612350796187099174),(1272,1582216129875072045039775274549252),(1273,4807512974080088863470573134889115),(1274,196819964190758),(1275,1004420926081917090),(1276,1099007517198532786),(1277,1764723158218520291320311362822164),(1278,93695551328666912121307177),(1279,1103503968926556361),(1281,3984938122718229372978),(1282,67103500542408131735937196),(1283,94569275646117),(1284,2089303614319446410256819423412228),(1285,12765570287955625025562),(1286,3088741),(1287,8744747603266966757530),(1288,139101912670389),(1289,1630363545428901930),(1290,131404995747998),(1291,1121520566123536562),(1292,1121523314097201315),(1293,1630365194897940522),(1294,1071985917487964323),(1295,1139515171880214682),(1296,102266796671027),(1297,195720318345252),(1298,1603335349118509092),(1299,3383655),(1300,131954214576300),(1301,1121496924677259414),(1302,12766142246207812681802),(1303,8523413693780588830886),(1304,4685981958111276711986),(1305,229254751617060),(1306,16644751512),(1307,3088681),(1308,195719982514212),(1309,71032767728592055201939643),(1310,13208364209366475857993),(1311,1148538315932745878),(1312,4464621033075992100905),(1313,3088743),(1314,3383679),(1315,3137913),(1316,207266465562686),(1317,136904701288617),(1318,1121500773102297254),(1319,4464364296557258113044),(1320,1030031100196445177233518551090),(1321,4058747612061388652585),(1322,210021687222334),(1323,118211594150038),(1324,8523395679382683541654),(1325,11363577188362316300313),(1326,3481897),(1327,1143997876692525141),(1328,9187383865151929393302),(1329,1720444884227965007),(1330,207266465431614),(1331,210015244378174),(1332,136902688022697),(1333,3088705),(1334,8080529691030267969683),(1335,11806425148020624793632),(1336,25703686199),(1337,75263528310740760795472018),(1338,572023679438274616),(1339,3449209),(1340,1040453574143320214),(1341,8781636581767243186374),(1342,1044962120432017571),(1343,4686017992406457630776),(1344,3416421),(1345,14698602646),(1346,572023680512278584),(1347,3416373),(1348,495455339551440964),(1349,18740564065546316900859940),(1350,1612398075388420194),(1351,113262516822174),(1352,8781695141208057897161),(1353,2924841),(1354,8781695141208057634985),(1355,1612358493171146790),(1356,196819494158374),(1357,196819964190790),(1358,1612358493171146822),(1359,23891599365),(1361,594281949503504278197575073860),(1362,1720444883556876367),(1363,23892639749),(1364,136904768397465),(1365,210015244501047),(1366,1071985919501590726),(1367,1076430138050854968),(1368,1071984270165958695),(1369,210015244632119),(1370,8120885253),(1371,1004403882242261128),(1372,8523224525002509672598),(1373,1071983720075411495),(1374,999917328669417622),(1375,118211393167510),(1376,8191322747112879743129),(1377,6789226075724801400982),(1378,70124486727690471777525896),(1380,115461271264297046370148446),(1381,70126220762173494508462216),(1382,1663173),(1383,8523251546600273944726),(1384,1387175209643450404),(1385,1441184320042999840),(1386,1720444883825385527),(1387,7343049350197241128486661276581930),(1388,11437260579666835972118),(1389,559611164336608577823624683678),(1390,195720653922372),(1391,38387453335714659312222246),(1392,195720251088973),(1393,13909124285543915864086),(1394,11437247068318063804438),(1395,990912328639266911),(1396,1603340847549096009),(1397,1612358492768493606),(1398,9187577530382810521764),(1399,1396148323836420118),(1400,231454446207012),(1401,1612358492768493638),(1402,1720444882482872351),(1403,195720318378020),(1404,8781690634857772146851),(1405,9187302805307043135638),(1406,8080624266071344644251),(1407,1720444884228071518),(1408,1657386792662171689),(1409,1062978719843696751),(1410,1035952722691031239),(1411,936859232539041861),(1412,10920981429183024775176),(1413,1603338096756564009),(1414,210015244501051),(1415,128658297348243),(1416,8117553791813754970268),(1417,999920078253867205),(1418,139648178307193),(1420,3449191),(1421,3137895),(1422,96725429042773705840017453),(1423,4685896363877215911974),(1424,13208364209366475661353),(1425,93090424309049696622772249),(1426,195728975347780),(1427,210015244501023),(1428,1603335347977494569),(1429,1603340847884443689),(1430,76775940094462099585171550),(1431,1387141674270367780),(1432,1612350796187099206),(1433,1035950524204638402),(1434,855787295844245658),(1435,42207857228854686786719679103767298250),(1436,70730351788226115544768659),(1437,3456755716564354659121853792878012350811127812),(1438,1603343596931948585),(1439,210015244632123),(1440,1040453574143393987),(1441,4685981961960171487302),(1442,1099002567986733239),(1443,1657386792527724585),(1444,64685316704144714168991890),(1445,72544220132995625156960456),(1446,1085496718316462281),(1447,11437526295343385690134),(1448,128656686538949),(1449,15705358435),(1450,70730351792736862132076698),(1451,8191322758108935610527),(1452,999917328870662303),(1453,1878054926790860850),(1454,1396148323836420134),(1455,1396149973036736550),(1456,1144036913717919918),(1457,112712626946228),(1458,7748648061243099940566988172492855),(1459,544997684500004920),(1460,1076469725167837367),(1461,1040435979809480854),(1462,11585127268431583174682),(1463,136904768422067),(1464,8523251547150365376681),(1465,1044945627757215825),(1466,119852606586963),(1467,905331286368460871),(1468,1630397080936497259),(1469,522472963416333114554352582802),(1470,1099002568590942386),(1471,500955134281426225119985460445264598589538),(1472,1148548761561784510),(1473,999917328870744259),(1474,122060489285782),(1475,8744680039376146169992),(1476,1139515171880214698),(1478,1720444883825385566),(1479,140202632265839),(1480,71939646596776409353871506),(1481,8670987650768714547362),(1482,12080865429),(1483,128650444644436),(1484,8670825501939333480623),(1485,210015244001311),(1486,8781708652557031366857),(1487,122060219670551),(1488,117661166936148),(1489,115463853326510728799469615),(1490,1067481766225600674),(1491,71939609662749818444439754),(1492,9335110951675620638893),(1493,1004406083547447455),(1494,3088747),(1495,7416419872882147139732),(1496,195720317820963),(1497,8560329699926614810820),(1498,122060489285830),(1499,1058450378587398298),(1500,8560226109437932544153),(1501,1062978720179642575),(1502,73751264213560905069519000),(1503,8781690634858913194150),(1504,1135019818724262044),(1505,8523251548799699968169),(1506,23891640325),(1507,8781695141208057569449),(1508,1071983718196175011),(1509,8818561578617231671459),(1510,7010591510958326489251),(1511,8781713157803979694253),(1512,11437260581316170539046),(1513,12756591141492972316989291118313830673069268504348975260409924),(1514,1693453527530406009),(1515,98967321780281),(1516,126458199302230),(1517,207264854720562),(1518,12212041833064035303428),(1519,15435849812),(1520,210563054059570),(1521,38387010757986372278476850),(1522,1878054926186668085),(1523,70126220951341722899071142),(1524,11437553315291949621270),(1525,11806488226453155913769),(1526,176480139853886),(1527,1657386792661942313),(1528,108208159068491229607297151),(1529,6004321182253668927820097734909960),(1530,7932955736791659724953),(1531,11806461204855593074729),(1532,16913072249),(1533,76170407160909068781322395),(1534,2089281327771039405301756061679620),(1535,999917328870596761),(1536,569483248557709473859642834972),(1537,206720266993785),(1538,572023679438274601),(1539,4787230566592684710803515138089147),(1540,14351949740946371952644),(1541,1612398076529352807),(1542,14093884491596093153335),(1543,3137851),(1544,14093884491596361588791),(1545,1148538315932745751),(1546,128657827389637),(1547,1603340845535633449),(1548,10921224623563372568612),(1549,15532464787827211018276),(1550,11363577186163293044765),(1551,1896069325031907378),(1552,1071986469458256035),(1553,128657222557782),(1554,38387859155078731002167338),(1555,11585253370320728318002),(1556,10920972421984172711972),(1557,999920078253867035),(1558,136355146301539),(1559,1333096278779002897),(1560,1040449725517078678),(1561,8523364151435908800665),(1562,1144016572148334655),(1563,139652339056723),(1564,102266125508775),(1565,14499523693536048365572),(1566,8892402627248079429833),(1567,8855473082259450224692),(1568,999919528229396633),(1569,15679984690623282462756),(1570,1071985919501590694),(1571,8892371093252916822070),(1572,9150512897751291936888),(1573,7600842277073078861864),(1574,1080990362929848404),(1575,6369265946340618698955658357071922),(1576,14130476207229041524756),(1577,138552827093065),(1578,1630365194897940554),(1579,855785096552505507),(1580,8781690634857772146863),(1581,193132549993065123368197554182),(1582,990912328639266975),(1583,1099007515788984483),(1584,1099007515789025443),(1585,128106796474565),(1586,8707921672961711890605),(1587,231454110531634),(1588,14094393464882962882654),(1589,1612349146650714147),(1590,1121530463808970936),(1591,16912425047),(1592,8781713157805590405283),(1593,8892389116999288766630),(1594,1720444883556851791),(1595,13134590733973505613865),(1596,200569863221943472370722406404),(1597,131949516423255),(1598,1878059875398467634),(1599,1720444884228071486),(1600,134705074331846),(1601,131954818097264),(1602,136352864600151),(1603,1333096279584350225),(1604,1603343596932210761),(1605,73753219672018809186042020),(1606,1720444884227678255),(1607,202317723713553),(1608,486442641329258546),(1609,1607854893543809118),(1610,572019282264440900),(1611,136901614280841),(1612,1747441190875791432),(1613,138551887585365),(1614,112162871140533),(1615,9187518980837935972488),(1616,11437233557518980341782),(1617,14462675234789779685392),(1618,127008827916394),(1619,100065961246871),(1620,594283158614169680468738654371),(1621,9187334333254019203238),(1622,229253677752355),(1623,231452701007907),(1624,1062978718233223331),(1625,14905212431228647825442),(1626,107605761626473150496022564),(1627,4169450583507002105897),(1628,3023205),(1629,1607847196761096233),(1630,120410684907682),(1631,586854307718535750471763902618),(1632,1342104577746755623),(1633,23204014903317512612516392423234927468730744291474),(1634,24764162104),(1635,4464621033075992297528),(1636,855786745484386458),(1637,29621708112329671178600470),(1638,70126184003807081819349128),(1639,1085495067035615368),(1640,107605761446326966176481300),(1641,2089303612203088261587729672962052),(1642,195720250826797),(1643,1724175665335251888982071854546948),(1644,616566079173800140566827647142),(1645,1720444882751512638),(1646,6490997544581005010934819331751992),(1647,122060556337185),(1648,136905574121529),(1649,64684320570944889677881480),(1650,10920981429183024775204),(1651,14314907612571175788578),(1652,990912328102273171),(1653,544994935116832809),(1654,7018411948854286449054533474811925),(1655,1148547112294277310),(1656,1441185969377509405),(1657,11437553313642615029798),(1658,1062978720179380399),(1659,12175256455500821782597),(1660,886427939687426135477235540066),(1661,15235383493),(1662,71335294344912241560273103),(1663,1720444883825385534),(1664,1630372891680661546),(1665,7748194932568920649095976520384518),(1666,71335294362929935181734050),(1667,1121530463137497257),(1668,1396163716932083743),(1669,38386752472029849033523238),(1670,9408897926320587399322),(1671,1144045709810909342),(1672,14647174186978827886626),(1673,631421359645211193615417008303),(1674,1720444882751307807),(1675,14093884491596361850967),(1676,117658147291287),(1677,73751264213560904868102295),(1678,94569476980901),(1679,1396185707164639270),(1680,73751153519580715926364308),(1681,93090424327065194845323289),(1682,604184259195119492702319968408),(1683,968374537346662553),(1684,11437553315291949621286),(1685,134702389198902),(1686,8781690634858308944030),(1687,1035941175671111782),(1688,1148547113099509926),(1689,8855274923878597517424),(1690,76171477256702479739740254),(1691,999917328870596767),(1692,131405465313438),(1693,70125113957525223174881433),(1694,574474002033287802400930152614),(1695,1044945627757691016),(1696,138552290951326),(1697,41376886793488085464959554867162308762),(1698,9039976582034362949807),(1699,7010591510958326538409),(1700,195720318345284),(1701,113261375897751),(1702,102265051635863),(1703,74054897792164145543757970),(1704,1053963822665654466),(1705,345766766418777594156586245780629360230559),(1706,13577312604388932247593),(1707,8781695141208057634991),(1708,4058770141606411051078),(1709,70126220762172394527023240),(1710,1103504516601798815),(1711,1657439569421647980),(1712,16712114228),(1713,9187383865151929393300),(1714,1103503969194582170),(1715,63475652987732343903125651),(1716,8670956118424228823199),(1717,810731503931269172),(1718,7674750867053080813721),(1719,117659824758836),(1720,999917328870793417),(1721,66196215737755668879589533),(1722,9039890987802718191773),(1723,73751411796522343066771614),(1724,1148544913472209071),(1726,508967238213476393),(1727,9187550532427431878822),(1728,119860459299015),(1729,1058466873409683663),(1730,626469297404112141561766363294),(1731,210563859537958),(1732,75264635106376885273411731),(1733,1076460377775333538),(1734,631421661544606689548570247354),(1735,9335124487216131555484),(1736,1040456319767822376),(1737,1067454278904684692),(1738,1144046254264148023),(1739,73753219599959565679304852),(1740,981888633220063378),(1741,103915929772194),(1742,544989436485001269),(1743,8781695141206715383966),(1744,1085494517682479270),(1745,107605761603952953134563373),(1746,4416032162577047661415277819287355162227769348),(1747,74055377407511161772409019),(1749,8117553796212875280533),(1750,207266465562683),(1751,572023680511991864),(1752,1607854893543809086),(1753,7010609527555859259555),(1754,139101912670395),(1755,25703686197),(1756,1058459173606678686),(1757,1693471119716065366),(1758,1053959968133062742),(1759,8855473100951147896918),(1760,1148544913472151727),(1761,100065759666233),(1762,1121530461124223145),(1763,552187453220513031108183744670),(1764,71032583247640519694049452),(1765,130305349746844),(1766,7933005280234777591958),(1767,8523224525002509721750),(1768,72846562344937562890952873),(1769,1148548761762881719),(1770,76170960747878315168432255),(1771,1148549312122437783),(1772,8781690628810659405990),(1773,4949363559935925738530310989193362),(1774,127008827957394),(1775,855784546662473897),(1776,72544109294885952004866184),(1777,8560226109437932535960),(1778,571995401465830571959456817302),(1779,1040432131384615062),(1780,963883581633183830),(1781,77077544364569200577241246),(1782,8523364145386782736542),(1783,1040435979809628329),(1784,1085498917339250839),(1785,1076489519061254295),(1786,8117553798961385939130),(1787,131406606360739),(1788,4169459615447818510372),(1790,9408915964910835785879),(1791,72241878051680066983215262),(1792,109961364316245),(1793,1040449724778561682),(1794,7010591510958125162646),(1795,1062978718233108643),(1796,1148540514955804839),(1797,968387181260513431),(1798,8523395679382683369625),(1799,1040449724778717363),(1800,1022418282630906004),(1801,1148547113099706558),(1802,1860040527677186067),(1803,1144036915328434302),(1804,1144050659761021054),(1805,544996034964029478),(1806,508965587268436018),(1807,117659959255191),(1808,1144019320927740062),(1809,842270998262964375),(1811,3456755715068729765043245875887660757487321092),(1812,8080516175283046555797),(1814,1139522868595876012),(1815,138554573144173),(1816,74962256307204769859534905),(1819,73751411787513494880067732),(1820,1099005316765728931),(1821,106663500767381),(1822,9372026982004190511172),(1823,9372081028507649163332),(1824,851282596168188059),(1825,1135009372893601855),(1826,74962256307203669542961260),(1828,1603420021917040708),(1830,15238145640648483528766),(1831,102265185853589),(1832,1148531167496429731),(1833,76775940211555689762717816),(1834,990912328102305951),(1835,1062978719843868847),(1836,1121524415488213170),(1837,837753101695492154),(1838,1144050659156279381),(1839,16913465558),(1840,74962256307206961366515768),(1841,138552828035193),(1842,1693471118910758998),(1843,72544183289024528348135492),(1844,990912328102273183),(1845,9002857884217955876921),(1846,206720401080441),(1847,9002857885317668872356),(1848,1135033558458294379),(1849,1116992775226597433),(1851,900828239852978331),(1852,13135225826743652696132),(1853,128656283213930),(1854,16913186937),(1855,15385719596536963022916),(1856,1116992771669819455),(1857,1693489815038001258),(1858,604185771496213750096313376946),(1859,345768760199901757683076335022785686814782),(1860,136351656124469),(1861,13208377722364716572713),(1862,1135035764393893999),(1863,7896134300739042222165),(1864,1035945570160394325),(1865,529895767542884520472601673883),(1866,1135027516781904018),(1867,67103463630905586478407842),(1868,1004423126514516126),(1869,8228234263402032414878),(1870,72543150109230114912059504),(1871,9002839870919159349396),(1872,8523364151433291284626),(1873,579423041886100376784526074018),(1874,932350138709885086),(1875,38387342839920893333323826),(1876,1144013269855313977),(1877,73751264222569753524600984),(1878,139652339662974),(1879,628946084214071732561583390922),(1880,777501304935034428973220593690),(1881,9298239979326845288575),(1882,9372081028504428642472),(1883,628946084140266739667870007454),(1885,581900130373797246123438792862),(1886,968389381894348947),(1887,67405731997299143102152851),(1889,1616862092395864126),(1890,4464382314254705270804),(1891,628929761648980646518346678292),(1892,67103500542399335240056991),(1893,900822188578897983),(1894,128657222738026),(1895,9039945032097489870998),(1896,1071985367463542883),(1897,23204148724122091254866725280728350811379121201246),(1898,9002835366218879410324),(1899,73751411796522344006320281),(1900,66499000716590270525923474),(1901,1035930177400258623),(1902,9002835366219215044756),(1903,14094456515277745717310),(1905,9372026955621683494996),(1906,968389381626175667),(1907,16913186899),(1908,121510733381804),(1909,628946084324752197003370913966),(1910,5152326321881675633144492010619050),(1911,42207857228854686786719678552132247725),(1912,197370860912699),(1913,140202431144134),(1915,9003029039697641357499),(1917,6641584541099946262622),(1918,76171181568332357807145008),(1919,8523251547150365376687),(1920,510089936098419493731738828946),(1922,8781713157804248031390),(1923,106663500800151),(1925,1058448178758901927),(1928,9372026984762097385631),(1929,68310876628332994337489059),(1930,4766925864395369621936667918368914),(1931,72544183090872744565268586),(1932,8781690634857772081323),(1933,544759813648946585956085104786),(1934,1062978719843958959),(1935,75264229494184994586116271),(1936,5030641751457588846266482919932052),(1937,572023680512278581),(1938,120960977658058),(1939,963872582959538234),(1940,1720444884228038715),(1941,616567890975906890394308411538),(1942,75264635227975175596474516),(1943,572019281995685929),(1944,8117553791813754724499),(1945,9298240003516235317375),(1946,42207857228854686786719669206484738194),(1949,126458199482470),(1951,8634062630824485150882),(1952,1035927978377003071),(1953,1144046258962169919),(1954,1144052859924242539),(1955,628946084140266739667064602770)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2438096,get4 s2438096 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2438096 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f5415985790811 0xa240a6817513a6 0x87c00e8cfd04ba 0x33a42bc87d88813) (w 0x159415984091476 0x5d410f89d30faa 0x102612e8289029a 0x301c246857906dd)) (q (w 0x189c379869086df 0x152c040808306e6 0x10241b78a3b19d2 0x5344e987d50512) (w 0x97400e81750566 0x33a440c421f843e 0xa2636086e084bb 0x5d43ea8acd04b9))) (q (q (w 0x274c10f8707029a 0x102616c8dc686df 0x31742048c1504b9 0xb646d9425d982a) (w 0xa2412e8ea3140a 0x87c00e8175029a 0x2d14100425d86de 0xacc5e0840c8403)) (q (w 0xdbc60a854b0252 0x5d60ba825d003a 0x5d212ec62f0ec1 0x74589821f0e0e) (w 0x33f478e8012803b 0x252a0bac4ed18ba 0x7f4157421f9556 0x29145558950855f)))) (q (q (q (w 0x271a159c6cb103a 0x2704159836f8662 0x102611b8e988567 0x72c203806d0d4a) (w 0x2502205c0190c1a 0x39c4791466d8a4e 0x3c8c49d46a59276 0x26f43528e7a8db3)) (q (w 0x102c3018e190aca 0x1a96204806c8817 0x1a9420385751cc5 0x102c4de82cd06f2) (w 0x744390440b829a 0xdcc2bb8013053a 0x4a42b2814d0816 0x1112205c6a70d46))) (q (q (w 0x207c5408e7b0b56 0x1b1c5a289bd17aa 0x11161f884ed07f6 0x1a940358f190495) (w 0x53422282cd06f2 0x4a41f883eb0032 0x102c2fb85f50d46 0x3a1c1598e80888b)) (q (w 0x15dc009829d03f6 0x11141b883731382 0x1a9c20585f50bee 0x152c2b2814d0d46) (w 0xfc40ba84ed18ba 0xde2159c01d07da 0x2bfc7a144098812 0x22a210fc6eb043e))))) (q (q (q (q (w 0x102e4d889b71926 0x15941fd82b31c7d 0x741f683f102ea 0x198c7a042b38af2) (w 0x20745228a850dd6 0x1c2415944458d96 0x26dc317840a8d47 0x1adc204440b9362)) (q (w 0x53403683990dc2 0x152c09482b318ba 0x102600e83ed09da 0x1a9649681b91229) (w 0x1a9e14882950be1 0x1b8435b83790496 0x17c47188aae8d8f 0x7c472e840b1d26))) (q (q (w 0x31742bb85750026 0x159471e860f0f42 0x181c363837107f6 0x13b42a584070d46) (w 0xfb40ba840900d6 0x7400c83eb07e2 0xace2bc82b3029a 0x5c4588069081d)) (q (w 0xacc27683ed0a96 0x3b4c4de4409803a 0x17d430189c10392 0x36ac2b280190812) (w 0x22c40338c5d0b36 0x5d4276854b002e 0x7415983ed07e2 0x1822204c5790e1a)))) (q (q (q (w 0x3bea351cb5317a6 0x17f46998f170caa 0x15d472e840b0d46 0x159471e85650aee) (w 0x31742a58e770e12 0x1adc362857907f6 0x31740ba859b0dc2 0x53415984090a96)) (q (w 0xfc41f684ed002e 0xfb42768545003a 0x16ac4d942b3803a 0x102e73b854a8813) (w 0x2472351c70b0565 0x2702363c8a9182e 0x22a449a46f39e66 0x20d43f186c78d8e))) (q (q (w 0x87c4e047219c5e 0x2d1435f82cd0e42 0x3c7c10f47d58aca 0x1b0c39089c118d2) (w 0xfc41fd87d50d6e 0x15dc00987010aca 0x1f5627683ed18ba 0x38bc5a98aa31d59)) (q (w 0xfec3ea86050bf6 0x1c042ba86a30aca 0xfc40ba814d0566 0x4a3eac01d07da) (w 0x1a3a3ecc5770af6 0x21420547fd897a 0x1b3479687208817 0x36ac37989c118d2)))))) (q (q (q (q (q (w 0x102c30285f90aca 0x1f641f684ed07f6 0xfb41f881750566 0x102e3ea86a3003a) (w 0x102a351cb011245 0x166a205c2b30e02 0x152c62e8e5906e2 0x102c2a242898512)) (q (w 0xfb41f882b30512 0x7600e801709da 0x17fc20742898b2e 0xfb624b840e8567) (w 0x1462205c5f9081d 0x3caa2cdc03d0072 0x33222ffcc9d059a 0x24fa390c6bd0a7e))) (q (q (w 0x257c4b3895d15aa 0x205e1d58c348fab 0xa2463185131cbd 0x7424b840d09da) (w 0xa7414f8efc9163 0x399c3f585d503a2 0x2d4c4e08e7f0562 0x4c11b86891c5e)) (q (w 0x1b46328689097e 0xfec2a68559025e 0x2b346318289029a 0x1034276849319f6) (w 0x103c45886050566 0x3752249c01d092e 0x7fc36989c1063e 0x4cc04380851d5e)))) (q (q (q (w 0x5342a685591a9a 0x5c67d8acd0512 0xacc20684ed0032 0x125c20788b10c0a) (w 0x22c43808493003a 0x1532099c01d0aae 0x5362768013025e 0xa2600e85571161)) (q (w 0xa2400e84970815 0x2bcc4d8401d8266 0x10b40a642899352 0x4c411d8237007a) (w 0xe92159c4e70a9a 0x393440e431f84d6 0x11ac009440b9806 0x124e2aa8ee888d7))) (q (q (w 0x312224bce571731 0x241bd48b1801e 0x2635b8cc90d6e 0x4c404d8cc90925) (w 0x4a4232806c938f 0x274e27685470a8a 0x1a42500c42307f1 0x6ac23786250532)) (q (w 0x3aba502ccb1048e 0x11c41fc86230976 0xb6c4664a3b89da 0xa740978010919b) (w 0x42550c2d906fe 0x26a551c3c30782 0xfe40404aaf9d7e 0x3a044df4ac78a86))))) (q (q (q (q (w 0x2c5e15886e89627 0x1b9c7a186591e81 0x187c1be4b8b8dd6 0x2e666e485490d7a) (w 0x2c0a5e9c1a31a09 0x20d41b386e9045a 0x15646a64b038f3a 0x10dc5eac5450a9a)) (q (w 0x301e2738bb50a2a 0x34145e981f51dd9 0x202458c8af297a7 0x174a624c095095a) (w 0x31ec4c845b38b66 0x318e070803898bb 0x1852649c7f9106d 0x15ec5aa4cfb88a6))) (q (q (w 0x2cfc3ea4d05810e 0x25844ef894c8fab 0x1fd467d85449a67 0x58c05089d899f7) (w 0x58e15f881115ca 0x255a4eccb3f1251 0x149c4ab4d7b967e 0x2bac4d74da992aa)) (q (w 0x14b44b44dab934e 0xf26d9ce0111f6 0x284a6e3c0ed0846 0x1ec41f08cc108b6) (w 0x328c2e586330eee 0xecc66a8ceb095a 0x2bac57986f506c6 0x248c69a8e8d1276)))) (q (q (q (w 0x23a44d589b313ca 0x209454087f50fde 0x14bc2058c03103e 0x18d4660440b96a6) (w 0xc22d86150c32 0x51c0c540038e76 0x102a22dc16b028f 0x30ec3d1440b8e12)) (q (w 0x12b40b48ca317fa 0x291440f8a850dd2 0x31ac2e985d5103a 0xcf436588250fde) (w 0x20943f78a5d0056 0x207c54085cb07fe 0x18660dc833d0d96 0x1ce45cd838f07b5))) (q (q (w 0x18ec3fd87ff0e7a 0xaf4013463384b2 0x1fec31d80571b46 0x18ca013c33d0e7a) (w 0x18643328027076a 0x1c9440e8a45150e 0x1fbc52e802b104e 0xffc6758487104a)) (q (w 0x1b2c40f8a810b96 0x4ca013c1b9067a 0x1ddc001402b8932 0xd8c4f240038f62) (w 0xcc61d87af0006 0x23a44ea40038fea 0xcc16e852f0006 0x76c0ec866315c2))))))) (q (q (q (q (q (q (w 0x12b45408a9f03aa 0x106a001ccff02d2 0x756256850507ce 0x386c5428003130d) (w 0x1fbc579881f0cc6 0x1b2c40e8a45104a 0xe5a983430e12 0x78c0ea81970f5d)) (q (w 0x1dc3a0876d0f6e 0x2b5425683b302d2 0x1fbc5228af319fe 0x386c40f8825103a) (w 0x248a0eac6630d96 0xe20580030e12 0x26aa205c4ab19ed 0x29dc47744ad8e12))) (q (q (w 0x12b2319c8350c33 0x2e7c18740038006 0x20943f781db0bae 0x26ca39cc81d13c6) (w 0x3472001c0030e12 0x2c94099473b84c2 0x11a424e413387f6 0x156e2ad8dc88f47)) (q (w 0x1ffe45f833d190d 0x284e01a80330bad 0x1ffc49d8027130d 0x2a7c52e86110d26) (w 0x1fbc509881f1502 0x97a56ac5a9104a 0x8fc098849300f2 0xe041bc88c906f6)))) (q (q (q (w 0xe9c1d583df118e 0x127212fc091011e 0x18fc2348b258aaa 0x328e11f806c973f) (w 0x244047825f07b9 0x82c0ed88c30596 0x242212fc091011a 0x34d64348d1d8a56)) (q (w 0x2542244c4890b8d 0x159473e8d350e72 0xbf239cc9870b52 0xdec11f81c90d16) (w 0x32741bc88c91b4e 0x34d61d389e5059a 0x7660ec866713e9 0x2e7c69a83430e71))) (q (q (w 0x207c540813315aa 0x183426885a90006 0x3104484473991de 0x1ce44914ad592a2) (w 0x18fc00e8b9e8e73 0x1ce639c89aa973f 0x1ce26eac2a719e1 0x9c49d47398e12)) (q (w 0x291430886eb1a6a 0x207c5408a9f103a 0x20943f785a91426 0x13445cf8693004f) (w 0x1ffa69ac9870d96 0x4a4651425f84be 0x34d23ffc37b06f2 0xc306873904be))))) (q (q (q (q (w 0x209c392882514ba 0x9c365425f8d96 0x234a013c693130e 0x9c651c8cf0a3e) (w 0x2e7c39c825f0aea 0xd0c001860d09a2 0x284437040039246 0x2ea471640278d8a)) (q (w 0x128c2e9425f8ffe 0x1ce60078c4a8c1b 0xe25687090005 0xf72256c4411769) (w 0x28025cfc08f0122 0x22c2500c5bd08e2 0x174a625c3c30782 0x271a69ac6650832))) (q (q (w 0xb641a34dfb85b6 0x91400743478b7e 0x271c118837f0b16 0xa22118c13105b6) (w 0xc4de4e198822 0x25ac5d040038e12 0x389629388229743 0x35ce1668d7300d9)) (q (w 0x38ae6b984690c51 0xb6c4e38d67001d 0x359e2348cb0938f 0x38b62cd80e30a29) (w 0x38c62de847104c9 0x38ce0df823d04e1 0x38d611c86b30c49 0x26f4001860317f1)))) (q (q (q (w 0x2f3616a8bcc8007 0x233a001c7090005 0xb6c35f4bf98a4e 0x540664e3d961e) (w 0x2a1c27a87ae9c7f 0x2bf42a444f59502 0x114c2a44afd8a8a 0x392e149837a9c8f)) (q (w 0x393635b8d750252 0x2622731c2d906f9 0x2702733c9790a4e 0x74470d40038006) (w 0xe38480029ce3 0x7240d0819d1c55 0x302470a870e9ceb 0x385668788789813))) (q (q (w 0x381c6108f151dd5 0x38b464580150b7e 0x7142738a011dca 0x322e5c18ee49843) (w 0x39fe4dc8f2912c9 0x23ca740c0030e19 0x91c0d54e878676 0x3a8e29589049d33)) (q (w 0x261a756c32b15b1 0x3ae64848eaf8a56 0x38da75fc52b1201 0x11a45088c210d16) (w 0x155c2a38f250d8a 0xd5427385751916 0xcc40ea84449843 0x229c4d3894d135e)))))) (q (q (q (q (q (w 0x29c458b444591c2 0x210a538c43f1296 0xe9c5c487a10252 0x1fe441b86e90faa) (w 0xac42298a7118aa 0x29c60e2806c9087 0x21a461088430889 0x151c792843b0406)) (q (w 0x308627385750aae 0x260a5c6c1d51719 0x7042cd4ea39d46 0x2104345812705fa) (w 0x11a450880270c8a 0x151c79286c51402 0x139c2ba8c8b0aae 0x17040d088469d83))) (q (q (w 0xd245da8b0f07ea 0x210c587c6c516fa 0x2b346108ea31d82 0x322c2ab85471e4a) (w 0x2d4a421c4e70aea 0x3c9456688431d82 0xc30386090aae 0x32c42048439d02)) (q (w 0x2df636286e11c6e 0x1b743d1c4cf0f45 0x2eba610c5571422 0x2ebe1aa80cb0312) (w 0x210400e8c210dc1 0x3cea610c5570d8a 0x289c2248c5d1816 0x172403687df099e)))) (q (q (q (w 0x3b32769c1ad038a 0x114c41987f518aa 0x11141668b110faa 0xac41018e6f05ee) (w 0x7146e58ed2888b 0x10ec370862d088a 0x10e2222c5570d8a 0x1272230c46108ca)) (q (w 0x155c22484610dba 0xac50884cf008a 0x30845a984451422 0xae1aa8045175e) (w 0x91c2bb857b1b09 0x97c6b98b990526 0xe7c03382cd0252 0x97e2ab8069004e))) (q (q (w 0x15242df861f0355 0x854064814901ae 0xe7c36282f705fa 0x32603c8069004e) (w 0x32416882cf01ad 0x39bc596856500f2 0x1a4013839f0d8a 0x18240158a348193)) (q (w 0x3a0442180030c0e 0x35e5d78c208057 0xbda10ac5571d01 0x1244645864b038a) (w 0x11162738f250aea 0x12645138e190891 0x172403687df099e 0x26a42d481ad038a))))) (q (q (q (q (w 0x2c4c15a8ea68fab 0x135c3ea8e6f05ee 0xf4c4c284451326 0x26a42d486c50dc2) (w 0x26c4317804506aa 0x202c5bf4843936e 0x20d441b87e31632 0x210c1cb8963167e)) (q (w 0x35c4d8862f042a 0x26dc32c85a91d02 0x1141aa802b1352 0x210e00186070c12) (w 0x172476081ad0191 0x2cfc41a87e30266 0x97c01389630c5a 0x18242ab8c2100d2))) (q (q (w 0x19642d48e810c0e 0x210c4d48003136e 0x8743ea40c98056 0x26c431786070c12) (w 0x1b1437083d3136e 0x1d8a12fc0031d02 0x128c0de8cf70f8a 0x185434b848104b6)) (q (w 0x171c2e4828903be 0x2c643fa880b0e4a 0x20cc41b88390fc6 0x2c4c1978cff106a) (w 0x26a432c85a9129e 0x39ba144c9b10c5e 0x1b14001860904be 0x3cc4423425f9d02)))) (q (q (q (w 0x18540d684531d3e 0x20cc3f187f50b92 0xe5c4b18b3f106a 0x19642d486c504be) (w 0x155c4d8862f1352 0xa241a482cb1d02 0x26dc42189070192 0x14bc10182dd0056)) (q (w 0x2c0a015c0030c12 0x3261d583830572 0x97e1c182b91849 0x363c31484b70d21) (w 0xa26322808b0552 0x1b2154c33b1265 0x6c6ba8e331ace 0x18b446686e113d6))) (q (q (w 0x85c5688a2312c2 0x85e49b81ad0132 0x1b411f828904e1 0x2cdc064846912c2) (w 0x210437086b30d6a 0x281424b8e9c8fab 0x33f40648d5312c2 0x1acc35a86b71476)) (q (w 0x15d462e48438dc2 0x2c0e03381291732 0x2c34533873f1305 0x25841d58383167e) (w 0x1a409d88431606 0x291409982170faa 0x29dc5408a870f36 0xcec365881f103a)))))))) (q (q (q (q (q (q (q (w 0x229c4d389370b52 0x1c5a10bc52f11c2 0x36942e583ff03be 0x255c49f85a91446) (w 0x2cfc445895d1252 0x1fbc5228845191e 0x20745408a871016 0x274365881f104a)) (q (w 0xc640408e731442 0x125c72b824d037e 0x11a4328869100da 0x1adc59b8cfd1b1e) (w 0x1b844f586b30d6a 0x338a04ec1ad1082 0x35a42ba8df718ae 0x1ad46b284b70d22))) (q (q (w 0x19c37086250c52 0x62408781490b7e 0x174c5bb8696837f 0x1f7c5408a27100e) (w 0x1f562d486591446 0x257419d83831d89 0x6fc31687d51266 0x67c05d8e29081a)) (q (w 0x6240e6810f0032 0x86c04e806900ce 0x1140d680990422 0xac10a82170c0e) (w 0x27600186091d02 0x23043e9833b04bd 0x9c4116823f0472 0x11a40368d530512)))) (q (q (q (w 0x1ad451d8d83166e 0x210400e86e10d66 0x352c4e783d6833f 0x6fe0348e4d1b4e) (w 0x31471d82431985 0x846086810f1a96 0x86e59f8ab3127d 0x3244ae42398cb2)) (q (w 0x29dc52282391266 0xc8c1a786cb103a 0x360c6a981bf0422 0x1acc35a86b71476) (w 0x1a4022801d0dc2 0x1ffa0dfc19f0312 0x338c6a582d30782 0x4cc67c4211821a))) (q (q (w 0x2e2a11cc5a90cb2 0xd3c365881d148a 0x15dc2bd82110646 0x4a45cc85650aea) (w 0x6240338069008a 0x1a5c26082388423 0x2a0440587ef0487 0x97e32c881f104a)) (q (w 0x39ca144c8311add 0xa26365828910d2 0x1824022802b04be 0x55a12fc0030c0e) (w 0x207c05d879b184e 0xe0c15c86cb04a2 0x24cc76d895d0676 0x6fc316821104be))))) (q (q (q (q (w 0x85c04e819f0312 0x3a0400186070c12 0x3ab204ec2150056 0x1594615419f8762) (w 0xae458683690d72 0x36d44b080c90756 0x4cc36e83810f46 0x29dc540879b148a)) (q (w 0xcec365881f103a 0x181c4d389370b52 0x8540158e810006 0x28247564133813a) (w 0x24fc69a84170762 0xd3c59f892912b2 0x74420882211bea 0x2a7c6478a97153a))) (q (q (w 0x202c3f78a4513c6 0x207c412881d1502 0x19642d4826904d6 0x299c39f41bf8512) (w 0x1e6c5228b3f0dd6 0x207c40e80c1150e 0xcec15c86cb04a2 0x24cc4bf8edb12ba)) (q (w 0x24fa108c8d9113e 0x278c59f8929033e 0x34c365881d148a 0x43c0838323069e) (w 0x6fc1d0818902a6 0x1e8c6da82110cb2 0xac740852f003a 0xe0410a8609008a)))) (q (q (q (w 0xc3038133013a 0x1f7412f821082a7 0x3a0429781530c5a 0x4cc04e83810056) (w 0x16646408992813b 0x2a7411c84d70822 0x3243f18b190e8a 0x22c424b89630572)) (q (w 0x1adc51d8d831aa6 0x1e8c4c286b30d6a 0x26dc303801d0dc2 0x16a401589390006) (w 0x32674085571352 0xb642a584710101 0x22c4122837d0d7a 0x55c2bb857b018a))) (q (q (w 0x3160c481291732 0x1f8c58c880b0485 0x2cfc099c835106e 0x210432280c512c6) (w 0x3a042ab80c90c5a 0x19643038609008a 0x27400189b71352 0x10446fa8992818b)) (q (w 0x2c643a28a9d09ae 0x258c15c8b3f106a 0x743d18db5130a 0x1b742ab86590b52) (w 0x78c11a8b2e8193 0x9f4003876d0efa 0x3ac41b380a7032a 0x1e6c54b8a9d07ce)))))) (q (q (q (q (q (w 0x20cc3c58b190e8a 0xeac15c8b3f106a 0x24e4455886b12c6 0x312053c6590b52) (w 0x26a44db89390192 0x3a040018607013a 0x754791409d8056 0x269c49b89af0676)) (q (w 0x31615888e1114e 0x43c083834f1c3d 0x16645aa8513172a 0x104426784cb0b46) (w 0x2a043f78a9d0472 0x24d4418881f104a 0x155c022825f0c5e 0x2745a980c51d02))) (q (q (w 0x80c303843b0056 0x33ea064c0030c12 0x1b2c542881f0aca 0x24cc4d2833b0c5e) (w 0x1b8435a80c50192 0x181c21d86090406 0x2741588b530056 0x32674085570006)) (q (w 0x2745a9825f0189 0x1824101843b0056 0x54e31680030c0e 0x18543e387bf19ed) (w 0x120425287f5098e 0x1b2c6638a85103e 0x269419d819f96ce 0x32431681531266)))) (q (q (q (w 0x2d4c06282b10a5e 0x181c21d802b013a 0x32600186090406 0x2cfc2678db512bd) (w 0x2a043f78a450472 0x20c440f8825103a 0x3a0412f862f126a 0x2d4c06282b1008a)) (q (w 0x80c21d802b013a 0xc30380c90c12 0xcec317819e8193 0x14bc0648933134a) (w 0x2745a980c50562 0x80c303843b0056 0x2baa062c0030c12 0x8843fb81d11632))) (q (q (w 0x8b404580991436 0x127423084488193 0x36d426786dd003a 0xd3c16980c906f2) (w 0x258c1d38b1310d2 0x155c0998b3f19fe 0x1824022802b1d02 0x18bc4d482b10c0e)) (q (w 0x3144db809d1362 0x4c4041409d8006 0x2bfc2298ae6818b 0x20743fa8a4518aa) (w 0x8fc46640c9903e 0x51c25685a48267 0x1e8c2ba8d530a8e 0x51e00e84e71402))))) (q (q (q (q (w 0xc3038215013a 0x67e2cc844882a7 0x44557855b006e 0x1adc6d384971dde) (w 0x1acc51d8d5319fa 0x28d20dfc6e10d6a 0x25fa0a9c09d02a6 0xcec5c641d58a56)) (q (w 0x2e344c042119206 0x284c108833f0a56 0x202c3f78a45191e 0x24b2108c825103a) (w 0xac410842179ad6 0x10ec10b88311d46 0xf8c15e8bdc8423 0x135462a87af19ee))) (q (q (w 0x120425281b30fea 0x1c7c542881f0192 0x18bc3658b67198e 0x24cc48089a5067e) (w 0x84444f885f134e 0x54c5a982b1042a 0x182410186070a5e 0x32604e802b0006)) (q (w 0x31e20eac1d51201 0xd1436542118946 0x6ec2408210842b 0x35246478697153a) (w 0x202c3f78a9f1446 0x196440f88251502 0x10ec75188310423 0x18b4420813b042e)))) (q (q (q (w 0x3a04015809d0192 0x2cea11ac0030c0e 0x106c15e8331075e 0x1ecc387873d03c6) (w 0x131c1f087c70ece 0x2a5c0d982770946 0x1a6434b8a13153a 0x14c02c8a231a92)) (q (w 0x202c3f789e3009a 0x209440e82111502 0x3a8c41885a9103e 0xac410b862d0406) (w 0x182421d80c9046a 0xc303802b013a 0x14c04e81d480a7 0x258c1c180a680a7))) (q (q (w 0x24e427385750ab6 0x54c3228a350c22 0x27474086090406 0x26a400189b70056) (w 0xa42e340c980a6 0x16920a9c5a91446 0x1fd40c588071abe 0x114c2a38c55025e)) (q (w 0x18bc2738f250aea 0x62c09485468317 0x196451a84e70aea 0x62e2ab89b11352) (w 0xae41c18c51167d 0x196419c818b12c6 0x241c4c280bf1352 0x27401589391d02))))))) (q (q (q (q (q (q (w 0xc02989b70192 0xf5c43484388057 0x28ec67e8d53092e 0x1acc35a86b71b4e) (w 0x1e8c6da86e1037e 0x10e2029c557003a 0x1acc35a8a3b19fa 0x51c6da86e1037e)) (q (w 0x2762ab801d0f46 0x2b94064c15d0309 0x265c434895315a6 0x18dc39987590a3e) (w 0x368c76380bd02a6 0x259c15c83830716 0x21cc47680f900a6 0x2a0475489891166))) (q (q (w 0x20744f1881f150e 0x24f441888270e4a 0x155c00e87a3004e 0x3b1a029c9bb135a) (w 0x27405f89670706 0x24f475480531216 0x743d18989004e 0x35c58a40538aae)) (q (w 0x181c01589bf0c12 0xd7204ece810006 0x2a044c48153057a 0x27449e8831103e) (w 0x14c31688410276 0x22cc4768e810c0e 0x26b42d48003137e 0x37d44cb40538056)))) (q (q (q (w 0x2c64598851f0822 0x12742298c550fee 0x1e8401386e1099e 0x26d432985570d8a) (w 0x342420d409d9312 0x1d9c3d9873d03c6 0x35e25184c70f8e 0x278c34c8b310542)) (q (w 0x10141ff880b0fde 0x331c412881d0366 0x20c438f8b671c36 0x262404e893d1d52) (w 0x22cc476843b003a 0x26d4329862f0b52 0x11142488a10813b 0xd5436285571e4a))) (q (q (w 0x54e72e8988828f 0x2c3c62a8bad1cd9 0x15d40a384531916 0x26fc0a984e71e4a) (w 0x26b44da86530aae 0xf8406b41479376 0x278c34c8b310542 0x6cc240880b0fde)) (q (w 0x386c6638825103a 0x3aa4418871f16ce 0x194c04e8147127a 0x80c02989b50c5e) (w 0x3a04303843b0c12 0x26ec4df88b311da 0xac4d685a90006 0xa605e80288007))))) (q (q (q (q (w 0x19744fa82770d31 0xa015c7ef1016 0x87408740538e06 0x35e0718038813b) (w 0x2761aa809d05e9 0x1ae409886211199 0x16f42388174821f 0xf1c1a38080828f)) (q (w 0x5d62c48b5882a7 0x144a0c5c52712ed 0x6fe2738545086e 0x15320eac0db19a5) (w 0x37ec03f4211891e 0x14844ca42178792 0x126c57e421d930e 0x139c6b8423580d2))) (q (q (w 0x90e6b68a348473 0x14c30382391cf9 0x8e60b986fa80a7 0x43212fce0b0a29) (w 0xbfa13bc16f02ee 0x147c4a2427d8df2 0x2d3a17fc9430513 0x35041e58951057e)) (q (w 0x194437d83a702ea 0x145420880d30ba6 0x1fbc4d584e71de6 0x39f440e89e3104a) (w 0x16a4001896500a6 0x1be456a40539356 0x261c0298e7d0a56 0x5d6237887880a7)))) (q (q (q (w 0x22d219fc46f04c9 0x109c779435d8b62 0x153424785468717 0x36321d0c0af0f5a) (w 0x35a42a243e38976 0x21434643e78926 0xe8c23a4439810e 0x26bc5f7891c888b)) (q (w 0x12761c1893688c3 0x1452242c4850911 0x56c3bd44898072 0x12b61ec83db04ea) (w 0x14c001c6ff0005 0x156e1e586fa80a7 0x252a2c4c0871d49 0xea457146078662))) (q (q (w 0x1a3625b84748c43 0x26f239fcc1f1325 0xa2001c00300a6 0x44472340298182) (w 0x1e143fc881106ba 0x14e15c86b10e86 0x2652358c6ff1379 0x1c2c001477b9936)) (q (w 0x21442de8e3a8f0b 0x22741658f2d0d7e 0xea3d1c34d0d86 0x156406747ad8336) (w 0x5dc72b83d48f67 0xb2c5e98a2b1956 0x1f5638080028fa7 0x1ae4580862d0fa5)))))) (q (q (q (q (q (w 0x3ccc41b87a31016 0x196400189231cfe 0x1f4e3c289b91382 0x38bc4d989e511c5) (w 0x25dc30289230fa6 0x26e400189c10a3a 0x261c4ca87010f0a 0x100c4bc47d38006)) (q (w 0x38ec43b48439312 0x16fc222888c908b 0x108c35f86d3108a 0x144c6458bd5084e) (w 0x1b0c3c2860b0a2a 0x301a222c4e70006 0x1f4c00184450c0a 0xac432989b4888b))) (q (q (w 0x1e142228eb48ca7 0x265c290890a888b 0x126e24d864e8f0b 0x261a10ec21d1211) (w 0x1814603877b8ef6 0x3c42222c003088a 0x168408447d3810e 0x26e432c89c090bf)) (q (w 0x11163ea8444911b 0x337a0b1c3a902c5 0x11144d547d58982 0x22d61528a8a888b) (w 0x18bc5808cb91445 0x18bc47148c1936a 0x976152825c91b3 0xa471c62f1601)))) (q (q (q (w 0x3492001c4450e0e 0x2c044864445869a 0x28063178934939f 0x1b52504c0190399) (w 0x5240664a3b86b6 0x1eb442341498156 0xb2c27784ed1692 0x211e5f288328f5b)) (q (w 0x294254fc4d7161a 0xd5c7994aaf864a 0x358449d86d5069a 0x1c2c73f883317ca) (w 0x259400187011382 0x265426b89ab0b52 0x3bc454e4003930e 0xd5e4e089b9111a))) (q (q (w 0x10444d589650e16 0xc38084e70a26 0x3c742b786288007 0x2b5662187968adf) (w 0x27ee05f832913f5 0x2b8e28a8dc70a25 0x2042572c4910c95 0x2b9e1d58b3f181e)) (q (w 0x2752001c7070005 0xa0c2ea4aeb8cb6 0x7742ea4afd8cba 0x2441ef41dd8cba) (w 0x9bc02f4b03811e 0x2ce28780b280bf 0x11b21b8c3711c81 0x15fc70b446d8112))))) (q (q (q (q (w 0x102e23d840a8a1f 0x278223dc363102d 0x16ec57c48178b7e 0x194e2e7865293c3) (w 0x322a0a9c68302a5 0x1b0c6c44af98d7a 0x2b6e16a8ada961f 0x772588c17b1d91)) (q (w 0xb740d741dd8b6a 0x16d61668cbe835f 0x32a230fc61f13e5 0x1a1c68949f3848e) (w 0x2c563618f2a8d0f 0x3a4a596ccbd1d2d 0x1ad43d64b37810a 0x20fe5e2883e8f5b))) (q (q (w 0x3c6a59dc6c31e59 0x4c44e34b499cd2 0x87e371821e938f 0x389a100ce390401) (w 0x2d3e18580db01b2 0x1a1a329c6930ca5 0x162c74d46878796 0x2d062748b4096ab)) (q (w 0x27ea3d6c4e70f59 0xd0c52049fb856e 0x80616c82009483 0x2d6631c81bb1445) (w 0x2ee25bfc0031379 0xeac4df4b8d89a2 0x26a431786ff00a6 0x14e4db855712c6)))) (q (q (q (w 0xe0c16e81af014d 0x26fa053c9b712c6 0x1c2402980a70dfe 0x264c4c284d71352) (w 0x26a42d48b7f0006 0x2a7c4e040538006 0x4441140a7932a 0x2a7e66e85c6835f)) (q (w 0x3c00980111001 0x3c00981ae96ff 0x15940538986835f 0x14e38380530af2) (w 0x14c053c70712c9 0x1c1c2d489aa80a7 0xd3c702405380a6 0x2eb615f8be29733))) (q (q (w 0x261a5dcc7071275 0x15e44e04bdd8e0e 0x18dc2634be38006 0xa945808c0f8d3e) (w 0x29a438989230f92 0x22341ab8419082e 0x21bc45789771372 0x202c28e82c7058a)) (q (w 0x2c3441a88370e8a 0x15e42b2870b17c6 0x16a45ee84d70006 0x10665dc8707132a) (w 0x29c20c87071355 0x11c4123807e8833 0x81e2de82069773 0x1b9c1d38651068d))))))))) (q (q (q (q (q (q (q (q (w 0x350c1904bdd8dd6 0x18aa5f1c2d30636 0x9140a985bd08e2 0x11c40a641538d06) (w 0x30863028a3a983f 0x2142c78c1f042d 0x343210bc12f176e 0x54e0a982db0262)) (q (w 0x2d3a2c7c3c9042d 0x2d3e15b83b1064a 0x2bea612ccbb1655 0x1c941ee4afb85a6) (w 0x30ae094837e984f 0x1cc402181b50419 0x105c2d941b58e52 0x310e16983188b67))) (q (q (w 0x31461d682a107b9 0x283a63cccc90495 0x3272507c64f0936 0x237c10b4c8188d2) (w 0x254210bc1530022 0x26ac4e0892311ce 0x43c640854c91bf 0xdf2087c1310d72)) (q (w 0x1a8c4dc42f385e6 0x239e16187168d47 0x237e4e08e8d11bd 0x2142645ca8f0639) (w 0xd4c5fa85871546 0x31061698c4101d2 0x283a561c0e91585 0x9bc1d24a0f84de)))) (q (q (q (w 0x32a614782289937 0x1a42655c26d039d 0x1894621846f0536 0x32c61238bd31962) (w 0x35020e7c26b039d 0x153265dc3c10786 0x144c28a83f3194e 0x18bc4a64cbf89ce)) (q (w 0xc9456c4cc39296 0x2806500893695b3 0x24944da86531af9 0x243266fc9ad1376) (w 0x2bca486c325065a 0xf046a34af39d86 0x445aa4cf785a6 0x34fa2c3c5870b16))) (q (q (w 0x11125aac44d07e2 0x35f4460893d035a 0x26ec49289b50ca6 0x35f44914445935a) (w 0x23064d9893b1372 0x33e62a68d510a8d 0x279c6f04cfb994e 0x34361d8830a99fb)) (q (w 0x145465f842719f5 0x161a65fc4e70a26 0x2e142c3c35119ee 0x317e16c8c5e970b) (w 0x27fc67dc0ef1a95 0xd442c38b8519ee 0x2e1607185168b0f 0x5241794d1390fa))))) (q (q (q (q (w 0xd346928b3b0e76 0xbce27382cd1882 0x2ed2313cc810c4d 0x392c1be4b3b87ea) (w 0x3c05c82f1176b 0x4c4087858b01ea 0xb3435f8c5f007a 0x180451d40f589ce)) (q (w 0xaac0f782288b17 0xd4c6458bf48557 0x1b0c179460181d2 0x2c8e1948b2285e7) (w 0x27c2620cd9b06f1 0x218e43188a311ba 0xe92194c32915bd 0x68c6828a4d00d2))) (q (q (w 0x274c76c807f1772 0x37ec1bd80e50926 0xf0c5f1837f1992 0x228e097808505a6) (w 0x23760428087183d 0x4bc6fd8bb700fd 0x2d2c2d249d391ba 0x27c60b780871caa)) (q (w 0x2ee435e89f306f9 0x26c72a85471622 0x2aca588c8dd025e 0x1c1c3bd4b4b8562) (w 0x8fc02f837c983f 0xd4c68c4c819dde 0x1af47808b7b1917 0x15342378cba96f7)))) (q (q (q (w 0x317c40c81311bf6 0x310a682c2d3040e 0x9040d18be314e6 0x31926a1c2d306fe) (w 0x11c403c849300be 0x351e2498dc898cb 0xc6a691c2b71a45 0xb4c1a88afb151e)) (q (w 0x1066029841895f7 0xc7a4fdc9fb1211 0xdfc1bc82250252 0x21404482951a72) (w 0x25dc2948908844b 0x9b42ff4d51930e 0x4c439d8b148bff 0xb3459a83790252))) (q (q (w 0x17c2488548966b 0x152a6a9cc9d06da 0xdce12083731e7e 0x71c615cc2b063d) (w 0x29b616d8a6c9abf 0xdce249847506e5 0x228a6b2c57b13a5 0xac446048a38af6)) (q (w 0x2f4c6b5c9c11ad3 0x350c0d381291936 0x228c0ff81a501c2 0xd4c38383190636) (w 0x8026a1cdc505a6 0xe942d281a70e42 0x7fc0d2819b0346 0x2f8c190812908b6)))))) (q (q (q (q (q (w 0x15dc2658dfb01e6 0x350c38388a31a82 0x35aa0d2cdc505a6 0x315c0708819040e) (w 0xb4c1a987070636 0x2dec62f808083ff 0x914103837f0262 0x806042808905a6)) (q (w 0xac41008dc51181 0x7fc3838201088a 0x69660f8dc5034a 0x307c3838c210de5) (w 0x1c1c10e41a5834a 0x29ea0d2c1a503ff 0xe96265842108d6 0xd6c66685a319c5))) (q (q (w 0x2f82210c605008a 0x24ec5a5846b856e 0x24ec61289228b47 0x18b4390c9ab1372) (w 0x32f450e8cb10ca2 0x2dee682846f0d72 0x1c1c6a085771ad6 0x6941e083c306a6)) (q (w 0x6aa5f1cc1f1b8a 0xc4c79a82471956 0x2dec35c84ef197a 0xb4c1038d0508de) (w 0x2dee1e183c11a82 0x15dc5bd8d690889 0x37145f187071a82 0x69460f83c30782)))) (q (q (q (w 0xf5c0448420888b 0x9de022835b04ee 0x2ed446682d90101 0x2dee0ed8ade919b) (w 0x248c446890d056e 0x26ac4e089511276 0x9dc1d38707121b 0x307c0d2844503fe)) (q (w 0x6945348c1e834b 0x124c2bd8dc884ef 0x111672b8eef07ae 0x1a445888c8107cd) (w 0xf5c043857b025e 0x11943238b2487cf 0x35047808201080e 0x38408085a50aee))) (q (q (w 0x133c5038d1b05f6 0x2cd464e83930aaa 0x1c1c16683190636 0x1692070cc1f069a) (w 0x66c29f8a2b0202 0x354c17b837d05f2 0x1eb465e8f35048e 0x81c23786b909de)) (q (w 0x15dc1a682cd0f46 0x248c46c89b28203 0x404100c9c11372 0x3841d38cbb0996) (w 0x69460f87071146 0x2c6c74540e184ee 0x248c4a889b31696 0x4064d589c11372))))) (q (q (q (q (w 0x3cd2103c5b10c2d 0x1bca0a3cce9028e 0x9dc0d28b35072e 0x2ee4734453f81c2) (w 0x38ac1eb849309de 0x1e8e72b8eef088a 0x343c14986271769 0x43c2bb857b1a82)) (q (w 0x16fc2de88190262 0x18aa087c2cd0f46 0x287414988190b7a 0x39a46748d0f07ae) (w 0x17fa313c55508d2 0x327432780670266 0x43e383810f0c4e 0x14fc08787070201))) (q (q (w 0x1c2c0d2827701c2 0x4060a4837c81c3 0x38636480e10831 0x43e4bb8d591355) (w 0x27ac315862d0ca2 0x104462f88191676 0x124c1598707130e 0x10dc2a68131037e)) (q (w 0x15d400184e70a26 0x3a3408741a581c2 0x38bc4c3810f9382 0x144c20881a504ef) (w 0x3842ba870709ce 0x2a1c6918908834b 0x2ed418583810f26 0x271c19282b7074e)))) (q (q (q (w 0x8c416d813101c6 0x341440c8e3b12a2 0x8c606984e718be 0xde41bf826917f5) (w 0x2432134c2d91542 0xe9c1e080f11842 0x69c7118d4b04d2 0xf416c86bf0352)) (q (w 0x108c11886891c7a 0x261c49d81a5084e 0x1c1c27385150a26 0x69607085750006) (w 0x4c458a81c30079 0x1564249854d193a 0x144c0df84370aaa 0x15d400182cd09ce))) (q (q (w 0x29a417986f28353 0xb3435f83f50352 0x144c383870b034a 0x3842ba800309ce) (w 0xc641a9889481c3 0x91469c8a6d0642 0x6961e086b71a8a 0x3840d4c6c10ef5)) (q (w 0x16846b18d188463 0xd444f4831b1b06 0xc62179c6b70d6a 0x18b45e983211916) (w 0x245ca82f30e42 0x8c436186b70d66 0x1b044d5888d1146 0x11410e42f381c2))))))) (q (q (q (q (q (q (w 0x1c843028419889e 0x21e47778a150c5a 0x360c23785550926 0x22341798cbb0996) (w 0x1b0c35a86b31356 0x38436088a30462 0x1ac2aa8dc885e7 0xc7c50288188a7f)) (q (w 0x4a43ff8c651936 0x1adc35980091bf6 0x2ed22ffc6b50a7e 0x9bc43c861f8c3e) (w 0x111414d826f8c9e 0xbcc29f85ff07ce 0x1b0435b86b50d66 0x2062179c0e10d86))) (q (q (w 0x27a459b8bcd074a 0x1b3422343e786a2 0x1b362658a7b159a 0x246fd83e71ad5) (w 0x1a2411886c30d6e 0x38436088a305e6 0x1574259844687cf 0x1bce35a85470a9a)) (q (w 0x7ac2a28f130925 0xddc36688190966 0x1acc30286f30262 0x32ec26586b70d6a) (w 0x337a1bbc0e10d82 0x32ec1d283771ad2 0x358445183e70782 0x8c407086c10d86)))) (q (q (q (w 0x168a1bbc2f30d12 0x25445a9899509ae 0xbcc1bb89c1074b 0x38436089870d86) (w 0x150c64d814685e7 0xde41bf81290a7a 0x1114687826e828f 0x69412281470c4e)) (q (w 0x1b0c35b86b50d66 0x15ec36085771a82 0x6961a88cf6828f 0x69421083a50f09) (w 0x15ec6a081471ad6 0x261c11882f30aee 0x51e07086c30d82 0x6960d28d4b15f5))) (q (q (w 0x43a0a3c70b028d 0x104436185ff1c5e 0x1b042ba86b50a26 0x9947898d6a821f) (w 0x32ec50a8317165a 0x1adc3598987021e 0xacc28a86c30d82 0x153409781bf0926)) (q (w 0x15d435a8513086e 0x43e38580e1028e 0x1acc13b8e150bfd 0x1c2c35a854d025e) (w 0x6fc21b8555021e 0x144c20886c30d82 0x51c07086b50aea 0x71c6af8378821f))))) (q (q (q (q (w 0x161c0778aa315b6 0x1adc35a86b315c6 0x220dfc6c30d82 0x237a004c12f02ee) (w 0x1a24120826903d2 0x352c6fd85ff0912 0x15d435a85150012 0x19c64d861e838f)) (q (w 0x14fc6a38eef10f2 0x18141ad8d3a83d3 0xa340f48cbf121a 0x71c1d38e211a1e) (w 0x1b0c36086b70d66 0x352c0df85130846 0x27fc35a85150012 0x51c0708575021e))) (q (q (w 0x15d400140098e16 0x3846b0800900a6 0x17b2001c7010d92 0x17b2004c4350076) (w 0x17a2029c5eb0976 0x22070c4b70966 0x262fd84351432 0x43e2f68d390bd1)) (q (w 0xc64347835310b1 0x51e0fc89e116d6 0x7dc0d188751b3d 0x19544c041bf8bd6) (w 0x7a66ff8442838f 0x8c61a3867f0021 0x9962fd81f10bd9 0x17b42f482990d1d)))) (q (q (q (w 0x4401e81e884d3 0x37ec4e98cf50026 0x9be701851283d3 0x144a13bc31f0cf1) (w 0x44244428d8866 0xb3450b42b38026 0xdde21789da85e7 0x4bc08783f30079)) (q (w 0x17b21d2c5450a8e 0x17c201dc03b007a 0x324c37443e7852e 0x18bc2d584218c2a) (w 0xa6c34744458caa 0x2a3c50a85ea8913 0x13bc01d453d821e 0x13bc7a3458789da))) (q (q (w 0x84459c45a389da 0x17fe11d837c8423 0x1856237867d1439 0xc4e2f783130da9) (w 0x26a30fc0691781 0x3592108c1310422 0x326c3ff46278786 0xb4c313853d03d2)) (q (w 0x7f4530877a8c4f 0xadc19288b48d9b 0x26e469589230dea 0x17b421a8a610de7) (w 0x1afc1c08d610d9a 0x5bc16d813301a2 0x1fc4e383a702ee 0x1b2404288dd1aca)))))) (q (q (q (q (q (w 0xbcc6a380670c4e 0xc38385870a7e 0x4c33f88788c4f 0x14f46fd803b08e2) (w 0x5dc54186268d9b 0x161c29f86cd1aca 0x3962313c7070006 0x1b3646e807f05b6)) (q (w 0x1c86436847110f1 0x1c86390867f1a81 0x4cc007805f19e9 0x351c36687210136) (w 0xc31387070a7e 0x20a428e88008137 0x13b427784e71046 0xc31385f90136))) (q (q (w 0x7a413686788137 0x7b4379413393a6 0xdf41c0826b0356 0xe9c29e83c3025e) (w 0xbcc71c8d610266 0x1c1c00186c91a8e 0x4ce04d824705b2 0x41a0f4c9d30461)) (q (w 0x12c6a889f10f66 0x5bc0bb80030012 0x8c6530821c8013 0x24ec37a82b71169) (w 0x9ae4dc89511246 0x2436a83230462 0x5dc1d38019002a 0x8c6001853d02de)))) (q (q (q (w 0x8c46a98d671939 0xf0c097837d0702 0x4cc35a84e70a7a 0x26c0f4824705b2) (w 0x3962099c0030e0e 0xe4c73a423185b2 0x178400481ab1aa6 0x54097837d13e6)) (q (w 0x7a412382d90032 0x139c2fc85fb0e0e 0xc04d81330462 0x4433f84428013) (w 0x8c427384350012 0x5400c81330bf2 0x802004c0030136 0x2704695809b8762))) (q (q (w 0x72c13883710d7e 0xa2c0fd81f10c8e 0x8dc04282f30d92 0x88c1ad80488267) (w 0x23040f4c28f044a 0x2141798371063e 0x88e00185eb0ca2 0x387c10e835b10bd)) (q (w 0xde413882d30396 0x15642c382f30446 0x17ac1478493046e 0x4cc38386470006) (w 0x153406780850a7a 0x10942ac8493029a 0x380c01e83a507e6 0x161c13482f30422))))) (q (q (q (q (w 0x33e00487070006 0x26e4e0809b12a1 0x17ec72c813385a6 0x1c1c0018009019e) (w 0x33e00480030b46 0x15342ac812f04ed 0x6430f84750a8a 0xbcc383853d06f2)) (q (w 0x4bc008824105b2 0xc72c801919f2 0x53606782d90012 0x2f2c24482190449) (w 0x7b46bf868f051e 0xe9c13541cb85b2 0x21434781bf1722 0x540e581cf0cf2))) (q (q (w 0x64134843505b2 0x11420e5c3810646 0x133c33c8b4916a2 0xe541778c970aaa) (w 0x5438381cb193a 0x2413484350daa 0xc27380cf0032 0xde20e5c14d0d6a)) (q (w 0x66c0ce85eb0912 0x68c2f5422385b2 0x214097868f06fa 0xc0e582230cf2) (w 0x72e06782d90012 0x17c424481470135 0x17ec16c80150336 0x17e421a87070012)))) (q (q (q (w 0x33c00c80030396 0x26a0a3c14d09ce 0x19e4042868f13c2 0x2438385fb028e) (w 0xc0e585f9086a 0x53427380cf0032 0x124c2a240098e16 0x11bc33e833f197a)) (q (w 0x106420740cf8c2a 0x113c10986d4828f 0x12c40a388c0829b 0x10bc1fc85e90ca2) (w 0x1554098808304de 0x33c07085450a9a 0xc0048cbd05e6 0xe9c10041478e0e))) (q (q (w 0x17ec3838dfb0397 0x741bb8f470006 0x33c38381470c8e 0x51e0018009197a) (w 0x14c0f681f90135 0x240a380cf0e0e 0x71c4c142258006 0x8942fd809a838f)) (q (w 0xc0048707019e 0x7e43698c428463 0x33c38382310396 0x240a382250bf6) (w 0x802004c70b0006 0x12dc25983130bf6 0x37ec2a683a707ae 0x21c04480830262)))))))) (q (q (q (q (q (q (w 0x16ec2dc86b90d66 0x1c1c00180090b6e 0x33c1088818819f 0x1c1c2dd85b90d72) (w 0x1c2c00180090b6e 0x7a2067c5770013 0x8720a3c2951882 0x1adc2ba86d506b6)) (q (w 0x29b401e8425028e 0xbcc0f88d7f052a 0x33c75b853d021e 0x51e00480030af6) (w 0x72e14882950bd5 0x26ec4da8c8912f1 0x29cc76741e99312 0x26c1698b451dfe))) (q (q (w 0x3adc0e58a6d028e 0x242bd853d0aea 0xea0a3c003019e 0x72e2bd87d9001e) (w 0x18ac53684710079 0x72c0a3867f048a 0x242bd810f0a7a 0xdfa0a3c003019e)) (q (w 0x4cc1bf41cb98f2 0x84624483e68267 0x8445368ac70265 0x17ec06780090d4e) (w 0x51c0018647003a 0x1b441e08c42803b 0x742f1809b168a 0x51c2fd80cf1d6e)))) (q (q (q (w 0x76004857b0006 0x2332099c57b1a81 0x18ac2a18471141e 0x51e67a867f048a) (w 0x33c004801d0266 0x30ac111401d8006 0x4433c8241028e 0x6fa099c2d90a7a)) (q (w 0x4bc0bd8bb70d1e 0x4ce16c8133010a 0x73c1bc8aa30135 0x4433c8241028e) (w 0x7416c81330bf6 0xc00480cf05e6 0x35745db809a828f 0x1b440a3812f02f6))) (q (q (w 0xb6471c81330bf6 0x2400182f3003a 0x13bc74a401d819e 0x10d45e44133803a) (w 0xdfc29e829b0bf2 0x33620a3c0110482 0xdfc5db81a30d1e 0x4cc0a3808502f6)) (q (w 0x1af427684e70a82 0x33c0048003003a 0x12f42f4401d8e0e 0x1c2c00e40cf8972) (w 0x4ce1d88950803b 0x21403f82db0395 0x111c4508036828f 0x325c30f41bf889e))))) (q (q (q (q (w 0x2ed460a847508a2 0xf46cf813119d2 0x1b5438381bf0bca 0x16dc2dd85b90d76) (w 0x1acc2cc85970aee 0x6fe0018009003a 0x1ff414a8a6d0101 0x2041488a6c8397)) (q (w 0x72e0e58d9f0bde 0x72c54784890bdd 0x15d42bb81bf086a 0x16dc2dd85b90012) (w 0x20520dfc003003a 0x32946c8801b04ba 0x26a0e5c5bb0b72 0xc00e85b70e0e))) (q (q (w 0x73e00181bf0bf6 0x187c5368cc906e5 0x3c58787070782 0x4c40078bb50262) (w 0x15942bb81cf0396 0x16dc2dc86bb0012 0x740df85dd0bf6 0x1e5456c41bf8006)) (q (w 0x6fe38581be8397 0x145c36a8105008d 0x1ae4359842b16aa 0x4bc0bd8146820b) (w 0x16e42dd85b7037e 0x260018009003a 0x2200eccb91911 0xf1c6bc41478e02)))) (q (q (q (w 0x73e1ac8870837f 0x8464b08bd11299 0x21da111c67f0c55 0x2dbc5b842259bb6) (w 0xd446bf85ed142a 0x43a118c5fb03e6 0x53211bc0e107e6 0x53602984290996)) (q (w 0x7cc1a88d3d16e1 0x5d633e81748483 0x153212ec67f178d 0x32a2135c0cf01c2) (w 0x2242137ccfd1a72 0x7c42f7427187e6 0x1e6c408896484ef 0x26e462a89b28517))) (q (q (w 0x16ec03f42ef8fea 0x4b467c43138b72 0xab40e2822a825b 0x8e621c8238855b) (w 0xc7e2dc85bb0101 0xcfe30480470895 0x365a1b8c42507f1 0x33e21b9c0271422)) (q (w 0x24e21c9c4b307e6 0x26aa1cace891386 0x17c6cb43a59536 0x22fc64388ba80bf) (w 0x103e1c9854c87cf 0x9da20cc1770df5 0x1acc6bf42778bfa 0x97221acc2103e2)))))) (q (q (q (q (q (w 0x1cca12ec5b70bf6 0xe141ec4439870a 0xe165cf86df0e66 0x2cc418584111825) (w 0x209440e87ef13c6 0x12e637c89428927 0xe4e2a683930a25 0x14a29ec40312e9)) (q (w 0x3ea029c5bb03da 0x225a29fc1ad0176 0x7844fa45418a3e 0xa8c31886988a87) (w 0x161e3dc87628aab 0x92a2d1c35505ed 0xf34696424b84c2 0x986709867b0b6e))) (q (q (w 0x150a0fec1a303f9 0x3c15945438cba 0x374c25d85128567 0x16245c045dd89ce) (w 0x2e5408443e387c6 0x2eec11a81748213 0x384c13083cd08de 0x1bfc72f41758b6e)) (q (w 0x265437f8c6e846b 0x290c59842618dfe 0x25444d589b90df2 0x162677984111366) (w 0x1bfc2bc81bf046a 0x27740c541bf8e06 0x261c27385790bc7 0x26ac24986ca8bcb)))) (q (q (q (w 0xafc1d483310bca 0x26cc4b289511372 0x8d437f8703037e 0x124e4348eb8837f) (w 0x6fe37f8235037e 0x8d627385790725 0x6fe37f81bf1379 0xe4e3d78ab10611)) (q (w 0xa940eb8c5b07b9 0x98427385e28bcb 0x178e37f89870af2 0x16262bc85dd0b11) (w 0x35042c4849307c5 0x178c73e82350472 0x6fc2bc87030dfe 0x8d674781ae837f))) (q (q (w 0x204a11cc4c70d2d 0xf8e009800f0022 0xe2e2bc838b180d 0x4f60ad813d18b5) (w 0x3a3a0dfc1bf0d61 0x352c007803d147e 0x85c2c781af0026 0xafc310415382a6)) (q (w 0x34c19889650d96 0x1bfc0a98e7d1506 0x54e0df86ff12a2 0xaca0d7c6830ab5) (w 0x6bc2738a8301de 0x6fc0a982610af2 0x153471880c482a7 0x15e450e8cbd1a8e))))) (w 0x5d2062c46f0d02 0x5d606280890af2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16711991515),(3,14942159955973048942596),(4,139654688628923),(5,7932955736791659724959),(6,1387139475112747028),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,1661890392088027209),(19,1139540462862434485),(20,25692219556204164505796614),(21,1914091971288031279),(22,1720444884026581023),(27,106663500726409),(28,106663500767378),(29,8560329705972988919954),(30,109414427410578),(32,812168459339776419804129820712),(33,145140366901257),(35,11275534473),(36,13423018121),(37,13423149193),(41,1044962121035882659),(46,15089778950057228369924),(47,73753219748578353382531220),(48,1139531664554631277),(49,614090803816416128958354473145),(50,1071985919434211494),(54,13691617436),(59,14942214005766452543494),(60,1058467972988494019),(61,11437553330685045260313),(62,1720444884228071483),(63,106663500832914),(64,106664373272722),(65,113812473921682),(69,16107577515),(74,1657386792527847503),(75,210015244574767),(76,12080996517),(77,9372081028507649884328),(78,70426865783568316243320980),(83,16711630906),(86,73752260351253334273065112),(88,819753549076562071),(89,122609707712663),(97,56497788065518830396677797586829279250),(98,1148547112294277307),(100,1297054836503805975),(102,85772108734610),(103,1044962122311393487),(104,98966516727957),(107,968380583385440407),(110,10256777031044749778962),(111,873787398823288983),(112,1044962122311262411),(117,968380583385489559),(120,819742003801809042),(121,963857191877664914),(122,2721010816037619318191317734558429406595293336),(123,963870386419851410),(125,1139513522209980564),(128,6936818042713054314645),(130,75264192600717190279798952),(132,6789212555029375033494),(135,8560329705973794521246),(141,15121510078609214046209153087049875460),(150,579423041849166354041235824787),(153,138550679953471),(158,23575750731573682906464262),(163,16711901371),(164,10403119253),(166,616567892599445575253282594985),(167,6789212551180748734600),(168,103914654646424),(169,1148554259119849593),(170,1040456323392266441),(177,427446162526816703371777089616536173412356),(186,631425591217675290137868230839),(194,1297054836638056472),(197,138551887863893),(207,1004413231111372936),(210,9187406393047214530718),(212,136905641083080),(218,4326747475466501712712138131430251301357879300),(222,10773132750418941878306),(223,140204377456859),(227,1080992561953103956),(228,94569275629730),(229,1896049531674861590),(230,98967590576290),(231,9187577554023518478489),(234,17115575191170419564760689313000325124),(236,1612358492499599401),(238,1612350795918204963),(239,1612349146650828835),(241,10846928735012546469922),(242,10847144907794660253730),(243,10847144912193109418018),(244,13135225826743653302398),(254,819750801170038951),(255,16711860376),(256,9372081028507649769534),(259,13355938164705535516714),(260,1333096279584350215),(264,767595366769121160316886384678),(266,25233924121),(269,1720477324451766382),(270,16913186968),(271,14094393464879741657182),(273,8671010170415783207082),(274,604170356437490934879188353170),(279,470968576149796767899684002923542193684484),(280,9187519004478375534750),(282,963883581633183865),(283,8560329705973593170078),(284,911225422852347127172663181384),(288,75264192600716638376313001),(289,74961296959429793220690089),(292,71335294344902343740719266),(293,1053937981793280162),(295,1342104578082299938),(296,4464382312605236477972),(299,11216124833512066236456),(300,1441211808303480877),(301,1441185969377484837),(302,1121525515335098537),(303,8191322758109472342169),(304,17114513529),(306,9187519004479382216873),(308,628946084140271246017618886854),(309,70126220951344472349335706),(311,594283460734921598935651041416),(312,1071984270166810819),(315,8781690621113876734121),(316,1720444884227596335),(318,13872879385020057501817),(321,1441184869865873447),(324,963870383936282678),(325,15385719566838605979674),(326,1040453574143393999),(339,11216124826914795126824),(340,1035926878462722105),(341,72846340749794557503545480),(342,72846340749793457857699976),(343,571996610686834115616328450210),(344,1080992568865448047),(356,1338782651207984607975840436764676),(375,15385719596536963121226),(377,1121520566123585717),(378,846777897163456660),(383,117659958976566),(392,11437553315291882373142),(393,127008828022930),(399,127008828154002),(404,314470017726169984386585640985),(410,819747501359702073),(415,5030631862445380626379100524970136),(419,1071985916682657955),(427,9372081028498857705531),(430,13355951675504417628234),(439,100066833408057),(440,69823804956933137469309123),(441,626471412470885137752549335188),(442,1541591888941272553707278082113540),(443,69823804997469932564807875),(450,4382532011717853905141649793682105619584172036),(452,117659019452456),(453,9408875425917119881402),(456,188185324230183448801647394820),(457,69292297416595456813086117321003950130),(458,136351657132089),(464,70730351788228314701947027),(465,138552223965370),(466,1612427220499677254),(479,115463853326510728799469599),(488,139650796044470),(489,131957302050973),(497,1053955574180593770),(499,1333164457022914577),(500,126034132625999394608021571),(502,14832697541),(516,16913350755),(517,1486240109874995269),(518,13691822274),(519,8634076146023964139674),(524,1148548761762652311),(525,12027664488512367419458),(526,12027736550504854519879),(527,12027736550504854511682),(528,38387453542908282603651134),(538,75264413961631778458640537),(539,126457461932231),(540,118779765956988535008526340),(542,7158066364011812626543),(543,1053942376886517823),(545,589329282504779927391449628818),(546,572019282264277054),(557,10805797016),(560,111230030895635943822016592),(565,1724932538856038453),(566,932356736383549611),(573,139650191056955),(574,12765570287405265166362),(578,195719647174733),(580,9372026984762365821119),(587,71335294344894647226482863),(589,1135039063399309484),(590,1080962874132111419),(598,3568263526443546791099684667418792828747341842),(604,206720400826452),(611,1513254010252525640),(617,1080978823360118984),(621,2089298664070889265111775794298884),(625,14647124667723489001476),(632,119861130453155),(634,126034132639500296744484900),(644,8458651263486426340319734364782633),(647,122609976328318),(670,1117002666804420677),(671,1139513522208940053),(672,117655865040903),(673,1612350795918270511),(682,1657386792662163501),(686,14832672962),(695,8707921672961711882405),(696,235235811468354868127023104006),(707,2679077),(709,1121530463808463001),(710,1040444774828761246),(717,999917327796682898),(721,73751411787513494880157849),(729,1612349146651091011),(730,71637488735172821102379162),(744,13208364209366475989071),(748,1612380483202375750),(754,29231292844900176476532450722739514831339549491206),(767,6936818042713255731354),(768,75263565298804501731590297),(771,1053942376483864633),(774,13208364209366475874383),(777,90069069184355891866329122),(780,28253823017),(783,138552223965364),(793,25703686185),(798,1720444884026613847),(800,132507057873052),(803,138554573168874),(804,71939757254703061325463722),(809,1144042955796766823),(822,900819989153095734),(828,8523323606392395554974),(835,9408879931715770310831),(836,1144046262788374758),(837,112161730027669),(838,1076488967493869762),(849,13577938677308997877868),(850,98967321477157),(851,1040455772025512107),(856,17114792056),(867,13135135721761327120452),(876,9297969730909650141278),(879,2292105426830165765949484571869188),(886,38387564232380473602957353),(887,1720444884026638391),(888,38387453497865138430525490),(890,138550546071589),(892,25233924151),(903,14351864145614343290884),(904,117570471166459236979884036),(905,14499438098204019703812),(906,1769969080590188548),(907,14647012050793696116740),(908,4685914397519326462002),(909,14794631044877875544068),(910,15089787958356128956422),(911,544994935116857380),(913,19932323896),(914,3547457),(915,227055728476210),(918,3252489),(919,3318025),(920,14315015698961427202052),(921,14499483139698522718212),(922,14610163604140780027908),(923,14794640053176776130566),(924,927837192025522216),(925,11476992165),(926,14351918195407746891782),(927,127248593063336578107744306),(928,14610172612439680614406),(929,233103042428978),(930,231453774987314),(931,1896077572711030825),(934,28317832031714857941190544562782150670487830790150),(936,3449113),(937,3219739),(943,3219749),(944,4685981960860928294960),(946,3350821),(947,3186983),(949,3252519),(951,3350823),(953,3449129),(954,71939646596776409353797790),(955,3219755),(957,16913187016),(961,3514711),(964,544968544220520489),(965,3449141),(966,242661940067096226279310377001),(967,3547445),(968,4464391319804625338390),(970,3449143),(972,1878054926387961875),(973,3416379),(975,3416411),(976,1139540462862295221),(983,229254751731762),(984,3219787),(987,3252551),(990,3481929),(991,3187019),(992,3219821),(994,3318091),(999,3416405),(1000,3449173),(1001,1144046262788341919),(1002,122060555296801),(1004,122610244935854),(1005,210015244394575),(1006,1139541013624758459),(1008,4685968450061442203684),(1009,3449189),(1010,196271349284926),(1012,544992184458739750),(1014,197370860912702),(1015,3481959),(1017,3383659),(1018,3416427),(1020,3481963),(1022,9372026984762365960366),(1029,3481969),(1030,93701049143017298549997630),(1032,1414164371814653978),(1035,8892402629444485013660),(1037,873798394140835894),(1040,210019539738734),(1041,106663500726356),(1045,69823657405494696363671704),(1046,72846340961481333518287016),(1047,3137905),(1048,25233924149),(1053,986406529988288662),(1054,1387139475112828948),(1055,107605171330660042675683368),(1056,139104127639708),(1057,139651399532613),(1058,604173378862733952191225413783),(1059,1724932538856071221),(1061,11363464596172608692259),(1062,1603340847884378153),(1064,69520023853916902279889046),(1066,16980353196),(1070,2213875031462952386601),(1071,995396682987520148),(1072,1022435323785953426),(1073,579387977797812130688010534940),(1074,169328750534697),(1080,1121530463137636536),(1083,73751264213560905136619668),(1084,76171182144862937689981130),(1086,968389381626019986),(1088,1116992771199557683),(1090,968378385838825619),(1092,73751411801025943231070356),(1094,1144052859924242535),(1096,1071984270166769859),(1100,837769594772381754),(1102,1099007515789009059),(1106,1720444882952609847),(1108,195720318378052),(1110,1720477324451766366),(1112,1117005968963780728),(1116,11437526295343385591830),(1118,1121530463204597913),(1120,9298240005715124355182),(1122,837759151493054619),(1124,1058450378654703779),(1128,1099002567986733237),(1130,11363464596172743024660),(1132,572019282264178729),(1133,69827109437495),(1137,1657386792662163497),(1139,119988322814695694584037380),(1141,117269973957713831009583108),(1143,25233924137),(1144,8892402629447102578844),(1205,117661166936149),(1250,73751411792017094171631673),(1252,8523301092793580413097),(1253,968389381894627481),(1254,8560329705973257412771),(1255,111227816989079286699622452),(1256,1053944575909773375),(1258,14462598659850004201478),(1259,1582191371073917402547305542893572),(1260,14094150240809358573620),(1262,1040453574143393993),(1263,1720444884026351671),(1264,1071983718196240547),(1265,3383607),(1266,138550948388927),(1267,113261375971486),(1270,115708633757849303062952971453800430747652),(1271,1612350796187099174),(1274,196819964190758),(1275,1004420926081917090),(1276,1099007517198532786),(1277,623967722191093323340473360437),(1278,93695551328666912121307177),(1279,1103503968926556361),(1280,1080992565509857332),(1281,3984938122718229372978),(1284,107214464712869),(1285,12765570287955625025562),(1286,3088741),(1288,139101912670389),(1289,196819494387719),(1290,131404995747998),(1293,1630365194897940522),(1294,1071985917487964323),(1295,1139515171880214682),(1296,102266796671027),(1297,195720318345252),(1298,1603335349118509092),(1299,3383655),(1300,131954214576300),(1302,12766142246207812681802),(1303,8523413693780588830886),(1304,4685981958111276711986),(1305,229254751617060),(1306,16644751512),(1307,3088681),(1308,195719982514212),(1309,1121530463204483225),(1310,13208364209366475857993),(1312,544997684701659177),(1314,3383679),(1315,3137913),(1316,207266465562686),(1317,136904701288617),(1318,1121500773102297254),(1319,4464364296557258113044),(1320,1030031100196445177233518551090),(1321,4058747612061388652585),(1322,210021687222334),(1323,118211594150038),(1324,8523395679382683541654),(1325,11363577188362316300313),(1326,3481897),(1327,1143997876692525141),(1328,9187383865151929393302),(1329,1720444884227965007),(1330,207266465431614),(1331,210015244378174),(1332,136902688022697),(1333,3088705),(1335,11806425148020624793632),(1336,918833841128644764),(1338,572023679438274616),(1339,3449209),(1340,1040453574143320214),(1342,1044962120432017571),(1343,4686017992406457630776),(1344,3416421),(1345,14698602646),(1346,572023680512278584),(1347,3416373),(1348,495455339551440964),(1349,18740564065546316900859940),(1350,1612398075388420194),(1351,113262516822174),(1352,8781695141208057897161),(1353,2924841),(1354,8781695141208057634985),(1355,1612358493171146790),(1356,196819494158374),(1357,196819964190790),(1358,1612358493171146822),(1359,484615264747301579564895019016756734181432),(1361,927846539149631651),(1362,1720444883556876367),(1363,23892639749),(1364,136904768397465),(1365,210015244501047),(1366,1071985919501590726),(1367,1030031100196445177233451425842),(1369,210015244632119),(1370,8120885253),(1371,1004403882242261128),(1372,8523224525002509672598),(1373,1071983720075411495),(1374,999917328669417622),(1375,118211393167510),(1376,8191322747112879743129),(1377,64986552030362042941857945),(1378,70124486727690471777525896),(1380,115461271264297046370148446),(1381,70126220762173494508462216),(1382,1663173),(1383,8523251546600273944726),(1384,1387175209643450404),(1385,1441184320042999840),(1386,11474127041817504694308),(1387,7343049350197241128486661276581930),(1388,1396149973036736534),(1390,195720653922372),(1391,38387453335714659312222246),(1392,195720251088973),(1393,8191322758109136871586),(1394,1080994218401947820),(1395,572017629775437850),(1396,1603340847549096009),(1397,970579147049783329211019296774),(1398,9187577530382810521764),(1399,1396148323836420118),(1400,231454446207012),(1401,572015983460925502),(1402,1720444882482872351),(1403,195720318378020),(1404,999917328266600627),(1406,886461786363329532461824016431),(1407,1720444884228071518),(1408,1657386792662171689),(1409,175925887434769),(1410,1035952722691031239),(1411,936859232539041861),(1412,10920981429183024775176),(1413,1603338096756564009),(1414,210015244501051),(1417,1144050657008746559),(1419,14094393464882962882622),(1420,3449191),(1421,3137895),(1422,96725429042773705840017453),(1423,4685896363877215911974),(1424,13208364209366475661353),(1425,93090424304546096995401753),(1427,210015244501023),(1428,1603335347977494569),(1429,1603340847884443689),(1431,1387141674270367780),(1433,1035950524204638402),(1438,1603343596931948585),(1439,210015244632123),(1440,127008492937411),(1441,4685981961960171487302),(1442,1099002567986733239),(1443,1657386792527724585),(1446,1085496718316462281),(1447,51510160957727098944520663014769295364),(1449,15705358435),(1450,1044959921610211464),(1451,8191322758108935610527),(1452,1603343596663513133),(1453,1878054926790860850),(1454,1396148323836420134),(1455,1396149973036736550),(1456,1144036913717919918),(1457,112712626946228),(1458,7748648061243099940566988172492855),(1459,544997684500004920),(1460,1076469725167837367),(1461,1040435979809480854),(1462,11585127268431583174682),(1464,8523251547150365376681),(1465,1044945627757215825),(1466,119852606586963),(1467,905331286368460871),(1468,1630397080936497259),(1469,314470019238834525277763551273),(1470,626468692387718947242868285593),(1471,927851486079336520),(1473,999917328870744259),(1474,968389381894381715),(1475,8744680039376146169992),(1476,1139515171880214698),(1477,115461787800176897257627742),(1478,8892375589155761365145),(1479,140202632265839),(1481,8670987650768714547362),(1483,128650444644436),(1484,7010587002960048496790),(1485,210015244001311),(1486,8781708652557031366857),(1487,175926021652497),(1488,14362935417),(1489,115463853326510728799469615),(1490,1067481766225600674),(1491,71939609662749818444439754),(1492,9335110951675620638893),(1493,1004406083547447455),(1494,4685914399168258334775),(1495,905323042246467737),(1496,195720317820963),(1497,8560329699926614810820),(1498,846779546229661850),(1499,1058450378587398298),(1502,73751264213560905069519000),(1503,8781690634858913194150),(1505,8523251548799699968169),(1506,23891640325),(1509,8818561578617231671459),(1511,8781713157803979694253),(1514,8191340772507713486999),(1515,98967321780281),(1516,126458199302230),(1517,207264854720562),(1518,14094370921041806483550),(1519,15435849812),(1520,210563054059570),(1522,1878054926186668085),(1523,70126220951341722899071142),(1524,11437553315291949621270),(1525,11806488226453155913769),(1526,176480139853886),(1527,1657386792661942313),(1528,108208159068491229607297151),(1529,6004321182253668927820097734909960),(1530,7932955736791659724953),(1531,11806461204855593074729),(1532,8120770577),(1534,2089281327771039405301756061679620),(1535,999917328870596761),(1536,569483248557709473859642834972),(1537,206720266993785),(1538,572023679438274601),(1540,8377598313280522735265044985069572),(1541,1612398076529352807),(1542,14093884491596093153335),(1543,911225422852347127722418962480),(1544,14093884491596361588791),(1547,1603340845535633449),(1548,10921224623563372568612),(1549,15532464787827211018276),(1550,11363577186163293044765),(1552,1121530461124108441),(1553,128657222557782),(1555,1950092727270375456),(1556,10920972421984172711972),(1558,136355146301539),(1559,1333096278779002897),(1560,1040449725517078678),(1561,8523364151435908800665),(1562,1144016572148334655),(1563,139652339056723),(1564,102266125508775),(1565,14499523693536048365572),(1566,8892402627248079429833),(1567,8855473082259450224692),(1570,1071985919501590694),(1571,8892371093252916822070),(1572,38387564223372725196677199),(1573,9150512907099087233144),(1574,1080990362929848404),(1575,6369265946340618698955658357071922),(1576,11806425144722022850592),(1577,138552827093065),(1578,1630365194897940554),(1580,8781690634857772146863),(1581,193132549993065123368197554182),(1582,131955757621360),(1583,1099007515789058211),(1584,1099007515789025443),(1585,873798943896707223),(1587,231454110531634),(1588,14094393464882962882654),(1589,1612349146650714147),(1590,1121530463808970936),(1592,8781713157805590405283),(1593,8892389116999288766630),(1594,1720444883556851791),(1595,13134590733973505613865),(1597,131949516423255),(1598,1878059875398467634),(1599,1720444884228071486),(1601,131954818097264),(1602,136352864600151),(1603,1333096279584350225),(1604,1603343596932210761),(1606,1720444884227678255),(1607,202317723713553),(1608,486442641329258546),(1610,572019282264440900),(1612,1747441190875791432),(1614,112162871140533),(1615,9187518980837935972488),(1616,11437233557518980341782),(1617,14362288145),(1619,100065961246871),(1622,229253677752355),(1623,231452701007907),(1625,14905212431228647825442),(1626,107605761626473150496022564),(1627,4169450583507002105897),(1630,120410684907682),(1632,1342104577746755623),(1633,1080992565644075062),(1634,24764162104),(1635,4464621033075992297528),(1637,29621708112329671178600470),(1638,70126184003807081819349128),(1639,1085495067035615368),(1640,107605761446326966176481300),(1641,2089303612203088261587729672962052),(1642,195720250826797),(1643,1724175665335251888982071854546948),(1645,1720444882751512638),(1646,6490997544581005010934819331751992),(1648,136905574121529),(1649,64684320570944889677881480),(1650,10920981429183024775204),(1651,14314907612571175788578),(1653,544994935116832809),(1654,7018411948854286449054533474811925),(1655,1148547112294277310),(1656,1441185969377509405),(1657,11437553313642615029798),(1658,1062978720179380399),(1659,842274297670394025),(1661,968387181864665239),(1663,1720444883825385534),(1664,1630372891680661546),(1665,7748194932568920649095976520384518),(1667,1121530463137497257),(1668,1396163716932083743),(1669,38386752472029849033523238),(1670,11437553313642615029782),(1671,1144045709810909342),(1672,14647174186978827886626),(1673,7933045816481526595737),(1674,1720444882751307807),(1675,14093884491596361850967),(1677,73751264213560904868102295),(1678,138548666638421),(1679,1396185707164639270),(1680,73751153519580715926364308),(1682,604184259195119492702319968408),(1683,968374537346662553),(1684,11437553315291949621286),(1687,1035941175671111782),(1688,1148547113099509926),(1689,115461271048122061541998702),(1690,13208440770560141221967),(1691,999917328870596767),(1692,131405465313438),(1694,574474002033287802400930152614),(1695,1044945627757691016),(1696,138552290951326),(1698,9039976582034362949807),(1700,195720318345284),(1701,113261375897751),(1702,102265051635863),(1703,74054897792164145543757970),(1704,16913072280),(1706,13577312604388932247593),(1707,8781695141208057634991),(1709,70126220762172394527023240),(1712,16712114228),(1719,117659824758836),(1723,73751411796522343066771614),(1725,1720477320760639572),(1726,508967238213476393),(1727,9187550532427431878822),(1728,119860459299015),(1731,210563859537958),(1733,1076460377775333538),(1735,9335124487216131555484),(1737,1067454278904684692),(1738,1144046254264148023),(1740,981888633220063378),(1742,544989436485001269),(1743,8781695141206715383966),(1744,1085494517682479270),(1748,109963646017594),(1749,108207716346633456886612006),(1750,207266465562683),(1751,572023680511991864),(1752,1607854893543809086),(1753,13423018105),(1754,139101912670395),(1755,25703686197),(1756,1058459173606678686),(1757,1693471119716065366),(1758,1053959968133062742),(1759,8855473100951147896918),(1760,1148544913472151727),(1761,100065759666233),(1762,1121530461124223145),(1766,7933005280234777591958),(1767,8523224525002509721750),(1768,72846562344937562890952873),(1769,1148548761762881719),(1770,6491123774564630644571886808530973),(1771,1148549312122437783),(1772,8781690628810659405990),(1774,127008827957394),(1775,855784546662473897),(1776,72544109294885952004866184),(1777,8560226109437932535960),(1778,571995401465830571959456817302),(1779,1040432131384615062),(1780,963883581633183830),(1781,77077544364569200577241246),(1782,8523364145386782736542),(1783,1040435979809628329),(1784,1085498917339250839),(1785,1076489519061254295),(1787,131406606360739),(1788,4169459615447818510372),(1790,9408915964910835785879),(1792,109961364316245),(1793,1040449724778561682),(1795,1062978718233108643),(1796,1148540514955804839),(1798,8523395679382683369625),(1799,1040449724778717363),(1800,1022418282630906004),(1801,1148547113099706558),(1805,544996034964029478),(1806,508965587268436018),(1810,873787397950611529),(1814,8191322758108666937497),(1815,138554573144173),(1818,9039976582587138564269),(1819,73751411787513494880067732),(1820,1099005316765728931),(1821,106663500767381),(1823,89620667891861),(1825,1135009372893601855),(1826,74962256307203669542961260),(1828,1603420021917040708),(1831,102265185853589),(1832,1148531167496429731),(1833,76775940211555689762717816),(1837,837753101695492154),(1838,1144050659156279381),(1840,74962256307206961366515768),(1841,846779545692692634),(1842,1693471118910758998),(1843,139651399532665),(1845,9002857884217955876921),(1846,206720401080441),(1847,9002857885317668872356),(1848,752167665607172152),(1851,900828239852978331),(1852,13135225826743652696132),(1853,128656283213930),(1854,16913186937),(1855,14094447511374073421927),(1857,1693489815038001258),(1858,604185771496213750096313376946),(1859,810731503931039768),(1860,136351656124469),(1862,1135035764393893999),(1864,1035945570160394325),(1868,71032730672951778725888163),(1872,8523364151433291284626),(1873,131951596871792),(1876,1144013269855313977),(1877,73751264222569753524600984),(1879,16912424985),(1881,9298239979326845288575),(1882,9372081028504428642472),(1884,16912679033),(1885,581900130373797246123438792862),(1886,968389381894348947),(1887,1035911485299933269),(1893,900822188578897983),(1894,128657222738026),(1896,1071985367463542883),(1898,9002835366218879410324),(1899,73751411796522344006320281),(1901,1035930177400258623),(1902,9002835366219215044756),(1903,14094456515277745717310),(1905,9372026955621683494996),(1907,16913186899),(1915,9003029039697641357499),(1917,6641584541099946262622),(1919,8523251547150365376687),(1922,8781713157804248031390),(1923,106663500800151),(1925,1058448178758901927),(1931,72544183090872744565268586),(1936,5030641751457588846266482919932052),(1939,963872582959538234),(1943,572019281995685929),(1945,9298240003516235317375),(1952,1035927978377003071),(1953,1144046258962169919),(1954,1144052859924242539)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2438096 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c0c0ba838b04c1 0x21c67783cf0dfe 0x6fc0a98089018a 0x54e1978906818b) (w 0x31638080c50d61 0x5d637c8a470ddd 0x131c0de87650f99 0x6fe32a8c54835f)) (q (w 0x172a10bc7071381 0x9860d6856f0b4e 0x7ae0e081eb044d 0x34fa01cc03901ee) (w 0x2b140088039084e 0x169201cc0190382 0x3de26784490aba 0xace26c84d71315))) (q (q (w 0x26dc4d489ef1361 0xe2e0708474865f 0x16dc1e7c5fb0481 0x1adc35983ce88eb) (w 0x1c3c1c78730879f 0x1ebc65682ed057a 0x15f45474493950e 0x2ffc18e831b0b02)) (q (w 0xdd22adc6b50d6e 0x1a645d88255040a 0xf8420d42059446 0x104c20a89d684ab) (w 0x15e60f98a2e87c3 0x23aa0a7c0e9029d 0xb642ff45898c6e 0x258454e895c8b1f)))) (q (q (q (w 0x178e0bc85128bbb 0x2aac1d881cb1069 0x17fe1598b748397 0x25da30ac3b1128d) (w 0x11ec44c46218806 0xacc4bd447b986a 0x5cc68742b38bfe 0xaca2ffc37d06f2)) (q (w 0x1d32159cc37018a 0x7b45f346278142 0x1ae427684ef0076 0x21dc05482248077) (w 0xc7c0418d9e844b 0x352a189c5bb0626 0xe1c21c46319b42 0x1ade3618c6c8873))) (q (q (w 0x30c461e80e71be1 0x1b466c585ec8d9b 0xb3c0588e030bc5 0x16b44f640b18596) (w 0xe341c78c7705d6 0x74c3f1878b0e8a 0xadc58f88351516 0xa940dc83b11556)) (q (w 0x5e428b41d3866e 0x43a2f1c0cf021e 0xf2369c51102f2 0xd5407380e30072) (w 0xa644fb4039808a 0xfbc44885ed13ba 0x10ac69f8b550032 0x26404582208533))))) (q (q (q (q (w 0x34c2b281ca8133 0x19c11f8d8e8397 0xf401b8cce87df 0x1b560088013001e) (w 0x3c36a8e2516fd 0x1b5645880110026 0x194433188f107c5 0x1bbe268844887c7)) (q (w 0xc8c199831d1035 0x3c1f18a850d7a 0x352c009801113ce 0x2b3439c806910fa) (w 0x15942878d2f081a 0x166c2fa86030dde 0x149c6f48b7f10c2 0x352c36a88230a3e))) (q (q (w 0x4c007803d006e 0x22c201bc8b10022 0x4c43e803d846a 0x9f2034c011001e) (w 0x20d41918a77063a 0x143c21e86e7150a 0x1af401e859b0aca 0x22c401b801b00d2)) (q (w 0x440078d4b13ce 0x1c1c6a0400f8026 0x180c2274011801e 0x2104370401389a2) (w 0x1d0433385d48037 0xaec15e871717fa 0x18bc4b840378d5a 0x20403f8010807b)))) (q (q (q (w 0x236448b40698106 0x2241eb407f931e 0x20e1e680108103 0x8d64a9863d1289) (w 0x9f637382870dd5 0xa1e2c985910021 0x20d201cc4230071 0x11400943cd98ce)) (q (w 0x22942838be88027 0x30f21f1ca4513c6 0x74456f443d8ce6 0x2fd2283c6510bda) (w 0xafc4a2450f8696 0x1264124459b92b2 0xfc61f8801900d6 0x2682339c5b718e5))) (q (q (w 0x27dc28d46d58ace 0x19dc33a80108ddf 0x265c28f89888ceb 0x122e24586228cef) (w 0x2a045228ac91cf1 0xc22379c81f103a 0x19544db472183ca 0x1d960bd8b568e73)) (q (w 0x1e1627784ed00d1 0x1e8e35e82cf1d41 0x241c4c2852912e9 0x1d9454747ad9b66) (w 0x423b2ce030be2 0x34cc4dd47b38cfe 0x28d421587ac8f73 0x1ad435e80ac8fff)))))) (q (q (q (q (q (w 0x2c605887a2815b 0x364c0568ebd0199 0x27da066c06704da 0x16dc6f985f103e2) (w 0x1ffc28b851302f2 0x33c08747a3946a 0x200613681c8819f 0x193a409c499170d)) (q (w 0x89417a86c50746 0xb4400a835f019a 0xbf2066c0a901da 0x1e8c32386c50dba) (w 0x2a41688015019a 0x33651a87ff0a2e 0x192c24c8495088d 0x9b440087a30bfa))) (q (q (w 0x543d687ff019a 0x16d41cb8646819b 0x204c64e42258b6e 0x11c1af880105ea) (w 0x33411280cf0bfa 0x543d6851302f2 0x145c05780a901da 0x3842066ca350ffe)) (q (w 0x17bc0238213041e 0x17d433a80cf1a7e 0x253c26c8bac844b 0xbd64c289bf133e) (w 0xfec73086f31cda 0x26f21d1c4cf1766 0xe8c50889091d5e 0x44244829506fe)))) (q (q (q (w 0x84c6ec84bd1bae 0x159468d82fd0646 0x89405780ed05a2 0x16dc35985a70152) (w 0x5e469f8047019e 0x28d43d685130a2e 0x258a109c0170ffe 0x370c1d142f585ea)) (q (w 0x284475c43a385ea 0xa541bf82f50746 0x12f46eb80110912 0x86410782f91bb2) (w 0x1acc2db80470426 0x15940678d3f0b4e 0x89405780ed05a2 0x145c0bc80170152))) (q (q (w 0x1ffc51a87ad0a26 0x84e56489c0841f 0x4210cc35f1089 0x2e4c31285f11e16) (w 0x5e42b282131be6 0x33d4231801085eb 0x327404d8df30c46 0x86435986c505ea)) (q (w 0xbd6289851702f2 0x724035840d033d 0x2a4168801505fa 0x145c0238513002e) (w 0x20745228212833f 0xabe15780108427 0x2ed41098df30c49 0x1acc36282af0d4e))))) (q (q (q (q (w 0x207452282f5033e 0xb4400a85650d96 0x2a411280cd015e 0xcd42898179002e) (w 0x28d43ff851701da 0x2a63d6820f0bfa 0x2a44de86c50431 0x5c07682d1002a)) (q (w 0x17f43ff8a350a2e 0x242a054c7ad041e 0x1b9c4c440af950a 0x207452280af0a56) (w 0x2e244de40af8d96 0x26c431786ed12c6 0x2bc4db89bf1242 0x19fc2448eff0646))) (q (q (w 0x15e462c85f50ca2 0x3c405880cf0d4e 0x15fc05480111bba 0x15940bc85750afa) (w 0x28d43ff85170a26 0x16ac3f040a98f5a 0x26dc4d881ad0c5e 0x17d4328867f1796)) (q (w 0x440878443137e 0x15942be85810afe 0x13a403486bd0d72 0x5b40a840b189d6) (w 0x157424c80f70dc2 0x9b45e540cd881a 0x43e6f980110c96 0x5dc0b88a1f0435)))) (q (q (q (w 0x167c370415181de 0x20145228150833f 0x28440cf869f021e 0x112426084cf0962) (w 0x19444de82a5019a 0x29e427480690d72 0x11c4db89bf0162 0x13ac2fa85fd1242)) (q (w 0x2b2058c6b50d7a 0x2784087c19b06be 0x1ae42fe80b10be2 0x2c627584e900d2) (w 0x34fc2f681ed008d 0x1a435c80b102a3 0x3c2058c4eb09d2 0x66e0fc85e10832))) (q (q (w 0x2412058c6b10161 0x11242608eaf198e 0x3dc37f840d1c5e 0x375c6fe816d066a) (w 0x66c69885f10ca2 0x17d4058857f14f2 0x1a40a885fd008e 0x2a435c84e909d6)) (q (w 0x66e3d687ff146a 0x291431686970f71 0x209440e856f1016 0xcd41af86cb1a36) (w 0x103423984490982 0x5c434780f7176e 0x214077816d02ee 0x1a43d68a35010e))))))) (q (q (q (q (q (q (w 0x331a07bc651008e 0x202c23081778c5e 0x1c320cfc6cb104a 0x3bfa066c449019a) (w 0x67c00884890646 0x11c06684c10962 0x3dc0788df30ca2 0x139c35e86b50be2)) (q (w 0x17d4751819b0bfa 0x13a4275806902a2 0x1ffc3d680b10d72 0x2ce05480b3146a) (w 0x17f405981f9021d 0x13a4275806902a2 0x1ffc3d680a90d72 0xcd405740b3946a))) (q (q (w 0x34e414d86510642 0x15942c080110886 0x66c0598519157e 0x1af435c81510bfa) (w 0x2c427584e900d2 0x28d43ff87ad0152 0x145c36985128153 0x10c42f18512815f)) (q (w 0x19fc14e40b18b72 0x2ce00881f71b72 0x3366f0808504dd 0x3de33383b90dd1) (w 0x2c8a087c2471cc5 0xf1c0084151856e 0x196431e419b8792 0x7de1ad8d06833f)))) (q (q (q (w 0xdf41bc817307ad 0x84e17284fa841f 0x1f8c3e88745144a 0x6b405d8d208433) (w 0x1f8c3e885cb09f6 0xec45608950844b 0x1b9c3748565074e 0x864112893a84df)) (q (w 0x8663a282b50806 0x154c2c4871106e9 0x18e431b84130432 0x171c2e583a50326) (w 0x20d43f18b190e8a 0x26ac32c85a904de 0x21bc47488af1212 0x1c0438389c1132a))) (q (q (w 0x341c26c84030406 0xb7c57e81e28327 0x8660cb8375056e 0x8165ac86390409) (w 0x172c1ba82e10431 0x81439a8cd70ed6 0x65c2d485510aa6 0x286c117824e8433)) (q (w 0x1f0c22e862f0ec2 0x29425487170ef2 0x202c5058535191e 0x20cc41b879f0fea) (w 0x1d1450986e7032e 0x136454b8659153a 0xffc20280251632 0x2241ea42258b52))))) (q (q (q (q (w 0x13a4034422f810e 0x11ac555424f89d6 0x1cec08082f884df 0x1ae4259862a8203) (w 0x164434085150a32 0x83c0b98ca70022 0x145214ec37906fa 0xabe04383d70b22)) (q (w 0xabc008817b0a29 0x1a471d80ab06f6 0xbf412786bf0b7a 0xd3414e873b048e) (w 0xbda055c6c3059a 0x1b0c16680ab0202 0xb340a48bb48157 0x1ac2398bce8203))) (q (q (w 0x72440085bd01ea 0xb3462f86bf0a2e 0x124423940f58112 0x139c14ec6250c56) (w 0x3d4157c6b909d2 0x329c08082fd05f2 0x2ed41bc83c10536 0x1b0c1668089048a)) (q (w 0x19f45df40ab8156 0x189425b862881eb 0xdf216fc6b90203 0x21c04042e1859a) (w 0x16a42d781e48103 0x196c306869685eb 0x5bc0b68320866b 0xffc357849282db)))) (q (q (q (w 0x172c41e82eb090e 0x16a45408a871656 0x335a0b7c3370372 0x3417682bd071e) (w 0x42176c83d05d6 0x1a21afc66f0ce2 0x161400842db85b6 0x641fb824886eb)) (q (w 0xdd62c183748747 0xee6065834b05f1 0x1a21e4c54f0a6d 0x93a168c2cf05a2) (w 0x1b442f443d7868e 0x25c47658c7e8807 0x1f448e440d92e6 0x202220cc91f1222))) (q (q (w 0x16ac6fc444395e2 0x1dc2b5840a888f 0x12ac119877d0f8a 0x11ae371800888c3) (w 0x111c0db81b10465 0x315422b89d50eee 0x2c0440387f51436 0xed444188bf0c5e)) (q (w 0x6de6be88d90766 0x24a40db846b1261 0x29dc4778d7d1272 0x6de3178b011012) (w 0x2ba223cd6115d9 0x17e421589dd097a 0x259c15c893c88af 0x2e605c806888d7)))))) (q (q (q (q (q (w 0x1ff2243c3ab12b5 0x21c41544919c12 0x28ba248c4910d1e 0x10cc4f0449383da) (w 0x1a0c00844b19ca2 0x36e415744b38d02 0x1c1c6a844bd849e 0x160e73f89aa8af3)) (q (w 0x37dc5db8d991191 0x139c275824f097a 0x178604082ae8b0b 0x178e15b83b11515) (w 0x53e2758353029d 0xaba275c7011381 0x232412380810bfe 0x6e42f183810402))) (q (q (w 0x1af415283b11d6a 0x15e4025814f049e 0x26e427586e3064e 0x12c0a789510e16) (w 0x1c1c49d89230af2 0x269c0c9896e89d7 0x7dc1ad899912fe 0x1ad427e84eb0b16)) (q (w 0x18362bc80f909ce 0x19641d883cd0dd1 0x1c0449d89c1056e 0xf36383860d09aa) (w 0x2b0c306c70712a1 0x191e12786bd06b6 0x191c025814f0c19 0x14620a7c579079a)))) (q (q (q (w 0x26e21e6c0e70b02 0x13ac2c5860d8e0e 0x53e2bc86b5029e 0x1a34042831f046d) (w 0x224211bc4b70d1e 0xc4c1c5431f8862 0x1a211bc23704e2 0x3872138c5b90b76)) (q (w 0xacc4a982bf1086 0xace4da89bb12ce 0x8de0628465046d 0x2032189ca4b0005) (w 0x11ec37488350f2a 0x3cc5b582170717 0x17ac32880c50012 0x17ec138806903da))) (q (q (w 0xd4411440f38006 0x28bc541804901e2 0x7b413885fb01e6 0x1224042800300d2) (w 0x7b42f5868f051e 0x17ec062806900a6 0xc13887070626 0xd441e78d0681e7)) (q (w 0x17b40f98490851f 0x17ec701831f04ca 0x1a3a18fc01904e2 0x8c454a8087010a) (w 0xc13885fb018a 0xfb473b85488463 0x21c1bb8d4f029a 0x31400487d90d1e))))) (q (q (q (q (w 0x17ec11b84ed04e2 0xe2c159414d8006 0x19440a68265084a 0x2418982710e0e) (w 0xc079831f0462 0x1954194414d818a 0x26e44a88e431276 0x288438389b31212)) (q (w 0x9c46bf81d10626 0x53444884250566 0x3cc18f82310bf6 0x3ce06280090006) (w 0x13bc00b80870259 0x2a0c14683a0825b 0x3cc27780030aea 0x732079c70b03fe))) (q (q (w 0x53664f8acb04ce 0x152a0e6c4571521 0x114c088854d0b2e 0x86c41982ef0516) (w 0x11ec38386b51ac2 0x2410b8d07018a 0x3cc1ad8003018a 0x7fc1e788bc83ff)) (q (w 0x7fe07980030bf6 0x8c627380e71075 0x19440ffc70b03fd 0x103c0b88108846f) (w 0x292c68386b304d2 0xec38581870af6 0x17ec06280870462 0xee079835b0006)))) (q (q (q (w 0x15145ea8e4f10bd 0x341c35980e104d6 0x14c65e835b0aee 0x1acc0fb40538bf6) (w 0xec029801081c3 0x314004800301e6 0x7c40708d7e8013 0x3cc00182370012)) (q (w 0x1a42bd812c8013 0x17ac2f481ed084a 0xd6c43886b30eea 0x7fc32884350bf6) (w 0x2600180f30012 0x24f201dc4cb089d 0xd440a640538762 0x93c0e640e18bf6))) (q (q (w 0x17e4215810514fa 0x380c2888b6a81e7 0xb5416b87648213 0x2ffc0bd8601142a) (w 0x422096c9cb0866 0x1aec3004109910a 0x10cc084817b025a 0x4261a98bff1396)) (q (w 0x42435e8ab9049d 0x2a42084c35301d2 0x4b62fc842b0a0e 0x53613885db1709) (w 0x2222071c0e31bb9 0x2afc55141f7873e 0xd4c074850f10a2 0x75454c41ff85a6)))))))) (q (q (q (q (q (q (q (w 0xb0c3ca8b19061e 0x336c38c88350582 0x3a42ad41d58b52 0xc740d388508463) (w 0x11f422e41a78d76 0x19f43ba42378a76 0xb6416d42658022 0x49e093806884d3)) (q (w 0x2702029c053124d 0x15fc5c741338266 0x4cc374426b911a 0xf72138c9c1111a) (w 0xa2e1528b470faa 0x145c2c985910979 0xa6c25e428d8a32 0x3c2117c22f07aa))) (q (q (w 0x5409c40f1802a 0xace00a81348273 0x4d200ac015026d 0xb5c0344017802e) (w 0x2de05b8068826b 0x1a205ac0b500d1 0x31c03441318262 0x3b60768068818f)) (q (w 0x1a2095c12b00d1 0xb5409a4069824a 0x111a09ac9c9024b 0xb2c287413785ba) (w 0xb5e1278ae28587 0xee2058c4e90161 0xb5456142db8596 0xc4e2748b8285df)))) (q (q (q (w 0x3a1218fc24f0ddd 0x16a419a4329824a 0xdde19285e2866b 0x8121c5c6e31715) (w 0xcb42f2420580b6 0x5e60bc8df28743 0xee62dc85bb1c75 0x13d21f6c76d03c9)) (q (w 0xbaa207c6ab0d5e 0x255a21ac2bd017a 0xecc37444478a3e 0xed457a44578cc2) (w 0xe340dd8cb488cb 0x39c53c44898c72 0xa6422644918b02 0x29a402385f90856))) (q (q (w 0x2ffc0f789f68533 0x1cf2275c24f1a4e 0x2aca276c4af04f6 0x103c65644ef8cb2) (w 0xec45bd440f8366 0x13d632c8337056e 0x141e4fe86ad1641 0x10ac27385750a25)) (q (w 0x14462b68a628a1f 0x38223ac13508e9 0x22f416a82cb0092 0x17ec1e7824108ea) (w 0x9062b58b2681c3 0xefa16ac6651479 0xc6229dc32b056e 0x19942e8454b9a7a))))) (q (q (q (q (w 0x5c400b454d954a 0x5c4159455b9e0e 0x1c2c717455b8ab6 0x27341274579937a) (w 0x38c067458b8d72 0x162c28b851301ce 0x38e2c58516819f 0x42266c4cd089d)) (q (w 0x17c22c9c57d0b02 0x278407683170b72 0x176e0aa8c3c8ba3 0xa162eb82850ba5) (w 0x42a2ebc5811a6d 0x11441f580c718c6 0x1140f584d1171a 0x704562800e83d7))) (q (q (w 0x42c08680c7030e 0x108c21380450072 0x2c04417863c801f 0x42e32e8aea8073) (w 0x3bda2f1cab70a29 0x3ccc10080b10b6e 0x22f475a89c10266 0x53c38087071476)) (q (w 0x144c0e585168bcb 0x24ec4a88ef70862 0x4240a7814d1382 0x3ad438085e50c16) (w 0x58c4a841cb8e02 0x2c643cd89cb152e 0x104420a84130f2a 0x160c1ab88351066)))) (q (q (q (w 0x21bc47489771356 0x53c30680a71382 0x17940e585fb1276 0x4cc56c41638e02) (w 0x145c4e580d312a2 0x1e544d58a9d0822 0x15f40d245839632 0x20d2300c5d717fe)) (q (w 0x18342b28b8b0b06 0x19441d245838e02 0x10b400882450c56 0x26cc62f80d70b7a) (w 0x1e543f7883518fe 0x34c0738ad90f2e 0x144c28a8411086e 0xec449d860d0b06))) (q (q (w 0x53c0b1860112a2 0x27042f281cb0bf6 0x299c31341638e02 0x58e38381628397) (w 0x2db41df81cb13bd 0x23a44a882bf17d2 0x1e543cd8a45115e 0xf643d487a70f4a)) (q (w 0x14642ef84bc8397 0x178c086859d030e 0x2fa40e880d301ea 0x316a216c2bf19e6) (w 0xf745338c8d1736 0x10b43ca87a9106a 0xe1c45788e90402 0x3e427e81cb12a2)))))) (q (q (q (q (q (w 0xa9449141cb88f6 0x1c1c30687010396 0x72e08485fb014e 0x72c4a8832d1245) (w 0x4242fd804b0e0e 0x72e0b18aa906b2 0x72c0a6c6b90299 0x1c1c55487011382)) (q (w 0x64c4d041cb82c6 0x13aa0c9c70709fa 0x64c4bb442d85de 0x261c001860d01f2) (w 0x1c1c1ac8aa90c16 0x72e0e5819382c6 0x93c12385e1068d 0x42179c5b705e6))) (q (q (w 0x19fc33e85df079a 0x424554870105e6 0x64c2fd81090136 0x2aa438387010396) (w 0x34044d9409b82c6 0x7640ea41099372 0x1b0c0e7416383b6 0x197c2b48a848327)) (q (w 0x73e2fe8a948397 0x67e0cf8b1b152d 0x172a0eac5fd1595 0x12d431542f387fe) (w 0x91c5518abd1bee 0x3a45fa8851034e 0x22344d541a785a6 0x10de32989ac879b)))) (q (q (q (w 0x1c1c3808f451365 0x267432a899a896b 0x7b40758a5689d7 0x17ac219858c8b07) (w 0x163635c824f0bd2 0x422cec0c70171 0x177e1bc83c30782 0x19ca2f0c0e714ad)) (q (w 0x9a435f45e38be6 0x180653789168bcb 0x182e64a82251069 0x2932306c6d51329) (w 0x3a40778bbd045e 0x80420885130a32 0x85c1b183ab06ae 0x3272117c34d0d86))) (q (q (w 0x2ac22482df0932 0x804265842711a2 0x68452683a71546 0x11c6928bbd0e76) (w 0xb5c11780a703fe 0x1b0c4d58f33069a 0xc3068af9042e 0x1fb2055c565042e)) (q (w 0x6860ec86670766 0x1ccc2a981131415 0x131c3e387c90e7a 0x1a7c31b86390946) (w 0xe941528b010342 0x23a449189a11356 0x1e7c405886f115e 0x20d441988371632))))) (q (q (q (q (w 0x2ac4dc83cd0dce 0x10ec10b8003130e 0x64c14c821c8157 0x93c2eb40ab8156) (w 0x2dac0fd80110343 0x1c9a0ffc0e90642 0x13ea100c5af058a 0x93c619422f99da)) (q (w 0x242db80e08533 0xb5e38088ec81c3 0xd36455886b13ad 0x2e21abc51f1315) (w 0x85c72e40b981da 0xd5452f43a59312 0x189e28f88ce8947 0x30c42488ebb049d))) (q (q (w 0x2a429381031196 0x234c36485b7119e 0x189c46980f50c4e 0x80c1f385b705ee) (w 0x244046820b03a2 0x36e2323cc2f035a 0x2b40d588cb0922 0x3d44fc824f17f2)) (q (w 0xbc42db862711a6 0x74410183e70c8e 0x6b4048808d0416 0x5e428b40ad985e) (w 0x5e621885f10a26 0x1af4168862711a6 0x80c1f385b7015a 0x244046820b03a2)))) (q (q (q (w 0x5e62db8178815b 0xbc635e82d11946 0xe043658a6b1605 0x6b405682f105fa) (w 0xf9c1058c2f03a2 0x2b61018091011a 0x2b2178c0ef1be5 0x2b6365882514ba)) (q (w 0x2b4472870711d1 0x1c1c47240ad8686 0x2b647480ad0c8f 0x321a325c6c111d1) (w 0x2394327c33d0e46 0x193e32788be8ca7 0x192c47288e90d8a 0x28dc61740ad815a))) (q (q (w 0xc141ee46658d96 0x143c46b84d90f5e 0x23c69388cf1186 0x232c31388d30122) (w 0x82c05481d117f2 0x20944138a5d0e4a 0x2342d586cb103e 0x1bc05688630122)) (q (w 0x1cc0288071009a 0xc161a186c9009e 0x238425a801d0d3d 0x21c435b88cb119e) (w 0x218c048809306b2 0x144038804d00de 0x2394361804f00e6 0x1a7200ec0ad060a))))))) (q (q (q (q (q (q (w 0x24404983598c5e 0x1bc4318693096a 0x1cc0288071009a 0xc1c1054627809e) (w 0x2e7c1c081371186 0x23c1a080ff1606 0x1dcc3a88091011a 0x189c40787251012)) (q (w 0x22dc056870b11c2 0xc1447280bb003a 0x1c2c31388e0803b 0xe0458187ab1016) (w 0x7417d82fd0646 0x2b418288e50d86 0x189c3a38808803b 0x1c4026806f10c6))) (q (q (w 0x22fc027807300a2 0x1c1447080ad003a 0x2a4c59e408d91d2 0x23432940bb990e) (w 0x1a6a00ec01d117e 0x238425a862f0886 0x2440498ce10be6 0x218c2d5801d035a)) (q (w 0x1c4026806f015a 0x236027807300a2 0x1c1447084b506b1 0x30bc3b9880911d2) (w 0x1bc43180910126 0x1cc0288071009a 0x740d6808d009e 0x1992046c64b015a)))) (q (q (q (w 0x239400e81ad0686 0x14ac467401d811a 0xb2c19688c2811b 0x24e00e8337117e) (w 0xea41ee86190f51 0x23940498091011e 0xb2c46188e90e0e 0x7600e82cd118e)) (q (w 0x1bc05680bb10c5 0x1cc0288071009a 0x7445f8093009e 0x74327409391c2) (w 0x24c38288e8803b 0x293200ec01d11ca 0xcdc1f340939042 0x7444618093117e))) (q (q (w 0x80c2d48a971642 0x29144048b190ee6 0x238432c8c8f100a 0x7460088e90e0a) (w 0x13c039804d00a2 0x24e16b806f00e2 0x2b647486ff11d9 0x238432c8cc5191d)) (q (w 0x74600809311ca 0x13c039804d00a2 0x76056806f00e2 0x7600e870911d1) (w 0x72026c08d116d 0x7604988e50686 0x230c45f842d1945 0xd14198833b116e))))) (q (q (q (q (w 0x13e191801d1176 0x93a028c3490859 0x346c289806f8382 0x1ce0de85ca80e3) (w 0x2e641d38bed173d 0x15fc2be88ed0022 0x93c0d08bff0aca 0x22ec1a780e905de)) (q (w 0x328c026804f003a 0x136034806c803b 0x24404783b107b9 0x23b400e88c3009e) (w 0x209c39288e90dfe 0x23a4323804f0d96 0x13e1438e0c803b 0x7b406f818714c1))) (q (q (w 0x9742db82650bd6 0x179c066408d8bf6 0x10a4046866b011f 0xd6c2fd8045084a) (w 0x24635a85e0811b 0x1b0433e80110ef6 0x2460488dec8127 0x265415b83251a15)) (q (w 0x6a2056c9a112a2 0x24c2f581ed0122 0x16dc12e85fb011a 0x17ec2c18672811b) (w 0x24612e80110d6a 0x3ac0f686cf1bc1 0x44024809114ae 0x17ec2188433039a)))) (q (q (q (w 0x23435a85b704ba 0x126360808d043a 0x34fc2cf859900f1 0x6a40568045089e) (w 0x1b046b08217043a 0x17b40e883cf0e02 0x2bc2db85fb0092 0x17ec02485e90cfa)) (q (w 0x21e2024c6b50b6e 0x177c10740799b02 0x1b2046c085010e 0x8fc095812108ce) (w 0xf942104091848e 0xbe2049c66315e6 0xd246f38d3d0772 0x2b616581f31bde))) (q (q (w 0x224a057c2c111cd 0x159c28540bb8a3e 0x22cc001889b09be 0x2a643f887830e02) (w 0x173c0198031006a 0x22ba05dc0bb1156 0xcec3f440cd8e0e 0x3344558033006a)) (q (w 0x21fc216888681d7 0xd141a1833110f6 0xd43f488ab0646 0x220c05d88970066) (w 0xd606688ab01d6 0x22aa05dc34f05dd 0x3ae44980cd0a3e 0x33e2fe842b019d)))))) (q (q (q (q (q (w 0x10ac2fe858b13b9 0x4de293888e81ff 0xd444f857f01fe 0x225c44980cd1156) (w 0x149c45541a181d6 0x37aa0d4c893019a 0x29e46e0824f01de 0x223c0e6c57f13ba)) (q (w 0x225c01a889f0352 0x297458441a981d6 0xccc019802f104a 0x229c36580cd1156) (w 0x227c2bf8155087a 0xccc0758897006a 0x68443f81a9110e 0x22ac09b80cd1156))) (q (q (w 0xc3a075c893019a 0x3ac45980310762 0xc6019881d13c6 0x17441278a550a35) (w 0x10cc453867513c2 0xf041e180111612 0x227c019802f074e 0xb0c05441a1806a)) (q (w 0x33401a889f0342 0x207452280eb1166 0xc4443882514ba 0x15942ed81368063) (w 0x229c37486eb0ca2 0x3344558b090756 0x291401a889f1126 0xcc4128a5d103a)))) (q (q (q (w 0x22cc018888b005e 0x824441402f81d6 0x1b2c4128a5d005e 0x22ac1a180cd1156) (w 0x3344558541019a 0x33c2a0402f9126 0xd444f8527111e 0x21fc44980cd1156)) (q (w 0x14ac43d402f805e 0x3344558893005e 0xc62cd83be805f 0x2db41b582530c25) (w 0x28c050877d0f5e 0xefc257874d00ee 0x22941db8be91746 0xbc3cd82bf13be))) (q (q (w 0x16ec06b4033803a 0x1b34215882d0a2e 0x28607a87b2806b 0x258a051c3d711a1) (w 0x159437840cd9102 0x4de01782c881d7 0x1cca0d0c01d0e61 0x7439a41a9803a)) (q (w 0x17600e805c8413 0x1da105c01d0e35 0x1cda03bc02f003a 0x1c72129c02f003a) (w 0x1cf212ec02f003a 0x1d02132c01d005e 0x2752164c02f003a 0x1c3a16bc02f003a))))) (q (q (q (q (w 0xbc38b42ef805e 0xc16017871285f7 0x1d32003c02f000d 0x1c52183c02f003a) (w 0xbc61d430f805e 0xd6600e8cd28667 0xe421b5c02f09c5 0x7426d4391803a)) (q (w 0xbc00e811a8753 0x7401785708237 0x7401780288773 0xf3e0178c088053) (w 0xf5e017801d0dbd 0x6d21f3c01d169d 0xbc1d041b5803a 0xbc1c243a1803a))) (q (q (w 0xbc00e813c870b 0x7401781d2827b 0xbc00e8cd683a7 0x740178036887b) (w 0x7401782ec806f 0xbc00e83e085db 0xbc00e816e87c3 0x110e00e858882df)) (q (w 0x866017801d0431 0x81221cc01d0871 0x742304205803a 0xbc2764461805e) (w 0x7408544af803a 0x740b1410b805e 0xbc00e8d0282c7 0x7600e834c89b7)))) (q (q (q (w 0x682017c02f015d 0x1ce44d840af85de 0x26fc70d89ac869b 0x52c1b688c489c7) (w 0x10b4481414b82e6 0xd2428f852b131e 0xd3625a834c82e7 0x202c52282790d31)) (q (w 0xdb632c8825103a 0x1fd42e984a906b9 0x1b9c41a88331632 0x13b62d886591892) (w 0x3262285c5bf0c51 0xf2c041454184ca 0xf2e3d882d68107 0x38e21b8c5b906e1))) (q (q (w 0x37c08342cf859e 0x1dac0f140df830e 0x361c37445718592 0x162638389a08b07) (w 0x25b22c5c65f05ad 0x180c0f545998a4e 0x19442ed859883d7 0x268c2c4899f0dd2)) (q (w 0x16244cf86331316 0xee22cdc9a30762 0x299c04b88b902ce 0x1b2c40e8a4513c6) (w 0x1c342cd899903b6 0x15942c4899f0686 0x141a2cdc9a30762 0x197c1dc45078cb2))))))))) (q (q (q (q (q (q (q (q (w 0xf740b08ab30cc2 0x20744138a450e4a 0x1c244ce82a50d96 0x16244cf83430b36) (w 0x8a20b0c9a30762 0x432133c22704ce 0x293a0b5c16b02e2 0x10a4266459b8372)) (q (w 0x1b2c50685cc8853 0xd3c631831c899b 0x16c62808a9a8b3f 0x26ea19ec33d0b35) (w 0x25322cdc9b516ce 0x1c1f645db8662 0x2f406080ae87db 0x17863bb82d6815f))) (q (q (w 0x7f22f3c4b51181 0x143c00141fd8522 0x17b638589b88a1f 0x2d0a14ec0810539) (w 0x2ffc4e585650822 0x131c02e87cc8be7 0x17ee129875a80bb 0x75e33081d715bd)) (q (w 0x9c63a2883504e1 0x1c2c04d8d61056e 0x26ac2d48d5112a2 0x1c04001858909b2) (w 0x25dc4c3851d132a 0x261c04d8c528c27 0x35443858d6112ee 0x17ee2fd81848c33)))) (q (q (q (w 0x51c3c78865014d 0x13642e589a10fce 0x189e0dc89870d56 0x34a44dc81d10bc5) (w 0x10243d489e317d6 0x21943c68c1b0f0e 0x27044c386210706 0xc9c15b89770e02)) (q (w 0x184c4a880a70372 0x31dc0d445e38c32 0x53c52882d71502 0x15ac2b4838d071e) (w 0x74c0eb83770c1a 0x4cc38589b9054a 0x189c2f181470b12 0xb7415b83270372))) (q (q (w 0x261c310886f0c32 0x53e38089c112a2 0x1c9c3ef8c890bd9 0x24204858909b2) (w 0x24ec02482b71366 0x248c1ad8a4b1a0e 0x25dc6a88613029e 0xa0a7c951130e)) (q (w 0x8c404d40e181c2 0x261c385851d132a 0x53c6a8835312ee 0x90413e82d68137) (w 0x194455684b4829f 0x124610821c84fb 0x4ac1bd421d8136 0x109403c87750c3e))))) (q (q (q (q (w 0x16dc055827d1aae 0x11d41698bdd0bf2 0x19441e684b5074e 0x18f4375895112ca) (w 0x270404d8aab161a 0x152a03cc7010b12 0x33941a982d303a2 0x74c19b85b712a2)) (q (w 0x248c2f38eb50dea 0x3b9c4dc898710de 0x24ec2fc87011382 0x9ba095c09b0326) (w 0xa3c10e89510812 0x26c0c9893b0256 0x148448487731dce 0x265403c8835130e))) (q (q (w 0x4ae38089c10c1a 0x89c1338a091a7d 0x1814534804506b6 0x28e427c816e8327) (w 0x2ac37a893b043b 0x74420881931246 0x4ac4d5819f153a 0x1f8c58c85211212)) (q (w 0x21bc03c88351066 0x26544dc809b130e 0x1c044e0860d0b12 0x3840558eb280f3) (w 0xe0c4fd40e1828e 0x1245348c211276 0x29c00189870012 0x270472189510136)))) (q (q (q (w 0x3ad2001c1470e02 0x26c07080030156 0x51c38089c1132a 0x1f1c607400380f2) (w 0x15ac1328b01054a 0x20cc2a681d90dce 0x262d487eb100e 0x31dc1ff80af02dd)) (q (w 0x2a046568a3916b2 0x21bc4d583cd0012 0x162426c843b1382 0x248c4c380030a1e) (w 0x2ac49d86f51372 0x26c079809b0e02 0x4cc09640498006 0x1c044e085f9020a))) (q (q (w 0x294a03cc9510136 0xadc03c89ab079a 0x24ec0248951064e 0x162426c89230156) (w 0x1c04001809b0a1e 0x16a41384049930e 0x9f42d380ea80f3 0x26ac215812d01fe)) (q (w 0x4cc15b832500f2 0x162426c89c112a2 0x18144c387010a1e 0xc0248a691276) (w 0x342b840798136 0x153454b84570482 0x1c9c3f588330f0e 0x27fa006c5a90f5e)))))) (q (q (q (q (q (w 0x25940d280ab8afa 0x2fc19c800d0572 0x1ad411885d71212 0xa3c6e283511356) (w 0x29a449d80790602 0x162426c80490406 0x1c044c389c10a1e 0x1c2c04d80031372)) (q (w 0x6fc4c040038e0e 0x1d143fa84d90a66 0x2cfc57388351066 0x323426d40498572) (w 0x26e1e787c680f3 0x38608f875305ad 0x3ae04f813f0239 0x10cc12785d10a35))) (q (q (w 0x1a1c14340f38962 0x4760a4810e820b 0x4ae15b83b1155d 0x3960c380e50219) (w 0x145c28a857d1609 0x2fc481410d8d72 0x31d4132412d926a 0x2ec12741478482)) (q (w 0x11542a885348327 0x69615b8ca0833f 0x2c412780ed0a2d 0x76621585f514fa) (w 0x7e00f80230419 0x8e1a181db0f21 0x57e1ec815f07bd 0x8c64c284d918f9)))) (q (q (q (w 0x27e2138c5b711a1 0x2d64057427d8596 0x10141ff8a8102de 0xfec01f8b76850f) (w 0x172c1068a9d0d3e 0x1f8c3b98b191016 0x16a432c8835106e 0x2a641428570851f)) (q (w 0x12dc69c42858b52 0xc9631486250fa6 0x25f216cc2d91d31 0x23fc216832786ae) (w 0xcec1a289471262 0x267c36586f90646 0x14ac47f43518b12 0xd5e38489a086a7))) (q (q (w 0x16244cf851f12f9 0xe3637e89a086b7 0xf3e2c48831133d 0x4f21c6c38d1339) (w 0xd9c40880fd0502 0xae4543879b05d2 0x15c0c240fd8706 0x1dfc26d82a70a4a)) (q (w 0xf64257827b0eae 0xcec5cd80fd0f4e 0x299c5868b3f0706 0x268c1b184871b6e) (w 0x3f62c4899f071a 0x59404f813f01c1 0xba41b388110502 0x1ea43d3878b0f36))))) (q (q (q (q (w 0x3f2070c3830572 0x299c07083db0f12 0x2cfc1c1833b161a 0x268c1b184871b6e) (w 0x3862c4899f071a 0x94c261865702ed 0x12b408f87550416 0x6440ad809f04ea)) (q (w 0x1e6c42d83671022 0x3841ec8b1d15a2 0x207c54382e90282 0x209c39283db0572) (w 0x16244cf833b079e 0xd6c4c5409f8706 0x3f637f89a281c3 0xd8c4d0809f090e))) (q (q (w 0xdfc1cd855a813f 0xb04184411f86f2 0x3444164413d9762 0x56e1d782d68283) (w 0x82e4f085d1063d 0x122a13ac52712f9 0x11b4026427b892a 0x8fc048801108c6)) (q (w 0xadc5d1404d848a 0x162413a899e8123 0xa061d38c7e84eb 0x267a153c4e10f5d) (w 0x20d453b85890df2 0x1594532835085d3 0x301448c431f9346 0x267c1ba89a3063e)))) (q (q (q (w 0xc7e1d385650b12 0x349c53b821511fd 0x27c5868931106a 0x267c14b83c112b6) (w 0x29d44cf435b8b12 0xd6c4a383310b12 0x16244cf89a3074e 0x2240bd85650b2a)) (q (w 0x1baa044c6f7063e 0x268c1d8856505d2 0x196477d417b8afe 0xa440f789991712) (w 0x7ee2c4899f03f6 0x47c12284eb1509 0x7ec18c83210646 0x15940bd894705a6))) (q (q (w 0x15fc4d185930112 0x47e4ce8589133e 0x267c6ef88ef1231 0x1be44a3417b8b12) (w 0x20d44988a7702f6 0x47c4ad8b0d013e 0x268c2c980890aca 0x1c242c4899f0afe)) (q (w 0x16244cf83271342 0x287c0a480fa8113 0xe5c056411f8696 0x194462284ea815b) (w 0xcc430a8a7e82f7 0x7ee2c4899f128e 0x2ffa148c3571339 0xed41dc41938326))))))) (q (q (q (q (q (q (w 0xb2416382fa85d3 0x144a18fc2010f5e 0x3fc2cc43279c1e 0x267c4be80e10112) (w 0x9d44b643578b12 0x172442a806084eb 0x2152030c1ad038a 0x1e844cd835b847e)) (q (w 0xe36148862d0c5e 0x18417b835506a5 0xe5c1a8881f1502 0x16244cf897d059a) (w 0x26642d489a10d8a 0x121c53f435186ae 0x1bfc47f89a3068a 0x16244cf80890326))) (q (q (w 0x3f21e7c0e10522 0x1be440e8a45181a 0xd444ad83cf128e 0x26642c4899f0522) (w 0xf7207ec9a106ae 0x268c24380791736 0x291415280e109fa 0x1b2c4138725103a)) (q (w 0x16244cf83430522 0x5c194407992b6 0xb8416f808d0ac2 0xe343d0899b0bbe) (w 0x2c04208862d0c5e 0x202c0708659153a 0xa4436588250fde 0xb2c2c4899f0686)))) (q (q (q (w 0x1e41cb89a30d8a 0xb7e07e89190dfe 0x7e412380f50bbd 0xb2c2db8271049e) (w 0x266c27588e28653 0x1a4c16f89990652 0x1b2c412880b01c2 0x16244cf83430522)) (q (w 0x1e41cb89a30d8a 0x268407e89190dfe 0x2324328829c85bf 0x93c2748175048e) (w 0x1bfc13889a302c2 0x16dc4d086c5072e 0x13f42c4899f12fa 0xb7c4a380fd1232))) (q (q (w 0x13ac46d427181c2 0x16244cf82910d26 0xd4637f89a0853b 0x251c138829d1346) (w 0xd4403c427185be 0x141a03cc0fd1232 0x26641a889a30c2a 0xb7c4a3807904e2)) (q (w 0x209440e87ef13c6 0x3f448c83430d96 0x1e62c4899f0522 0x5840ba860f02f5) (w 0x74410184fd0d26 0x13d44cc8a791a3e 0x278c15b830b01a6 0xa444be86cb103a))))) (q (q (q (q (w 0x24c419d89a30762 0x3842c4899f00f2 0x7ec4cc40fd8112 0xc0407e891906ae) (w 0x174a07ec9a30522 0xaec15e845707c2 0xc820b0c6590d5a 0x146455184110bb2)) (q (w 0x2ffc074824f157e 0x268c32c835305a6 0x1fbc07e894704ea 0x25f419d86cb104a) (w 0x1e4498809f12b6 0x267c04480e10522 0x3a41a940798b12 0x25f4070808914f2))) (q (q (w 0x3f44a38589133e 0x1e44cc408984ea 0x35a03cc3510112 0x94c3eb40898626) (w 0x35e15e82fa813f 0x2af2070c0d315dd 0xb0c04180e90b22 0xcc000830681fb)) (q (w 0x31a000ca67057e 0x7e443b824f14b2 0xb6c53882f68067 0x5d616586c51422) (w 0x93c5b58de513c1 0x2b5a0bdc0e917fe 0x160f18195000a 0x6561ac82bd054d)))) (q (q (q (w 0x110a0fdc5bf18e1 0x33ac19e82e7028a 0x12dc2ef41458372 0x125c3148625041e) (w 0x85e10b89be841f 0x27e2053c0a712c5 0x16fc16c427185a6 0xa4606c830e84eb)) (q (w 0x92a119c5e10465 0x7d42c9419d833a 0x299c12085fa83eb 0x1ea441a8cf107ba) (w 0x19c06581f68497 0x316062807883ef 0x332a01ec03d12e5 0x974401429d857e))) (q (q (w 0xb661ba8e12854f 0x136312804d0c45 0xc6c19083231ce1 0xb7e0018651137a) (w 0x26f2173c4cf0895 0x1b2c19743138006 0xcf60018b1914ee 0x26e44c3862116cd)) (q (w 0xd4600189bd1366 0xd4e0018c851325 0xc6e18153129d 0xd5e001860882a7) (w 0x26a21bac0030c1d 0xc483438d8006 0xf7e0018938879f 0x264a1f0c0031309)))))) (q (q (q (q (q (w 0xc4ba442d8006 0x115600189b68897 0x26c2236c003129d 0xc43544758006) (w 0x122e0018920890f 0x18a1b0c00306c1 0xc72940638006 0x12b60018e82892f)) (q (w 0x3a22257c0031469 0xc58944b18006 0x12de001873e896b 0x90a261c0031895) (w 0xc72242438006 0xcfe001833e89c3 0xcba275c0030a79 0xc3d6432f8006))) (q (q (w 0x2a600180a889eb 0x30b2007c003001d 0xc00e44f98006 0x33600180cc803b) (w 0x138a283c0031e41 0xc1ca44e38006 0xe0018230872b 0x8c6074834f0639)) (q (w 0x1aec09283f30c55 0x2e6411882930536 0x2ffc4e5859303de 0x7be07480bb049e) (w 0x7541338a2916e1 0x18c20eac1f3026a 0x17f46e781d50556 0x152403c4267826a)))) (q (q (q (w 0x1142fe81d48527 0x7cc022826683ab 0x32ca072c04501ca 0x93c4e54267800e) (w 0x3aa410b40bb8176 0xc7673d84748557 0x11d21f9cda9014d 0x39f4189450f8c0e)) (q (w 0xaa6154838c8a37 0x121a28ecea308a9 0x16ec2494533956a 0xbfe17f846c8927) (w 0x311a29ec5db08a9 0x16dc11141d983b2 0xfc624683f08447 0x177a07ac5b701e9))) (q (q (w 0x16dc050448d85a6 0x10a62fa84288143 0x10b20bac34b02e9 0x9421e45499cca) (w 0xe8e35c83a2887b 0x5e20f5c34b03d5 0x4942cf417989d2 0x8601080ae824b)) (q (w 0xf82057c4d9033d 0x1b141b9419f8972 0x122619d848886e7 0x6da01ac0cf0069) (w 0x9417641b78caa 0x75e1de81d685db 0x3a048c32b0121 0x7c0da400f86aa))))) (q (q (q (q (w 0x15602a8204803f 0x16e400c84310805 0x8162738078836b 0x1e2195c78500f1) (w 0x11c403c440388d2 0x11be237807888d3 0x1e2238c55700f1 0x15d403c44b98ab2)) (q (w 0x13a62bb807889cf 0x1e22abc57b00f1 0x4a403c412f825e 0x48e09180788253) (w 0x1e2093c12700f1 0x151c03c41318262 0x1e62a280788a8f 0x11da239c52f08e5))) (q (q (w 0x14bc27844778a5e 0x5e297801689e3 0xaca09cc52f0271 0x14bc00a42b38a5e) (w 0x14be2978562802b 0xdca026c1fb0099 0x30cc01a437380d6 0x15602b8054806b)) (q (w 0x1232012c025050d 0x133c26580991b6a 0x64a143c0450892 0x12e42d2448d8b26) (w 0xa5c16145458312 0x2ac03842979a4e 0x1c62c98011084e 0x2ae34c84830d3d)))) (q (q (q (w 0xdbc236832d0915 0x23cc0c98394865b 0xf7c10a86cb1806 0xdbe37f893a842b) (w 0x1eec18281dd04b9 0x2aea0eec41b0f6a 0x34c073830d1bae 0x120e5cb8982861b)) (q (w 0x156623a862f08a9 0x20c342810501e5 0x282c162811a8107 0x14d2079c79f0f5e) (w 0x3ce3cf80f308b2 0xf7c236839511a9 0x3a45b08032820b 0xd2c16182971a4e))) (q (q (w 0x17d401a40338596 0x46e1b08318806b 0xbe417e83490e75 0xe5c5c48a1f0292) (w 0x67404643198d8a 0x2ed40ce4349810a 0x22428a419d85c2 0x36d43704089849e)) (q (w 0x8ce13f823288b3 0x15622adc32b00f1 0x151a2acc5790e12 0x11c43d045638aca) (w 0x15de27385148aeb 0x113e22784bb1999 0x16e4218824f07f1 0x2ffc27a43f98032)))))))) (q (q (q (q (q (q (q (w 0x1ac033852e8863 0x29c088837c80cf 0x121c3cf80f31416 0x1e9c1ec40f389b2) (w 0x12ee2c085a486fb 0xc6a297c1310a8d 0x7d4127431b99f6 0x7d628b83210a32)) (q (w 0x156a18dceff0635 0xbec3e5451788e2 0x15e636c83128ab7 0x188a2bdc2ef0885) (w 0x1254269458988de 0x9e40d98460892b 0x172466a8617037e 0x1fe434c8aff13be))) (q (q (w 0x324440388330fbe 0xadc3d787270e86 0x36c06c801c84f3 0x446dc822288c3) (w 0x144c0f6824e8447 0x16462be843301ea 0x1b212fc59304bd 0x16222cac6230806)) (q (w 0x162a2c4c5b70cfa 0x2c4716458b8cc2 0x97a2ccc593049e 0x167e0fd8cf5049e) (w 0xef433381e10b05 0x11a42de862283c3 0xef440b8130877b 0x100c31445838252)))) (q (q (q (w 0x11de24784768b73 0x56a237c46f00f1 0x60c1eb415b875a 0x16a432d8a3c8307) (w 0x16ee003876c891f 0x22a2e8c3431249 0x88611382210c06 0x2e22113c34511f1)) (q (w 0x201c1d387f516f2 0x26441d88c7e8bb3 0x87a2edc98f128a 0x2e9404645df8ace) (w 0x642da8017010a 0x274468b8960802f 0x2162b38cdb161a 0x263c4c8807d12b1))) (q (q (w 0x7142834085810a 0x70e17e81c305fa 0xaca17ec6af0a71 0x23611d858f011a) (w 0x242a0c0c1810305 0xf6a0c1c8fd19b6 0x26ea0c0c3d90302 0xeac4b0423b9b56)) (q (w 0x68c19245079376 0x8ce1198a1a8347 0x87a192c10108e5 0xd3c0ea421f8aca) (w 0xd3e1a28e8683ab 0x14e62c1812f06bd 0x119e2de84670c45 0xa122c1ccad0329))))) (q (q (q (q (w 0x18dc57442858822 0x17861c784428b1f 0xfb204fc09f0ae5 0xaec06b45738b5a) (w 0x2c34088856281af 0x1e6c4ae8edb1022 0x158e40e8a45103e 0x14ba2f1c79b189d)) (q (w 0x5242da452f8656 0x210c2cd41499c7e 0x2540b482328b6b 0x25657f8c7f0caa) (w 0xb22119cba106a5 0xa0408f45e7805e 0x20740d68a4505ee 0xe5c36286cb0e3e))) (q (q (w 0x23ea2f6c5ab059a 0xd0c1a2891500a2 0x2e5c46d89430bda 0xb0c18c45f98caa) (w 0x89c02889128bf7 0x236c4a085ed0686 0x19542fc8527007a 0xf67338c830466)) (q (w 0x1fd44058a450129 0x209440e81bb0366 0xcec365871f103e 0x2e5c49685ab0377) (w 0x15940c98e008bf3 0x6dc54289411226 0x149c495833b11b6 0x8cc1b186550bf2)))) (q (q (q (w 0x16d2302c03d1906 0xf601e86050556 0x2322dac4c717dd 0x158637088550ac2) (w 0x2e2201ec03d1cf5 0x286c1168a450502 0x13ac45487df0fe6 0x85c1a6855907c2)) (q (w 0xa0601e847508aa 0x139c238820500f1 0x324415d809480f3 0x201c3ef87f3148a) (w 0x1e426c88a91502 0x1554229828107be 0x2a043f98807037e 0x13ac27c88a90fbe))) (q (q (w 0x11d42ac823306c6 0x85c1a683e108aa 0x320c22a403d807a 0x19546448d7a8467) (w 0x291440f8a81081a 0x207c54081e9103a 0x250c028892c83d3 0x23bc46d833b122a)) (q (w 0x14449542818d96 0xd0c19d89411226 0x1954140852711b6 0x399c5d084f50d96) (w 0x36c445441e983d2 0x29c1f084eb0756 0x8cc0f48559042e 0x159428b403d807a)))))) (q (q (q (q (q (w 0x8ce229807883d3 0xe3fa800306ba 0xc721aec4710dc1 0xa9c334403d807a) (w 0x6c71a806c854f 0x4a40088db51082 0x1e42a3846f0806 0x9042738471040a)) (q (w 0x287428b431d82b2 0x14bc094810e881b 0x100c2348db500da 0x139c206c471081a) (w 0xbd410183748a2f 0xc2618487af0726 0xff41c9c6c5153d 0x1ab415b802f125a))) (q (q (w 0x50c1ee43fd90a6 0x4f40c086950886 0x13941b5858f060e 0x145c1fe83090d56) (w 0x215416482650ed6 0x197c32883ef063a 0x16dc4b488530cc2 0x19644bf84fd1502)) (q (w 0xefc29680008287 0x13f40a18957057e 0x29144f187251742 0x1be440f881d104e) (w 0xda20a1c9690662 0x45621c8385022a 0x13d2183c8410b29 0xda6375856502f6)))) (q (q (q (w 0x194432c897f1286 0x13d40f7891486d7 0x7bc47d438591de 0x2fdc0c083fd922a) (w 0x10221cc8530872 0x10045a385ad083e 0x10e426286370b1e 0x162c164872d0f6e)) (q (w 0x13f4330865f0cb2 0x24b4362827c8083 0x9040b282051022 0xd141fe4165961a) (w 0x255c0b280410686 0x1ef4522872506d6 0x209c540879b1016 0xe1440f8825103a))) (q (q (w 0x25fc0a189431742 0xc2020c65912d2 0x11944a240318a3e 0x50c19880308287) (w 0x320c4b580408063 0xffc1c94143807a 0x1ab415b802f1256 0x215428b84d90612)) (q (w 0x25bc4a085b707de 0x278c3928527109e 0x207c40e88271502 0x1dac32c86510d96) (w 0xbe32f86610592 0x16dc35f806f05ed 0x25243628397059a 0xc8c198832d072a))))) (q (q (q (q (w 0xc22017c659005e 0x278c15f84db09b2 0x20744aa896f1282 0x13f43658527103e) (w 0x1bc198866c80df 0x1dac32c8651005e 0xbe32f86610592 0x1be26383d70d41)) (q (w 0xda44b741658886 0x2c2448943698a4e 0x13d429581ef0086 0x136c26c820103ce) (w 0x209440e895514ba 0x1cb427e86cb0a4e 0xdae18082c90ed6 0x149c11381ef1225))) (q (q (w 0xbc1b4836b0686 0x198432f86590ca2 0x244c0f78940805f 0x1be447784f5044f) (w 0xb445be43698a4e 0x54c19683951422 0x25545f4894086d7 0x22b40b3836b0a4e)) (q (w 0x11a4201847113c6 0x194418e824100f2 0x814218881d148a 0x2914017824109ce) (w 0xaba017c369103a 0x28c1278081048e 0x50a040c6c511a2 0x320c01e8041005e)))) (q (q (q (w 0x186c35a8458805f 0x4bc14985470806 0x10633f867d0022 0x16dc02083ef0819) (w 0xe144a140a388e2 0x1ba441a8a770df2 0x17434f41439742 0x25ac524836880bb)) (q (w 0xbe01e802f0286 0x1b2c37c8343044d 0x1042ab80108287 0x6a020c67f0cfa) (w 0x1b141cb831905b6 0x164c218416785a6 0x93c3248245044f 0x25fc1a382d30b6e))) (q (q (w 0x89a1b4c9571286 0x25044b782711a8a 0xda41a3824f0a4e 0xec45d086510cb2) (w 0x320c01783a70756 0x11a405a4271807a 0x1e42a38c6113f2 0x2d62738471040a)) (q (w 0xbc1d5827107e5 0xd840778ace84e3 0x19f418d801103fe 0xe3c42540ef8cfe) (w 0x9940a281a90ae2 0x27d40b0858f05ae 0x214c4bf8bdf05aa 0x89a0b0c48912d2))))))) (q (q (q (w 0x19241a38245049e 0xcec0b085b701de 0x291442a8167125a 0x2ea45408a870fde) (w 0xb4c40f8825103a 0x1b20b0c943070a 0x1e42a384030252 0x7fe42a84e7040a)) (q (w 0x24ac15281b91831 0x29744898bd70642 0xb4c0f780e90586 0x149c0a18941104a) (w 0xed41d3816109ea 0xfcc5d083b10766 0xeac641803d04e2 0xe5c194402f805e))) (q (q (w 0x139c05141438d8a 0x1e4201802682c3 0xbc733422788e2 0x18ac2348268805f) (w 0xe6c0948245176a 0x13a41f783070022 0x11c405180410aae 0xbd418840418b6e)) (w 0x115c16484610ed6 0x29c52289e308ca 0x51c5ad0b5e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4650225376860451096516206047551847865478529048),(1,8458391267366815501035249878229042),(2,4036884102509738602490587085209888001314062375),(3,1823994135250616324),(4,1030004500249668766440694022185),(5,7932955736791659724959),(6,172882219830590720424416640386337077526548),(7,70125630542933125896675481),(8,13825851550),(9,1085478024403820697),(10,837759151358828635),(11,42207796376662024866668575850371448923),(13,9335151508813493272732),(14,36270652577777240387076114),(15,64473561576999749432685049346540142616),(16,25692477869176789232009237),(17,4464575970687882436630),(18,1032476148718823385629257441314),(19,1139540462862434485),(20,382843905034723349),(21,1914091971288031279),(22,1720444884026581023),(23,1144053409680785529),(24,7748648056103689395621327538921503),(25,5152336223890094573723430698680473),(26,8892371093253520957593),(27,59485528932433873656068965696794771460),(28,38387564232380473401860137),(29,1044948926493933704),(30,1144053409681064136),(32,1139539913844678746),(33,145140366901257),(35,11275534473),(36,579394325949790343628633628725),(37,13423149193),(38,8781713157805590405275),(39,9408879927317388181657),(40,968374537346687129),(41,1144014372990345268),(42,111234309995293603218694183),(46,61146779990761728292828561327259877380),(47,73753219748578353382531220),(48,107603732840475941045313634),(49,72544330867512608388858041),(50,1071985919434211494),(51,138553297576027),(52,873801142919995547),(54,13691617436),(55,61151302975540049868497496819049398276),(56,35727079606666592988227140770675753111),(57,881501563171890735469918748706),(59,222656339492894),(60,139102650974298),(61,11437553330685045260313),(62,1720444884228071483),(63,70730056410593918379016254),(64,5152358508927159944818506004349109),(65,1148544913002455223),(66,115461271264312439801372763),(68,999917328266444953),(69,16107577515),(70,628930366370379086639706374235),(71,4868370110341400174780225030529160),(72,115463853326546462927396911),(73,38387379751426189114761278),(74,63478101621770852752711491466002006050),(75,210015244574767),(76,72542338389438828110987400),(77,1022640328065971320277887631364),(78,70426865783568316243320980),(79,4649007395823642066974),(80,8818602140153620512926),(81,68625168125055603071842987230789820456),(83,12483231802),(84,15503630488),(85,1657386792661917744),(86,626471412913728596010388070569),(87,12765628835850292469837),(88,127558852731075),(89,71032915225967506482290846),(90,76473561160206186016333914),(91,116011497177243),(92,532377692656404243436818088084),(93,968382783818113177),(97,56497788065518830396677797586829279250),(98,2089050),(99,873797844385079445),(100,1297054836503805975),(102,102266796179507),(103,1040449724912836761),(104,98966516727957),(107,1787965339506991108),(110,10256777031044749778962),(111,7158066371160383324296),(112,1396198901572632631),(113,8560329699925943459990),(114,8523301086746266378393),(117,1270046982769172501),(118,968380584794800279),(119,591806371693678271305379905714),(120,819744752983539863),(121,38092482935294612961031556987166186615184172875820),(122,1058472920455176358),(123,1720444883556589615),(125,1139513522209980564),(126,9408807862024956977305),(127,1040453574143320233),(128,1062978719843999914),(130,11364014103501365280788),(132,13356577748428912582698),(133,1765473183786131486),(134,1035952723295010966),(135,1058449279075770522),(138,35901702513585497608435961176549441543356272500740),(141,57430728750771664231645336),(142,8670816494188712099989),(143,76471568695648152356036772),(145,87421711769690),(146,7158160952250988773529),(147,873787398689087578),(148,102814874558554),(149,15348659458703475793973),(150,8633886957998994792469),(151,102815008776282),(152,873801142919979098),(153,139654889652287),(154,1040442027123564713),(155,163425616602537183590800834564),(156,837759151493046363),(158,107605835413450544845873187),(160,30830486299436118354182174),(161,76473229100789662762852533),(162,64473805077341989827605427143385096196),(163,14353287334229588009006),(164,586854307718535750470287425685),(165,105016045363355),(166,1049465722005807257),(167,14463967798671241338958),(168,11363577185613537116185),(169,12215058489),(170,1040456323392266441),(173,215509514051639),(175,1441184869865881631),(176,9335110974217488130138),(177,59485528932437803439786499483778752516),(178,64475022554232425082764701673269198852),(179,76473229051236322966429877),(181,828749753013706888),(182,824256599485063327),(183,126034317106939383767007236),(185,70728912771031233823850581),(186,9334971336238478729369),(187,4464621033075925188664),(188,1058472920455078054),(189,71939609662749817034956953),(192,6490650871194270698445886376321028),(193,115461787683040419885072408),(194,1297054836638056472),(197,138551887863893),(201,999917327058542745),(202,69288098611140460453352136186829979652),(205,140201558532283),(206,70729097265500169579045018),(207,25234423892),(208,1747438439814627332),(209,628946084214071732561583071395),(210,11437233557519181668374),(211,4766935774263393062232304699900057),(212,1769956437951479812),(215,1643068319514160961698552676130850),(218,8560329699925742239912),(219,6641399885817702727721),(221,314473344153980540605476323381),(222,10773132750418941878306),(223,1630372891680661578),(225,604171565400217553952960610452),(227,1080992561953103956),(228,94569275629730),(229,4686017992405652463672),(230,1148544913002537143),(231,8781690634857973473449),(233,2576145822525533716545153916018692),(234,8855477597407708258457),(235,38387563989156953713926185),(236,1085494518219350070),(238,487303126865525480055846476614610593136644),(239,1612349146650828835),(240,69825901027375),(241,10846928735012546469922),(242,10847144907794660253730),(243,10847144912193109418018),(244,1139521767271555162),(245,8892235967670567379097),(247,1058464122214359193),(250,7932991768887213572246),(251,76473560930495114075414681),(253,1071986469458370723),(254,100067035119783),(255,9335110965419515936858),(256,227054654545955),(258,14430134362),(259,13355938164705535516714),(260,1783467236833591300),(261,589329282098915525123791765671),(263,628944875251318074295981588650),(264,767595366769121160316886384678),(265,841827035144225548489443401765),(266,1693475520111870004),(267,17046683768),(268,2256101356080684308355045538839687533285532501705515745284),(269,1720477324451766382),(270,1032549590962364965554722471940),(271,14094393464882493571199),(272,60755311607662697298296968),(273,8671010159420666831006),(274,8539208914063286591853024137355333),(275,9335115480016138707034),(279,471007293728267009061107150070535707639836),(280,7932924208294793625753),(281,139102650056779),(282,115461787683056913834795062),(283,7018530795329408935213364194852890),(284,911225422852347127172663181384),(285,108208232882491324453748774),(288,210015244476447),(289,7896143322784388907177),(292,71335294344902343740719266),(293,1039908019752078870773143814168),(295,14430134434),(296,4464382312605236477972),(297,220457316237342),(298,12027664488512367419461),(299,11216124833512066236456),(300,1441211808303480877),(301,1441185969377484837),(302,224855362748446),(303,968389382431424665),(304,107603105867361763047284804),(306,213860246470686),(307,163424407381515613989675089924),(308,13020651699),(309,9298239995270434512999),(311,4685914399168258302005),(314,1058448727910678691),(315,8781690621113876734121),(316,2576145827362085657844693384749109),(317,1071985919098757325),(318,9003069580890380624053),(320,113646959832847407626698836),(321,1441184869865873447),(322,886425215988238694273815691294),(323,2821370972087237724855747009727374671975071897),(324,963870383936282678),(325,7464719082872457424359010993635369),(326,9408911463510231793814),(327,7768660568481946696068992512368676),(328,14499586746131264233476),(329,999920077112557658),(331,968374537346736281),(332,8523364146486898344089),(334,3615931166055868063766),(339,33854018603831621241389086),(340,126455917625401),(341,139650057355321),(342,72846340749793457857699976),(343,8781708643209840279722),(344,1080992568865448047),(345,734173611150237787),(353,968378385771700377),(356,217708537167902),(359,1099005316765753507),(360,13020602547),(363,215509513912350),(364,1148547113099444398),(365,9002857885317668774041),(367,76171145035173417633103975),(368,846779546430947482),(371,8560212598639050653832),(372,38386900059509731810074670),(374,93090424367598141247356948),(375,1751936541212688388),(376,8818602140153620652183),(377,1603335349118459940),(381,1787965338231652356),(382,12765561280205473341466),(383,14362787894),(386,1769950939722170372),(387,76473339799274549836742746),(388,38093843438654374718953128914679971847347213058094),(390,421992508810125571216394585954775466434610),(391,216060678782980),(392,11437553315291882373142),(393,2064504),(396,76471568695647052710166680),(397,69823399110542519138967730),(398,945862663353829798526460092447),(399,69294386158116081572222012522980687876),(402,584378731273449016470552264795),(403,8523395679382683426995),(405,14161297498),(406,12215189561),(407,13208949749344904347686),(409,1769961388371099652),(410,13578415989046484197455),(414,15533239502632307327014),(415,594280739766361240182206038168),(420,76775423468534994893578399),(422,1080992561953177711),(423,98966248038457),(424,1135039063197810744),(425,14362935416),(427,131957033582760),(428,255041944849009797557095907332),(429,1139539913173590187),(430,1139544861982556250),(431,132507192090782),(432,101716906541208),(438,13909417050859333541935),(439,17114234932),(440,8523341629039725543619),(441,9335043392732803735700),(442,131957033337000),(443,4685743240939995267108),(446,1873531533873578032),(452,117659019452456),(453,14094393462680718401630),(454,15436021862),(456,22971841336692315527544836),(458,12215287865),(464,53171411936819234062960055222343532568),(465,8707921664714904912044),(466,17047404670),(468,255041340828965974745089818628),(476,3505286745255513014302),(478,1071986469458436186),(479,115463853326510728799469599),(484,12766142246207812681754),(485,181974409265182),(486,1144052859925217391),(487,10201530392),(488,139650796044470),(489,131957302050973),(495,12080578612),(496,983124),(497,124826276740063985788190775),(499,6287861445035046257876057496920068),(500,126034132625999394608021571),(502,252559716987521837669936152580),(503,9335124487216131694765),(504,1058458625595957434),(508,1040449724980166851),(510,8670938089174325329944),(513,129206375243866),(516,16913350755),(517,1486240109874995269),(518,76473339799272351820251226),(519,1878047777616207907),(524,115461271264297045430624296),(525,12027664488512367419458),(526,12027736550504854519879),(528,38387453542908282603651134),(532,1085494517682479240),(534,14362280022),(538,11363577186163292930067),(539,9371999958209550753903),(542,3136257265096450080786),(543,1053942376886517823),(545,1747458785141817348),(546,572019282264277054),(547,102262702268474),(549,13422755912),(551,72241878047169870420320392),(554,16107110512),(555,210015244656687),(557,10805797016),(560,297131906443057227474093228055),(562,210015244443679),(563,1071986469458518211),(564,129206240960602),(565,1144016572014116915),(566,12214796342),(567,8670969634721139122266),(568,16980353114),(569,927853687049044059),(570,15704457322),(571,1053963822464254043),(573,139650460467263),(574,12765570287405265166362),(577,131957099700308),(578,195719647174733),(579,983045),(580,13135468955694468079661),(581,11275272232),(582,968374536876925081),(583,1612350795918467145),(584,1040449724912754841),(585,1040449724912836771),(586,1080994216724250824),(587,9372026955621683495032),(589,1135039063399309484),(590,1080962874132111419),(593,76773615656080674871255125),(598,206723890872426),(599,1753240),(600,12214280245),(601,140203773485214),(602,139650191523903),(603,15533122346360974778418),(604,14832345178),(605,990910129481449631),(606,8781708643209840279710),(609,927846539149631608),(611,1513254010252525640),(614,544994933103591460),(617,1080978823360118984),(621,115457101651563058035015710),(624,8855491096660711178348),(625,9371981886635362418726),(627,14967038042),(628,14966972506),(629,109959216537669),(630,4685981960860928368719),(631,1720444884228038711),(632,117661905477723),(634,1638552),(636,15704457315),(643,1144046259230605375),(644,8458651263486426340319734364782633),(645,1062978718233084067),(647,128655075131449),(648,1720444884227907663),(653,2064598),(654,16107372656),(665,712709),(668,8892393622245230207066),(669,115463853326546462927396895),(670,131953610063929),(671,1139513522208940053),(672,2988723862498156331038),(673,1612350795918270511),(674,999913477022883930),(675,999920077649428570),(676,206722548695126),(677,70126220951325229083672742),(678,14094924830806597451855),(682,1657386792662163501),(683,14966579290),(684,15704457325),(685,1517749360589422596),(686,14832672962),(688,5152358510740585396576417578508379),(689,7647037939493419573809486477606965),(695,8707921672961711882405),(696,23576045938032805247467550),(697,252569690625533658360627478532),(698,1139540460647653466),(699,118211594076250),(700,1135006070667591774),(701,34156176091577611851022340),(705,69288098611140460859261574450828787716),(706,71032620118606270661353630),(707,2679077),(708,1062978720179544154),(709,1765480880501809182),(710,8781695141207319666846),(711,1603343596328165449),(712,1058472920455176361),(713,14967038126),(716,8560329699924332789913),(717,76775645036595923336593464),(718,519993456080634109459912925334),(719,589330793994208438342028583065),(721,73751411787513494880157849),(728,1612349146651156567),(729,1612349146651091011),(730,911225422852347110679854514217),(732,8707921672961913077850),(733,1328598176239861764),(744,1144006672785547321),(747,118211594346655),(748,913676220450598765400570028095),(749,115461271264312439532937302),(750,108207716328594869120974906),(751,115461271264294843655610455),(752,14315182367883982708740),(753,8458354135516740752622225239531570),(754,1099002567986790587),(755,23576488700429018706722820),(758,42040628630434610300756911407384846392),(761,532377692250440737785551634535),(764,579410344733458619372378161210),(765,76472491046363736227356850),(767,76775607935975732257636522),(768,792346308872607721403749695520),(773,7768477349124670730229114490019925),(784,138551887568965),(793,25703686185),(798,1720444884026613847),(800,132507057873052),(826,132507192058014),(827,139652339056761),(828,8523323606392395554974),(836,1144046262788374758),(837,112161730027669),(849,13577938677308997877868),(850,98967321477157),(867,13135135721761327120452),(890,138550546071589),(892,25233924151),(911,544994935116857380),(912,51513548117647472096831828635223916578),(914,3547457),(915,227055728476210),(919,3318025),(925,11476992165),(930,231453774987314),(937,3219739),(943,3219749),(947,3186983),(949,3252519),(951,3350823),(953,3449129),(955,3219755),(965,3449141),(970,3449143),(972,1878054926387961875),(973,3416379),(975,3416411),(976,1139540462862295221),(983,229254751731762),(984,3219787),(987,3252551),(991,3187019),(992,3219821),(999,3416405),(1000,3449173),(1005,210015244394575),(1006,1139541013624758459),(1009,3449189),(1010,196271349284926),(1015,3481959),(1018,3416427),(1029,3481969),(1032,1414164371814653978),(1040,210019539738734),(1048,25233924149),(1055,107605171330660042675683368),(1056,139104127639708),(1059,1724932538856071221),(1061,11363464596172608692259),(1062,1603340847884378153),(1066,16980353196),(1070,2213875031462952386601),(1074,169328750534697),(1083,73751264213560905136619668),(1102,1099007515789009059),(1106,1720444882952609847),(1108,195720318378052),(1110,1720477324451766366),(1116,11437526295343385591830),(1124,1058450378654703779),(1128,1099002567986733237),(1132,572019282264178729),(1133,69827109437495),(1137,1657386792662163497),(1143,25233924137),(1250,73751411792017094171631673),(1253,968389381894627481),(1255,111227816989079286699622452),(1256,1053944575909773375),(1260,14094150240809358573620),(1262,1040453574143393993),(1263,1720444884026351671),(1264,1071983718196240547),(1265,3383607),(1266,138550948388927),(1274,196819964190758),(1280,1080992565509857332),(1281,3984938122718229372978),(1285,12765570287955625025562),(1288,139101912670389),(1293,1630365194897940522),(1297,195720318345252),(1298,1603335349118509092),(1299,3383655),(1302,12766142246207812681802),(1304,4685981958111276711986),(1305,229254751617060),(1308,195719982514212),(1312,544997684701659177),(1314,3383679),(1315,3137913),(1325,11363577188362316300313),(1326,3481897),(1327,1143997876692525141),(1331,210015244378174),(1339,3449209),(1340,1040453574143320214),(1343,4686017992406457630776),(1344,3416421),(1346,572023680512278584),(1347,3416373),(1348,495455339551440964),(1350,1612398075388420194),(1355,1612358493171146790),(1356,196819494158374),(1357,196819964190790),(1358,1612358493171146822),(1361,927846539149631651),(1362,1720444883556876367),(1363,23892639749),(1365,210015244501047),(1375,118211393167510),(1376,8191322747112879743129),(1382,1663173),(1385,1441184320042999840),(1386,11474127041817504694308),(1388,1396149973036736534),(1390,195720653922372),(1391,38387453335714659312222246),(1392,195720251088973),(1394,1080994218401947820),(1395,572017629775437850),(1399,1396148323836420118),(1401,572015983460925502),(1403,195720318378020),(1406,886461786363329532461824016431),(1407,1720444884228071518),(1408,1657386792662171689),(1411,936859232539041861),(1413,1603338096756564009),(1414,210015244501051),(1419,14094393464882962882622),(1420,3449191),(1423,4685896363877215911974),(1424,13208364209366475661353),(1428,1603335347977494569),(1431,1387141674270367780),(1433,1035950524204638402),(1439,210015244632123),(1440,127008492937411),(1442,1099002567986733239),(1443,1657386792527724585),(1446,1085496718316462281),(1449,15705358435),(1452,1603343596663513133),(1453,1878054926790860850),(1454,1396148323836420134),(1455,1396149973036736550),(1457,112712626946228),(1458,7748648061243099940566988172492855),(1459,544997684500004920),(1460,1076469725167837367),(1461,1040435979809480854),(1465,1044945627757215825),(1470,626468692387718947242868285593),(1476,1139515171880214698),(1483,128650444644436),(1485,210015244001311),(1486,8781708652557031366857),(1489,115463853326510728799469615),(1491,71939609662749818444439754),(1492,9335110951675620638893),(1493,1004406083547447455),(1494,4685914399168258334775),(1495,905323042246467737),(1496,195720317820963),(1497,8560329699926614810820),(1498,846779546229661850),(1499,1058450378587398298),(1505,8523251548799699968169),(1506,23891640325),(1515,98967321780281),(1516,126458199302230),(1517,207264854720562),(1518,14094370921041806483550),(1519,15435849812),(1520,210563054059570),(1522,1878054926186668085),(1524,11437553315291949621270),(1527,1657386792661942313),(1528,108208159068491229607297151),(1529,6004321182253668927820097734909960),(1530,7932955736791659724953),(1531,11806461204855593074729),(1535,999917328870596761),(1537,206720266993785),(1541,1612398076529352807),(1542,14093884491596093153335),(1543,911225422852347127722418962480),(1544,14093884491596361588791),(1547,1603340845535633449),(1549,15532464787827211018276),(1550,11363577186163293044765),(1553,128657222557782),(1555,1950092727270375456),(1556,10920972421984172711972),(1560,1040449725517078678),(1564,102266125508775),(1567,8855473082259450224692),(1574,1080990362929848404),(1576,11806425144722022850592),(1580,8781690634857772146863),(1582,131955757621360),(1584,1099007515789025443),(1588,14094393464882962882654),(1589,1612349146650714147),(1594,1720444883556851791),(1595,13134590733973505613865),(1597,131949516423255),(1599,1720444884228071486),(1614,112162871140533),(1622,229253677752355),(1623,231452701007907),(1627,4169450583507002105897),(1632,1342104577746755623),(1633,1080992565644075062),(1635,4464621033075992297528),(1640,107605761446326966176481300),(1642,195720250826797),(1645,1720444882751512638),(1646,6490997544581005010934819331751992),(1649,64684320570944889677881480),(1650,10920981429183024775204),(1651,14314907612571175788578),(1653,544994935116832809),(1656,1441185969377509405),(1658,1062978720179380399),(1659,842274297670394025),(1663,1720444883825385534),(1668,1396163716932083743),(1670,11437553313642615029782),(1671,1144045709810909342),(1673,7933045816481526595737),(1674,1720444882751307807),(1675,14093884491596361850967),(1678,138548666638421),(1679,1396185707164639270),(1683,968374537346662553),(1684,11437553315291949621286),(1690,13208440770560141221967),(1700,195720318345284),(1702,102265051635863),(1706,13577312604388932247593),(1709,70126220762172394527023240),(1719,117659824758836),(1723,73751411796522343066771614),(1725,1720477320760639572),(1735,9335124487216131555484),(1738,1144046254264148023),(1742,544989436485001269),(1750,207266465562683),(1751,572023680511991864),(1754,139101912670395),(1757,1693471119716065366),(1758,1053959968133062742),(1759,8855473100951147896918),(1766,7933005280234777591958),(1768,72846562344937562890952873),(1769,1148548761762881719),(1770,6491123774564630644571886808530973),(1777,8560226109437932535960),(1783,1040435979809628329),(1795,1062978718233108643),(1805,544996034964029478),(1815,138554573144173),(1819,73751411787513494880067732),(1825,1135009372893601855),(1828,1603420021917040708),(1837,837753101695492154),(1845,9002857884217955876921),(1846,206720401080441),(1847,9002857885317668872356),(1855,14094447511374073421927),(1862,1135035764393893999),(1864,1035945570160394325),(1877,73751264222569753524600984),(1887,1035911485299933269),(1894,128657222738026),(1896,1071985367463542883),(1898,9002835366218879410324),(1899,73751411796522344006320281),(1901,1035930177400258623),(1902,9002835366219215044756),(1903,14094456515277745717310),(1905,9372026955621683494996),(1922,8781713157804248031390),(1923,106663500800151),(1931,72544183090872744565268586),(1939,963872582959538234),(1943,572019281995685929),(1952,1035927978377003071),(1953,1144046258962169919)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2438096 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17a40318bc306e9 0x18741228011085e 0xdec1bc812100d2 0xb4c42087dd1192) (w 0xbc1a940638b6e 0x93c12385fe80d3 0xe5c0a188d10102 0x2062db86c5059a)) (q (w 0x115c12081411a3d 0x48652289e314ce 0x19f4219820b01e9 0x2e207ac3c10986) (w 0x36d41cd80d108ce 0x164c127837b02f6 0x3bc67a81fb009a 0x16dc16980f500c6))) (q (q (w 0x7c40bc85e4809b 0x16042c985850dae 0x16dc2c884950b4a 0x92a031c64510aa) (w 0xa9460b81d70fc6 0x21040c480630916 0xadc0b084550c5a 0xe040d68c1a80c7)) (q (w 0x15840f688350356 0x1af412786e9048e 0x167c12f86510d6a 0x33d40b085b70b22) (w 0xddc1c0820e8173 0xa940dc8269048e 0xdd424581b50b32 0x14a40318cf50172)))) (q (q (q (w 0x134236839509ea 0x85c225808107be 0xbc1f084eb08aa 0x18e01e85b700d2) (w 0x151c23481271081 0x1e42738227059e 0x2e63628471040a 0x1afc25e81870975)) (q (w 0x16dc233827b05a2 0x93c00a817c81a3 0x4412f818701ce 0x56068867f0b26) (w 0x38dc04e80b105a1 0x5c409c8f06813b 0x12c1ba81b5020e 0x32c0c48157013a))) (q (q (w 0x210442a839f05b6 0x12e05c86c50c8a 0xc9204ec6bd064d 0x93c00c8e07047a) (w 0x157c2cb809d0d7e 0x1b142db86e110aa 0x13245d340198172 0x2762be867d08c6)) (q (w 0x19fc1e8848d0065 0x157c04e80d1002a 0x12c00c8a11073e 0xf436280b909ea) (w 0xdf200ac06300d2 0x2044059879b053e 0xe540888123024e 0x151c237846907a2))))) (q (q (q (q (w 0x81403c80b509ce 0x191442a88410706 0xbc1ef80a70dae 0x2f40824019807a) (w 0x9cc09083ed0f0e 0x164c2d785ad163e 0xe542d28a030aca 0x6240f7849508da)) (q (w 0x122c00c84f50b22 0x19144208cb710aa 0x112c243803d0c5a 0x173c03483e108aa) (w 0xf7c1c182b9042e 0xbc03180a7002a 0x7bc095846c8033 0x219452d848b079e))) (q (q (w 0x20443ce879b0f16 0x81427385470222 0xce1c182b908e2 0x11cc33f83f704bd) (w 0x12e2db86290c4a 0x4ac2d2850d16c9 0x1e6c0c487951066 0x98c1b3806d0f3a)) (q (w 0x2d8c269804b045a 0x12e1c182b90b6e 0x97c095867f0bc5 0x2761c182b90b6e) (w 0x8f442a804b0dc1 0x1e1c59781ad0356 0x93c0c681ed0242 0xe5404e86b50d7a)))) (q (q (q (w 0x13d42c881ef08da 0x6401984970406 0x29c00a83df0706 0xf42e785b700c6) (w 0xbc1f08455042e 0x1f946a4401580d2 0x43200cc6590c5a 0xb8410785bd1e0e)) (q (w 0x1e842b08855047e 0xb341cb80190aea 0xe1c0c040338d8a 0xbec1e783230412) (w 0x3341638d271d56 0x104c11384d90e8a 0x18e40d6818f03a2 0x27d454e848f0c5a))) (q (q (w 0x1c946a48a250b1e 0x20d441c87e31632 0x1b1401980a70dd2 0x13ac2258487007a) (w 0x85c32c806907c2 0x541c685a908aa 0xa6c7824033805e 0x44098826906f2)) (q (w 0x11a41cc823f025e 0x7fc273854708de 0x12e238820500f2 0xb940dc821909f5) (w 0x1c9451289f5057a 0x1f4458c87451016 0x20d441b88390fc6 0x16a432c84d90dd2)))))) (q (q (q (q (q (w 0x29c00c804a80c7 0x139c2a3811115ce 0xf7c0318471040a 0x541c686590066) (w 0x85c2258487007a 0xbc1f084eb08aa 0xaf400e401580d2 0x280c20a84130576)) (q (w 0x93a00cc5a91512 0x17cc08683210346 0x6431684f501d2 0xf7c026838d0cb2) (w 0x2ea442a81ff02ce 0xeac1d980a705a6 0x541d384b5076a 0x112c01e84eb00d2))) (q (q (w 0xbc1f08455042e 0x35340a58b6a802b 0x155c42e829308da 0x16e41248223045a) (w 0xe041cf839d0806 0x11c42c4835d004e 0xd6c1074019814e 0xbe16683970f42)) (q (w 0xce0e388db1285 0x1a2c212840705cd 0x356c0ce826d018e 0xd5471b804505ee) (w 0xdc201ec5fd059a 0x177c09884990656 0x7040368ae50bb6 0x3ec0e18a45033a)))) (q (q (q (w 0xf47368149103a 0xb3436285fd015a 0x592026c3d3072e 0x290448a40638f8e) (w 0x1fc28f8069838e 0x18b400a8c5d009a 0x5c0638148813b 0x2154238805f011a)) (q (w 0x5e1cb82cd0d8a 0x10fc48786551481 0x1cec17b811f1e86 0x2741d383b11712) (w 0xb343628015009a 0x13633b862d072e 0x2364245803d095d 0xf623a83970d8a))) (q (q (w 0x37bc18c873b1dad 0xf41d384b51712 0x54026821708aa 0xf61cb82cd0d8a) (w 0x71417b8355095d 0x1361cb82cd0d8a 0x147c02fcb9700d1 0xca03fcc5d00fe)) (q (w 0x1cec17b811f0512 0x1fc1d383b11712 0xe5c16686c5009a 0x8b4079404d8cee) (w 0x1e7c3fa80af1436 0x10b468b85671066 0x11541f0834d09f2 0x9340268475042e))))) (q (q (q (q (w 0x1e842ba854f10aa 0xf61cb82cd007a 0x20d4026c7e300c1 0xcc0348edf1cde) (w 0x147c5a983970d8a 0x39bc02687f680ff 0x260401980691436 0x8b428f83970d8a)) (q (w 0x2d4c03f83a71712 0x302a026c2b10c5a 0x133c24c8243144e 0x23f403081750fbe) (w 0xd0c1a282f7122e 0x236c4a285ed0646 0x3174026898f131a 0x2d4c1cb82cd0d8a))) (q (q (w 0xf400a82b10c5a 0xbdc1aa8148809b 0x19da03fc0fb00d3 0x71402f404d809a) (w 0x2a1419182f70a3e 0x71448b405f8ace 0x17b4191834305ee 0x263c6de88db128a)) (q (w 0xe5c16686c500be 0x215433b82b118ba 0xf402687a10aea 0x9b40348372809b) (w 0x17e1cb82cd0d8a 0xe5c16686c500fd 0x31a431e81e880d3 0x70451187df148a)))) (q (q (q (w 0x17c5728069035a 0x17646aa405f87a6 0x5c02f407f91b2 0x182c31e401787a6) (w 0x1e842ba854f0ace 0xe3403f848b002e 0x11541f0834d085a 0x1342ac8475042e)) (q (w 0x17e44c04017807a 0x13663d851f007b 0x264461181bb125d 0x17e33b804d131e) (w 0x202c5228cd50129 0x207454087f5195a 0x12ba03fc81f104a 0x9e4236808d83aa))) (q (q (w 0x10b41f084d708aa 0x13e41ef81b70916 0x11d410b8455069a 0xba202fc36300be) (w 0x29fc542836d09b2 0x13b419d883100fe 0x26444bd898d125e 0x19dc158804d131e)) (q (w 0x22a41ff80d6809b 0x1fda03fca810f5e 0xcbc2b88005195e 0x1ec43b6807f0fd6) (w 0x115c16b80770592 0x13b4243863d005a 0x11541a68279071a 0x8e2002c47509ae))))))) (q (q (q (q (q (q (w 0x1fc4058ae10f96 0x20d441988370fc6 0x6dc27684d7000a 0xd34216838d07be) (w 0x11d410b845507c2 0x17c5a9804d090e 0x1562002c3630876 0x5400284830a3e)) (q (w 0x36f44c8404d802e 0x5c002804d00bf 0x87c53c4005802a 0xbdc0a481030696) (w 0xe5c16686c501f6 0xacc05b8d12802f 0x147424c807907f2 0x9b41a4806d15ca))) (q (q (w 0x10ac1cb82cd033a 0x18cc48f404d87a6 0xf4c0268069002e 0x5e22a8005002a) (w 0x165c2b0824f13b9 0xb3436287a10aea 0x1400b804d872e 0xb342fd4017802a)) (q (w 0x104426584be80d3 0x2bcc2c9801108a6 0xe9c1e083c30842 0x269c46d894d00d2) (w 0x5400b86890562 0x26bc2d58455000a 0x144c1fa85c0802f 0x236c4a6809d968a)))) (q (q (q (w 0x165c2b082b1049e 0x18b43d08575009a 0x540028455002e 0x5e1cb82cd0d8a) (w 0x2ecc15985fd0391 0x2b94267849900f2 0x674136834900da 0x1341e98397059a)) (q (w 0x30c433c824e815b 0x5240818491157e 0xf4c05680fb05ee 0xe5c16686c5009a) (w 0x1b2c0d689c4809b 0x1fdc3f18a771446 0x1a41168f41040e 0xb3436283a71712))) (q (q (w 0x6b473540ad872e 0x1f8c53b85c90d96 0x1b140568c7f106a 0x143a056c397059a) (w 0x260436584ad02e6 0x131c3db87ca815f 0xcd420280b384aa 0x1fbc2e38697153a)) (q (w 0x207c4128a811016 0x2b44c089a5015e 0x2b65a984fd0876 0x2d61d380690969) (w 0x185c2aa87771981 0x1fd440587b5065e 0x20cc41b841b1632 0x31fc5798093106a))))) (q (q (q (q (w 0x11d41c684ed016a 0x13f41b1843b015a 0x1341588b53002e 0x27200bc015000a) (w 0x236c661409d849e 0x15d42b08597013a 0x5c31685590f42 0xb341cb804d0562)) (q (w 0x5e00a80050d8a 0x3b414a8d0f06fd 0x38c13b82691e0e 0x17f42c085930162) (w 0x27621580ff0926 0xa8c04ac40f0129 0x1fd432a89cf0d32 0x16bc01082ea815b))) (q (q (w 0x6e463b83ff0d5a 0x2474363848919d6 0x202c52280ad126a 0x209440e8a81150e) (w 0x300c5eb803d103e 0x11d40db848a815b 0xbb2056c4e1015a 0x10d42e5843d0182)) (q (w 0x18d42d581b9081e 0x2a1c54089af123e 0x53409682ec8163 0x17bc76885f10b96) (w 0x16bc2d68020816b 0x11241fd85cb19a2 0x2d43288bef0982 0x339410681d1007e)))) (q (q (q (w 0x18e431b82a50372 0x2974058862f123a 0x20945408a871016 0x28046018bd7103e) (w 0x27405685590906 0x1472010c3630856 0x25340e882d30462 0x269c46d833b1c36)) (q (w 0x2b41588455126e 0x10142a0403f86c6 0x2d66638b670fb6 0xc8c1a78ac10729) (w 0xe9c1da8565016a 0xac43748c6908ae 0x2ec28685f2816f 0xd3c1548395042a))) (q (q (w 0x20d453b86cb0676 0x1eea05bc2b1016e 0xffc20d81e30ede 0x171c54e833509de) (w 0x202c3f7802b148a 0x209440e81b31502 0x20c438f8e1b103e 0x2dc4d289350676)) (q (w 0xac45a984fd007a 0x15c201ec0ad0406 0x1fac006832f0576 0x13641e7807f017e) (w 0x15941dc82c90326 0x115c25a83b50762 0xac427e86e915fe 0xe3427684870406)))))) (q (q (q (q (q (w 0xffc2dd400d88ea 0x171c15b82bd03c6 0xcf4001840f0056 0x20d441988370fc6) (w 0xf842438203001a 0x1232001c475071a 0xce425883cf19ee 0xf41ef80030646)) (q (w 0xd8c21d80ad007e 0x1400b802116a6 0xed42b84003802a 0x103c04b82030a9a) (w 0x2c411d88db0dd2 0x207c1588b53134e 0x207452288250fde 0x7d2006c5590d96))) (q (q (w 0x3a41278abf1546 0xb4c29589031396 0x2a7427784111296 0x2914006862f134a) (w 0x1b2c412881d0fde 0x15642418a010676 0x1400b80210006 0x161c12a4003802a)) (q (w 0x238c2e98335037a 0x2a0440587ef00aa 0x138c40f8825031e 0x85c365871f0b36) (w 0x10dc4da85ab0c5e 0x254a006c9ad1376 0xd14198890b00a2 0x13400680178ba2)))) (q (q (q (w 0x13f400a843b05ba 0x860018217000a 0x1a5c2e983350165 0x202c3f78437135a) (w 0x24944128405013a 0xaac67586cb0b36 0x18bc2d58021127a 0x85c4da89891376)) (q (w 0x10ec00284fd0006 0x3944824003802a 0x16191853d068a 0x6fc04287bf0815) (w 0x131c3fa8a450f8e 0x207c40e84a50902 0x1b2c5428b67198e 0x75447d40218caa))) (q (q (w 0x75447e403d8066 0xe2401e851f128a 0x8446d8343068a 0x317476686550876) (w 0x120a01ec003002a 0xf601e805f0a3e 0x122c3a2808d0199 0xeac59f88d9106a)) (q (w 0x13e421680a709ae 0x11d422a83e1069a 0xf60018015007a 0x2bcc2678b071a91) (w 0xeac02281750fc6 0xcc48a88fb106a 0xac46bd895712fe 0x2cfc79340338c5e))))) (q (q (q (q (w 0x2a34121403f8562 0xfec48b898d0982 0x202c56e851f0d2e 0x20d441b87e31632) (w 0xd0c1a28033007e 0x2d4c21d862f0042 0x2ba019c2b118ba 0xac4019895f1b5a)) (q (w 0xb1416382668067 0xac19782bf007f 0x20d441b8b19096e 0xeac59f88d90126) (w 0x11541f0838d014e 0xcc243855908ea 0x5401e8b530562 0x35ba015c3a50006))) (q (q (w 0x10ec31780210676 0x211a010cecd18ba 0xf7c0538b3f09ae 0xf841a684f9085a) (w 0x5401583a50042 0xd1447d40218006 0x20d453b86cb0502 0x2532015c1c71af6)) (q (w 0x10644f08343053a 0x3fc26a824f01a6 0x2c342b289dd14f2 0xac4215865112c2) (w 0x1b2c002891e8067 0xcc41a8a7711de 0x164d785ab0562 0xce4828051123d)))) (q (q (q (w 0x253453b852b11de 0x1459f88db106a 0xd1447b403d92c2 0xe9c1da82c3016a) (w 0x115c59f821b18fe 0x6ba026c62f0caa 0x1a5c2aa84a10322 0x23bc0df805f9436)) (q (w 0x1fd44058ae115ee 0x20cc41b87e314ee 0x1954317804d106a 0x2d944a5404d85ba) (w 0x93c20c89e10686 0x10ac4ee80ff02aa 0x2c3458b86510aca 0x207452289e3167e))) (q (q (w 0x1344af89d1015e 0xf621d802b007a 0x14026c33b1b5d 0x3fa002c93712c2) (w 0x3c5c03fc2770b26 0x194415886550856 0xcec1da80b4810b 0x18bc22b89d918fe)) (q (w 0x2dc067834e8127 0x20d453b8c030d96 0x21421d862f0126 0x1344af4093800a) (w 0x140428093126a 0x26c26340058056 0x1601e80048057 0x2d1a01ec42b00fd)))))))) (q (q (q (q (q (q (q (w 0x207440581b10056 0x1c7c1ff8405104a 0x18bc439859b0d96 0x17444dd89b50b56) (w 0x10dc32b803d124a 0x26ec4da843b0ca2 0x238c2fe89248057 0x2094260880b1766)) (q (w 0x34365817707f6 0x26d427e843b0b36 0x3616e80171376 0x166c38f802904a1) (w 0x11ac49e82ab0706 0x18bc2d5802b001a 0x26d44c489bb12ce 0x17c2e44005800a))) (q (q (w 0x1f8c3fa880b15c2 0x236441a8833106e 0x361d58b3f088a 0x3200bc20513b9) (w 0x11d42ac843b05ba 0x13e41a683e108aa 0x840028217014e 0x8ca006c0150006)) (q (w 0xf7c1d584450092 0xd3427c80a7001a 0x1423a821708aa 0xe00a80030042) (w 0x2ed45d584e90021 0x6c3228129081a 0xb3436284710aea 0x4a41704005872e)))) (q (q (q (w 0x15d4002801b0c3a 0x161cb86c508e2 0x2aac1d381671285 0x250a006c56719b6) (w 0xc8c47d891501ca 0x1b2c29288ef0df2 0x1b6c006883514ee 0x25ec4bf85b7005e)) (q (w 0x360018005002a 0x1544266853f09f5 0x202c5e28063080a 0x207c4128a810f9e) (w 0xc62010c4d90d96 0x32c47a8183074e 0xc8c1a2833105f2 0x197c12082650042))) (q (q (w 0xe5c16686c50cc2 0x2df447e40298276 0x29dc28f852b0a92 0x210436d8029106a) (w 0xa61cb82cd0c5a 0xa401785b71d21 0xc00280150876 0xa662e8659001a)) (q (w 0xae48a86a519c9 0x250c3b681e7039e 0x29141208aab00ee 0x209440e8cad14ba) (w 0x1b2c2b384df103e 0x25fc19d85b70082 0x2512024c97b125a 0x80c0e781e51a3e))))) (q (q (q (q (w 0xc3c1798304809b 0x13448b81b9086a 0x2a045438cad13c6 0xcec365881f103a) (w 0x1db428f8857125e 0x1364120858b00ee 0x196432885b70082 0x196474886610cbe)) (q (w 0x17e28f8dba809b 0x17c40e8a450099 0x197c33080290092 0xc00a86510cb2) (w 0x18448a402998ba 0x1f8c191834305ee 0x159c2d48835150a 0xe5c002800d0c7a))) (q (q (w 0xa400186c5059a 0x14142c1400d92f6 0x212a024c6e708ae 0x5142b88bb10bc2) (w 0x207c5438a8104ca 0x1242e9404d8d96 0xb40208bdf12fe 0x20743f78a450c7a)) (q (w 0xcec365881f104a 0x214c4bd800d125a 0x360148c5d0006 0x2ea411a885502cd) (w 0xb3437483a70762 0x2f640304049800a 0x23f44a282f701ca 0x1b2c2a486f90646)))) (q (q (q (w 0xe5c16686c50a3e 0x20d43f18a770a56 0xa400180150092 0x65c0f1407f801a) (w 0x172c2988212810b 0x1ebc06b83ff07d2 0x24e26c87cf1502 0x6a42e2855109f5)) (q (w 0xc3c60e8435017a 0x1eec20e80930d5a 0x72c16b825d0592 0x1f3c2e7804109b2) (w 0x26e5408a870912 0x15c40dc80251471 0x26345ec8e1b0a9a 0x103c1da83b10136))) (q (q (w 0x2a0437386e908ae 0x147c497833b10ae 0x209440e87ef148a 0x5421d805f103e) (w 0x340148c5d0006 0x79c672400d80fe 0x207c4128cad14ba 0x72014c3370372)) (q (w 0x32b421a830f05e6 0x17e2438a81150e 0x10c0e880f90235 0x17c3b88bf319ca) (w 0x122c15281b9066e 0xb4c0b381cf07be 0xe9c25a876d0e52 0x2aac0a7807704ca)))))) (q (q (q (q (q (w 0x115421d824119b6 0xe342db83e109ae 0x3ac27d407f8ace 0x18c202855108fa) (w 0x197c2c582650ea6 0x1ab42e440ad8cc2 0x3ec06d81ad0616 0xf3c16d80cb08da)) (q (w 0xd8c05683b50a42 0x1b142b384d7090e 0x7da057c13b072e 0x148419183cf16fa) (w 0xbc00d862d015e 0x10ec36282cd072e 0x1e543e887e307c2 0x202c419879f106a))) (q (q (w 0xfbc42a807f106e 0x19841c680410b6e 0x194422a86590cbe 0x54001800d085a) (w 0x2c60ea848a815f 0x3040dc84af020a 0x162c056805f071e 0xf8426b84870876)) (q (w 0x19641c686610cbe 0x1f44216856708aa 0x20cc3cf88350f16 0x2ce1ef88371016) (w 0x339400f876703cd 0xa940dc8c7719e2 0x148423681cf0916 0x10ec05983b51a12)))) (q (q (q (w 0x19641c686610ca2 0x1e543b987e308aa 0xf7c65788390e4a 0xf8421684d7106a) (w 0xcdc0e7848a803f 0xf7c00f80b38962 0xfbc42a807f015e 0x19841c685b70082)) (q (w 0x5432886590cbe 0x10b422a83630006 0x2df4257401f801a 0x18b436d8b010916) (w 0xb3422a85b7005e 0x1ec411b402f872e 0x1fe1ac82d7014a 0x2bf467880ab0721))) (q (q (w 0x338a057c3b30542 0x2df41aa80450b42 0x121c18081630916 0xf2400d40b5885a) (w 0x11b409b82db014a 0xed429083cf016a 0x1844057807f02b2 0x2a6c36282dd090e)) (q (w 0x65c2d48d350b66 0x10b42b384d71462 0x13dc29b401b952e 0x4dc0d680a50b96) (w 0x6c191830305ee 0x16cc5188055032e 0xbc1c685a9152e 0x2c643cf880b0e4a))))) (q (q (q (q (w 0x20cc41b88390fc6 0x140248567106a 0xb7436282cd072e 0x121c1b18003002a) (w 0xf8421684d708aa 0x117a002c01f001a 0xffc1f485c708fe 0x32b43d7819501ae)) (q (w 0xb242d484d71502 0x16c200dc2d70f62 0x115c288801b0fd6 0x6e016863d0dce) (w 0x6a422184051a91 0x172016c2d704ca 0x184400d402f8156 0x18f4020838d090e))) (q (q (w 0xf7c1f084550006 0x75468f846c8093 0x1db40dc848b03ca 0x173c16b807700be) (w 0x18e4017405d995a 0xa84678869900bf 0x174257407f8766 0x1e5441983e109ae)) (q (w 0x1c9403f842d106a 0x115441b880b1072 0x17a02ec43b090e 0x122c152803919e2) (w 0x148423683cf03aa 0x10ec02e83b51a12 0x10b41f08455090e 0x20dc40588350f2a)))) (q (q (q (w 0xf3a01cc8390e4a 0xce425883370162 0x9bc06c857280bb 0x11b456c8b5f03a6) (w 0x17e26b8487096a 0x79c021872f0ed9 0xa940dc8ce5041a 0x17c18081d50916)) (q (w 0x115421d803900ea 0x173c41a87950ee6 0x17425780f90ace 0x10b426b8833195a) (w 0xc00a804107c2 0x7c002804907be 0x49201cc00d085a 0x18b413a86290b7a))) (q (q (w 0x2b342e585c7035a 0x114143809907f6 0xce419b83cf0916 0xa3a020c3df0646) (w 0x1da40f182a50372 0x32b425b82bd060a 0xf9c236804100fe 0x16cc69a841103a2)) (q (w 0xe342d48a9b152e 0x2c6440587250072 0x20dc41c87e30f2a 0xf7c02488351066) (w 0x10b426b801f000a 0x34243845507c2 0x1600180150876 0xf8c57782910f5d))))))) (q (q (q (q (q (q (w 0x2452006c9e3057e 0x344a181cf0516 0x209c405872519ba 0x1b2c40f8825103a) (w 0x11c429985b70ca2 0x250a00fc6c50756 0xe648a88fb03aa 0x7c1a183450662)) (q (w 0x255c4968b0d0aca 0x9a00fc4650b16 0x9e420830700d6 0xc63d851f003d) (w 0x73c4a1401f802a 0x147c4ab8ee3001a 0xcec365881f103a 0x31ec2c5801f05ba))) (q (q (w 0xc2db8651002a 0x111a006c53308ca 0x360068567161a 0x149428f86f90071) (w 0x7e41a8a7711de 0x1802006c015001a 0xeac0188b9b039e 0x73c48b403192b2)) (q (w 0x41258945054a 0x1c9401884db0a56 0x20744138a7713c6 0x198432886cb103e) (w 0x2512018c9590756 0xd0c1988917039e 0x1b2c52380308073 0x344c8897b0072)))) (q (q (q (w 0x1400180150b6e 0x147c626400d8ca2 0x35ea006c00d1b7e 0x7e00f80318a3e) (w 0xc8c47e80e51289 0x1524365852b0df2 0x256459f883514ee 0x16d200fc01f12f6)) (q (w 0x172a01cc08500b2 0xb1c1fd82ef19ce 0x133c5188243058a 0x154208850109fe) (w 0x17542e985b302ea 0x67c48a84af125a 0xcec4ab8bdf12fe 0x202c47786cb0a3e))) (q (q (w 0x20dc3f18b1914ee 0xc62998031106a 0x3b74110850b018d 0xfec56683f104c2) (w 0x74426786430486 0x1b1402281750822 0x23f44a28a9b152e 0x1f8c58c892f122e)) (q (w 0xcec1a183450662 0x2cfc53f88350646 0xc44ac898d0756 0x54006801f18ba) (w 0x1c9a006c0050006 0x7e23680cd0146 0x6142e68ad30379 0x16c02c84050c6e))))) (q (q (q (q (w 0x16bc187879b022a 0x140c5f4829d0f26 0x7c3ef87a50a42 0x29c1d584d7090e) (w 0x11b406687570ebe 0xc62d68460803f 0x278c10087271a1a 0x10623680cd014e)) (q (w 0x1e941ee85210309 0x125c013813b0082 0x135c00f8203054a 0xe342db865107c2) (w 0x11c42c58b0d0cb2 0x1d5c05383ab19b6 0x198432f846504ca 0x1dcc672401f88aa))) (q (q (w 0x35dc1ee81ad0f52 0x11042d2817f02da 0x27840fc81e70bd6 0xa94195839f031a) (w 0x1b1413e82cb004e 0xc040e784970916 0xe342db8455002a 0xc00f84710006)) (q (w 0xeac66d86590ca2 0x1dac0538b0d0aca 0x198432f84650592 0x2ebc196401f88aa) (w 0xd041e7404182a6 0x73c16d848b0093 0x1b14013839f0082 0x11c400f80b307be)))) (q (q (q (w 0x29c1d5801519b6 0x19641c685b70ca2 0xc200fc00308aa 0x11b43a28d0d0b5e) (w 0x363a013c795019a 0xd2c0fb82f70e76 0xa941ec8381095e 0x125c24586c50596)) (q (w 0x135c22a8027039e 0x29c1d5842d07c2 0x74418840278b6e 0x16b404584610452) (w 0x1142fe8d8f0b5e 0x54c19680410e8a 0x135c05380cd08da 0xf7c191879507c2))) (q (q (w 0x3b52018c5b70166 0x1cec1fb84f1018e 0x21046c786230032 0xa941a083cf03ee) (w 0xc40e7827d0916 0xc8c05983df0d8a 0x20d441c8725004e 0x19841c685b7003e)) (q (w 0x5432886590cbe 0x10b422a80050006 0x33c4064401f801a 0x832013c2a118a2) (w 0xfb41528b010b86 0x1cac3ac8043004e 0x16a42d680d9061e 0x1d14686807b0332)))))) (q (q (q (q (q (w 0x121c066846d15be 0x20d43ca87730756 0x20e439288371016 0x1eba013c0a7167e) (w 0x16a454b85b3007e 0x121c101808d071a 0x20cc21683e109ae 0x115459f88351632)) (q (w 0x128451640318602 0xbc1ae86e10ada 0x33c431686390702 0xa94580869f07b2) (w 0x121c24b848b0d8a 0x202c419879f0756 0x2cfc41c8725106e 0x1fa01fc455014e))) (q (q (w 0x9c01f803100ea 0x135c24380150876 0x20dc405842d07c2 0x7c59f88390e4a) (w 0x3422a8005014e 0x8ac0e28c38804f 0x23a018c08b0452 0x18a4566844d0202)) (q (w 0xe342fe80310c4a 0x1142d385a91082 0x54c19687450082 0xc619180cd072a) (w 0x17f40f981350a95 0xa84607403f8b6e 0x1db40de81e31446 0xbbc003875d0f8e)))) (q (q (q (w 0x1ebc5f282c5058e 0x2a5c2d980551a6a 0x80c01f838d0b52 0x1f8c41984870876) (w 0x20dc40588351632 0xfe1808455167e 0xfdc1ce856f05ed 0x13c443b80c70746)) (q (w 0x122c2db827d0032 0x156a00cc2cb0d8a 0x34d43d784c7058e 0xe342d485b318d6) (w 0x2ac1e7862d0032 0xa941a08b010d3e 0xc401f84970916 0x2c6440580270646))) (q (q (w 0x2cfc41a8833106e 0x10b405384d7003e 0x34243845507c2 0xc00a843b000a) (w 0xe5c0308e6e800b 0xe3c017400d8d8a 0x215200cc2a10506 0x16c031401f838a)) (q (w 0xe92013c265005a 0xea43d74005800a 0xa9c0488936805b 0xc30885cf0102) (w 0x159428c4031800a 0x34c54c838b0822 0xf6a01fc02303b6 0x3752021c3dd04ae))))) (q (q (q (q (w 0x14ac021818500ae 0x9943c08757007e 0xc44d3866700ee 0x29144f18725063a) (w 0x209440e88270fde 0x260c00280030d96 0xc64a68f430ca2 0x24dc48f81b91851)) (q (w 0x173c040803d054e 0xc00286510c22 0x1914025403f802a 0x6e410e404383fe) (w 0x247c0d3834b126e 0xfc4d3851d03de 0x2a0452e8a45063a 0xc440f8825103a))) (q (q (w 0xc00a86510d96 0xc64c18867000a 0x277407789e1049d 0x2c2c042403f8856) (w 0x2a6c4fa87af04aa 0x1edc01f89a70b52 0xb4c16489370ed6 0x36547a183b300d2)) (q (w 0x1fbc52286e9074e 0x20742b2856b1502 0x1b2c542881f104a 0x136427e80150876) (w 0x260c00180050086 0xd8418d40318062 0xa6401e806905a6 0x19441d38f43134e)))) (q (q (q (w 0x2a143758aa517ba 0x207424f8569148a 0x5402186cb0062 0x2532018c0050006) (w 0x27745b2824f13c2 0xb201fc42b0b6e 0x253410882bf077e 0x1472016c96110ce)) (q (w 0x18ec23c8a111dae 0x35242e58259035a 0xb1c362830507fe 0x8043d78937056a) (w 0xb5c26c87c117ca 0x2a044c1886709b6 0x199c4138725103e 0x1b2c40e8a450dd2))) (q (q (w 0x1b1444e404b8b52 0x11a424e805781da 0x81403c83db0a2a 0xb402582411736) (w 0x194401f89a70b52 0x1c9458686e90aca 0x20744138a4513c6 0x13f430886cb103e)) (q (w 0x291453389611306 0x1b2c018881d0a0e 0x26ec00a8003000a 0xd140198936805b) (w 0xb429e833b0686 0x1544117402d800a 0x1bc01584d9080a 0x18b409d8453178a))))))))) (q (q (q (q (q (q (q (w 0x7f43128d8f0c56 0xae2db85f103a2 0x14c4a188490135 0x194437386e90762) (w 0x2a0427e843b0056 0x202c40f879f0f9e 0x1d4c1b1882514ba 0x90413287c705ae)) (q (w 0x291402184570396 0x10ac01686cb103a 0xc002809d0102 0x164c4ee402b802a) (w 0x10ac4f08c59049e 0x194441080ee8063 0x20401582d30062 0x1b2c40e8a450b6e))) (q (q (w 0xae0018005002a 0xa8c09e883f0e41 0x80c295824b0d2a 0x278c40f8a8114ee) (w 0xb243b582d70ebe 0x207452284570482 0x1b9432c81cb0d96 0x33c422180208067)) (q (w 0x1c94019891b054a 0x72c1208265104e 0x2a9c40e8a4508ae 0x1964365881f1502) (w 0x3541d040218dca 0x2b6468f8121061e 0xadc2078093183a 0x10744a480211266)))) (q (q (q (w 0x2a1c32c8c4d0dca 0xb5c413872513c6 0x115c12082c90f6e 0x2a9c0e5881d148a) (w 0x86365881f1502 0xce01380390f5d 0x250c2d48a9709b2 0x8437483b11e82)) (q (w 0x1dac41287ef1016 0x90413287c70592 0x2a0455384570396 0x2074522838b103e) (w 0xcfa010c4fd0d96 0xc5425f8071159a 0x2afc265842701d2 0x1a41e183c10022))) (q (q (w 0x64c75f403985a6 0xa649980291236 0x1b2c3b585650072 0x13ea01fc4d90602) (w 0x4fc22e804b87fe 0x1642a985370a6a 0x313426c803f015a 0x1f3c21d86510cb2)) (q (w 0xd8c412880b0f3e 0x90416482d70f62 0x72c40e8a4508ae 0x1b2c40f8a81154e) (w 0x9545948084807f 0x24b42ea8a9d009a 0x20943f78bdf12fe 0x2a9c16487b70ed6))))) (q (q (q (q (w 0x14e365881f1502 0xc043b580290d95 0x2a5a014c4d90aca 0x136401485a90066) (w 0x1ba41d3806900a6 0x13f421d803f0dce 0x1dac41287ef1016 0x90413287c70592)) (q (w 0x207452284570396 0x1b2c40f8a81154e 0x10ec01580210602 0x10c00a802d0c22) (w 0x297a010c003000a 0x7442f880a10922 0x24f449281b919ca 0x10ac2db8081013a))) (q (q (w 0x1b2c4128a5d005a 0x262400a8003000a 0x4fc27d40298042 0xc142a983ff0a6e) (w 0x2a04085809f004e 0x202c40f879f0f9e 0xae32d84d9104a 0x2a0403084a305ed)) (q (w 0xce1cb86c5103e 0xa94011815d07b9 0xac1d78033124a 0xad415b82c1127a) (w 0x1c9440f87af0f32 0x16a426c8873104e 0x1b2c41287ef0a86 0x262402184fd0876)))) (q (q (q (w 0xb401489ad12a6 0x8400a8003000a 0xe5c03085a28067 0x14ac49e890b0d8a) (w 0x13643d782b5056e 0x249440f8a810b52 0x1fbc4a980331642 0x10c4c486cb104a)) (q (w 0x26b42d48003000a 0x164a019c0210052 0xe603480390782 0xa940b782e302bd) (w 0x14ac48581ef124a 0x1ebc20782bd0056 0x209c392881f09fa 0x16a426c88730d96))) (q (q (w 0xe449e803f8cba 0x2624021843b0ca2 0xec3484053935a 0x349c1e08357008e) (w 0x36034800d0072 0x2afc1908aa3049d 0x297c16980e91396 0x138c54d81d10822)) (q (w 0xa44d6803300a6 0x1fbc01680211312 0xc00286cb104a 0x14ac1254021802a) (w 0x22e44a1890f054a 0x17c4069820503a2 0x16dc01e8a7913ba 0xa632884570856)))))) (q (q (q (q (q (w 0xafc1df852b0001 0xa44ae8c4d1292 0x278c40f8a7709fa 0x29fc365881d148a) (w 0x11ec456821b0aca 0x6365881d148a 0x30fa014c5b70061 0x158c28a846900ae)) (q (w 0x1594238820500f2 0x257440e8a45161a 0xce0f7891a8063 0x14ac1258901054a) (w 0xa46268edb0062 0x115c53b86510cb2 0xc6365881d148a 0xee01482f114f1))) (q (q (w 0x104428c80e91cb5 0x35ec2b2803b0bba 0x1fbc0188b3f0dce 0x1b2c40e8a45104a) (w 0xc002802d0002 0x192000c021002a 0x13642bb40318856 0xafc40f87af09aa)) (q (w 0x26b42d480d312ce 0x2bbc4c486510062 0x259c4a98b5d03a2 0x20744f180210002) (w 0x5400180050d96 0x15e33f859280a7 0x139a02dca790062 0x2a6c208851916b6)))) (q (q (q (w 0x14c02d89ad0b52 0x2bbc5ae80d303a2 0x1fbc40f8953057e 0x1b2c40e89e3104a) (w 0x262400a8003000a 0x14e010800112ce 0xa601480570075 0x3b463086d71e09)) (q (w 0x175c237851508d2 0x11c410284e700f2 0xb0c14b83d48077 0xac0ac852b1216) (w 0x8043d7893d058e 0x207440f84fd007e 0x16a44b388730d96 0x194401d84d90cba))) (q (q (w 0x844c4802d0876 0x140298029135a 0xae00080150006 0x1ebc2358d2714bd) (w 0x74440f85a909b2 0x8142738512807f 0x2a6c208803f00af 0xa44d6802b09c6)) (q (w 0x84000898900a6 0x1436588250fde 0xbda000c0150006 0xb341cb87a1003e) (w 0x45c17e401f8d8a 0x77415083e5005e 0x8616382c50ae2 0xae2b484a90a69))))) (q (q (q (q (w 0x842b581191415 0x86402a80218056 0xbe54e8a97058e 0x1d143cf880b0e4a) (w 0x20dc41c87e31632 0x86c49f88351066 0x19642d484d9003e 0x33c4208949044e)) (q (w 0xcb44a188490082 0x10ec4a9839502a6 0xc8c016801509fa 0xcc41a18003000a) (w 0xcc480403f8002 0x1f8c18b800c8067 0x1ba42c988350a32 0xe41d38b690782))) (q (q (w 0x7bc5eb400d80d2 0xa40064053869e 0xec30d8226801b 0x7bc47b403b80f2) (w 0x2a9c017405d9222 0x1d143cf880b0e4a 0x20dc41c87e31632 0x17459f88351066)) (q (w 0x13f421d8659001a 0x136401480330b52 0x7bc485400d87fa 0x14c01d800d0ba2) (w 0xd0c1a28331007e 0xb400a80050006 0x2b5468f40018002 0xf7c0e882a50372)))) (q (q (q (w 0x27404080310916 0x85c3288659071a 0x15a42b583a0801b 0xadc60e8d1f02a2) (w 0x122c1ef81b903a6 0x1364243809d0102 0x20d43ca878b07c2 0x3437488390e4a)) (q (w 0x10c00a845508da 0x12d410b8003000a 0xffc039402d8002 0x16a413281dd0eba) (w 0x44c2bd85c6805f 0x14d4505822507ca 0xadc015802f0ad6 0x1d143cc821900aa))) (q (q (w 0x78454e8a9703be 0xb41c685a91e5e 0x2c643cf880b0e4a 0x20cc41b88390fc6) (w 0x136400686e9106a 0x1427e843b0086 0x85c24380150006 0x11b425a83e108aa)) (q (w 0x21c078400d8002 0x92c12782af01f2 0x15943ca85190a26 0x2c7c5ae80b9054a) (w 0x7440fe84970916 0x19443308031007a 0x29c10b846d08aa 0x16a016c42b019a))))))) (q (q (q (q (q (q (w 0x20d40e8879501c2 0x11b401686e915be 0xb606680a7042e 0x34c20884e70a31) (w 0x1d145778a9d09b2 0x303441a87951632 0x334016838d0b52 0x12d4236800d014e)) (q (w 0x85c00a80050006 0x3600083e108aa 0xc54127811d05f1 0x15f455f851301d2) (w 0x1a401c84c316d2 0xb4c01486c5072e 0x31d422b8570805b 0x15ac112402f8482))) (q (q (w 0xac27d80190ae2 0x1c945ac8a9d0432 0x1f4458c879f1016 0x20cc41b88390fc6) (w 0x136432c802f106a 0x12a00cc2bd0576 0x115c013801d0aa6 0x20dc404824118ea)) (q (w 0x1fbc58c8a810f9e 0x2fc00c8a970fd6 0x121c24581ef079e 0xaf415d84d90602) (w 0x940dc8a328033 0x196415d80190012 0x307401340098b52 0x15ac3ef878708ae)))) (q (q (q (w 0x1c9c40488350ad2 0xf7c00487451462 0x10ec02184d9005a 0x16a41f08455090e) (w 0x82004c029071a 0x20cc3cf87e30432 0x20e439288371016 0x20d458c8a97153a)) (q (w 0xb1c26c8659167e 0x11c5b9869e8033 0x6410182a506ae 0x2f943a283df1a4e) (w 0x74402a805709b2 0x202c54e8a970822 0x20cc41b87e31632 0x240538b3f106a))) (q (q (w 0xa41c686590b52 0x13f421d800d0602 0x121c00a8003000a 0x41f08455042e) (w 0x3345f0821a8013 0x7c32c85a909b2 0x33c420838d044e 0xe540a9832d0082)) (q (w 0x85c0028003002a 0xc8c00083e108aa 0x7bc245400d8012 0x7619c8337079e) (w 0x15469380490031 0x1d144058a9703a2 0x20d441b87e31632 0xb426c80a7167e))))) (q (q (q (q (w 0x16a400e83df0076 0xc04014838d0cb2 0x11541f08009001a 0x13f40008487042e) (w 0x5421d8003000a 0xe17980368003 0x252000c7090001 0x2094405881f0fea)) (q (w 0x372002c81d148a 0x1bfc00040098e9e 0x10ac186828c8003 0x692006c67b0b6e) (w 0x563a582d701ba 0x1200cc5fd1739 0x207c540862f19aa 0x761028bfe800b))) (q (q (w 0x347200bc4e7002d 0x44c3401f8002 0xc4c012c01f0043 0x19d42c640278002) (w 0xae24885f5006a 0xb627382050a29 0x25da019c0010a35 0x9c29380330056)) (q (w 0x9e00089870002 0xc4a01ac0010315 0x24ea013c001004e 0x1bd400140378002) (w 0x42d4886f1246 0x80c14280128007 0xb201cc2b70006 0xe44a880e90482)))) (q (q (q (w 0x42d4854d056e 0x254429d80148073 0x137419984e7003a 0x153401c87af09b2) (w 0x103c3f78a4513c6 0x207c412881d1502 0x13f419d80f90d96 0x26ac00085a910de)) (q (w 0x7c01980011382 0x5601a8027006e 0x13442d2845b0a8d 0x14e200ec20509ce) (w 0x5200fc1290c82 0x418980210e06 0x291403e8004802b 0xa40c54027903a))) (q (q (w 0x1b2c01389b30066 0x400a833b1372 0x1db463b81e4804f 0x307413280770342) (w 0xadc68f853b14ce 0x115c01389510266 0x103c52289e30912 0x207c40e8a81150e)) (q (w 0x21bc4dc89c10d96 0xdc19d85cf002a 0xadc18640278002 0x7340aa8a7912a2) (w 0x24244bb857f0856 0x278c29585270a36 0xcec00086cb103a 0xa013c02706de)))))) (q (q (q (q (q (w 0xee4026802f0406 0x15341d883b50036 0x1ba400285a9012e 0x26ac59f85791c36) (w 0x103c1e689b91382 0x207452288250fde 0x1b2c40f8a81154e 0xe000893b0676)) (q (w 0xf1407482df1ba5 0x146c4a889090afe 0x259415a82b70a56 0x26ac2d48d9d0e4e) (w 0x1b2c40e80c509b2 0xc1b7833b0002 0x44c38015004e 0xc4a001c0010626))) (q (q (w 0x5a41e540058002 0x31fc13f84ab0816 0x392408481bf15fe 0x5600086931366) (w 0x248a00dc00112c9 0x432640278002 0xde0008994805f 0x270201cc00112ed)) (q (w 0x44d5403b8002 0xfe00089b8807b 0x2542020c0011211 0x44d940438002) (w 0x126000886e808f 0x390a025c00113c9 0x4717404d8002 0x1560008e4880a7)))) (q (q (q (w 0x3a3202dc00117e1 0x473f405d8002 0x186000849a80bf 0x1022031c0010d45) (w 0x431040658002 0x1ae000813280d3 0x422037c00104d5 0x41a840718002)) (q (w 0x6000806680e7 0x134421580ff1bc5 0x2e1e1800a80cf 0x1d601b851f0041) (w 0x1e610284e717fd 0xda03dc3bb1a29 0xb74001407d8a46 0x108c78280ec80ff))) (q (q (w 0x15c016835f084e 0x13d4016c2050bae 0x30a02bc62d00f2 0x18ec1ff8059090a) (w 0x1d243fd82c7060a 0x51c10087af05ae 0x96402b84d900f6 0x1f3c54080210092)) (q (w 0x3dc4138725103e 0x16a441287ef0a9a 0x2cfc02e8cff14fe 0xf4365881d148a) (w 0x12e4320405780fe 0x7603c802d003a 0x7426c807b063d 0x15c6a483ff00d2))))) (q (q (q (w 0x12c02f8b3f00ba 0x1fbc52280f70a9a 0x207c412881d1502 0xec00d80490d96) (w 0x7601e85a90042 0x2e8c53383bf0771 0xafc52289e3114a 0x20743d784d9076e)) (q (w 0x16a415f86cb103e 0x6c01d80210086 0xcc00e84fd007a 0xb607e8002803b) (w 0x12e01c85270041 0x8436584d917b5 0x3140168043057e 0x12c00e803d0036))) (w 0xec0250066 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14832476251),(1,180),(2,120),(3,1823994135250616324),(4,14757782585029880373266),(5,7932942225992777613471),(6,51512757433016063114197363508975689778),(7,70125630542933125896675481),(8,13825851550),(9,1085478024403820697),(10,115465772819316570627907674),(11,127008023060570),(12,8781708652006201696425),(13,1523770),(14,126456320434232),(15,1085496715363180634),(16,84),(17,4464575970687882436630),(18,1245305),(19,1376296),(20,1058472920455127223),(21,1085494518219350169),(23,130307833036972),(24,8781708652006201696422),(25,214),(26,13422764117),(27,1753174),(28,1638472),(29,2080894),(30,1884262),(31,1966192),(32,1245208),(33,1490998),(35,1917034),(36,5),(37,1638521),(38,102266796236863),(39,9408879927317388181657),(40,968374537346687129),(41,16108044397),(42,195729177788484),(45,13208922725544896036991),(48,131957301944492),(49,1657456615542866028),(50,1917027),(51,72846340961485183151317144),(53,17047142463),(54,13691617436),(55,1080982120820498535),(56,1630435022207967274),(57,131957100445752),(58,1753209),(59,222656339492894),(62,14362288201),(63,53),(65,1148544913002455223),(68,999917328266444953),(75,210015244574767),(84,15503630488),(98,2089050),(99,873797844385079445),(103,1040449724912836761),(111,7158066371160383324296),(127,1040453574143320233),(128,1062978719843999914),(135,1058449279075770522),(173,215509514051639),(181,828749753013706888),(205,140201558532283),(222,10773132750418941878306),(229,4686017992405652463672),(230,1148544913002537143),(236,1085494518219350070),(245,8892235967670567379097),(253,1071986469458370723),(288,210015244476447),(293,1039908019752078870773143814168),(295,14430134434),(297,220457316237342),(301,1441185969377484837),(342,72846340749793457857699976),(353,968378385771700377),(364,1148547113099444398),(383,14362787894),(386,1769950939722170372),(388,38093843438654374718953128914679971847347213058094),(405,14161297498),(410,13578415989046484197455),(456,22971841336692315527544836),(476,3505286745255513014302),(478,1071986469458436186),(532,1085494517682479240),(551,72241878047169870420320392),(555,210015244656687),(571,1053963822464254043),(601,140203773485214),(644,8458651263486426340319734364782633),(674,999913477022883930),(686,14832672962),(712,1058472920455176361),(718,519993456080634109459912925334),(732,8707921672961913077850),(755,23576488700429018706722820),(800,132507057873052),(826,132507192058014),(914,3547457),(915,227055728476210),(972,1878054926387961875),(983,229254751731762),(1015,3481959),(1018,3416427),(1029,3481969),(1055,107605171330660042675683368),(1062,1603340847884378153),(1263,1720444884026351671),(1265,3383607),(1297,195720318345252),(1314,3383679),(1331,210015244378174),(1339,3449209),(1343,4686017992406457630776),(1344,3416421),(1356,196819494158374),(1365,210015244501047),(1424,13208364209366475661353),(1433,1035950524204638402),(1440,127008492937411),(1443,1657386792527724585),(1446,1085496718316462281),(1485,210015244001311),(1491,71939609662749818444439754),(1494,4685914399168258334775),(1495,905323042246467737),(1499,1058450378587398298),(1530,7932955736791659724953),(1531,11806461204855593074729),(1544,14093884491596361588791),(1555,1950092727270375456),(1599,1720444884228071486),(1614,112162871140533),(1645,1720444882751512638),(1656,1441185969377509405),(1658,1062978720179380399),(1683,968374537346662553),(1684,11437553315291949621286),(1700,195720318345284),(1709,70126220762172394527023240),(1766,7933005280234777591958),(1768,72846562344937562890952873)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2438096 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x4633a8dd10021 0x109400880c701bd 0x1140098d5b0852 0xc26885f506aa) (w 0x114424c802e8023 0x13441aa8045055a 0x5c019402d8006 0x15945d64017803a)) (q (w 0x764015806500ce 0x136428f8037169a 0x742fa80170042 0x102017c03b0036) (w 0xbc02540578a5a 0x31fc1b287ae805f 0xfc023806500e2 0xa401940598fea))) (q (q (w 0x7401084d900b2 0x291440f803b0036 0x5c01786cb103a 0x74401880368053) (w 0x34a466d80470ca2 0x10c0268c1113be 0x29144f180170052 0x6c00e86cb103a)) (q (w 0x12c017803f0076 0xa60e68032802f 0xe404182c300ad 0xa401c807d0006) (w 0xbe38180168053 0x82018c0a90005 0x19402a87af09e6 0xafc5408031001a)))) (q (q (q (w 0x7400b80290086 0x20744f1881f0036 0x12c019802f0d96 0x5e1a18026801b) (w 0x3a00dc3310085 0x3e00180130c06 0xb200ec33105fd 0x17dc5d780110c82)) (q (w 0x147c01b40118006 0x6c001802100a2 0xd140204029801a 0x3400b800d0052) (w 0x327431f85b8801b 0x7c123810f0b7e 0xa7c61340298006 0xec4354882702fe))) (q (q (w 0xbfc22786cb0b4a 0x7ac007801d1666 0x126400983eb0022 0x2ebc03684d108a2) (w 0x180c1aa8045055a 0x4c1f5855d0006 0x180c268804508a2 0x147c00789968023)) (q (w 0x8401a80111312 0x3a40058dcc801f 0xd2c1668d2717ea 0x34019800b8006) (w 0x34c195859c8023 0xa4320801f077a 0xb3401e805b0046 0xc0218027001a))))) (q (q (q (q (w 0x4c01580328027 0x134441287ef0a8a 0x159437486510022 0x1b2c40e8a450dd6) (w 0x1e640044013802e 0x25c2d4802304a6 0x1d42b3802b007a 0x299c37580130482)) (q (w 0x3e4008806b0086 0x2074522881f0076 0x3c00b80270d96 0x1c0c01080350042) (w 0xe1aa80028013 0xe42007c07f0379 0x2c025401180fe 0x5ac5db400b801a))) (q (q (w 0x7ec34084b30336 0x15fc00180450112 0x2e00580328007 0x1ba432880190095) (w 0x540358a7f007a 0x291454080c50076 0x207c3fa803f103a 0x24005801b0d96)) (q (w 0x1a5412540138066 0xec03584570dd2 0x6c004803f01f2 0x5640e8a4514ee) (w 0x8429380030071 0x1b2c0098015001a 0x24029800b0036 0xc22001c0330c5a)))) (q (q (q (w 0x1d8c3b680ff107e 0x159401e86510546 0x29fc374824b00ee 0x90422b8aab0396) (w 0xfc07c803b00d6 0x207c5408a770086 0x1b2c40e89e3148a 0x80c004800b0036)) (q (w 0x4c01084d90006 0x56c12d800e802b 0xb0400383050ec6 0x3524393879907fe) (w 0x2a042d483351446 0x16440cd86fa800f 0x33c039867b0afe 0x136400a8007007a))) (q (q (w 0xfc024800d0042 0x202c40e881f0086 0x209c39288250fde 0x24005801b0d96) (w 0xcc00180130406 0x2fdc67880108007 0xa94024800d06c6 0x2c82003c009007e)) (q (w 0xb62007c5a900de 0x179c284401199ea 0x2a6401b865b082e 0x16a40ed800f1642) (w 0xeb41d78011007a 0x18e400383a700d6 0x3431680530c6e 0x207c021803f0092)))))) (q (q (q (w 0x20744f188250fde 0x6c36588270e4a 0xc01380090016 0xf745cd83b8801f) (w 0xec03584571556 0x92a008c043018a 0x4e01d806b08ae 0x21346a48481000d)) (q (w 0x1841238100800f 0x435c824f08ee 0xf45a0804f174e 0xf740bf85a5000e) (w 0x1bec1d383c70336 0x13f400880130afe 0xa9400d80f9001a 0xcc2608009007e))) (q (q (w 0x18c5a38651094e 0x1c940018027001e 0x29dc540880b148a 0x207c412881d104e) (w 0x6c004803f0d96 0x280250016 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h50 h52 h58 h59 h61 h62 h64 h106 h112 h114 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2438096 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R u1 Z15 1),(R u1 Z15 1)⟩,Z949,(R u50 Z1705 50),Z2691⟩,⟨⟨(R u71 Z309 71),Z3946,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1126 7),(R u6 Z1918 6),Z2846⟩,⟨⟨Z554,Z4026,Z554,Z554⟩,Z1322,(R u44 Z2175 44),(R u128 (R u112 Z3296 112) 128)⟩,⟨⟨(R u32 Z745 32),(R Z4118 u106 106),(R u32 Z745 32),(R u32 Z745 32)⟩,Z1481,(R u112 Z2415 112),Z3550⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3860,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z998,Z1773,Z2745⟩,⟨⟨(R u1 Z379 1),Z3968,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u32 Z1172 32),(R u7 Z1962 7),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z609,Z4045,Z609,Z609⟩,(R Z1374 u123 123),(R u44 Z2227 44),Z3333⟩,⟨⟨(R u65 Z828 65),(R Z4138 u62 62),(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1528 u96 96),(R u128 (R u112 Z2477 112) 128),Z3602⟩⟩,⟨⟨⟨Z162,Z3904,Z162,Z162⟩,Z1041,Z1831,Z2783⟩,⟨⟨Z440,Z3984,Z440,Z440⟩,(R u57 Z1231 57),Z2011,(R u121 Z2973 121)⟩,⟨⟨(R u6 Z644 6),Z4065,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1392 32),Z2315,Z3385⟩,⟨⟨Z873,(R Z4167 u62 62),Z873,Z873⟩,Z1571,(R Z2537 u114 114),Z3663⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3928,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1089 70),Z1880,Z2815⟩,⟨⟨Z503,Z4007,Z503,Z503⟩,Z1274,(R u57 Z2080 57),(R Z3209 u125 125)⟩,⟨⟨(R u7 Z695 7),Z4086,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1427 u96 96),(R u112 Z2371 112),Z3491⟩,⟨Z916,(R u1 Z1644 1),Z2627,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3828,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z975 u52 52),(R Z1742 u114 114),(R Z2695 u114 114)⟩,⟨⟨(R u71 Z313 71),Z3950,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1139 71),(R u6 Z1925 6),Z2853⟩,⟨⟨(R Z576 u108 108),(R Z4030 u62 62),(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1344 u59 59),Z2185,(R u128 (R u112 Z3304 112) 128)⟩,⟨⟨(R u112 Z778 112),(R Z4122 u106 106),(R u112 Z778 112),(R u112 Z778 112)⟩,Z1486,Z2420,Z3564⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3866,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1002,Z1778,(R Z2751 u125 125)⟩,⟨⟨(R u65 Z396 65),Z3972,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1190,(R u7 Z1971 7),Z2908⟩,⟨⟨Z616,Z4049,Z616,Z616⟩,Z1378,(R u44 Z2238 44),Z3351⟩,⟨⟨(R u65 Z837 65),Z4155,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1535 32),(R u57 (R u50 Z2490 50) 57),Z3616⟩⟩,⟨⟨⟨Z189,Z3909,Z189,Z189⟩,(R Z1051 u69 69),(R Z1847 u108 108),(R Z2801 u114 114)⟩,⟨⟨Z453,Z3988,Z453,Z453⟩,Z1237,(R u112 Z2039 112),Z3052⟩,⟨⟨(R u70 Z664 70),Z4071,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1403,(R Z2326 u125 125),Z3412⟩,⟨(R Z894 u114 114),Z1576,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3690⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3932,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1097 70),Z1886,Z2829⟩,⟨⟨Z510,(R Z4011 u62 62),Z510,Z510⟩,(R Z1292 u58 58),(R u121 Z2104 121),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z706 7),(R Z4102 u106 106),(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1451 u61 61),Z2396,Z3500⟩,⟨Z925,Z1661,(R Z2641 u123 123),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3833,(R u65 Z26 65),(R u65 Z26 65)⟩,Z981,Z1746,Z2700⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3956,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1148 71),(R u70 Z1941 70),Z2857⟩,⟨⟨Z580,Z4034,Z580,Z580⟩,(R Z1348 u59 59),Z2214,Z3318⟩,⟨⟨(R u1 Z798 1),Z4128,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1506 u62 62),Z2425,Z3572⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3881,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1022,Z1786,Z2757⟩,⟨⟨(R u65 Z408 65),(R Z3976 u62 62),(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1214 u96 96),(R u71 Z1994 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z625,Z4054,Z625,Z625⟩,(R u32 Z1382 32),Z2278,Z3372⟩,⟨⟨(R u50 Z849 50),Z4159,(R u50 Z849 50),(R u50 Z849 50)⟩,(R u32 Z1541 32),(R u57 Z2499 57),Z3623⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3916,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1063 6),(R Z1851 u108 108),Z2806⟩,⟨⟨(R Z473 u106 106),(R Z3994 u106 106),(R Z473 u106 106),(R Z473 u106 106)⟩,(R u121 Z1252 121),(R u112 Z2054 112),Z3093⟩,⟨⟨(R u70 Z673 70),(R Z4075 u62 62),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1410,Z2334,Z3434⟩,⟨Z898,(R Z1582 u96 96),Z2607,Z3710⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3936 u62 62),(R u7 Z286 7),(R u7 Z286 7)⟩,Z1105,Z1895,Z2836⟩,⟨⟨Z521,Z4015,Z521,Z521⟩,Z1307,(R Z2112 u106 106),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u71 Z723 71),Z4108,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1460,(R Z2404 u48 48),Z3509⟩,⟨Z931,(R u65 Z1676 65),(R Z2646 u123 123),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3841,(R u65 Z33 65),(R u65 Z33 65)⟩,Z991,Z1763,(R Z2726 u61 61)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3960,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1155 71),(R u70 Z1950 70),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z596,Z4039,Z596,Z596⟩,(R Z1370 u123 123),(R (R Z2221 u108 108) u123 123),Z3323⟩,⟨⟨(R u1 Z808 1),Z4134,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1516,(R u128 (R u112 Z2469 112) 128),Z3579⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3886,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1034,Z1798,(R u50 Z2766 50)⟩,⟨⟨Z417,Z3980,Z417,Z417⟩,(R u57 Z1223 57),(R u71 Z2002 71),(R u121 Z2942 121)⟩,⟨⟨(R Z632 u69 69),Z4060,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u32 Z1387 32),(R Z2301 u61 61),Z3378⟩,⟨⟨(R u50 Z860 50),(R Z4163 u62 62),(R u50 Z860 50),(R u50 Z860 50)⟩,Z1549,(R u121 Z2528 121),Z3649⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3920,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1073 6),Z1869,Z2811⟩,⟨⟨Z490,Z4003,Z490,Z490⟩,(R u121 Z1260 121),(R u57 Z2070 57),(R u128 Z3197 128)⟩,⟨⟨Z686,Z4080,Z686,Z686⟩,Z1417,(R u112 Z2359 112),Z3470⟩,⟨Z905,(R (R u32 Z1609 32) u64 64),(R (R Z2619 u52 52) u59 59),Z3756⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3942,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1118 7),Z1905,Z2840⟩,⟨⟨Z527,Z4020,Z527,Z527⟩,Z1318,(R u44 Z2132 44),Z3257⟩,⟨⟨(R u71 Z730 71),Z4112,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1476 u125 125),(R u112 Z2411 112),Z3521⟩,⟨Z939,Z1687,Z2681,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3825,(R u1 Z16 1),(R u1 Z16 1)⟩,Z951,(R u50 Z1707 50),Z2692⟩,⟨⟨(R u71 Z310 71),Z3947,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1127 7),(R u6 Z1921 6),Z2847⟩,⟨⟨Z556,Z4027,Z556,Z556⟩,Z1324,(R u44 Z2177 44),(R u128 (R u112 Z3298 112) 128)⟩,⟨⟨(R u32 Z751 32),(R Z4119 u106 106),(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1482 32),(R u112 Z2416 112),Z3555⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3861,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z999,Z1774,(R Z2747 u125 125)⟩,⟨⟨(R u1 Z383 1),Z3969,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u32 Z1178 32),(R u7 Z1965 7),(R u128 Z2890 128)⟩,⟨⟨Z610,(R Z4046 u62 62),Z610,Z610⟩,Z1375,(R u44 Z2231 44),Z3335⟩,⟨⟨(R u65 Z830 65),Z4139,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1531 u96 96),(R u128 (R u112 Z2481 112) 128),Z3613⟩⟩,⟨⟨⟨Z163,Z3906,Z163,Z163⟩,Z1043,Z1837,Z2787⟩,⟨⟨Z442,Z3985,Z442,Z442⟩,(R u57 Z1232 57),Z2014,(R u121 Z2976 121)⟩,⟨⟨(R u6 Z647 6),(R Z4066 u106 106),(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1393 32),Z2317,Z3386⟩,⟨Z876,Z1572,(R u50 Z2548 50),Z3665⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3929,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1091 70),Z1881,Z2817⟩,⟨⟨Z504,Z4008,Z504,Z504⟩,Z1275,(R u57 Z2081 57),Z3211⟩,⟨⟨(R u7 Z697 7),Z4087,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1428,(R Z2380 u106 106),Z3495⟩,⟨Z919,(R u1 Z1647 1),Z2630,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z976 u52 52),(R (R Z1743 u106 106) u114 114),(R Z2696 u114 114)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3951,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1142 71),(R u70 Z1935 70),Z2854⟩,⟨⟨(R Z577 u108 108),Z4031,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1345 u59 59),(R Z2196 u59 59),(R u128 (R u112 Z3307 112) 128)⟩,⟨⟨(R Z786 u96 96),Z4123,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1487,Z2421,Z3566⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3868,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1003,Z1780,(R Z2752 u125 125)⟩,⟨⟨(R u65 Z399 65),Z3973,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1196,(R u7 Z1973 7),(R u57 Z2926 57)⟩,⟨⟨Z618,Z4051,Z618,Z618⟩,Z1379,(R u44 Z2239 44),Z3352⟩,⟨⟨Z840,(R Z4156 u62 62),Z840,Z840⟩,(R u32 Z1538 32),(R u57 (R u50 Z2493 50) 57),Z3617⟩⟩,⟨⟨⟨Z190,Z3910,Z190,Z190⟩,(R Z1053 u69 69),Z1848,(R Z2802 u114 114)⟩,⟨⟨Z459,Z3991,Z459,Z459⟩,(R u121 Z1246 121),(R u112 Z2042 112),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z667 70),Z4072,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1404,(R Z2327 u125 125),Z3424⟩,⟨(R Z895 u114 114),Z1578,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3691⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3933,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1100 70),Z1889,Z2833⟩,⟨⟨Z513,(R Z4012 u62 62),Z513,Z513⟩,(R Z1293 u58 58),(R u121 Z2106 121),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z714 71),Z4103,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1454 u61 61),Z2398,Z3501⟩,⟨Z926,(R u65 Z1670 65),(R Z2642 u123 123),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3835,(R u65 Z27 65),(R u65 Z27 65)⟩,Z985,Z1749,Z2713⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3957 u106 106),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1150 71),(R u70 Z1944 70),Z2859⟩,⟨⟨Z584,Z4036,Z584,Z584⟩,Z1353,(R (R Z2217 u108 108) u123 123),Z3319⟩,⟨⟨(R u1 Z800 1),Z4129,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1512,Z2427,Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3882,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1025 u5 5),Z1789,(R u50 Z2759 50)⟩,⟨⟨(R u65 Z409 65),Z3977,(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1215 u96 96),(R u71 Z1997 71),(R u121 Z2932 121)⟩,⟨⟨(R Z627 u69 69),Z4057,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1384,Z2294,Z3373⟩,⟨⟨(R u50 Z854 50),(R Z4160 u62 62),(R u50 Z854 50),(R u50 Z854 50)⟩,(R u32 Z1543 32),(R u57 Z2502 57),Z3642⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z3917 u106 106),(R u6 Z258 6),(R u6 Z258 6)⟩,(R u6 Z1065 6),Z1852,Z2807⟩,⟨⟨Z474,Z3995,Z474,Z474⟩,(R u121 Z1255 121),Z2060,(R u128 Z3096 128)⟩,⟨⟨(R u70 Z676 70),Z4076,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1411,Z2336,Z3443⟩,⟨Z900,(R Z1583 u96 96),(R (R Z2615 u52 52) u59 59),Z3722⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3937,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1110,(R Z1900 u69 69),Z2837⟩,⟨⟨Z522,Z4016,Z522,Z522⟩,Z1312,(R u44 Z2119 44),(R u128 Z3245 128)⟩,⟨⟨(R u71 Z726 71),Z4109,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1462,(R Z2407 u48 48),Z3510⟩,⟨Z933,(R u65 Z1679 65),Z2678,Z3801⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3854,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z992,Z1768,Z2729⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3961,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1156 71),(R u70 Z1951 70),(R Z2882 u52 52)⟩,⟨⟨Z599,Z4042,Z599,Z599⟩,(R Z1371 u123 123),(R Z2222 u123 123),Z3325⟩,⟨⟨(R u65 Z821 65),Z4135,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1517,(R u112 Z2470 112),Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3897,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1035,Z1799,(R Z2777 u62 62)⟩,⟨⟨Z421,Z3981,Z421,Z421⟩,(R u57 Z1225 57),(R u71 Z2003 71),(R u121 Z2943 121)⟩,⟨⟨Z633,(R Z4061 u62 62),Z633,Z633⟩,(R u32 Z1388 32),(R Z2302 u61 61),Z3380⟩,⟨⟨(R u50 Z863 50),Z4164,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1550,(R u121 Z2529 121),Z3651⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3921,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1074 6),(R Z1874 u5 5),Z2812⟩,⟨⟨Z493,Z4004,Z493,Z493⟩,(R u121 Z1261 121),(R u57 Z2072 57),(R u128 Z3198 128)⟩,⟨⟨(R u7 Z688 7),Z4081,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1421,Z2363,Z3472⟩,⟨Z907,(R (R u32 Z1610 32) u64 64),Z2623,Z3757⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3943,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1120 7),(R u6 Z1912 6),Z2843⟩,⟨⟨(R u44 Z534 44),(R Z4021 u106 106),(R u44 Z534 44),(R u44 Z534 44)⟩,Z1319,(R Z2142 u58 58),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 Z732 71),(R Z4113 u106 106),(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1477 u125 125),(R u112 Z2412 112),Z3522⟩,⟨Z942,Z1693,Z2682,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3826,(R u1 Z17 1),(R u1 Z17 1)⟩,Z952,(R u50 Z1710 50),Z2693⟩,⟨⟨(R u71 Z311 71),Z3948,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1129 7),(R u6 Z1923 6),Z2849⟩,⟨⟨Z561,Z4028,Z561,Z561⟩,Z1333,Z2181,(R u128 Z3301 128)⟩,⟨⟨(R Z761 u48 48),(R Z4120 u106 106),(R Z761 u48 48),(R Z761 u48 48)⟩,(R u32 Z1483 32),(R u112 Z2418 112),Z3559⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3862,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1000,Z1775,(R Z2748 u125 125)⟩,⟨⟨(R u1 Z385 1),Z3970,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u32 Z1181 32),(R u7 Z1967 7),(R u128 Z2896 128)⟩,⟨⟨Z612,Z4047,Z612,Z612⟩,(R u32 Z1376 32),(R u44 Z2233 44),Z3339⟩,⟨⟨(R u65 Z832 65),Z4153,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1533 u96 96),(R u112 (R Z2483 u108 108) 112),Z3614⟩⟩,⟨⟨⟨Z187,Z3907,Z187,Z187⟩,Z1045,Z1841,Z2788⟩,⟨⟨Z448,Z3986,Z448,Z448⟩,(R u57 Z1234 57),Z2023,(R u121 Z2979 121)⟩,⟨⟨(R u6 Z650 6),Z4067,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1394 32),(R Z2323 u125 125),Z3388⟩,⟨Z882,Z1573,(R u50 Z2551 50),Z3668⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3930,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1093 70),Z1883,Z2823⟩,⟨⟨Z506,Z4009,Z506,Z506⟩,Z1277,(R u57 Z2083 57),Z3231⟩,⟨⟨(R u7 Z701 7),(R Z4088 u62 62),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1439,Z2382,Z3496⟩,⟨Z921,(R u1 Z1653 1),Z2632,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z977 u52 52),(R (R Z1744 u106 106) u114 114),(R Z2697 u114 114)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3952,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1144 71),(R u70 Z1938 70),Z2855⟩,⟨⟨(R Z578 u108 108),Z4032,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1346 u59 59),Z2207,(R u128 (R Z3312 u96 96) 128)⟩,⟨⟨Z792,Z4126,Z792,Z792⟩,(R u32 Z1492 32),Z2422,Z3568⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3875,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1004,Z1783,Z2753⟩,⟨⟨(R u65 Z403 65),Z3974,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1202,(R u7 Z1976 7),(R u57 Z2927 57)⟩,⟨⟨Z619,(R Z4052 u106 106),Z619,Z619⟩,(R u32 Z1380 32),(R u44 Z2243 44),Z3353⟩,⟨⟨Z845,Z4157,Z845,Z845⟩,(R u32 Z1539 32),(R u57 (R u50 Z2496 50) 57),Z3619⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3912,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1057,(R Z1849 u108 108),(R Z2804 u114 114)⟩,⟨⟨(R Z469 u106 106),Z3992,(R Z469 u106 106),(R Z469 u106 106)⟩,(R u121 Z1249 121),Z2043,(R u128 Z3089 128)⟩,⟨⟨(R u70 Z668 70),Z4073,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1405,(R Z2328 u125 125),Z3425⟩,⟨(R Z896 u114 114),Z1579,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3696⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3934,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1102 70),Z1890,Z2834⟩,⟨⟨Z516,Z4013,Z516,Z516⟩,(R Z1295 u58 58),(R u121 Z2107 121),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u71 Z717 71),Z4104,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1457,Z2399,Z3505⟩,⟨Z928,(R u65 Z1673 65),(R Z2644 u123 123),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3837,(R u65 Z31 65),(R u65 Z31 65)⟩,Z986,Z1752,(R Z2721 u61 61)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3958 u106 106),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1152 71),(R u70 Z1947 70),Z2863⟩,⟨⟨Z586,(R Z4037 u106 106),Z586,Z586⟩,Z1354,(R (R Z2219 u108 108) u123 123),Z3320⟩,⟨⟨(R u1 Z804 1),(R Z4130 u62 62),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1513,Z2434,Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3883,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1027 u5 5),Z1794,(R u50 Z2760 50)⟩,⟨⟨(R u65 Z411 65),Z3978,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1216,(R u71 Z1999 71),(R u121 Z2933 121)⟩,⟨⟨(R Z628 u69 69),Z4058,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1385,(R Z2297 u61 61),Z3375⟩,⟨⟨Z856,Z4161,Z856,Z856⟩,(R u32 Z1544 32),(R u57 Z2503 57),Z3644⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z3918 u106 106),(R u6 Z259 6),(R u6 Z259 6)⟩,(R u6 Z1069 6),Z1860,Z2808⟩,⟨⟨Z477,Z3996,Z477,Z477⟩,(R u121 Z1257 121),Z2064,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨(R u70 Z679 70),Z4078,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1415,(R u112 Z2357 112),Z3446⟩,⟨Z902,(R Z1584 u96 96),(R (R Z2616 u52 52) u59 59),Z3735⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3938,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1113 7),(R Z1901 u69 69),Z2838⟩,⟨⟨Z525,Z4017,Z525,Z525⟩,Z1316,Z2126,(R u128 Z3246 128)⟩,⟨⟨(R u71 Z727 71),Z4110,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1466,(R u112 Z2409 112),Z3512⟩,⟨Z935,(R u65 Z1682 65),Z2679,Z3803⟩⟩⟩,⟨⟨⟨⟨Z35,Z3858,Z35,Z35⟩,Z993,Z1771,Z2730⟩,⟨⟨Z368,Z3962,Z368,Z368⟩,Z1158,Z1952,(R Z2883 u64 64)⟩,⟨⟨(R Z601 u5 5),Z4043,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1372 u123 123),(R u44 Z2225 44),Z3328⟩,⟨⟨(R u65 Z824 65),Z4136,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1525,(R u128 (R u112 Z2471 112) 128),Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3901,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1037,(R Z1822 u52 52),Z2781⟩,⟨⟨Z431,Z3982,Z431,Z431⟩,(R u57 Z1226 57),(R u71 Z2004 71),(R u121 Z2944 121)⟩,⟨⟨(R u6 Z635 6),Z4062,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1390,Z2306,Z3382⟩,⟨⟨Z866,(R Z4165 u62 62),Z866,Z866⟩,Z1552,(R u121 Z2531 121),Z3656⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3922,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1077 6),(R Z1875 u5 5),Z2813⟩,⟨⟨Z496,Z4005,Z496,Z496⟩,Z1269,(R u57 Z2074 57),(R u128 Z3199 128)⟩,⟨⟨(R u7 Z691 7),Z4084,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1423 u96 96),Z2365,Z3488⟩,⟨Z911,(R (R u32 Z1612 32) u64 64),Z2624,Z3763⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3944,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1122 7),(R u6 Z1914 6),Z2844⟩,⟨⟨(R u44 Z540 44),Z4022,(R u44 Z540 44),(R u44 Z540 44)⟩,Z1320,Z2170,(R u128 Z3292 128)⟩,⟨⟨Z735,(R Z4114 u106 106),Z735,Z735⟩,(R Z1479 u125 125),(R u112 Z2413 112),Z3524⟩,⟨Z945,(R u50 Z1696 50),Z2683,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3827,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z973 u52 52),Z1720,(R Z2694 u114 114)⟩,⟨⟨(R u71 Z312 71),Z3949,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1130 7),(R u6 Z1924 6),Z2850⟩,⟨⟨(R Z575 u108 108),Z4029,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1339,Z2183,(R u128 (R u112 Z3302 112) 128)⟩,⟨⟨(R u112 Z772 112),(R (R Z4121 u62 62) u106 106),(R u112 Z772 112),(R u112 Z772 112)⟩,(R u32 Z1484 32),Z2419,Z3563⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3864,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1001,Z1777,(R Z2750 u125 125)⟩,⟨⟨(R u1 Z386 1),Z3971,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1186,(R u7 Z1968 7),(R u128 Z2903 128)⟩,⟨⟨Z613,Z4048,Z613,Z613⟩,Z1377,(R u44 Z2237 44),Z3341⟩,⟨⟨(R u65 Z834 65),Z4154,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1534,Z2488,Z3615⟩⟩,⟨⟨⟨Z188,Z3908,Z188,Z188⟩,Z1048,(R Z1846 u108 108),(R Z2800 u114 114)⟩,⟨⟨Z450,Z3987,Z450,Z450⟩,(R u57 Z1235 57),(R Z2033 u48 48),(R (R Z2998 u106 106) u114 114)⟩,⟨⟨(R u70 Z661 70),Z4068,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1395,(R Z2325 u125 125),Z3390⟩,⟨Z892,Z1575,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3689⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3931,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1095 70),Z1884,Z2824⟩,⟨⟨Z507,Z4010,Z507,Z507⟩,(R Z1291 u58 58),(R u121 Z2102 121),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z704 7),Z4089,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1450 u61 61),Z2394,Z3498⟩,⟨Z924,(R u1 Z1655 1),Z2639,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3832,(R u65 Z25 65),(R u65 Z25 65)⟩,Z980,(R (R Z1745 u106 106) u114 114),(R Z2699 u114 114)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3955,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1146 71),(R u70 Z1940 70),Z2856⟩,⟨⟨(R Z579 u108 108),Z4033,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1347 u59 59),Z2209,Z3317⟩,⟨⟨(R u1 Z795 1),Z4127,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1493 32),Z2424,Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3880,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1013,Z1784,(R u50 Z2754 50)⟩,⟨⟨(R u65 Z405 65),(R Z3975 u62 62),(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1213 u96 96),(R u7 Z1978 7),(R u57 Z2928 57)⟩,⟨⟨Z622,Z4053,Z622,Z622⟩,(R u32 Z1381 32),Z2276,Z3357⟩,⟨⟨Z847,Z4158,Z847,Z847⟩,(R u32 Z1540 32),(R u57 (R u50 Z2497 50) 57),Z3620⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3915,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1060 6),(R Z1850 u108 108),(R Z2805 u114 114)⟩,⟨⟨(R Z472 u106 106),(R Z3993 u106 106),(R Z472 u106 106),(R Z472 u106 106)⟩,(R u121 Z1251 121),(R u112 Z2048 112),(R u128 Z3091 128)⟩,⟨⟨(R u70 Z670 70),Z4074,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1409,Z2329,Z3427⟩,⟨(R Z897 u114 114),(R Z1581 u96 96),Z2594,Z3708⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3935 u62 62),(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1103 70),Z1892,Z2835⟩,⟨⟨Z519,Z4014,Z519,Z519⟩,Z1306,(R u121 Z2109 121),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 Z720 71),Z4107,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1459,Z2401,Z3506⟩,⟨Z929,(R u65 Z1675 65),(R Z2645 u123 123),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3839,(R u65 Z32 65),(R u65 Z32 65)⟩,Z990,Z1760,(R Z2722 u61 61)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3959,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1153 71),(R u70 Z1949 70),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z590,Z4038,Z590,Z590⟩,Z1365,(R (R Z2220 u108 108) u123 123),Z3321⟩,⟨⟨(R u1 Z806 1),Z4131,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1514,(R u128 (R u112 Z2464 112) 128),Z3577⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3884,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1032,Z1795,(R u50 Z2765 50)⟩,⟨⟨(R u65 Z412 65),Z3979,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u57 Z1220 57),(R u71 Z2000 71),(R u121 Z2934 121)⟩,⟨⟨(R Z631 u69 69),Z4059,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u32 Z1386 32),(R Z2299 u61 61),Z3376⟩,⟨⟨(R u50 Z858 50),Z4162,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1547,(R u121 Z2525 121),Z3645⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3919,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1071 6),Z1866,Z2809⟩,⟨⟨Z484,Z3997,Z484,Z484⟩,(R u121 Z1258 121),(R u57 Z2067 57),(R u128 Z3195 128)⟩,⟨⟨Z682,(R Z4079 u106 106),Z682,Z682⟩,Z1416,(R u112 Z2358 112),Z3469⟩,⟨Z903,(R Z1585 u96 96),(R (R Z2618 u52 52) u59 59),Z3754⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3941,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1116 7),(R Z1903 u69 69),Z2839⟩,⟨⟨Z526,Z4018,Z526,Z526⟩,Z1317,(R u44 Z2128 44),(R u128 Z3247 128)⟩,⟨⟨(R u71 Z729 71),(R Z4111 u62 62),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1468,(R u112 Z2410 112),Z3519⟩,⟨Z937,(R u65 Z1684 65),Z2680,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3859,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z995,Z1772,Z2736⟩,⟨⟨(R u1 Z373 1),Z3967,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1163,Z1958,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z602 u5 5),Z4044,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1373 u123 123),(R u44 Z2226 44),Z3331⟩,⟨⟨(R u65 Z826 65),Z4137,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1526,(R u128 (R u112 Z2475 112) 128),Z3596⟩⟩,⟨⟨⟨Z141,Z3902,Z141,Z141⟩,Z1039,Z1828,Z2782⟩,⟨⟨Z437,Z3983,Z437,Z437⟩,(R u57 Z1229 57),Z2005,(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨⟨(R u6 Z638 6),Z4063,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1391,Z2309,Z3384⟩,⟨⟨Z872,Z4166,Z872,Z872⟩,Z1553,(R u121 Z2532 121),Z3661⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3927,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1086 70),(R Z1876 u5 5),Z2814⟩,⟨⟨Z501,Z4006,Z501,Z501⟩,Z1271,(R u57 Z2076 57),(R u128 Z3200 128)⟩,⟨⟨(R u7 Z694 7),Z4085,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1426 u96 96),(R u112 Z2369 112),Z3489⟩,⟨Z913,(R (R u32 Z1613 32) u64 64),Z2626,Z3775⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3945,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1124 7),(R u6 Z1915 6),Z2845⟩,⟨⟨Z548,Z4023,Z548,Z548⟩,Z1321,(R u44 Z2172 44),(R u128 (R u112 Z3293 112) 128)⟩,⟨⟨Z739,(R Z4117 u106 106),Z739,Z739⟩,(R Z1480 u125 125),(R u112 Z2414 112),Z3545⟩,⟨Z947,(R u50 Z1701 50),Z2690,Z3816⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
