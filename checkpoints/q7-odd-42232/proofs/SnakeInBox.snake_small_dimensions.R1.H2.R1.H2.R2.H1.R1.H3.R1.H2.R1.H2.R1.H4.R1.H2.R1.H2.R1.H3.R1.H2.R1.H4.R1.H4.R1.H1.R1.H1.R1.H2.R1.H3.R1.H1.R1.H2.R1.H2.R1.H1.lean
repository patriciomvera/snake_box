import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 106115288703145) (lf 6510321755) (lf 3359067)) (node (lf 6241394717) (lf 140200686117051) (lf 9445746397715736690848) (lf 126455917625396)) (node (lf 127005338443943) (lf 44535120453701) (lf 131407411994799) (lf 136354475212896)) (node (lf 16040452263) (lf 123709085573321) (lf 3449251) (lf 16040452263))) (node (node (lf 1433759) (lf 35738222026805) (lf 139103053766813) (lf 3285391)) (node (lf 6375596055) (lf 11806208975238779568176) (lf 1892455) (lf 138550679928886)) (node (lf 828759099802173604) (lf 113813212455107) (lf 2072757) (lf 139654620758136)) (node (lf 3691405347) (lf 47834326425623) (lf 3326223) (lf 3691405347))) (node (node (lf 5838659603) (lf 106115557187757) (lf 105784551419033653416149022) (lf 3219847)) (node (lf 6509830173) (lf 13624713411) (lf 61030211084387) (lf 126456722931776)) (node (lf 837765199746654370) (lf 7315628109) (lf 2089087) (lf 837765199746654370)) (node (lf 11437260579116744491030) (lf 729175) (lf 3359031) (lf 11437260579116744491030))) (node (node (lf 50031738724379) (lf 1564735) (lf 140202699579551) (lf 105564391079976)) (node (lf 3557138469) (lf 113812943986883) (lf 8389500973) (lf 123159664394326)) (node (lf 8707709976289488486564) (lf 6375989319) (lf 141304359002337) (lf 8707709976289488486564)) (node (lf 66524279136297) (lf 123159866687688) (lf 3440961) (lf 66524279136297)))) (node (node (node (lf 13020446866) (lf 1531963) (lf 6510321741) (lf 3318163)) (node (lf 10537361557) (lf 140200686117023) (lf 811043) (lf 138550545711156)) (node (lf 127005875298467) (lf 114912455614601) (lf 140203773452463) (lf 1884262)) (node (lf 1369121227842879528) (lf 123159329751240) (lf 3211529) (lf 1369121227842879528))) (node (node (lf 82814444134824463330082835) (lf 68723570860085) (lf 53332690034775) (lf 3391859)) (node (lf 12819112095) (lf 106115691389089) (lf 15973802182) (lf 117660227125306)) (node (lf 828759099802157192) (lf 120410416439491) (lf 17249018041) (lf 828759099802157192)) (node (lf 33538661834789) (lf 12617996333166656798742) (lf 3490073) (lf 33538661834789))) (node (node (lf 47832447049751) (lf 103916399665309) (lf 123710025195679) (lf 3441021)) (node (lf 123708011454621) (lf 565315) (lf 13355929156955920744490) (lf 138551351017536)) (node (lf 7315234859) (lf 15906480331) (lf 1720444884026638398) (lf 7315234859)) (node (lf 104465954168982) (lf 8120901719) (lf 3522871) (lf 104465954168982))) (node (node (lf 120407194837147) (lf 69823350956087) (lf 53332690051161) (lf 123156577386536)) (node (lf 810742502202319010) (lf 127007486189767) (lf 138554371817644) (lf 136353804124246)) (node (lf 7449468971) (lf 14966989007) (lf 141304358772929) (lf 7449468971)) (node (lf 66524816023605) (lf 12765570287955625001034) (lf 3244363) (lf 66524816023605)))) (node (node (node (lf 1638537) (lf 105016045559963) (lf 68725987057693) (lf 3440993)) (node (lf 12684861589) (lf 140200551866543) (lf 7181459523) (lf 109963377180726)) (node (lf 1035927981531652258) (lf 936859236700815496) (lf 1144045712696787118) (lf 1917034)) (node (lf 105564995961004) (lf 679955) (lf 3260685) (lf 105564995961004))) (node (node (lf 1220629) (lf 35738221977629) (lf 53332690001951) (lf 3252619)) (node (lf 14966579355) (lf 9445602264933595545776) (lf 130857387475110) (lf 1523770)) (node (lf 10994736874783114616866) (lf 1053955576194228418) (lf 208915598770268) (lf 10994736874783114616866)) (node (lf 11363464594523139899412) (lf 122060287959190) (lf 3195179) (lf 11363464594523139899412))) (node (node (lf 100066162565266) (lf 106115557138605) (lf 140202833862863) (lf 3359103)) (node (lf 11476967587) (lf 112713432342723) (lf 130857723322570) (lf 123158724870216)) (node (lf 11611234469) (lf 14832738501) (lf 141304358756543) (lf 11611234469)) (node (lf 1515577) (lf 8120901705) (lf 3522875) (lf 1515577))) (node (node (lf 120407194820755) (lf 69823216705583) (lf 12986944728738600517712) (lf 139649252048936)) (node (lf 1368103) (lf 127008023044291) (lf 61030076833839) (lf 126458467762266)) (node (lf 11879702699) (lf 16040714443) (lf 1157563659344150720) (lf 11879702699)) (node (lf 66524816023593) (lf 121510733373595) (lf 3391829) (lf 66524816023593)))) (node (node (node (lf 1679533) (lf 855787295844155546) (lf 123709890977997) (lf 3424615)) (node (lf 4228128799) (lf 7084410014100092207262) (lf 892997) (lf 126456051843126)) (node (lf 101716168335525) (lf 1663051) (lf 679987) (lf 2031736)) (node (lf 3959857203) (lf 1531274456747098132) (lf 3211535) (lf 3959857203))) (node (node (lf 3557007381) (lf 68723570810925) (lf 69825364451407) (lf 3449251)) (node (lf 8191210140627843104918) (lf 1597507) (lf 991305) (lf 109964048269376)) (node (lf 129205167038635) (lf 5436448837) (lf 1711436585126035516) (lf 129205167038635)) (node (lf 11437260579666835947558) (lf 1777753) (lf 3391797) (lf 11437260579666835947558))) (node (node (lf 10330573028833030750228) (lf 9298023808194401697964) (lf 122610245099679) (lf 3506559)) (node (lf 29139809902627) (lf 1630279) (lf 130857655943338) (lf 136352864600136)) (node (lf 12685025453) (lf 1695823) (lf 140754602934462) (lf 12685025453)) (node (lf 35737953558569) (lf 123709622509769) (lf 3277119) (lf 35737953558569))) (node (node (lf 1946378261) (lf 96111964126363120197550110) (lf 9445746397716005191888) (lf 109963242962996)) (node (lf 96218610196643) (lf 1035945575462789314) (lf 69826438291503) (lf 139652607492186)) (node (lf 11745452199) (lf 8781650092566125297862) (lf 3219847) (lf 11745452199)) (node (lf 136901614297269) (lf 999920078253801626) (lf 3408215) (lf 136901614297269))))) (node (node (node (node (lf 1335443) (lf 136902151184565) (lf 68725987057755) (lf 3391835)) (node (lf 4093878293) (lf 106115691372719) (lf 843875) (lf 128654940913716)) (node (lf 127005875314855) (lf 48933166964805) (lf 140203773485263) (lf 138553498501216)) (node (lf 16040583343) (lf 123709085556937) (lf 3514795) (lf 16040583343))) (node (node (lf 1695903) (lf 68723839311931) (lf 1135028616763637916) (lf 3309935)) (node (lf 6375858207) (lf 11806208975238779568160) (lf 7449927751) (lf 139650191573046)) (node (lf 792726454291169416) (lf 120410416455883) (lf 2039929) (lf 139654889193596)) (node (lf 3691405331) (lf 12617996333166656897094) (lf 3522835) (lf 3691405331))) (node (node (lf 3691241495) (lf 106115557187741) (lf 123710025195735) (lf 3375485)) (node (lf 6510092321) (lf 13624729795) (lf 61030211084331) (lf 128655746220096)) (node (lf 1053937981860438178) (lf 14027432139) (lf 210015244632158) (lf 1053937981860438178)) (node (lf 105015777091735) (lf 66526963769431) (lf 3408183) (lf 105015777091735))) (node (node (lf 50031738707987) (lf 35738356244535) (lf 8265145767599913156766) (lf 109962437656616)) (node (lf 95119098552483) (lf 118210990497987) (lf 139104127639757) (lf 126458199326806)) (node (lf 4228259887) (lf 7449731143) (lf 141304359002305) (lf 4228259887)) (node (lf 8120639543) (lf 136354476007638) (lf 3522881) (lf 8120639543)))) (node (node (node (lf 4899282953) (lf 11584834534455804051498) (lf 8389402717) (lf 3342687)) (node (lf 12684861595) (lf 105015911309487) (lf 7181492323) (lf 139650057355316)) (node (lf 127005875364007) (lf 119310502125705) (lf 1144045712696983758) (lf 136354877866086)) (node (lf 106114751783085) (lf 712787) (lf 3178765) (lf 106114751783085))) (node (node (lf 10403094675) (lf 68723570860077) (lf 69825498701915) (lf 3424627)) (node (lf 14966595743) (lf 141300197744825) (lf 15973802150) (lf 123157785346106)) (node (lf 1400875) (lf 129207314800843) (lf 16711884985) (lf 1400875)) (node (lf 11363464596172608782372) (lf 122610110881991) (lf 3195163) (lf 11363464596172608782372))) (node (node (lf 118208171532435) (lf 139100906021045) (lf 123710025162959) (lf 3473789)) (node (lf 105563922088092) (lf 5167980613) (lf 131407546245323) (lf 139650862661696)) (node (lf 7315267629) (lf 14027432133) (lf 1720444884026638398) (lf 7315267629)) (node (lf 101167352037526) (lf 6510288969) (lf 3359035) (lf 101167352037526))) (node (node (lf 120407060603027) (lf 69823350956079) (lf 53332690051105) (lf 126455112319016)) (node (lf 98967322140834) (lf 127008023060679) (lf 138554371571884) (lf 138552827412566)) (node (lf 4228243495) (lf 16040730831) (lf 141304224555201) (lf 4228243495)) (node (lf 3825639465) (lf 12765570287955625000986) (lf 3178833) (lf 3825639465)))) (node (node (node (lf 147339658756124) (lf 105015911211163) (lf 8389369933) (lf 3490145)) (node (lf 14832345237) (lf 140200551866527) (lf 811045) (lf 117659958689846)) (node (lf 1384489) (lf 972888033719779464) (lf 1144045712428351662) (lf 136355146301546)) (node (lf 105564995961000) (lf 6107619411) (lf 3293453) (lf 105564995961000))) (node (node (lf 3556941843) (lf 68723839311925) (lf 69825498701903) (lf 3375481)) (node (lf 12819095703) (lf 9445602264933595545760) (lf 991335) (lf 136351925076026)) (node (lf 102816082665643) (lf 1679437) (lf 208915598770236) (lf 102816082665643)) (node (lf 11363464596172608667668) (lf 118761685827734) (lf 3309867) (lf 11363464596172608667668))) (node (node (lf 117658348609682) (lf 106115557138589) (lf 140202833862815) (lf 3383707)) (node (lf 11476983971) (lf 13423386818) (lf 130857723322538) (lf 126457259802696)) (node (lf 12684992683) (lf 15906480325) (lf 140203773386943) (lf 12684992683)) (node (lf 35737953558581) (lf 729161) (lf 3277117) (lf 35737953558581))) (node (node (lf 120409073901723) (lf 69823216705567) (lf 12986944728738600517664) (lf 100067638165556)) (node (lf 56628540153895) (lf 127008023109831) (lf 69826438324303) (lf 1785946)) (node (lf 11879702695) (lf 14966972615) (lf 3162371) (lf 11879702695)) (node (lf 8120705081) (lf 122610245001371) (lf 3424597) (lf 8120705081)))) (node (node (node (lf 13691617436) (lf 103366643761306) (lf 139103322218715) (lf 3359083)) (node (lf 6375612447) (lf 9371810785588483047582) (lf 892965) (lf 128655075131446)) (node (lf 101716705222823) (lf 58829979623499) (lf 203416228479026) (lf 2064508)) (node (lf 3557187619) (lf 1531272257321074708) (lf 3244303) (lf 3557187619))) (node (node (lf 10470203538) (lf 68723570810909) (lf 69825364451359) (lf 3506553)) (node (lf 6509830175) (lf 5033730115) (lf 991273) (lf 117660629778496)) (node (lf 102816082649251) (lf 7315529805) (lf 17249050861) (lf 102816082649251)) (node (lf 11437260579666835947542) (lf 6510288983) (lf 3424565) (lf 11437260579666835947542))) (node (node (lf 10330573028832359645192) (lf 9298023808194401697948) (lf 140202699612367) (lf 3539327)) (node (lf 3557072931) (lf 56630687899719) (lf 1941613) (lf 138551887888456)) (node (lf 12684992677) (lf 6376005711) (lf 1153061708313116862) (lf 12684992677)) (node (lf 4362543159) (lf 136904298930391) (lf 3350935) (lf 4362543159))) (node (node (lf 4093878299) (lf 106115691405495) (lf 8302034753247350751392) (lf 117659824472116)) (node (lf 100616656707747) (lf 1035945575865450695) (lf 13503516619794991923246) (lf 126458870415456)) (node (lf 12819226795) (lf 53331750412361) (lf 3227907) (lf 12819226795)) (node (lf 106115288719529) (lf 120960977551514) (lf 3424599) (lf 106115288719529))))) (node (node (node (node (lf 1597587) (lf 136901614280873) (lf 6241869901) (lf 3440987)) (node (lf 6241624093) (lf 140200686117047) (lf 876643) (lf 1474612)) (node (lf 100617059360931) (lf 4899528773) (lf 140203773485231) (lf 139653010145376)) (node (lf 8781505959783715651750) (lf 114912791199944) (lf 3547567) (lf 8781505959783715651750))) (node (node (lf 1695919) (lf 33539064504365) (lf 1135030266232406172) (lf 3482023)) (node (lf 10805829787) (lf 11806208974138999439392) (lf 13208364209366475784230) (lf 105565599039546)) (node (lf 828755251310133384) (lf 120410282221763) (lf 206716306915384) (lf 828755251310133384)) (node (lf 1482805) (lf 12617996333166656897046) (lf 3408153) (lf 1482805))) (node (node (lf 5838921751) (lf 139101174472891) (lf 123710025195727) (lf 3391869)) (node (lf 10625756967207516225564) (lf 111063963566275) (lf 13355938164705535475786) (lf 1572928)) (node (lf 1053944579064422562) (lf 13758980293) (lf 210015244632126) (lf 1053944579064422562)) (node (lf 105015642742935) (lf 6510288983) (lf 3424567) (lf 105015642742935))) (node (node (lf 10404368998033204142098) (lf 69823350956091) (lf 9371954918370892693662) (lf 117659019165736)) (node (lf 99517145063587) (lf 127007083520195) (lf 139104127639725) (lf 128657222615126)) (node (lf 7449485359) (lf 7449862223) (lf 141304358969569) (lf 7449485359)) (node (lf 35737953542185) (lf 136354476007624) (lf 3547567) (lf 35737953542185)))) (node (node (node (lf 145140367032329) (lf 11584834534455804051482) (lf 6510321693) (lf 3375457)) (node (lf 14832345243) (lf 105015911309471) (lf 6913024067) (lf 102266795671606)) (node (lf 819750800968704162) (lf 972891882211819716) (lf 1144045712696983726) (lf 138553901154406)) (node (lf 106114751783081) (lf 745555) (lf 3195149) (lf 106114751783081))) (node (node (lf 10403111059) (lf 68723570860061) (lf 53332690001999) (lf 3506547)) (node (lf 10671579287) (lf 141300197728441) (lf 15503769766) (lf 126456320278586)) (node (lf 58827026571307) (lf 129207314768067) (lf 140754200232120) (lf 58827026571307)) (node (lf 11363464596172608782356) (lf 122609976533143) (lf 3178785) (lf 11363464596172608782356))) (node (node (lf 118209782145171) (lf 139100906021037) (lf 140202833862871) (lf 3506557)) (node (lf 123156108132508) (lf 598085) (lf 130307900137643) (lf 117661166649416)) (node (lf 4094009381) (lf 14832771277) (lf 141304358887647) (lf 4094009381)) (node (lf 855785096552431766) (lf 8120967257) (lf 3391803) (lf 855785096552431766))) (node (node (lf 120409073885339) (lf 69823350956063) (lf 53332690018337) (lf 1376296)) (node (lf 98967590576290) (lf 118211393151171) (lf 1957999) (lf 139652339056726)) (node (lf 7449468967) (lf 13893198023) (lf 141303956119745) (lf 7449468967)) (node (lf 66524279119913) (lf 122610379350219) (lf 3342673) (lf 66524279119913)))) (node (node (node (lf 1417373) (lf 104466222637226) (lf 8389369885) (lf 3514795)) (node (lf 14832607389) (lf 140200551833775) (lf 7315677253) (lf 119858981978166)) (node (lf 26940786663461) (lf 972891882211819656) (lf 811091) (lf 138554169589866)) (node (lf 105564995944616) (lf 6241804309) (lf 3326221) (lf 105564995944616))) (node (node (lf 3557007381) (lf 68723839311917) (lf 69825498701855) (lf 3408249)) (node (lf 14966579351) (lf 9445602264933595480224) (lf 843849) (lf 138550948364346)) (node (lf 129204361732267) (lf 5167996997) (lf 208915598639164) (lf 129204361732267)) (node (lf 846777897163456660) (lf 999917878962077846) (lf 3244337) (lf 846777897163456660))) (node (node (lf 117659959279767) (lf 139101174472877) (lf 122610245099727) (lf 3408255)) (node (lf 93469629776035) (lf 13691822274) (lf 1071986469458493610) (lf 128656283091016)) (node (lf 15906218155) (lf 15906611405) (lf 140754603065566) (lf 15906218155)) (node (lf 3825655861) (lf 991321) (lf 3309885) (lf 3825655861))) (node (node (lf 120409073868947) (lf 69823216672815) (lf 123710025113761) (lf 102266661453876)) (node (lf 56628540137507) (lf 963883583378350274) (lf 69826438324271) (lf 136354072559706)) (node (lf 12819243183) (lf 16040714439) (lf 3187075) (lf 12819243183)) (node (lf 8120639529) (lf 122060556427466) (lf 3490133) (lf 8120639529)))) (node (node (node (lf 647199) (lf 104466155389082) (lf 123709890977949) (lf 3391851)) (node (lf 6375596059) (lf 9371806279240076607646) (lf 565285) (lf 1490998)) (node (lf 97318121824393) (lf 12175256455500821782594) (lf 2072825) (lf 2080894)) (node (lf 3557187603) (lf 1531274456746983444) (lf 3260687) (lf 3557187603))) (node (node (lf 12080873621) (lf 95507501207548606221221916) (lf 69825364418639) (lf 3539321)) (node (lf 53330676293663) (lf 6644342851) (lf 598057) (lf 119859653066816)) (node (lf 129205167055019) (lf 6241755205) (lf 17249050845) (lf 129205167055019)) (node (lf 11437233557518980268054) (lf 5973401673) (lf 3506485) (lf 11437233557518980268054))) (node (node (lf 10330573028833030733832) (lf 9298010295745849426076) (lf 140202699612319) (lf 98967321215016)) (node (lf 29140078370853) (lf 56630687883331) (lf 8389501035) (lf 139651399532616)) (node (lf 15906218149) (lf 7449747535) (lf 140203706269886) (lf 15906218149)) (node (lf 66524816023607) (lf 136903762043081) (lf 3375425) (lf 66524816023607))) (node (node (lf 2214830101) (lf 106115691405487) (lf 9445746397716005191840) (lf 119858847760436)) (node (lf 127004935774371) (lf 1035945575865442498) (lf 140203773485287) (lf 128657893703776)) (node (lf 16040452267) (lf 53331750395977) (lf 3350935) (lf 16040452267)) (node (lf 136902151184567) (lf 122060489179290) (lf 3490135) (lf 136902151184567))))) (node (node (node (node (lf 1597603) (lf 136902151184553) (lf 8389369947) (lf 3342685)) (node (lf 10805813403) (lf 140200686117039) (lf 811075) (lf 136351522422836)) (node (lf 127005338427555) (lf 110514274869385) (lf 140203773452495) (lf 128658296356966)) (node (lf 1450033) (lf 123159329751244) (lf 3383707) (lf 1450033))) (node (node (lf 13825851550) (lf 33539064504349) (lf 1826911) (lf 3359091)) (node (lf 10805829783) (lf 141300197744829) (lf 131407143297191) (lf 109963645616186)) (node (lf 828759099802173576) (lf 129207314784459) (lf 17249018073) (lf 828759099802173576)) (node (lf 31339638579221) (lf 12617969311018801217558) (lf 3424537) (lf 31339638579221))) (node (node (lf 47832446984211) (lf 103916399665325) (lf 140202833862875) (lf 3416479)) (node (lf 123708011454623) (lf 1613893) (lf 13355938164705535475754) (lf 136352327729216)) (node (lf 1417261) (lf 14832738507) (lf 210015244501054) (lf 1417261)) (node (lf 104465954168998) (lf 5973401673) (lf 3506487) (lf 104465954168998))) (node (node (lf 102815008792731) (lf 35738356211743) (lf 1843297) (lf 119858042454056)) (node (lf 99517413531813) (lf 118211393167559) (lf 138554371817676) (lf 1753174)) (node (lf 4228243499) (lf 14027448523) (lf 141304358969537) (lf 4228243499)) (node (lf 4362543157) (lf 1794139) (lf 3195211) (lf 4362543157)))) (node (node (node (lf 1376393) (lf 11584825526706189451290) (lf 68725987057741) (lf 3408225)) (node (lf 14832378013) (lf 140200551866551) (lf 6913024035) (lf 105565330604086)) (node (lf 1035923583082487970) (lf 7969930299079227113608) (lf 1076488969238724782) (lf 139653412798566)) (node (lf 106114751766697) (lf 680003) (lf 3244301) (lf 106114751766697))) (node (node (lf 84672462880915) (lf 35738221977645) (lf 69825498701911) (lf 3539315)) (node (lf 12819095707) (lf 7121298999747529801888) (lf 130857387475110) (lf 128655343566906)) (node (lf 10994520702001000833058) (lf 981897982156300482) (lf 2072701) (lf 10994520702001000833058)) (node (lf 11363446580124630417428) (lf 122060287959238) (lf 3162411) (lf 11363446580124630417428))) (node (node (lf 118209782210711) (lf 139100906021021) (lf 123710025162911) (lf 3539325)) (node (lf 11208532131) (lf 630853) (lf 131407411765419) (lf 119860189937736)) (node (lf 7315365933) (lf 15906513101) (lf 141304358887615) (lf 7315365933)) (node (lf 104465886920854) (lf 794713) (lf 3440955) (lf 104465886920854))) (node (node (lf 102815008776339) (lf 69823216705591) (lf 53332689952801) (lf 138549740404776)) (node (lf 98967590600869) (lf 127007486173379) (lf 69826438324327) (lf 123159932829786)) (node (lf 7449600047) (lf 14966972619) (lf 1157564759124213952) (lf 7449600047)) (node (lf 8120639541) (lf 122610379350171) (lf 3375445) (lf 8120639541)))) (node (node (node (lf 1679517) (lf 104466222637210) (lf 105181121531399715726917660) (lf 3424613)) (node (lf 2214846491) (lf 140200551833759) (lf 7315677221) (lf 123157516910646)) (node (lf 97318121824421) (lf 972891882211803272) (lf 811059) (lf 139653681234026)) (node (lf 3691421747) (lf 1531274456747098180) (lf 3162383) (lf 3691421747))) (node (node (lf 434197) (lf 68723839311901) (lf 69825364451415) (lf 3424633)) (node (lf 14966841503) (lf 9445602263833815416992) (lf 843817) (lf 139650460008506)) (node (lf 102815948431523) (lf 7315497035) (lf 1711436585126035516) (lf 102815948431523)) (node (lf 1499191) (lf 122060220711062) (lf 3375413) (lf 1499191))) (node (node (lf 2214780949) (lf 139101174472861) (lf 140202699612375) (lf 3441023)) (node (lf 1351717) (lf 13691846853) (lf 129758144315562) (lf 1638472)) (node (lf 11879686309) (lf 8707854109071898132676) (lf 140754603065534) (lf 11879686309)) (node (lf 66524279136309) (lf 8120967257) (lf 3162431) (lf 66524279136309))) (node (node (lf 837756402579759250) (lf 69823216672799) (lf 141302345474265) (lf 105565196386356)) (node (lf 56628540203047) (lf 1035941177416278210) (lf 69826438291535) (lf 138553095848026)) (node (lf 16040468655) (lf 16040845519) (lf 3195139) (lf 16040468655)) (node (lf 101717107974313) (lf 122060556427418) (lf 3359063) (lf 101717107974313)))) (node (node (node (lf 148439304618014) (lf 1548349) (lf 139103053766861) (lf 3457387)) (node (lf 4228112407) (lf 1581121) (lf 1603340847549022244) (lf 136351656640566)) (node (lf 101716168319113) (lf 12175328513094859710530) (lf 2039989) (lf 138555109113976)) (node (lf 3959873587) (lf 1761367) (lf 3293455) (lf 3959873587))) (node (node (lf 1237015) (lf 106115557187765) (lf 69825364418591) (lf 3187075)) (node (lf 4362346525) (lf 13356277955) (lf 1925227) (lf 123158187999296)) (node (lf 129205167022243) (lf 7315497029) (lf 1153060608667254972) (lf 129205167022243)) (node (lf 11437260579666835849238) (lf 8120901719) (lf 3522869) (lf 11437260579666835849238))) (node (node (lf 1269787) (lf 9298023808193998979228) (lf 140202699579599) (lf 100066832859176)) (node (lf 3557105701) (lf 56630687948871) (lf 8389501005) (lf 119861129461846)) (node (lf 15906349229) (lf 7449731147) (lf 141304359002361) (lf 15906349229)) (node (lf 3825655849) (lf 136904298930377) (lf 3408193) (lf 3825655849))) (node (node (lf 4093911069) (lf 106115691405471) (lf 9445746397716005126304) (lf 123157382692916)) (node (lf 100617059377319) (lf 1646665) (lf 131407411994831) (lf 1835104)) (node (lf 12819226791) (lf 1513254010252525640) (lf 3416479) (lf 12819226791)) (node (lf 136901614297257) (lf 1810525) (lf 3539287) (lf 136901614297257))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c9637483bb0e01 0x1c9e1e683bf0dc1 0x12cc38447258e4a 0x19da395c7190e53) (w 0x19ca396c1d703ba 0x1cb6396868f03d2 0x1cbe34781f10cbd 0x1cc617581030959)) (q (w 0x1b12399c0fd0959 0x192239ac52503ba 0x166400f47378b02 0x15dc32085988e73) (w 0x3dc39dc001003e 0xca416240f581ea 0xeba39ec2e101ef 0x8cc299473f85d6))) (q (q (w 0x1d0e13785448e83 0xfd23a2c23f042d 0x138c00d474788b6 0x157c2ab44e389ca) (w 0x1d262af855489cb 0x18cc3a5c6530b81 0x15cc31f858a8e9b 0x1d46000874f8026)) (q (w 0x16322b9c5730001 0x16642bcc0130af2 0x1d4e0bf80d48b1b 0x13640af83490035) (w 0xa4410e475589a6 0x1d6620f801a8eaf 0x1d3e00080e10e9d 0x6b23adc5870bdd)))) (q (q (q (w 0x85a3aec57f0b72 0x1d6c2fb475f8526 0x1d8602281ba8eb7 0x15723b1c07507ed) (w 0x19fa3b2c29308c2 0x11c07a4767806e 0x191c31a40f58092 0x1dae1b883f48ed3)) (q (w 0x9a3b6c34907f5 0x194c30d476f8306 0x1374262461b8c86 0x4fc26c44c5890a) (w 0x14241ba80268ee3 0x1dbe1ba876e8ee7 0x1dd60cc82290355 0x16e23bbc2eb0959))) (q (q (w 0x18e432b47698ed2 0x161c2e547798bf6 0xeda3bdc20b0b97 0x194c328477d88ae) (w 0x17c23bfc6330ca3 0x18542de47818c8e 0x6bc3c2c5f50f07 0x160e2c185f48f0f)) (q (w 0x6a3c4c77f0a49 0x18d4292425584aa 0x1e2e2f8857f8afe 0x16e22dfc5850b7d) (w 0x7fc0e5457f8afe 0x1e3e22c83b68f1b 0x1d123c8c4270761 0x40c0e547938502))))) (q (q (q (q (w 0x1e5e32386448f2b 0xcac1fe47998c6a 0x194c313479b88aa 0x14d23cec51b0b6e) (w 0xe2c1cd479f8446 0x92e12582168f43 0x1e8e1d183630a85 0x1942cc86410b55)) (q (w 0xd942a24065803e 0x18e42f045998a8e 0x160431b45ab8c6e 0x170432985dc8f4b) (w 0xed617583b48bbb 0xec22d4c6150b51 0x191c2dc47a78886 0xd761ae85428b73))) (q (q (w 0x18423d4c5b90bbd 0x5fc01345818b02 0x1eb617584a88f57 0x117c3d7c5070aa9) (w 0x1ece21785468f63 0x7223dac1030955 0x1cdc2f947b784f6 0x1cde39b85ba8f73)) (q (w 0x13dc2a147bb8a6a 0x1ef603a821c89ef 0x17c62f886470c1d 0x16823dfc2290419) (w 0x15f6305801f0afa 0x17621adc35b06b9 0x7c13c859d0c42 0x167632985f686bb)))) (q (q (q (w 0x17ea2d0c75b0745 0x1de41d145d98c72 0x182e13485468bf7 0x14c43e0c6510c85) (w 0x161c2fb83a28f87 0x1f1e07884aa8f8b 0x6e23e4c7810c69 0xb6425847cb81e2)) (q (w 0x1f3e07884b08f9b 0x14923e8c1dd0a49 0xba425447d383d2 0x1f5e14285588fab) (w 0x198a3acc4210eb1 0x19aa3ecc4b5096e 0x19ae3ec86d3097a 0x1f6636b84bd0cd9))) (q (q (w 0x1f6e0f5800b00b9 0x1dba3eec35105a9 0x1f7e2aa85590512 0x9523f0c1fb038d) (w 0x5412c425584ae 0xd1416a425784b6 0x182431142598582 0x96e00f84fb0b3e)) (q (w 0x14d2160c0370359 0x137429843458466 0x15ce2ba857289f7 0xe2c2bac0370731) (w 0x1f8e0f785248c47 0x1e822c5c58b0025 0xd40d647a1806e 0x1f9616c83a6806b)))))) (q (q (q (q (q (w 0x15da2c6c58d003d 0x67c28d45778c82 0x1fa626e85328fcf 0x1143f5c2630375) (w 0x1fbe26e85368fdb 0x178a3f8c42f0a85 0x15fc0d945858b0a 0x178e19883fc8aff)) (q (w 0xe623f9c1090961 0x16742db47f58716 0x1fe61c583968fef 0x6b23fdc2cd072d) (w 0x17dc1d247f78fee 0x1ff62f780450b0e 0x18ca3ffc0450749 0x30c23948018b3a))) (q (q (w 0x161c30684729007 0x11406183a50bee 0x18362d087f48b0f 0x149423985810c6d) (w 0xe5a2c0c1f30186 0xb6c16683a30eb6 0x191c31446378716 0x18542e348058bf2)) (q (w 0x7cc29248078bfa 0x1e2c1cc480987aa 0x186631c86188f17 0x6ba2e2c6390b89) (w 0xf3c401480b806e 0xf5e1eb85809007 0x6aa2c0c1970355 0x1e5c307480d81be)))) (q (q (q (w 0x203e11984730a6a 0x14c4408c7c10a85 0x1f063e085349027 0x6aa40ac51309a1) (w 0x14d240bc64f0b7e 0xe4c3ff48198452 0x131e30d84c69037 0x186e00280750bc5)) (q (w 0x7a309c6150c25 0x3d40dc459b8b36 0x9942a240f58376 0x17d43c181ac903b) (w 0x1e0e3e483968beb 0xeda3e4c2cd0739 0x207e00282f100a2 0x178e002802d0bc5))) (q (q (w 0x169a2e4c5e50b91 0x18e430b45a78c72 0x208627e85548c2f 0x1fd22f9c6390be5) (w 0xa042b8482380ae 0xe8a412c55d0aaa 0x165a413c51b100a 0x20143ff45978c7e)) (q (w 0x121438347e78fce 0x12d436648058906 0xa5c23085589053 0x6640cb868c9057) (w 0x20be14b8558905b 0x1fee1e5838d0ff5 0xc06181830108e1 0x6e2181c6290a35))))) (q (q (q (q (w 0x18a60ec819f04c6 0x20c635782230d85 0x71a419c3bb0ff1 0xc5a153c2ad054e) (w 0xf1c1d3411f823e 0x10fc2a342ad808a 0x14d403f8472878f 0x20d632486110822)) (q (w 0x1a3a41bc109039d 0x1d0c2a2883984ca 0x20f608181c69077 0x139e273801909d1) (w 0x87410a808b0ea9 0x13a62b6852c8117 0x29605280870199 0xeca41fc4570ab9))) (q (q (w 0x4fc10a484185c6 0x211627785429087 0x6f2423c3dd0a59 0x14ca424c4ad01e2) (w 0x482322c6470c8a 0x212e0de80d701e2 0x852426c4030a61 0x344076484f81a6)) (q (w 0x214e09e821490a3 0x17e22bbc5770001 0x201c1d448558f2e 0x65c02281d5037a) (w 0x4c30485928753 0x215e21a85468b27 0x5b40dc485984ee 0x11342ac416d82de)))) (q (q (q (w 0x165e2cb801e90b7 0x18d242ec0b1042d 0x191c30e46458c8a 0x16ee31c85ba8c3b) (w 0x187a322c6450a49 0x7543b0461f8c4a 0xcac27f84d08c4b 0x218617984b090bf)) (q (w 0x1094431c01904bd 0x79c1514865812a 0xf243ff48678186 0x14643f284ae90d3) (w 0x17dc0df81bb01e2 0x149431986530b82 0x21422e0c3c9008a 0xf0c3e945f782a2))) (q (q (w 0x17060f185c08fa7 0x4a000c57b0001 0x163c009457b8b22 0x4e2ca80128b1f) (w 0xa200fc59f003d 0x189c28d40298b46 0x1656315851a8b23 0x146a2cfc62d0a35)) (q (w 0x18542fe451b8c5e 0x17462f285d08b47 0x1802014c5e50051 0x194c2c845e58ca6) (w 0x173632385cc8b23 0xc0a2fec6470c05 0x18e42ca43038c8e 0x16be31f85ae8b2b))))))) (q (q (q (q (q (q (w 0x16c22ebc63f0bad 0x19042f345b18c82 0x631880008bcf 0x7a2bdc6210af5) (w 0x176c009401f8c12 0x176e1de86368027 0x1362074c15101d1 0xb120a8c4d102aa)) (q (w 0x7944064155865a 0x37c3ba41e58332 0x3a606880e88c03 0x180e268815109d5) (w 0x7221d0c3a10379 0x11434a4609809a 0x188605a80528c2b 0x151a313c02108c9))) (q (q (w 0x1374388462b84de 0x1a94305868c8c5b 0x18c626e87168c5f 0x18de2a3862b1071) (w 0x18e6132826f0d1d 0xeca317c6370c5d 0x2d402a463780a2 0x18fe08384b080ab)) (q (w 0x19060f181f50cbd 0xc52323c13f0115 0x9a1b4c36906e6 0x1f9622f865388c2) (w 0x1c1437684290df1 0x10ac21786de8df3 0x1bbc21b86e0901b 0x79237cc6f9101a)))) (q (q (q (w 0x75c32f41e58442 0x7b4339480d8cba 0x19b20f6c80d03c2 0x17cc302480d8976) (w 0x214616783969073 0xc0c32a486b8812 0x664181486d8c56 0x1ab427e86ae90df)) (q (w 0x1d42438c483090a 0x9c42c6406380c6 0x1ffc34e487384e6 0x21de1ba82f490eb) (w 0x6ea43cc6550a85 0xef4368487b84de 0x1f14319487d8776 0x89406e81aa8f8b))) (q (q (w 0x8961be847081bb 0x10041bec3cf0ae9 0x1e1c1be4575871a 0x17cc1be4787806e) (w 0x3760cc80dc90ff 0x220620684090af1 0xd2032c16900c9 0xe9201ac199044e)) (q (w 0x1ea40d648838716 0x16523d4c03710ce 0x1246098838f0922 0x1ea2442c35b08e1) (w 0xb3c1ce47a98442 0x165c39c858b1102 0x222602f83f6910f 0x1c62445c4850e25))))) (q (q (q (q (w 0x223e336888d8976 0x1fd2448c2cd0735 0x98c35145f58bea 0xe2c37648938d96) (w 0x151c01f8790912b 0x1e462e186550376 0x15da44bc0d30281 0xdf41c7c38f0722)) (q (w 0x10bc44145779102 0x226617583b69103 0x221244dc4850d05 0x8a416048858866) (w 0xf54292489d8332 0x22862dd8600913f 0x102c451c8190c92 0x66416048a583d6))) (q (q (w 0x10f42fd84f6914f 0x22a61b183a28bf7 0xe623d1c43d0f45 0x229a455c3910066) (w 0xe40d848a78b76 0x5243bd85b6915b 0x264239477b81ba 0x22c606c8750915f)) (q (w 0x11ca112c40f0449 0x1dea459c64d0c26 0x30c151477b8332 0x138429948b58446) (w 0x8ac19d858c916f 0x14d42988471110a 0x22e62a3827104e6 0x21ea45dc2651169)))) (q (q (q (w 0x524105487b833e 0x134a0a4c22b0a66 0x6643d448bd8256 0xd061a085788f53) (w 0x12aa45fc105038d 0x2c41fd48c18216 0x230e17884a88163 0x1d823e6c0f10f99)) (q (w 0x88443348c584de 0x231e178800890cf 0x1cfa058c0b107e9 0xe2c1d148c987ba) (w 0x233628e871a9197 0x79c3d448cf911e 0x234620588188f53 0xb0239bc7370359))) (q (q (w 0x229446748d383d6 0x23563cb85c2914b 0x229637f88a50cd9 0xe5a46bc5bb0359) (w 0x22cc40c48d9871a 0x229645286849167 0x17642f988231105 0x104411685349047)) (q (w 0x10461ec873e845b 0x22b246dc0370735 0x17b2113c199044e 0x12142ca45ed8026) (w 0xaf402088b0915b 0x6bc01a80dd0596 0x16ec2ca839b00b6 0x7ac0cc85f30b4e)))))) (q (q (q (q (q (w 0x2e005838b006e 0xb0201ac57d0881 0x160c2cf404183ce 0xaf62e8864e80b7) (w 0xb2e10584c30a89 0x1b14220c1fd09d1 0x130e13782650d3a 0x151c32b81eb1141)) (q (w 0xc141cd44e98986 0x16f42ce85830746 0x234c01b838b0b6e 0x8a40cc86e70dae) (w 0x13a41dc83db07be 0x1f6c20a80c4860b 0x19242d485ad1032 0x10f400585bd0b2e))) (q (q (w 0x1b9c36b88d3006e 0x130c1dc83db07be 0x119c139827104ca 0x2e18282290332) (w 0x3162e786570595 0x166404e81690e71 0x1944105820d0a8a 0x15e430085b70b96)) (q (w 0x14cc20984150ef6 0x9c611481991032 0x7c00085b30921 0xcc04e81690b36) (w 0x8342a2859901b2 0x1dd40d680dd0416 0x190c2dd85cb0ca2 0x8a40cc82710c92)))) (q (q (q (w 0x2234182800b03d6 0x220a005c8cf114a 0x1da40d6401f877e 0x2761ea80370fc6) (w 0xfaa005c00b0cd9 0x10e427b40d9871a 0x40c0ff812481bb 0x6ec0b581bc82d3)) (q (w 0x9c6056805082d7 0xb2e22f85070ab9 0x101c0d687850731 0x66c18143058452) (w 0x8e445b44398912 0x124606d874e887b 0x130e244819b0b29 0xff404a83470035))) (q (q (w 0x54c10e44e987ee 0x1d742e14153842e 0x16b61e086228afb 0x16ce38784b70ce1) (w 0x236a15fc2bf05f9 0x146a17ec38b0782 0xb7c39d45bd8b92 0x7d429242dd85ba)) (q (w 0x1746057829883eb 0xe2c3ff875b06f9 0x1644321474f8776 0xb3c16487508ebb) (w 0xa042b385588ed3 0x188c2f884728eeb 0x1ffa2f8c3bb0186 0xe2c1e080370fee))))) (q (q (q (q (w 0xc0c24a83968ef7 0x12563cb85310f02 0x15123c2c13d09a5 0x15623edc27502da) (w 0x20c3fa47e3888e 0x1f43fa47f7810a 0x1f63fb82a30102 0x1fd23fbc5610aa9)) (q (w 0x7bc04e4883877e 0x9ce1398856813b 0x18ca42bc23f0429 0xdc182488d8b22) (w 0x15ec2e9823c860b 0x12602483a48af7 0xc122e9c431115d 0xaec18e4305871a))) (q (q (w 0x22862418826863b 0x85a457c3bf0a49 0x151c1f5826100be 0x124c0d748b18856) (w 0xe6c24e81ae916f 0x167c28d85830b7e 0x149440083a68737 0x9dc02181ba893b)) (q (w 0x6ec05085468087 0xdb425840a184ee 0x160e39b853284ef 0xf0431184370ff9) (w 0xf4c3e44623871a 0xdc1e085f48f93 0x16ec32483448beb 0x8cc01b840b035a)))) (q (q (q (w 0x233e3cc87d08ffb 0x14d246dc2c90001 0x16ac15148dd8c92 0x8cc15045ab8a4a) (w 0x6ac0dc811511bf 0x196c2dd85c50b0a 0x9a40cb81d30cae 0x4f43ab41158466)) (q (w 0x1d5e0c1829a8cb7 0xd12470c17909a5 0xcc01448e38f2e 0x239608084ae8053) (w 0x239e1c684070731 0x1ffa474c4070a69 0xa142ab48eb8782 0x23be3cb85de91db))) (q (q (w 0x151a478c02100a5 0x157204cc0990136 0x134204dc50308b6 0x151a479c3f506ee) (w 0x14641be48f5886e 0x134a47bc40b0ffa 0x30c02c48f989da 0xe4c21b83a480b3)) (q (w 0x43c0c088e091f7 0x238602781ce821f 0x6ca47ec47707ed 0x14a070c22f01c2) (w 0x13f42ab48ff815a 0x240e28087849203 0x241606d819b035d 0x241e0fd827b1079)))))))) (q (q (q (q (q (q (q (w 0xd861d383610749 0x124616782c90921 0x11c2484c2330a71 0x10dc2a1490b885e) (w 0x15dc2c4800c921b 0x30c48280e100ba 0x18840e7400d806e 0x65c0e981b880bb)) (q (w 0x16260cb88a08aef 0x1d0c0dc84ed0f9d 0x42400447cf84de 0x228625584a905ca) (w 0x166404c81650e71 0x11b415141658a8a 0x193c3d285850a4a 0x11a42d5446d8c92))) (q (q (w 0x11a6236853508d6 0x11ae28482870aad 0xa242ac446d8ac6 0xdec03f858c8b57) (w 0x1fe112847108e6 0x8e413c85d70b15 0x40425542258452 0xd5404a801a84f3)) (q (w 0xa74011851086f7 0x3c18845d78306 0x5743a9808a921f 0x92400d47538996) (w 0x4fc26b4247848e 0xe8628c83a08493 0xafe18a82bf062d 0x244618185c30ec1)))) (q (q (q (w 0xdfa489c07507f5 0x1d410d45ed8bda 0x245e0a084d8922b 0x1d8248cc32d07e9) (w 0x88c299491b84d2 0x167432887a2923b 0xd961b288a88f47 0x6ca454c1fb1079)) (q (w 0x15f448d491f806e 0x76c01b8233032e 0x105620a85349237 0x24862a3809f0749) (w 0xbda491c0810545 0x10ac30549258586 0x22061dd8880924f 0x14c247bc1e711ed))) (q (q (w 0xe2c20583a310aa 0x102c2984855885e 0x24ae3e085449253 0x1f82312c1970c49) (w 0xa042ab492d850a 0xa940b18188925f 0x3ec0e341638546 0xa961d087fe8313)) (q (w 0x13da1d0c2290a65 0x7540d649318866 0x8a42c14933806e 0x24d614781c68b07) (w 0x20ca2c0c1d30b01 0x10b41d148338816 0x1a8428e869e926f 0x23fe01688fe9273))))) (q (q (q (q (w 0x141c3b987ab0959 0x1f563ea80268ee7 0x9c23b9c2970ee5 0xdb44924271805a) (w 0x225e0bc8896924b 0x7d249dc4fd0961 0x79c3fe41f58792 0x1dee0ea877a8ffb)) (q (w 0x2a182c1990609 0xf04411400b834a 0x89611d82249047 0x142e28580250a19) (w 0x892286c1970ef5 0x67c3e742258466 0x1f3e3fe86ba8ef7 0x1a3a49ec67b0dc2))) (q (q (w 0x19cc34b893f8ffa 0x24f649e83b1009e 0x9a4a0c04f0761 0xa5401349438302) (w 0x1dba4a3c297128b 0x15541d789498166 0x216c1ed844d0762 0xd2c16a494b8aca)) (q (w 0x19ba16ac313062a 0x1e740f2494d896e 0x15f62be87608f3b 0x155a4a7c2e7075d) (w 0x140c2aa49518a0a 0x25424aac45f12a7 0x17243124951852a 0x24412f49578a36)))) (q (q (q (w 0x22e09e808a92b3 0x16601b81e700b1 0x10924adc0ff038d 0xff41fa808d06a2) (w 0xd0c1c3495d84b2 0xd34212434386ce 0xd0c1fe83f5011a 0xa4409d821486cf)) (q (w 0x12d436b495f8012 0x9a4b1c70912c3 0x258c17382e312be 0xb4046886500ee) (w 0x147c1fe83f5015a 0x257e1d885670a3a 0xd5a4b2c947117d 0x142183c3070612))) (q (q (w 0x2596013800912ca 0x259e20584070ddd 0x25a638484b70cd9 0x1a1437f88f70d89) (w 0x17cc46685670a3e 0xd14362496b8c92 0x22d24b7c68512db 0x19d44b8c1db04c6)) (q (w 0x25ba4b9c6770ce6 0x259c28f856712d6 0x25242aa496b919a 0xb403b496f8ab2) (w 0x97c1fb821512eb 0xcc400b8019068e 0x25de013850502fa 0x8cc0e9884b0b01)))))) (q (q (q (q (q (w 0x192436285c50b76 0x147c416893d1032 0x540c886850d62 0x133c1ff8425043a) (w 0x143c00783f7064e 0x25dc010804f015a 0xe7c466851f0a9e 0xdb42948567007e)) (q (w 0x257c49283170586 0x25bc4b5895d06ce 0x160628e83af0762 0xd1c425c0150849) (w 0xc09083f701da 0x147c4b2800f04e2 0xec44b785290a3a 0x5d41d782c306da))) (q (q (w 0x2cc3d58947004e 0x249418b85810aba 0x25741b3895f06da 0xebc1d8896f12d6) (w 0x23403b43178a3a 0xa6203bc3fd07ea 0x1d7429845818166 0xc5a4afc38b127b)) (q (w 0xd1c198473f8e7e 0x19d40cf867292cb 0x5bc1af825a92d7 0x17942a3854307d2) (w 0x1d4c004435f8ca2 0xc9c03680750036 0xdcc3d54977865a 0x25e605b84ab0952)))) (q (q (q (w 0x1cfa4bdc3bb10a9 0x204427d473f87ba 0x25fe1ed83ae92fb 0x26060258071005d) (w 0x7224c1c3dd1249 0x224c2c0b5016e 0x17b24c3c071106e 0xb3c04182df09c2)) (q (w 0xe8c29885351216 0x1e5c30987f90fea 0x195432c85f30bb2 0x176c1dd838b0cae) (w 0xba167c40b085e 0x17cc3fc45db8166 0x12c00445ed8c92 0x262628f86849217))) (q (q (w 0xfda2d7c5af0b15 0x19da4c5c0b7015e 0x101c298498d83e6 0x26461b684a8931f) (w 0x15724bac0ad12e9 0x1402949938a12 0x2656010802505ea 0xfda4cbc04d039d)) (q (w 0xc9c00d841d00d2 0xdb4161832e9333 0x26760bd81409337 0x21724cfc1810219) (w 0x2344ba485d816e 0xff43be83f5011b 0x12aa4d1c3711343 0x72e0e584ad1292))))) (q (q (q (q (w 0x13ea4a4c4e309a5 0xd341c249a58816 0x1524d3c47d0902 0x9a43624055875a) (w 0x250c0e749a98e3a 0x117401349ab8aae 0x56c07649ad88b6 0x26c617484ae935f)) (q (w 0x85c09c806d0035 0x223445749b3842a 0x53c2bd488d8716 0x26d6109899c8af7) (w 0x26de2a2859904b5 0x12143f484dd098d 0x93c126801a898f 0x90c120801a849b))) (q (q (w 0x1fa628485568487 0x21de25588770959 0x26e60f981e30d1d 0xd024ddc1ff001d) (w 0xd140a581650102 0x195c46f82a30e82 0x20611985e10c92 0xfd403683270035)) (q (w 0x94400d414b87ee 0x23c00d416584a6 0x81c15882b3031e 0x94e224899884a3) (w 0xeda1a0c28f0ab9 0x15c42aa49998fca 0x141c2848026937b 0x42c14a81c6937f)))) (q (q (q (w 0x4940ab81909383 0xffc4444157824e 0xb120c8c79f041a 0xc8619083790696) (w 0x424013850710c1 0x2226179802690c3 0xeda4e1c1f71079 0x2716230804f094e)) (q (w 0x22a24e3c04d076d 0x22a608181fb0396 0xa8a4e4c2f10961 0xa5c47042a38466) (w 0x26fc4e4800891c3 0x26fa470c8e1132e 0x141c4d849bf809e 0x9c17689989363))) (q (q (w 0x272622887f69333 0x8324e5c297004d 0x8a41d082bd857a 0x1ec44a385588743) (w 0x273e0e284b0939b 0x218444480091332 0x218614a82970a9e 0x26fc41b88c7076d)) (q (w 0x265a430c8610aba 0x26664e3855d094e 0x266414a82971111 0x21844e64999938e) (w 0x142432948619332 0x155a4ccc86108be 0x11844cc8945928a 0x18fa4ccc86108be))))))) (q (q (q (q (q (q (w 0x42c0e788e1075a 0x26642a8854d0ca6 0x18a2a6c86108be 0x39c0da406180c2) (w 0x194e27e87ac80c7 0x1572025c04b076d 0x170c152486189fa 0x112c01342a58bf2)) (q (w 0x6412e48e1889e 0x101c378425d802e 0xf3c37049998e1a 0x10bc38049cd8782) (w 0xb6c36b49d18dd2 0x10bc37f42db8e12 0x1b8a4e9c71d0dce 0x1c0a4eac6fb085e))) (q (q (w 0x275e39186eb085e 0x1aa24a6c94d0e19 0xa144de49d98716 0x276e1c586e6937b) (w 0x1b1434287a90dfd 0x6643df49dd8d62 0x277e45286b08f7f 0x27860c1817b09a5)) (q (w 0x9a4f1c62d0e35 0x279e14889e58526 0x5fc4f4c13b01a9 0x27ae1d582f482ff) (w 0x1b824f6c62d0a65 0x3ac0b049ef8796 0x27ce016805293e3 0x27d635885830d09)))) (q (q (q (w 0x1344fbc2ed0011 0x27ee012829893f3 0x27f60cc82210419 0x27e61d889f9075d) (w 0xe824ffc271076d 0xdbc48943a18332 0x454342436f804e 0x45634e866d0d8a)) (q (w 0xa72500c19f1119 0x88c33b429d804a 0x10bc4094a038452 0x281e06a8008940b) (w 0xaa615482ab0901 0xa72155c1830aa9 0xe2c375429d8046 0x282e20e801a9413))) (q (q (w 0xfb426883770a25 0x2836059802687db 0x134c26b832b0a25 0x28464f08139141f) (w 0x1a82509c457075d 0x285637586890c4a 0x58250bc13909ad 0xde250cc17b02ea)) (q (w 0x13bc3884a1b888a 0x25cc33f4a1d8e12 0x14d427d883092e7 0x288605282b4943f) (w 0x288e35a82650d91 0x289635a826f0d41 0x73a513c3cf0e01 0x4140134a298216))))) (q (q (q (q (w 0x25aa515c1c70012 0x9a4346482d905a 0x634158496b8d4a 0x3fc4f981ce945b) (w 0x1c32517c02713e7 0x1c40044a318966 0x1ac440c86849467 0x28de07180d4946b)) (q (w 0x1e8637587a10d11 0x4d400480f901a9 0x1a7431586b0826b 0x13440be84d69473) (w 0x28f620586fa9477 0x28fe36282630d39 0x1a92520c40b0dc1 0x59c0984a438466))) (q (q (w 0x1ba2098c20f041a 0xab2107c3d50782 0xab636b869d05b6 0xb6e2698943140d) (w 0x281e195844507e9 0x23ca522c18b02c1 0x274439048f38656 0x1ab413286c08e43)) (q (w 0x1ad420586aa93a3 0x224e44986b6948f 0x1a12524c02d0011 0x292e358800b8016) (w 0x19d2526c44307e9 0x1a92521ca031486 0x14d45018675068a 0x3ce0798628949f)))) (q (q (q (w 0x1f8a314c7810ff1 0x28f438647e38aca 0x1c6c20586fe947b 0x294e52086ea94a3) (w 0x1b3643e89ef0d99 0x21f607988d50f3d 0x205651d88f31029 0x189a085c10b038d)) (q (w 0x28ec2894627804a 0x92400448d589a2 0x27a64f4802693df 0x2956039844907f1) (w 0x295e013810513d1 0x1a6252cc13f0439 0x1a7252dc6c104d2 0x4dc06a4a5d9352))) (q (q (w 0x27a4083802694bf 0x298e039821c94c3 0x299634d82690d85 0x612533ca1d0a85) (w 0xfcc52c4a6981f2 0x6345344a6b8492 0x29443a7869c94d3 0x1d3e34286ff0dce)) (q (w 0x2c44798a3b004d 0x7740f0866091e7 0xf4436841e18e5e 0x1b460998a4487a3) (w 0x1b42397ca5d0a8d 0x121438a46d18482 0x8540b882b0948b 0x1b9c286869c94db)))))) (q (q (q (q (q (w 0x29c620586fc94df 0x19ba539c40b0d2d 0x9a25ec6db097a 0x29de2228a758892) (w 0x9a53cc3770a21 0x86253dc45508b2 0xd4416b4a7d8486 0x18e631c889294ff)) (q (w 0xff227dc4fb0e0d 0xbb4383c02700e6 0x1d409b81330012 0x56c12f413787fa) (w 0xf461e683d09503 0x9a425c0191095 0xca40044a838652 0x2a1e49283b6950b))) (q (q (w 0x214a505c4191415 0x1cf4004485393c2 0x13a627482168e7b 0x297e120884f14bd) (w 0x1092274c15309d1 0xff45058095068e 0x1d43b18153042e 0x1b4192801a9513)) (q (w 0x1512545c3f707ea 0x60428947c38f86 0x4fc06a832b09a6 0xdd446a4a8d8492) (w 0x2a3e19682c509a2 0x8740c28073004d 0xa3414580269523 0x2a1654287469527)))) (q (q (q (w 0x151254ac06d04bd 0x34c0874a97943a 0x151409588f89533 0x4ae2e786570416) (w 0x43c54c8105141d 0x173e22483f6821f 0x23e602682e30011 0x1052043c0870195)) (q (w 0x248c29a40cb8476 0x161431a8797046e 0x4e400d42378c7a 0xdfe2f5837e8477) (w 0x105627b88730a8d 0x87422c813d004d 0x13de03a8a890f36 0x176e54485db004d))) (q (q (w 0x17ae353879f0d71 0x1a9e356879f0d81 0x14ca439c32d02a1 0x1aba115c4e10456) (w 0x14c2341c6830452 0x26ca207c40f09be 0x9f415a46af8486 0x6642c842b58486)) (q (w 0x283e0bd82169247 0x91413e8a21042d 0x10641c184789443 0x2a6e09f80d49533) (w 0x4e0098607082d 0x105e30481890011 0x181e1d782e303f6 0x99411081990255))))) (q (q (q (q (w 0x2a7603a80088257 0x245243cc86f10f1 0x4ac3584a9f8272 0x3d2095c6c50d0a) (w 0x21e207ac1dd04ce 0x26d41fe42678716 0x11742ad45518aa2 0x115c2aa48798512)) (q (w 0x23ce19688f2936b 0x22550ca030a65 0x2a961488aa38c8e 0x137448e89a50d7d) (w 0x287e50f8a4714e2 0x1c52553c2950aad 0x67c1814a7194e2 0x82c26d88bc9553))) (q (q (w 0x88c3cb85cd123a 0x2aae1a383fc917b 0x2ab637585ad0d11 0xaba557c35507e9) (w 0xa240134ab1831e 0x276c554869c9567 0x80407281b49553 0x1ac411186c4956b)) (q (w 0x180a55cc535156f 0x60c5594abb8656 0x26f64de855c957b 0x284a55fc32b02a1) (w 0x212c1fb4ac185ce 0xff41a383f69587 0x268a016c02d0bc6 0x94c1fa45e386ea)))) (q (q (q (w 0x15a42d542539416 0x2b162b487d69347 0x2b1e01180210a1d 0xdd41b882c50011) (w 0x1a5c1be86729593 0x27ee01189fa9597 0x2b3636181dd0d35 0x1bfc36280590d09)) (q (w 0x2b461b88330959f 0xaf2569c80b0ced 0x67c111891d04c6 0x257e205895e857b) (w 0x2361fa808d07f9 0x1b7243ccac710f1 0x232277c6d509de 0x1b561d883af124a))) (q (q (w 0x22332c38b0cc9 0x168c2cf46dd819e 0x2b5e2b387d695ab 0x2aa436285c301e5) (w 0xfd2079c66d0d3a 0x19c256cc3270832 0x292c39186b71146 0x228e1ff8a4b0d16)) (q (w 0x1ea21aac35509d5 0x1b243448adb9446 0x1ad4391870315bb 0x2b862b682b095bf) (w 0x27fa571ca4b0e39 0x2b961fb83f5124a 0xdc32485f30739 0x1a1451a82cd0796))))))))) (q (q (q (q (q (q (q (q (w 0x2b9e36b8a510dfe 0x1a1436281990f39 0x120c35889db0cda 0x19d4005868a8f3b) (w 0x19a625b86688017 0x2772574c05b072d 0xb345744aeb94ba 0x23bc45a4aed8906)) (q (w 0x1bec36089d10d4e 0x1a9e356870d0e1e 0x19242ca838b0f9d 0xdc3e4470f949e) (w 0x17cc3fe87c98d72 0x1f3e0cc8a4f0c92 0x1f3c3918adb0d91 0x22d63dc88f68f9f))) (q (q (w 0x1f3c35a86a5149e 0x274616e83a28f9f 0xae01580890075 0x1a2201dc86f0ca9) (w 0x2b7439140898f52 0x74c3c847a98d6a 0x1a040cc87fc95b7 0x235c04046818d82)) (q (w 0x1982040c1e7006e 0x161445d44b7896e 0x102c25b879f0c9e 0x1a8c43e8670896f) (w 0x12de20584b70d96 0x19860e88a3d0d4d 0x28d445988230c91 0x2734373842f0d0a)))) (q (q (q (w 0x19c638e840b0d62 0x13c1738283004d 0xf741d883af0c0e 0x1cda303c9df15ce) (w 0x28d411481d5006e 0x1a9e41686850d3a 0x19c4358840b0c0e 0x275c13346078a3e)) (q (w 0x1c6a133c7230dd6 0x81c4ef46078c0e 0x147c33848238406 0x29443e746718dfe) (w 0x14b433883dd1312 0x147c37f86070ade 0x1bfc303851f0f52 0x7e410284b68c0f))) (q (q (w 0x7fc57544b783a2 0x1bfc35884b715c6 0x8144a644b79046 0x1c8c3648a230112) (w 0x208c37f84b70d6a 0x22630388230cc2 0x1a943618a030fdd 0x2cc54383fc896f)) (q (w 0x181e1ee8027015e 0x16541c5870f0cf5 0x19862058a4f0c92 0x198435881990d09) (w 0x1a0435646618906 0x1f22330c6ff0cc2 0x102c2f9868511ee 0x192425a85ea8ce3))))) (q (q (q (q (w 0x1cfc37f840b0ce2 0x1bea25ac6610112 0x147c25a86ad0d02 0x1a444b886b8896b) (w 0x12d625a871a8bd7 0x17c1fe83711579 0x9842aa85cb0f7e 0x19862b389890ab2)) (q (w 0x19843218a510a69 0x22425a89890452 0x1a12044c71b0d62 0x1c74362869d1236) (w 0xf7c29685650a3e 0xb044c444b58112 0x280c41685910b6e 0x81407942c18716))) (q (q (w 0x12d40e884830582 0x7fc3ce40f38dce 0x1c72102c52d0a3e 0x27b455084db0256) (w 0x280c0cc85950c92 0x2b8a095c51f1312 0x4aa160c1ff03f2 0x3cc102856513b6)) (q (w 0x3ce04483df0906 0x4ae0cf81db0fd9 0x81611181990101 0x1c244b080f30e11) (w 0xe0401340f38d62 0x268c14382a9096b 0x15b41ef852d0fc6 0x16fc300866c8cc3)))) (q (q (q (w 0x19844ed800b0a36 0x7441018207105a 0x3cc2b683df0a5a 0x2e4b084830112) (w 0x14b4101c3df12c1 0x3cc2b6800b03fa 0x2e35887090112 0x9c41fb83ff0d4d)) (q (w 0x14b428f894b0582 0x2c04483db0762 0x28fc102898881e7 0xfda2dfc71d0d8a) (w 0xc24505847b010e 0x5ec5718127146e 0x28ac28f810502ea 0x1340278009004e))) (q (q (w 0x3cc2b285bf0582 0xb8c17383db0762 0x258c005808912fe 0x25fc2b2896e81e7) (w 0x1ac20bac3db0762 0x228c1fb40f381e6 0x7440fe820704e2 0x3cc2b6851f0a5a)) (q (w 0x2c1ed83b102ea 0x1572005c71b0112 0x994102408993f6 0x11fc04383f881e7) (w 0xdc0ea857c810f 0x4e19e801282eb 0x2064102c7b90b59 0x177431242c1947a)))))) (q (q (q (q (q (w 0x19a437d430990ce 0x15f613289dc88f7 0xf741d888f9075d 0x1b9c4e988748b7f) (w 0xeda300c9cd13b6 0x1f62330c3b11306 0x1474005466983fe 0x9ac27c85488017)) (q (w 0x19c6005872a89f3 0x1a0621880bd08e5 0x2f605e846f13a1 0x664205875d1031) (w 0xdee0af837a88df 0x27aa18ec3350639 0x111c3fb433586e6 0x18e610486388d4f))) (q (q (w 0x268a1b7c36f0ec5 0x141455246fb88a6 0xa61c880288e1f 0x26822c1c1990b05) (w 0x252c39f479d88ae 0x1661e780588e7f 0xc5a3a9c13f0ea5 0x13344bb43179296)) (q (w 0x1ea601089f2899b 0x17ea3dfc27d14d9 0x63451045fb85be 0x176e03a85da8f93) (w 0x323e7c5410e5d 0xd244cd400d83ce 0x9c0bd84d913c2 0x2dc258c7ab0962)))) (q (q (q (w 0x155422384510aae 0x12c23f6c4fd0aca 0x24043d8855508c2 0xa2230c4fd136a) (w 0x65c0ba4029833a 0x206119808082eb 0x1ac44ed846f0dfd 0xe540d644b1919a)) (q (w 0x1ab4160870c835b 0x12c428e84830dc6 0xafe00782be8583 0x10f420984150e39) (w 0x190c32a88190196 0x6644ed85910606 0xb0438d8447084e 0x1c24358851d0ce2))) (q (q (w 0xb06103852c8197 0x32c1cac4830e11 0x4aa20ac72b0197 0x2622258c7ff100e) (w 0x17644404415882a 0x105620a872a8ce3 0x4a409281730221 0x1ab60cf886c8223)) (q (w 0x1ec6196813f0011 0x1ec419880070285 0x109410d80930bb6 0xff41a388651096) (w 0x1ec6010807307ee 0x18c420581971279 0x1c1444a87230d46 0x11c405e84728c63))))) (q (q (q (q (w 0x194430988ab09f2 0x19342f985d90986 0xe2c1a286490c86 0x2f621783bb0816) (w 0xe2c1dd84a30b11 0x13b432344a3885e 0x13e62a3854304c2 0x1fc40b784a306b9)) (q (w 0x2f42fd82cf0f66 0xba05ec38b0776 0xd7642e815312b2 0x174c04f86710c21) (w 0x102c05e82cf0f66 0x141404540bd8776 0x212c1aa45898522 0x2f605e86e68ba7))) (q (q (w 0x1b8c4ea85f10d81 0x1bfc38e840b017a 0xd5410984d4817b 0x140c3a383fd1096) (w 0x135622d809b0656 0x4f4387832d09b1 0x17cc47b45fb8a0a 0x1c3e19687068ce3)) (q (w 0x1cc5448a590012 0x1e123f7c02108ba 0x279c3f780270a0a 0x14e438884db09aa) (w 0x8cc3388649134a 0x105437f86c514a2 0x17ec03a865a8a73 0x9c14987ee8bf7)))) (q (q (q (w 0x135626a865b8bf6 0x1c6a29cc5390e35 0x10541048539017a 0x11ca05ec51d0d0a) (w 0x1562060c40d0182 0x872206c45d0526 0x54c0a1453980da 0x15462a884d88ce3)) (q (w 0x48210cc3f10431 0xfb44ae478582f2 0xcb440a8a8f1476 0x13ac1aa876c87db) (w 0x2f628f80bc8edb 0x1522306c38b0c19 0x24a438d47f7943a 0x20562a186550f2e))) (q (q (w 0x236a433c8ff0439 0x16541cb81a30342 0x7f449a486d8be6 0x21f62178a6690eb) (w 0x15ec04c816f0449 0x14d423987f10f66 0x184432b88351252 0x22042fc85d90f2e)) (q (w 0x1c7420583bb085e 0x1edc357803f0666 0x8240db827b03fa 0x1fc20dbc6ff053e) (w 0x1a7434282cf0946 0x10540db871d0e12 0x2f428e86ff0e36 0x6de20a851d09aa))))))) (q (q (q (q (q (q (w 0x190c328887d0e39 0x1bfc38d840b0a62 0x8960db851d13c6 0xa042ac84270e9d) (w 0x250c43a851d0ace 0x156443c855708b6 0x6dc11285670502 0x2f628f80bd082a)) (q (w 0x14d20dbc05b06f9 0x2f437342258e6e 0x86610c8a16817b 0x16fc53d828b09ed) (w 0x56c42942cf8012 0x134c077832b0a26 0xb3c09f8a8d0492 0xeba167c0bd07da))) (q (q (w 0x2494289818314d6 0x4fc12484d30656 0x190c328872e8667 0x109c38e84a39252) (w 0x57c3b644d595ca 0x4f44f089150e6f 0xebc3b6c459004e 0x13dc03a879b05ee)) (q (w 0x57c12f47f18012 0x13640c1821504bf 0xfec53d806d027a 0xcb41f685d31232) (w 0x26bc48a43ed8a5e 0x14ac54981110bee 0x1fc427b80750f36 0x11540a548758012)))) (q (q (q (w 0x105c07d8a93146e 0x18da43cc13f03fe 0x2b9422a845905ee 0x2f419985d310f2) (w 0xa2c0ab46378006 0x49a43cc41701f6 0x1b74195851302ee 0xc546824909a6)) (q (w 0x174c26a46dd827e 0x14ac43c86dd09b6 0x441f688750c6e 0x233429786ff017a) (w 0x174c42980268c6f 0x1d8c3d886dd90ca 0x1e6c3b680750f36 0x1423b6c4f700ea))) (q (q (w 0x21d61d8894f0f62 0x47a43cc9e114d5 0x21e4275834f06a6 0x9c07c8a3701aa) (w 0x4fc43a845508b2 0x7fc1f6876d0012 0x2f431b83dd108e 0x356466852f0ade)) (q (w 0x47e46683ed0179 0xd3e1d7892507e9 0x116452b815d01dd 0x13541a7835388aa) (w 0x1fc419984db0ba6 0x14bc37f80bd023e 0x1b72199c0d5119a 0x1d43cd8ae50096))))) (q (q (q (q (w 0x454397404b817a 0x2a4c38e804b084e 0x13dc03a879b05ee 0x23341f680d50a5e) (w 0x60c289404b817a 0x92426981c70656 0x9a087c13f021e 0x1cc1958249899a)) (q (w 0xbde2e983f707ea 0x43c077884b15c9 0x43e05e82f7151a 0x174c26a8a931455) (w 0x1164013887909b6 0x24295810f08aa 0x2f419983ed0096 0x354466852f0dfe))) (q (q (w 0xfdc02782488097 0xd4c1d8894f07ea 0x2f41ee82cf0ba6 0x9260ad80ee821f) (w 0x21e2167c76d10e9 0x1164251802709b6 0x1c74167842708aa 0x1db408f8009021e)) (q (w 0x1bfc05e804b07ba 0x147c06a88cd0a5e 0x35613883fc8097 0x2992087c21f0429) (w 0x1fdc52d87f7108a 0x246048803c823f 0xb3e0e981d90cb9 0x65217bc28b12b5)))) (q (q (q (w 0xf3c006419582b2 0x1b1437f8685001b 0x16ec28f896305fe 0x47c32b85f30b4e) (w 0x258a08fc71d0226 0x7fc42342ff87ba 0x8540ca81848667 0x2a4c013813b020a)) (q (w 0xec42df82e7009e 0x287440a4105875e 0x109c0cac71d13c6 0x1bfc4b18333020a) (w 0x14742b7850b017a 0xb443a41058096 0x47a016c3b1129e 0x2f428f802d084e))) (q (q (w 0x12c28e8963020a 0xff44b283f6805b 0xb9c1718271023f 0x16ca173c3af0762) (w 0x253417384270946 0x278c37f8963005a 0x147402580bd020a 0x258a016c0bd05fe)) (q (w 0x14742b780bd0666 0x41628f8ae28097 0x2baa025c02d0096 0xb6025802d0a3e) (w 0xc54189834b070d 0x2060cb80808097 0xebc1d8892501a9 0x7fc17b8a7a81ab)))))) (q (q (q (q (q (w 0x1eac03a89f685ff 0x72407d83fd051a 0x7fc3c683b70cc2 0x22d41a2431385fe) (w 0x44607681108667 0x16e418181ad0a69 0x9a40e987910f2e 0xff20d6c1970466)) (q (w 0x144420434b93fe 0x13c01343538012 0xbfc18982f7129e 0x86a189c3dd03fe) (w 0xfb60368387941e 0xd441bc81550a15 0x1b428e8425069a 0xca417683fd07ea))) (q (q (w 0xbdc0c480270012 0x13c13d860905fe 0x2f401681fd0f6e 0x253c45f802685ff) (w 0x13c33583dd0b7e 0x9ec0fe80bd0f6e 0x258a17fc2ff005a 0x90c1f982c505a2)) (q (w 0x28ac0bc8215043a 0xbfc22a83ad004e 0x1edc0278609038e 0xb413d80bd03fa) (w 0x50c1a38a7c85a3 0x8c01080730e0e 0xd1e13e802685ff 0x9c427484a384fe)))) (q (q (q (w 0xb441ee894f0762 0x13564b180bd005a 0x1c6c20588130e39 0x13b419388d509b6) (w 0x9c13e808b0d5e 0x109c016851d0dfe 0x2f426a845908aa 0x87407687848a27)) (q (w 0xd4e1a9807502a6 0xd4c09d80f91521 0x142c013827d031a 0x1164289896307ba) (w 0x81c16884d508aa 0xb4628f80bd005a 0x1354213819508f5 0x656168851d0a26))) (q (q (w 0x12a0d8c0370361 0x71c1d680ff001e 0xa0e1ee82830392 0x1e5c38d840b1469) (w 0x1bfc38e8a390caa 0x109c41180270506 0x11644b1851f0a3a 0xb40ca800b08aa)) (q (w 0xdc41a5402d817a 0xa0e01187b0832b 0x1d9414987ef158d 0x65430342d18046) (w 0x1564148828f0ede 0xc5c1688527136a 0x15620cac4570a3a 0x65400542d18502))))) (q (q (q (q (w 0xb605e802d08ae 0xa340a98a0b0b9d 0x8c38740bd80e6 0x296400441538042) (w 0x6560a980731512 0xa360cb81d30449 0x86a18bc07307ed 0xd4e508813906f6)) (q (w 0x1c6c23dc7410d09 0x151432a87970d8a 0x1d0436244d5943a 0x14ae47f81c88a27) (w 0x2b2417d456f83fe 0x106416b860302aa 0x169e004832d1232 0x2464505837b142d))) (q (q (w 0x282c0a5437b865a 0x11ee23d86c48b9f 0x1d4c429815b1519 0x281c0a585a7004e) (w 0x24ca303c76307ea 0x210c2d34609832e 0x1c7231bca0b153e 0x2aec26d84ed0f86)) (q (w 0x9c32ec2611422 0x90c31b827f04fa 0x1c6c1ff84191416 0x1b761c586928cc3) (w 0x9c13e813b14d1 0x44600c83230222 0x2a0c09480e30011 0x90c00d87bf031e)))) (q (q (q (w 0x38e008850b0222 0x44632a879708f5 0xe542ca447b94ce 0x195c1c58685032e) (w 0xe5634e872f0dce 0xad2387c2071459 0x2a2c004418b8316 0x4ce3b1813b0266)) (q (w 0x5d637581750d11 0x854091806d1501 0x940be8943043a 0x1140de42b58042) (w 0x6f61c583030b86 0x3a429cc5391501 0x243a9c9e90e5f 0x1d96544802506f6))) (q (q (w 0x23aa3b6c4490329 0x1aec34787858716 0xb845418a1a8f1b 0x9a40ba42e18702) (w 0x4442a241758d92 0x4464f18a1d129a 0x1c723c8c2fd0dc9 0x4c3d041118222)) (q (w 0x8bc2e18781155a 0x5d431283c10462 0x1c8c36486a10d12 0x11240a540138dd6) (w 0x2784508829b1416 0xc5c1a9825282eb 0x8be14d844900e6 0xc5e48988f313dd)))))))) (q (q (q (q (q (q (q (w 0x1d5c14d817b09b1 0xd4e20c832714aa 0x81637382050a61 0x1b4400482e1004d) (w 0x1e6e2fb801b14be 0x90c0c583ed0035 0xafa0c5c38308ea 0x62c2b683df0582)) (q (w 0xe04154852c8317 0x8740ac8a948553 0x135a0acca91042a 0x1974195863704be) (w 0x4e420e841907fe 0xdec16d42bf9416 0x18dc544825f1502 0x282c09c82bf1526))) (q (q (w 0x147c05e8607083a 0xb6e016851d0e36 0x282c15f8943146d 0x169c303813f0c8e) (w 0x4d21c1ca890eda 0x5740af8155122a 0x5d416b813d09d6 0x4d61c18353045e)) (q (w 0x191c15f89430ea5 0x1db42d386071086 0x245400443839512 0x5740af815502fe) (w 0x5d416b813d09d6 0x4d41c18353045e 0xbec15f8918826b 0x147c16d813505f2)))) (q (q (q (w 0x4d6016851d0e36 0xca419082d70589 0x7fc51781890012 0x12941de86d282ab) (w 0xb6401f80f1074e 0x7fc0aa81c9038e 0x1cc2ec86190cd6 0x13a4544869d0c92)) (q (w 0x1b1413082690e82 0x1b9c50e84d50716 0x142c38e880513c6 0x1c6c28f8989026a) (w 0x1ef402e41358a3a 0xa2c045813d1286 0x1744f1847a80bb 0x112438e8027072a))) (q (q (w 0x1c6c09a8427088a 0x4d628e851f005a 0x22c10a89430ec9 0x285a045c027027a) (w 0x106450589b304be 0x15bc0458a070656 0x2f428f84e900da 0x812045c02d0a3a)) (q (w 0xffc5058a1109b6 0x23340458a93140e 0x52a045c02d1312 0x220aac0190832) (w 0xdec12f8a81151a 0x13a4544806d1366 0x13341c3417f82aa 0x13ac0af8603040b))))) (q (q (q (q (w 0x8bc0ba818302bf 0xb4045815502fe 0x22045c51f0a3a 0x28bc3d4818905c2) (w 0x964186418983fe 0x8be1c083df1436 0x13a4544818912d1 0x2f4045850b026a)) (q (w 0xc320c4c02d0a3a 0xfdc1fe87dd06da 0xfd451b8a0a857f 0x8bc004836d01f6) (w 0xf7c15f80750426 0x4440168a930702 0x9841458a9305c2 0x147c01680bd0312))) (q (q (w 0x22c28581350a3a 0x3ee32b8a96817b 0x1b9c1c5859514ba 0x1a740cb871d100a) (w 0x262404580bd0223 0xfcc12f83168117 0x85410e806d07de 0x5d43ab815e817b)) (q (w 0x17409e80bd06a6 0x147422280270a3e 0x7fc17b405d8892 0x19543cb8512817b) (w 0x278c4a6871d14ce 0x4d405e8110826b 0x1114224802700ba 0x1474016808b084e)))) (q (q (q (w 0x14ac274405d9312 0x44627786d28117 0x22a05ec0bd004d 0x219a045c1fd04f6) (w 0x29dc045413582f2 0x7f43db81c7026a 0xfd2045c02d04f6 0x38e20c815501c6)) (q (w 0x90c00d818f15c1 0x2a24039806d01c6 0x81c045856d09d2 0xb402e851d0a3e) (w 0x4d6330860681c7 0x1b9c1c5859501f5 0x9fc09a88050e3a 0x1a740cb80e304c2))) (q (q (w 0x22c4c4851d005a 0x1aba071c66b00ba 0x139c3cd40fb82aa 0x854039806d0a16) (w 0x90c2748a8901f6 0x9f4154802681f7 0xf7c54c80fb04fe 0x15b428f851d01c6)) (q (w 0x19aa071c05d005a 0x1b9c286821f0e1e 0x26242b6869d004e 0x62c0134135868e) (w 0x109c2228449026a 0x1742b6808b01c6 0xbb420b405d805a 0x1cc33581ff017a)))))) (q (q (q (q (q (w 0x110c4bf892507fa 0x27e451b866a8117 0xec40458a93038a 0xf6c1a78a0b026e) (w 0x174221897f124a 0x110c1ed80d5005a 0x852045c05d005a 0x2a4c52b80e90e5e)) (q (w 0x14742df8313009e 0x2cc27440e38a3e 0x6b436240e980e6 0x56407c894d0b66) (w 0x2428588050276 0x3a40138a8902fe 0x3e634e84430762 0x180c00a825f0409))) (q (q (w 0xb9c0aa85cf1422 0x262428e80f90eae 0x38c4bf82e30a3e 0x253c1d880e9004e) (w 0xb41ed84430116 0x9ec06a408b80ba 0x282c1218137042a 0x110c1a789250832)) (q (w 0x9c13e80fa81ab 0x15b406a894f1532 0x25fc1d880e90116 0xb402e844307b6) (w 0x2a02ec51f0a3a 0x262402e80cb0886 0xa44013405d805a 0x58406b891e8117)))) (q (q (q (w 0x84c10882a1030e 0x16140f383fd04c2 0x2424324864f0b76 0xffc50586850466) (w 0x139c04386c50e36 0x140c1b8836b13c6 0x111c2aa829313ce 0x159400587e30eea)) (q (w 0x147c28e802d088e 0xdd4256400b80ba 0xdc44c8402d8956 0xbd4399800880bb) (w 0x12b44a184a8810f 0x274c53786848197 0x138c09c821881ab 0x107c12687590842))) (q (q (w 0x20dc478851081c7 0x298c01340e99142 0x3e6255810701a6 0x243238501004d) (w 0x2a2400581951232 0x4d608084ac81f7 0x12b425481810a21 0x6544818026826f)) (q (w 0x24161813682b3 0x4cc10a8a8114c2 0x2c07d83f5004e 0x1ec4274806d1512) (w 0x12aa07dc51d0a3e 0x9c0afc17902fa 0x2c07d8865042a 0x3ee28e851f0f62))))) (q (q (q (q (w 0x2401680fd0fb1 0x5d600580fb0ec6 0x940118a8307e9 0x174a0bac0fb02ea) (w 0xb2071c85f01c6 0x219410a814301a6 0x147c0ba80e31096 0x3ec012800b0a3a)) (q (w 0x5d602e83f481c7 0x1cf20bfc0fb0016 0x1f74487418992ba 0x2a240c480070e66) (w 0x1f541b5817f0a3a 0x8c00580e305d2 0x2982071c0fb004a 0x231c09b40fb9502))) (q (q (w 0x904421800882ff 0x38c3b189190296 0x2a2c12082148297 0x215438a41898266) (w 0x3520c5c6fd0dca 0x6410f80ef0fc2 0x147c10a8a61020e 0x4cc0c480090662)) (q (w 0xfdc039814b004e 0x38c3b1800b07ea 0x1a8428686888267 0x2b2a0a5c9d70dd6) (w 0x29c4502418994e6 0x6b637e86e50e2a 0x4ce00581750265 0x2c28e85d302b1)))) (q (q (q (w 0x63409041758266 0x1f64102c2070202 0x147c09b82e501da 0x212c00482ff004e) (w 0x38c28e8a890266 0x352108c1750016 0x3a410a821f047e 0x3e417a851102fa)) (q (w 0x844003800b026e 0x38c28e8a8902ea 0x3a617780f681ab 0x3de005800912ba) (w 0x5d63ec82e9121d 0x213c07e8243069a 0x3dc01680070fba 0x1474544813301aa))) (q (q (w 0x2a8a06ac00b01c6 0x174c1fa89190996 0x5fc544800b02b2 0x2c28e80d51512) (w 0x63400881268267 0x90407782070eee 0x298409d8107042a 0x4cc2748073004e)) (q (w 0x2c07180d50a3e 0x257456484a88267 0x1440fe81c70212 0x4cc01182f3076e) (w 0x38c28e8a8901aa 0xb0c00440d58016 0xfd41fb80730196 0x4ce0c1851081c7))))))) (q (q (q (q (q (q (w 0x32c3d5876f0955 0x5fc28f828282ff 0x84628e80d50016 0x2c108827f02fd) (w 0x2aac30d40d581aa 0xff403a80f68423 0x2c02e80d50a3a 0xdb43f940f781aa)) (q (w 0x13fc3b8421986e2 0xb407e8174845f 0x3544ae83670016 0x8ba06ac51d01ee) (w 0x25448a40f78656 0x5d642584250286 0x1a2c38b84850c61 0x90600b8862845f))) (q (q (w 0x84603a82110ec5 0x97e38d892b0e39 0xcb401385010c05 0xa0e0bf8a890012) (w 0x54c004803d0bb5 0x147c00a82830042 0x147400581550b9e 0x574530415381aa)) (q (w 0x97a0aac19502b2 0xffc10f875509da 0x5fc03983f70436 0x173c00a815504c2) (w 0x4fc06a851d0016 0x4542a2415382a6 0x45638d8a5d0e3a 0xad20aac1010fb1)))) (q (q (q (w 0x73a0acc1770022 0x147c0ac8115132a 0x45600584ab09da 0x1a8436482690025) (w 0x147408a40138e46 0x90c12880ea822b 0x139c08a856d0da2 0x1c1c010817f02aa)) (q (w 0xb0c17284191416 0x844463800901c6 0x147400581370a3e 0x25fa071c15301aa) (w 0x1cc07d4115918e 0xcc41fa83fd083a 0x4207dc0070482 0x81c093852d0616))) (q (q (w 0x3ec0ad856d01de 0x5fc07c8177042a 0x298428f851d026e 0x1cc01381070276) (w 0x54c0058007023e 0x852071c0e301aa 0x33c06884ab0266 0x34650583f4819f)) (q (w 0x3be19584ff157e 0x1ce207dc5ad0dd9 0x59c051812f0b62 0x36c07d892b0f9e) (w 0x1e4424284c7093e 0x190c30b85f30ca2 0x40c00985350c92 0x130c39d40a393c6))))) (q (q (q (q (w 0x1b144ed826d04d6 0xa6014871d1256 0xf7c18a80a3001d 0x82410f898905ae) (w 0x13b4163851f08ce 0x7540de40db8952 0x1b0c3478485032e 0x28c00982330d76)) (q (w 0xb1c07884671312 0x13b40a383ff0206 0x8cc01440138952 0x26ec0e486c5007e) (w 0xc54324864f0426 0x3ac298816107be 0x1c6c4f184e705ae 0x4c0c9810d1312))) (q (q (w 0x12a4276836b01b6 0x45415c82ef058a 0x17c03a81470012 0xff41ff84191416) (w 0xf9c016805d07ea 0x3bc1ac80250412 0x147400580e30a3e 0xb04007401381aa)) (q (w 0xb5c2b683df062a 0xbbc16284a906d6 0xff420c80750012 0x4c005805d07ea) (w 0x25fa009c0d501c6 0x3c16a402985e6 0x3f43ec83df05d2 0x2c06a80e3005a)))) (q (q (q (w 0x1a8a009c013000e 0x28e376868b0c4a 0x3561b983770951 0x1c7206dc0130016) (w 0x38e32186510f9e 0x3ae0bb81730955 0x38c38d810f13d9 0x28a2071c013084e)) (q (w 0x57c3de80e300a6 0x11240bf8443004e 0x38e00580db0026 0x13643de832d0011) (w 0x29d40718501027a 0x36c009844902fe 0x19c410e40e38016 0x9c03980b701df))) (q (q (w 0x231a07dc0db0026 0x189c0af817f0f7a 0x2c09b80fb0042 0x3ee07180db0026) (w 0x43e05a80b706b9 0xcb40588865042d 0x1cc05b810f0012 0x3ec071851f0026)) (q (w 0x5fc27b88c6821f 0x3ec08784650196 0x38c06d80130016 0xfcc39b838681c7) (w 0x240c280813d09b2 0x3ec29c80ce81f7 0x5fc0138a610276 0x43e28880f8819f)))))) (q (q (q (q (q (w 0x8403980b714b2 0x2c28f80e3019e 0xe8a067c0db0026 0x33a06dc6e713b6) (w 0x1b741d140cf8a3a 0x28a453740e38d26 0x1884213821f1312 0x2c0af87bd0026)) (q (w 0x1ef406588c7042a 0x3540bf802702be 0xd5a08ac00b0026 0x21c16984430712) (w 0x9241038127060e 0xfbc1f9824309ce 0x2984083821d042a 0x33c28f8115000e))) (q (q (w 0x57c3de80eb0196 0x4c06a817f004e 0x9a083c51d0016 0x41c28e80d501f6) (w 0x43a07dc00b0026 0x2c07780210046 0x3ec05b80730042 0xd4435741078026)) (q (w 0x2dc05882e5058a 0x4c07d800b019e 0x36a087c107065a 0x1c742a186570bb2) (w 0x1f042a141158d9a 0xbc048885c825f 0x1d1405a810f0012 0x2dc039810714b2)))) (q (q (q (w 0x24600980fb019e 0xcb41628a7f0161 0x1c6c097871c819f 0x133c10f80b107fe) (w 0x33c00487bd10ba 0x147421384a909da 0x1cc0838a590016 0x4c07d8091016e)) (q (w 0x13442768114819f 0xb0c058884b06aa 0x24406782d905ea 0x14742248023084e) (w 0x4c07d8459020e 0x2460bc87bc8027 0x111c2b287af0115 0x22e00987e30016))) (q (q (w 0x33e28382ef0951 0x33c0bf8993004d 0x33e009800b0012 0xb407e87d50fb1) (w 0x9c00580130a0e 0xa444c940cf819e 0xc8c3a4817481f7 0x9c1fe85070656)) (q (w 0x3ec00180750ec6 0x3ec067800b0026 0x22e04580130016 0x142400482e50951) (w 0x116c0058027019f 0x12aa083c0130116 0x9c087c50902aa 0x22c083845b0016))))) (q (q (q (q (w 0xa443f441078026 0x279c28480f8822b 0x57c3de40f9804e 0x3e408380270522) (w 0x4c045845b0016 0xa4c03984e88117 0x4c045810788ba 0x4ee28084d88117)) (q (w 0x1aa44ec88eb0d19 0x12b43b7883c828f 0x54e08181ff0956 0x55602e82c30195) (w 0x19d4352891b0d19 0x7fc0e5883c82b3 0xbd4065415b8206 0x59e27f8aba82bb))) (q (q (w 0x16aa0b9c50104f1 0x1eba0bac56708ba 0x242425b419588b6 0x6f62f0864912e6) (w 0x6ee0dd85dd0545 0x1a8434483090dd5 0x72635a86c90e06 0xa320e7c6a104c6)) (q (w 0xa542ae42118466 0x2a0c10c80088427 0x5144f8421980ee 0x90e14a87e88483) (w 0x12a2044c5070111 0x47c1fe82498586 0x25d2128c55d015e 0x234198811f002e)))) (q (q (q (w 0x1c4c26e871e84bf 0x3a607480268507 0x9a13cc50904f1 0x20c213bc10304ee) (w 0x187438d89ed098a 0x4ac350428b8f2e 0x9e613c8298851b 0x157413c829504ed)) (q (w 0x1574044817e84ef 0xa864dc852484f3 0x862151c071023d 0x941798089138e) (w 0x278c322408988ae 0xa1c282855a8433 0xcf419c84708553 0x1a1411486b0856b))) (q (q (w 0x7bc34242b98e36 0xcc2162c525057f 0x2bc2ae42c780ba 0x14c438d42d3958e) (w 0xb5e4f1879705ab 0xb6e1b682c3023d 0x612170c1e70b05 0xff2090c1210bee)) (q (w 0x40c4d8418585b6 0x940bf886085cf 0x43c39542ed8042 0xbde25c86d685df) (w 0xbe636b830101b5 0x1b1406d88010fa5 0x12bc16c86ff0dce 0x3e406787bd02f2)))))))))) (q (q (q (w 0x117422d84270d0a 0x142417784570e4a 0x18ca177c7190522 0x1ac43e984851246) (w 0x276c37387110d8a 0xbbc22b86850dfe 0x15c2177c72b0e32 0x142414885570a42)) (q (w 0x2aa414a89c285f7 0x239416c88cb0bf2 0x142424284bb0cda 0x115c21387110d62) (w 0x115c39286e70603 0x1cac38c82ef05f6 0x7e60fc89c085df 0xb642e487cb095d))) (q (q (w 0x98c16788270a36 0x6e43e688ca859f 0x209a17dc5c50bb2 0x142421388e505b2) (w 0x1f9c34e43078dce 0x287c38d41f983f2 0x16ec12186490abe 0x19b416781e50d3a)) (q (w 0x109c3428199060e 0xeec36289db0a12 0x121435886ff0dce 0xeec24281f90e22) (w 0x276c37387110d62 0xbbc005808b0dfe 0xf2c457084e 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218257487577106),(5,16711991515),(6,841892324332782483405841801256),(9,139654688628923),(15,1540297599323136022),(20,9187519003931237343439),(21,1269909),(22,15503843494),(26,29017724957496355705962526),(29,1724932538856071221),(32,1387144423384981554),(33,11437553313642615029791),(36,103366625961301253300871199),(37,8265114235804579315848),(42,122608902652055),(44,1261061226340196374),(45,187473309876274),(46,15503843531),(48,27505866598602031528951835),(49,6936804533563641110676),(50,274849892430181496961257136146),(59,8191340768108593004690),(62,841895944026646563144132395037),(63,479138343779741987957084058753565821599774),(64,4686035980413936525365),(67,69823362217059869948977298),(68,631419243582268977050400800926),(69,16711901371),(70,999919527357005975),(72,8080529691030066618515),(76,210015244001311),(77,1148547112294277310),(78,66524480446514),(80,115463853326510728799469599),(81,93701122929993593387991102),(82,15033704603),(88,120960977551519),(94,9187406393047214530718),(96,1585320401457315869),(98,1039908020416364322709259640882),(101,127007419056286),(103,9408879919618457878674),(104,1013431976647540908),(106,15503974607),(108,1558297154291458074),(109,1540348726613835846),(110,1720444883556851791),(112,11363487114170745593876),(113,103371053603221157259558966),(116,8523382158137434161310),(117,15503597743),(119,8633932013241286017178),(121,572025876515348533),(122,51510039263269477034498124828954214431),(123,8671010166567828152483),(124,77077544382596244342857886),(125,1148544913472184495),(130,139654688358568),(131,140202430914719),(133,1040435979876753583),(135,140203236327599),(136,9371999958214516793416),(138,1153061707843068079),(143,8634076146023695663258),(144,589316889465485269564592038054),(149,1396163717603221559),(151,4686036005155095937084),(152,6369414459848786694579663816376346),(153,1144045712696787135),(154,127006881996969),(155,1144042963716391110),(157,1058472919582498986),(163,12618536819004386558010),(164,114859537981652103437107245),(165,628949710548714116696536743996),(168,130857655943341),(169,1121523313090568350),(170,127007217705118),(171,7084378482304758366344),(172,475425196851623666408468701242),(173,136904701305001),(174,8523359645637191155870),(175,15503581355),(177,792373505903281064101879808032),(178,112163139592373),(179,9298217486070337626316),(180,9187518980837935972488),(181,11437233557518980341782),(182,11437481256048577101871),(185,129208119845033),(186,1148554808875557023),(191,127007418998942),(194,1053964373293850778),(196,102766959628342598346358838),(197,5111746643766348181702675004063814),(200,63144699026110621330755484294800957490),(202,1153061707843330255),(214,623992510225384299524386553962),(216,1387141674136125476),(219,3615998738193965293618),(221,2535462151401982389519270893846550),(222,69789216417210510720529489193283190876),(228,5111721881942436534074425775980606),(229,1040436529632567462),(231,41875225656872440087137695956833148987),(240,864791195288543289),(242,77077655085588032733577391),(246,819754099503210553),(250,206716306907177),(257,136904298930279),(258,9187518986335896805540),(263,16644751449),(264,4612100385330925314068),(265,1148548761762848943),(268,76170960274964613857509432),(274,37782326334113491792052244),(275,1387141124380196893),(277,208915598368813),(278,1711436584387567645),(279,628949710917694051759322202238),(283,13909408017268712341533),(285,1058458075168858268),(288,39216972425023949205077171292744253602),(291,112162871140533),(292,130857387516099),(293,1139515171880214682),(294,139101912670395),(296,631421359755927690704930324639),(297,8670983146620136554655),(298,139101912703165),(299,1135012671898730676),(300,1663173),(301,4095654622004349616158),(302,1135019818724311220),(303,70730351788226114873671831),(307,5152356028815065782730765967515701),(312,12215083159),(313,1720444883153936415),(315,5172603778213533150567252897374366),(316,631421359645206677371137474718),(321,1135043461243666541),(325,126039814907786119481245770),(326,93701048998870218395099195),(334,1144028117624897718),(336,1693459025222377560),(337,70730351788226114873450643),(338,1029994525689216141678560600102),(339,1157531219791372454),(340,9445881512851785916591),(341,1153061707239121071),(342,12618608884295005823058),(346,12986944728738331992133),(348,138550948823101),(350,4612172442925231693850),(351,12080586809),(352,1153058408301600937),(354,206720266608728),(355,1053969320089575618),(357,1148544913002586302),(360,1153061707239137467),(361,9408893446363412684955),(362,208924121595996),(363,229265087742044),(365,8634076146023494377626),(366,31133049908326391303356434),(368,4612172442925231677460),(371,9408879922918737764521),(374,1148547113099706543),(379,1638521),(380,7140254996157169673250455197253701),(381,69955451063623578062749181011141517362),(382,186922815750197),(383,38884422118876493127331454452682211487),(384,347126898864022747418533311415452042985559),(385,229254751731762),(386,4612095894375950123061),(398,1486237360290619461),(409,563003285909807157),(410,1004422027338637506),(416,1148548761762881719),(417,15034097867),(418,1711436584052072501),(421,8191340775256492654774),(429,210015244394575),(431,8376949635118416150647697652203550),(432,12617969311018801291286),(434,12618072894360322195535),(435,1135030266299637969),(436,1004421478052601992),(439,8117553783566612283539),(446,1531277205794603061),(447,1747441190875791432),(451,103366643802266),(455,26374463522),(461,29621929576841346988523540),(464,4612172441275964235802),(468,28413003779752412666306598),(474,8523395679932774949014),(483,1720444882482872351),(488,123158725075033),(491,544988887534764097),(518,1153061707037761695),(519,208915598680141),(520,1040455223880638665),(522,126458535788730),(540,229253677752355),(542,208915598319661),(544,1121520016770474167),(560,1153061708111864023),(564,309521583406484639259858272312),(565,1153061707843117231),(566,1148557008704118959),(567,4612127424522687569973),(584,310777513829957650),(586,15385147558010628489266),(590,36573253062157757671997462),(593,113262651236539),(600,28413003779759010407211063),(602,1013424828613771422),(606,138551888248956),(610,1630371791967707210),(625,139104127639708),(626,1148557009912447166),(627,16913375466),(636,14094370921041806483550),(637,14020579464784290562140),(653,237501088940082),(678,140203236450487),(680,5213210689498272066079103405883554),(697,213859441066002),(698,186923487027253),(699,11437274093764252966950),(700,216059135492124),(701,32946032777861764011687964),(702,67706930285912033512136763),(703,36573252940546272940818452),(704,7084410014100092207255),(706,3547457),(707,240188780772721991280061063223),(708,140203504656559),(709,213310356422684),(710,2878034374362090684444),(711,217708402933788),(712,227055728476210),(713,222656205258780),(714,231453774987314),(715,213860246470686),(716,210015244378174),(717,217708537167902),(718,3383639),(719,235302065684530),(720,12581102845019237793862),(721,3514711),(724,3514649),(726,186923151450165),(727,164382088986652),(732,3416373),(733,3449141),(734,170980635459634),(736,8781690577125961613367),(738,3449143),(740,3547447),(741,3383611),(742,3416379),(743,8670983146620136677548),(744,7084410014100092207259),(745,138554371735773),(747,9372022478411073536182),(748,3449175),(753,77077839544019371282784442),(754,3383643),(755,3219787),(757,792342078517993555556810948667),(758,1715922041469329476),(760,3579091739247999721525),(761,3449173),(762,3394592755719246094386),(765,1148547112294113455),(766,3416411),(768,1540370725571575990),(769,1135037963753324746),(772,169328817659957),(773,1720444882952658999),(774,3468402265407464456212),(777,3514721),(778,981884780365406231),(783,3481963),(785,4685887375921562181685),(788,1878051628054667332),(789,1720444882952609847),(790,15704498285),(791,14094177265709348806750),(796,1144019870682701883),(799,1071983718196175011),(800,100066833408057),(802,4612231013361833705528),(808,3383679),(809,1148547113099649225),(813,9408974513905283481787),(818,117659019141160),(820,136902620946615),(821,15436677288),(832,106389051208817217095868447),(833,8633913994991197044797),(851,1148557009174143195),(854,4685914399168258334775),(870,123159665246297),(874,69521425968616984666505402),(878,117659958665270),(892,1144037465285902431),(893,140202833617055),(912,9372063005311704694879),(914,136354475982937),(915,123159664599129),(916,1884281),(917,2031846),(918,864791196093849657),(920,1040449724912951465),(921,127006881947811),(922,1693459021128466487),(924,215509513912350),(927,1148554809077063881),(928,1711436585125814325),(929,1720444884026351671),(930,869299194237984922),(931,1148538865957069002),(932,1148557009912447198),(933,3383607),(934,3088695),(935,9298167937126104465502),(936,2804202360970796040210),(939,9372022455321329320094),(941,2810197),(942,209463542431794),(943,1148521271623147674),(944,11437373172956122243122),(947,123157382692885),(948,310772565826306066),(949,1076482371497976015),(951,131404995747998),(952,1071985917487964323),(953,1148549312122708151),(955,127008023060646),(956,3137879),(957,945879890288338208386951086135),(958,1148538315932745878),(959,3137913),(960,3416405),(961,1697907642959806532),(962,188022797295671),(963,29319845695890279371259940),(964,210564597612600),(965,4464526445387444584468),(966,12618536822302921441344),(967,986406529182982294),(969,1148524020402397338),(970,1040432681274646678),(971,3416445),(972,3121529),(974,9408825884121323061434),(975,1711436584052072507),(977,15237582610421116452943),(978,3449209),(979,1013430327178879126),(981,113262516822174),(982,130857387614409),(983,1153061707843354831),(985,1720444883154165822),(986,130857387352233),(987,869297544769233046),(988,3121493),(989,169882935853116),(990,986392784549527699),(994,13909268418326325510214),(995,15973802023),(996,77380587516749996168175785),(998,130857386434599),(999,1720480622986649694),(1000,1693419986250899511),(1002,1071983718397493406),(1003,1153061707239137463),(1004,1638568),(1005,115463853326510728799469615),(1007,1153061707239186625),(1009,1148554809278423230),(1010,140202699579566),(1011,29622150964808873643827255),(1012,1153061707843092655),(1013,93694149362606511313272854),(1014,1148554809949610209),(1017,1071983718196240547),(1018,1531274456747139092),(1020,1531274456747139140),(1021,1531277205794676809),(1022,563003284097769522),(1023,12617996333166656897079),(1024,3088727),(1025,1585320401457348673),(1026,15705358435),(1027,2810167),(1028,25233924161),(1029,1387139475112869924),(1030,1376377),(1031,309514329740872988888255602720),(1032,209465488818270),(1035,14056689230934203318308),(1036,1711436584052023349),(1037,12617996334815991488567),(1038,1720444884026400827),(1039,8523395679381676802206),(1040,1153061708111864030),(1042,77078319276469324007325883),(1044,117661166788694),(1045,1153061706769293471),(1046,102266796671027),(1047,1153061707239055519),(1049,1531292599292977220),(1050,15495828025202067570717),(1051,1040435979809480854),(1052,2842965),(1053,14094177263506634424379),(1054,1040435979876753577),(1055,1148548761561784510),(1060,93700274307639331088908310),(1061,138553499295917),(1062,1711436585126076507),(1064,1531274456747098189),(1065,1062978717293699247),(1067,869299194237984938),(1068,1720444883153903647),(1069,1153061707440644286),(1070,122608164495519),(1071,1062978720179642575),(1072,1148547113099706558),(1075,963874786412675223),(1076,12618117933655130783799),(1077,1531277205526167629),(1078,127254089670637592945246263),(1079,1878054926186668085),(1080,1148549309102055482),(1081,1071985918628880557),(1083,1040449175090118822),(1085,11437553315291949621270),(1087,1896068775611613237),(1089,1531290399934177300),(1090,115465402853035462873514063),(1091,6896259452208435238702510529282068),(1092,1040449724778659998),(1093,136355146301539),(1094,544989436820521010),(1095,2031784),(1096,1531272257321115668),(1097,9371810782839703584831),(1098,139652339056723),(1099,102266125508775),(1100,1040453574143320214),(1101,128654940856372),(1102,1387177408666730549),(1103,25233924152),(1106,123157383282747),(1107,1896048432431693877),(1108,127006546518185),(1110,231454378967090),(1111,206716306907192),(1112,7748737179928536761279703933476946),(1115,11363640236558076231700),(1116,520014602124716410713876761506771750051868),(1118,1032513932520806920036964327474),(1120,130857387352239),(1121,130857387614403),(1122,93696436884974090198638642),(1123,1040449724778561682),(1124,1121523315708190921),(1125,1540282755513507910),(1126,2039932),(1127,1715937984387751991),(1128,1711436584387567669),(1129,1387141674136125481),(1132,1531274456948473924),(1134,230905831194684),(1135,96718677547956825762471984),(1136,123710025162926),(1137,1878069770264780853),(1138,1071983718196175017),(1139,1531292598890332180),(1140,208915598630972),(1141,1540282755446358071),(1142,1153061708312879287),(1143,3121473),(1146,1720444882751512638),(1149,12618144953603694714902),(1150,9482639885863357194394),(1152,1153061708111863998),(1153,1062978720179380399),(1154,1387139475112747028),(1155,1040437629345521833),(1157,968380583385489559),(1158,1720444884026613847),(1159,936859236700815528),(1160,29621892683356498305671218),(1163,71939757146614470372851874),(1166,1711436585125814331),(1167,1387141674337476644),(1168,945889557857503962288917987359),(1170,126457461932231),(1171,14093884482799194873911),(1173,4686036005154961473596),(1174,1148524020133863590),(1175,1153061708312879291),(1176,1720444883556900943),(1179,103366736641765695558377542),(1180,100063880609846),(1181,1148547113099509926),(1182,4612172461069388365874),(1183,58035154519348314022256690),(1184,999917878961954975),(1185,131405465313438),(1186,9445881514499979534494),(1187,140201558532279),(1188,1139541563380416668),(1189,140204444491991),(1191,999917878962151625),(1192,1153061708111470767),(1193,1153061708111790287),(1194,1153061708111732943),(1195,29621892683356498238545970),(1198,1135030266299637957),(1199,4612172461069723951154),(1200,1638503),(1201,1884360),(1203,123159933067357),(1204,1884328),(1205,7084387493899240202298),(1206,1711473419906416693),(1212,130857387679935),(1213,4686036004055785594950),(1214,4686036005155968368732),(1216,986406526565646483),(1218,122607896027295),(1219,571994493996662073095202496662),(1220,2039860),(1221,120960977461407),(1222,864790092622274612),(1223,208915598770267),(1225,1148544913472209071),(1227,968378385771577491),(1228,1135033564565127261),(1229,119860459299015),(1230,860289794953273506),(1231,1076460377775333538),(1234,208915598762081),(1235,77379554490087314837536928),(1236,139650862145591),(1237,77380661222659848177696918),(1238,140202699612334),(1239,103915929772194),(1240,1148544912465666214),(1243,115457101723629448165965854),(1244,105565331071033),(1246,77078319276469324007325879),(1247,9408915964910835785879),(1248,1148544910922014895),(1249,1040435979809628329),(1250,77077839584549566758051999),(1251,999917328065290387),(1252,1148557009174143183),(1253,1148531167496429742),(1254,15034138713),(1255,8781690619464139595927),(1257,139653010866271),(1259,9372081019710214209631),(1260,117660227100730),(1261,1753171),(1263,123157786034344),(1265,16913350765),(1266,1148531167496462510),(1267,140201558532283),(1270,208922913775676),(1274,56221692002956122870136852),(1277,932350688801276086),(1278,11584848046354197815322),(1279,999917328065282203),(1280,4464553466433909489719),(1281,864790092890742843),(1284,138552827412563),(1285,123709890977964),(1286,113262516879511),(1289,1148538315999994054),(1290,93701049143017298549768254),(1291,1062978718233223341),(1292,8707723493685574607012),(1294,128658296529007),(1295,114857251076368392204533885),(1298,9297996782744386895935),(1299,136354475212889),(1304,138553901154425),(1305,986394981894971547),(1306,1711470125062791260),(1308,1720477324451766366),(1310,1135033564967780445),(1311,105565330595899),(1312,1008923972664533078),(1313,864793395117137981),(1314,138554169589859),(1315,1135030263882686522),(1316,106663500800151),(1317,102266662355071),(1318,1013430877136019658),(1320,16913268829),(1321,1135030265761734742),(1337,1008906380478488630),(1339,123710025195694),(1340,1144045712696926382),(1342,7527140881267734954138),(1346,9408830389920308936850),(1357,1058448727910678691),(1358,986394983572717723),(1360,14020390286112150356027),(1363,1153061708312797359),(1366,12544920994888417247324),(1367,1067475172176011466),(1368,58337681405931763935813792),(1369,1148531167630713006),(1370,7121289988698977624212),(1371,105565599539261),(1372,1711473424000327772),(1373,9298230999068242993356),(1375,1071985918628978861),(1376,9408825884671951364297),(1377,9298167941526633947290),(1378,1148541614937350327),(1381,102766959628342596131766326),(1382,8633941017688204460089),(1383,10331185593159076478998),(1384,1076488967493869762),(1385,93094372470733871977480228),(1386,188572821504050),(1387,1148554809076883639),(1388,1058469622390153421),(1389,8438017250200514750689917654179890),(1391,76776087713453984338837628),(1396,3615976217996805308466),(1397,9371954901326583218356),(1398,3800443658733900865586)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2458785 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x287a0fcc4851119 0x28f427d42438f32 0x12cc40486c0859f 0x102c17c883285df) (w 0x18d43c086ff0e36 0x18ec30986330b3a 0x24425742f98e4a 0xb6431f82f9019e)) (q (w 0x109c319859d1196 0x142422b8725050e 0x7b2048c1e508da 0x5c44e087450242) (w 0x33c3de807502f2 0x22bc0e880f9021e 0x142422e845b0122 0x24638c81e5050e))) (q (q (w 0x167446582d90195 0x117422d84270c66 0x6340808120819f 0x22bc0e88301111e) (w 0x115c3928287019e 0x1c6404881e50a12 0x24639584570dce 0x244005856708d5)) (q (w 0x233c34c409183ca 0x115c39280ce81f3 0x14940b98640819f 0x24422b8725019e) (w 0x1b9c04885051182 0x1052067c71908ae 0x2442fd80cf08ae 0x7c02b8472819f)))) (q (q (q (w 0x1e042ce86130fea 0x102c31a86330c76 0x117422d817e80af 0x116c065410f8016) (w 0x6e2090c00b08ba 0x232c2ff85c90f8e 0x98c0ec812105b2 0x1ad4350866f033e)) (q (w 0x115c21386eb0d92 0x157c2b385050bf6 0x2c0b9810f1202 0x1922090c091019e) (w 0x1e7c0cf81d905f6 0x294434e866d147e 0x5c600581730a0a 0xb6446584950bf1))) (q (q (w 0x1a3c205819f0196 0x1ac41c581710d7e 0x43c48085670abe 0x2442fd80cf0016) (w 0x484213845b08ba 0x2302087c4570dce 0x43a090c00b0a0a 0x2440678121139a)) (q (w 0x6640fc409188ae 0x24604889ac819f 0x264c010802502fd 0x122087c72b0122) (w 0xb3c38640498862 0x48407c86c08243 0x67c24a40f98966 0x166c16e89368243))))) (q (q (q (q (w 0x6842ec886d0092 0x26944af86490346 0x122c1c5840b0506 0x1caa024c71f0e26) (w 0xb8c12f417181f6 0xee41e88a130762 0xd0c1f1830c8343 0x102c16b41a384b2)) (q (w 0x137415e41d98e36 0x1c0c34b86fd0d7e 0xec417583e483cb 0x646111819083db) (w 0x6420fcc7970b9a 0x15c42ac4191833e 0xb3e4c9872a84b3 0x264c14a828704f1))) (q (q (w 0x1aaa13cc0210a12 0x257c35d41e583ca 0xb76364868f033e 0xb8e38d82bd0d39) (w 0x2c048808b04f1 0xbdc38c410f821e 0xbe6283802684f3 0x1cc1fe82db0345)) (q (w 0x2442ae810f05f2 0x3f401641a384f2 0x9e408787d485f7 0x43c17c81a30526) (w 0x232a0d1c1a30526 0x11c1b04301885a 0x33a183c5970ae6 0x1484362868503d2)))) (q (q (q (w 0x1b9c38c86b10e22 0x1ebc55940cf8346 0x33c2b181a38ab2 0x2232067c10f0122) (w 0x33c3954309832e 0xb7e16f8300819f 0xbe2168c56305a1 0x2442aa810f081a)) (q (w 0x2a12180c0cf0ae2 0x11a41eb430b85f6 0x1ac413181dd0446 0x1b1434e871b14a2) (w 0xc0606783010dfe 0xc0439280cf01f1 0xc06039875e81f3 0x244189c28f04b1))) (q (q (w 0x1d1a18ac0f9019e 0x9de2ae829704ee 0x15c43d789cb0ab1 0x33c07c810f0122) (w 0xc5e0678a3101f3 0xc5c18a80cf0485 0x14c207cc0f905de 0x1c7c20587970506)) (q (w 0x163c09684c88487 0x1fe403e886b063a 0x17cc30f85e90b36 0x1214324864b10da) (w 0xe2c2058283134a 0xd640ed871f0e26 0xa3c149869f004e 0x183c34085df07ce)))))) (q (q (q (q (q (w 0x1c7c205810f0486 0x3e437487010d8e 0x33c12c82610e4a 0x4ac34f407d8122) (w 0x141c4de412d8dd2 0x1acc0968297004e 0x90c2e1825900fa 0x33c07c87010d8e)) (q (w 0x131203ec091021e 0x187c3fc85e9063a 0x192432585f310da 0x102c02489a509e2) (w 0x1c4c245871f0716 0x17e438582df07ce 0x33c38086e90486 0x126392807d01f2))) (q (q (w 0x105402483130d3d 0x33c04880f900fa 0xc1c023816a8093 0x11e2c7858b0002) (w 0xa9a03ec0cf0e35 0x1cc18080ef0212 0x75c18440f9850a 0x1bf433f8485025b)) (q (w 0x69c4af416b8d2e 0x220c2928685090a 0x14c432485f30f4a 0x278c0b587110816) (w 0xc04013416b8dce 0x2094283816b047e 0x1240678725021e 0x257a0b5c07d0122)))) (q (q (q (w 0x69e38889e3090a 0x1b9c37f86b1033e 0x1f4067816b0d3a 0x3e607c802682d7) (w 0x18d20d3c199034d 0x270c33681f503b2 0x1bfc35881a70d0a 0x26f428380f90dce)) (q (w 0x1f40b582850fae 0x124067810f0122 0x1542024c7190e56 0x9c19580f7157e) (w 0x218427e82930aaa 0x244024810f0e56 0x244430872880fb 0x170434e40cf8092))) (q (q (w 0x33e39580cf04c2 0x12406784fd0e55 0x3de4e58860819f 0x33c048810f0e56) (w 0x12aa067c6e70092 0xcac55f84d9112e 0x124067850300fa 0x2b3a024c7190e56)) (q (w 0xb44150863b0b52 0xee43c7803f0496 0x1cc1fe82db075e 0x2440878049004e) (w 0xff416d878f009e 0x43c048802700e6 0x212c17f404f8092 0x1cc08f83f7000e))))) (q (q (q (q (w 0x43c4f28259004e 0x43c4f2804f0122 0x2b429e83f6809f 0x156401382f10f1e) (w 0x12441f80910a1e 0x28fc4fe407d821e 0x173436286b10d0a 0x148439685250c6a)) (q (w 0x68403e811f00be 0x2442ac8563009e 0x265c463407d8092 0x26fc4e2877d106e) (w 0x20fc287807d019f 0x1f60878049004e 0x2cc05781850ef9 0xabc08b877681f3))) (q (q (w 0xb140e88641036a 0x25404986350a4a 0xc941ff842505ae 0x29c056825f07ee) (w 0xbdc175879d0f1e 0x9c07c807d04b2 0x24402481a1021e 0x143c024854d009e)) (q (w 0x43c01380f9107e 0xec2027c0910092 0x13f405987ad07ca 0x43c024802710c2) (w 0x13e395804f0122 0x1f62f189fb107d 0x13c17985070951 0x222024c72b0092)))) (q (q (q (w 0x12438c404f8046 0x2262d183a68093 0x1b0c3b084850b79 0x147402440a78d76) (w 0x24417c855c82d7 0x686024800b021e 0x1e544c483a10979 0x17c0b580490016)) (q (w 0x6141b6808d0cd2 0x159c14c826105ea 0x257407489e30342 0x1ac4005810f0122) (w 0x69e024808b02d6 0x2a0c9c1930481 0x64a0dac08b04ee 0x6c0da851f04ae))) (q (q (w 0x9c004832300d6 0x139c04583f707ea 0x24c4e7802e80d7 0x2419183f1084a) (w 0x1fcc035802706f2 0x159c14c854f034e 0x3a41b3808b0342 0x43c0b5809112ba)) (q (w 0x153c3ea80490016 0x684024800b021e 0x24e3d7802680d7 0x124005810f0122) (w 0x1ac027802681d3 0x2c08780e90ace 0x2a035c0490116 0x244074c02304a2))))))) (q (q (q (q (q (q (w 0xb8a0c9c04900d6 0xfc0e041a193c6 0x12b404780f10172 0xc940cf8263084a) (w 0xc6414585c3023e 0x17c0c283fd07ee 0x24435886c50342 0x5d4011808b0016)) (q (w 0x13b434e854f00d6 0x2e6024816b0326 0x7320d0c1a10d89 0x129c0c280ad0cd2) (w 0x124035800b0122 0x12b408187d8834f 0x69e024800b034e 0x2e20dac2c305e9))) (q (q (w 0x2e60c9854f034e 0x69e0cf84851279 0x1b0c352848505b9 0x21c44af41cd8d7e) (w 0xc320ecc6a90d6a 0x6220fac2e50a4e 0x6f415e85f30dba 0x20b40f281d9039e)) (q (w 0x47c02f81cd0a3e 0x8c045800b03ea 0x2e44f1806b02ea 0x5ac1b3895d0326) (w 0x243a0c4c0490122 0x47a0dec2e502b6 0x8c0de825f130e 0x294c205828c837b)))) (q (q (q (w 0x79414585c3148e 0xfdc058805f0632 0x6f40e6818907fe 0x2c048895d06ce) (w 0x278c03581750116 0x13b405c816b0092 0x24fa058c1930a9e 0x20b42e189890aee)) (q (w 0x3c414586ff0392 0xff425683190a3e 0x13b40578261030a 0xa5c2aa89e3039a) (w 0x5d404880b10ab2 0x2c045816b00d6 0x3c40e040b18092 0xfc14584ad0b86))) (q (q (w 0x6141fe877d0632 0x684131819f00be 0x5d404586b10d8a 0x3a40b584ed0d3a) (w 0x2c048806b0162 0x3e407480cf0092 0x2c048806b0162 0x2abc0b3406b8092)) (q (w 0x2c607b832b10be 0x212c2e9889709a5 0x2c42e884ab07ee 0x13f42aa856702d6) (w 0x244005806b10c2 0x126024808b021e 0x1ae35587fd0ce9 0x2b32048c45d105d))))) (q (q (q (q (w 0x27b43228649115a 0x67c35840b9956e 0x1a744f1871b0172 0xf5437380b98716) (w 0x2474242875c819f 0x1c7c363838b033e 0x1c4c374869f0d66 0x142410989e3019e)) (q (w 0x15842b4844701f6 0x7407a40cf8092 0x2234246848f008e 0x1caa00ec38b077e) (w 0x1443be4047819e 0x1242238170819f 0x3d6501867481d3 0x1ac436281910d39))) (q (q (w 0x1e5c2e68049088e 0x1e9a07dc6b1147e 0x1fac3e8803f0772 0x77407d85c30c6a) (w 0x1ac4362869d033e 0x3a438d80fb8092 0x11c02485610ad2 0x111c14a82ce808f)) (q (w 0x18d2023c049008e 0x11dc1d740e98516 0x12422383f7030a 0x11e0238718821f) (w 0x1ca40b3c5090aa9 0x11e0248447008e 0x1c620b5c2ab10b5 0x60c2ac4047808e)))) (q (q (q (w 0x5c602484470d4e 0x62602485610e35 0x15640c8c41b1315 0x9a0c9c049088e) (w 0x1dac35341a1832a 0x9c02484470836 0x62438d8193008e 0x11c08380268313)) (q (w 0x12743e681be820f 0x18cc3a5869d008a 0x157413083410a4a 0xe2c2838049088e) (w 0xdbc1854193820e 0x64c0f080470046 0x41c28383410ad2 0x14c20c9c049088e))) (q (q (w 0x149431a879713c6 0xffc4dc81bd8a5e 0x141c1a085690326 0x6240838049088e) (w 0x41e39483d50dce 0x1ac4111852f0431 0x26c417b4193877e 0x1cac4e181031396)) (q (w 0x7c4342869d0cda 0x11c0c981e903ba 0x19da083c189020e 0x41c362419383de) (w 0x41e37380490ad2 0xbcc165828f019d 0x1cc01380750e56 0x1d60838047021e)))))) (q (q (q (q (q (w 0x20dc18c80e90541 0xee423b88c7149a 0x20fc3d3877d09da 0x9c07c80ad00e2) (w 0x15a42978447009e 0x1b52027c10f0092 0x33e02484471582 0x70c0e281570cd5)) (q (w 0x44526836d0efa 0x20fc06783d908ee 0xb4c01385e300fa 0x1242b48447009e) (w 0x6240238075021e 0x10340d0404f820e 0x1f6147855880eb 0x11c02780750e55))) (q (q (w 0x2e629780b880eb 0x15644e583bf053e 0x13c03a8049088e 0x33e37380470312) (w 0x3a6024844703f1 0x9a05cc3bf0171 0x1d405c81078df6 0x1d602480470312)) (q (w 0x2e601386fb0d75 0x2e2048c091004d 0x33c048804900ea 0x9a03ac047009e) (w 0x111c03a885b01f2 0x11e02780470092 0x13c02381950e55 0x18d445740478e32)))) (q (q (q (w 0x77407d88bd0dce 0x1c6c34e86c5033e 0x218427e82610d62 0x15a42b0865b088e) (w 0x72027c0470092 0x16743cf81490826 0x8dc3cb85cd0e96 0x22bc00ec6350c66)) (q (w 0x67c0ee80fb0dce 0x1c2434e86c5147e 0x196c02786b10e36 0x1242b08569008e) (w 0x218414a80f6809f 0x111c02780758e56 0x2a72027c049008e 0x1dc42e783fd10e6))) (q (q (w 0xcac2818049088e 0x12422380b08173 0x26c14c872b004a 0x13c01180250172) (w 0x11c02485690ac2 0x9c0c88048809f 0x12422381710ab2 0x2492067c65b0137)) (q (w 0x1e9c3be83fd07b2 0x5ac01380b3015e 0x3de024844710b6 0x13c410809b1461) (w 0x26e0248447008e 0x67c0ee801d0e69 0x1ac434e8a3f077e 0x3dc36286e70e12))))) (q (q (q (q (w 0x1242238821019e 0x33e4a88090803b 0x13c067801d0135 0xaa4083401d808e) (w 0x13c00e8049088e 0x111c0278953008e 0x11a00ec0470092 0x111c176404f8cb6)) (q (w 0x26e3958049008e 0x3a42e1812b0dd1 0x1c7c34f819f04c6 0x13c35985690d8e) (w 0x7600e80490ac2 0x160400e88fd0f4d 0x11c22388610ba2 0x1242b0804f0ad2))) (q (q (w 0x111c03a872b0136 0x1caa00ec049008e 0x12422380471042 0x2c414c401d803a) (w 0x15542b4855d0046 0x140c3538447004a 0x11c00e80b90092 0x7540dc401d8e56)) (q (w 0x147c41689890d3a 0x12b414580f10b86 0x9841fe81850632 0x59c2e8855509da) (w 0x1fb428e87e30aca 0x7404584470016 0x67c05340478092 0x5d4013404f8d1e)))) (q (q (q (w 0x1594005819502ce 0x1d600e8049088e 0x6540b38091008d 0x12422385650016) (w 0x4da00ec075003a 0x11e00e845505d6 0x7422a83ab026d 0x8cc20385f48093)) (q (w 0xddc240407583ce 0x18c00d409186d6 0x100437b406382ca 0xe2c36f409b92ce) (w 0x26c1cc40a7871a 0x200400f409b814e 0x118c00e8464803f 0x4940c780ec8163))) (q (q (w 0xaf435d40b9824e 0x1c0a067c6930d52 0x3a64b386f70802 0x3de41d896b0a89) (w 0x1baa07cc0ff1259 0xb3436d40cf819e 0x3fe30a86de81f7 0x41e449863912d5)) (q (w 0x43e44a801d014d 0x10bc3d987791195 0x5261c586e0824b 0x18ba0abca730d41) (w 0x4ba0b2c6430ca2 0x7434a412f843e 0x5ae21784290d46 0xb020b8c01d0de5)))))))) (q (q (q (q (q (q (q (w 0x12c20bac56d07be 0x1bb436586b70782 0x267c25641858d46 0x64610f88e88313) (w 0x35406580b50765 0x6861758195875e 0x2d406541b987ba 0x102c39140b5875a)) (q (w 0x25604a8422837f 0x22ba0e0c3d90769 0x4e44a4401f803e 0x101c57441c9802a) (w 0x7662148586839f 0x1e1a0eec5a30749 0x58a0f0c401071a 0xad41cb40bf817e))) (q (q (w 0x12e1b4804a82c7 0x79602086090d1d 0x7c6013845112a5 0x7d62a1816f0a8d) (w 0xa5414b82e7004d 0x1d8440388fa83f3 0x7d403f4213808a 0x1aa40cf869280ff)) (q (w 0x8de3c4862a8433 0x11aa120c3c91035 0x100c40742438ad2 0x1c6c1e284290186) (w 0x1bcc37386850dfe 0x94621b86f68497 0x12a212cc29d02fd 0x7b41db425f8996)))) (q (q (q (w 0x78e0f1869c83db 0x175c25542638a4a 0x9de15b82b3022e 0x144212cc0a904b1) (w 0x63408b84ab005a 0x45e13b82590562 0x26740bd827f004d 0x9de13f821484b3)) (q (w 0x97e1a4899b04bd 0x9601284ff122d 0xbac1ea83d30db1 0x3540654283841e) (w 0xa0c0ca820e8517 0xf5451341958772 0xecc05a83ae841f 0xa361d7844b0507))) (q (q (w 0x4fc10d429d85e2 0x263c3dc88e6827f 0xa9e11986c48543 0x1b842d6875b11d5) (w 0x2bc14d42a98cfe 0x1b5a057c21b042a 0xe34379421b8ff6 0xaae119891e8537)) (q (w 0x134c26c8349065d 0x134c1b884d68563 0x19442a580a2856b 0x28e32486430b8a) (w 0xaf649584070de5 0x6cc0ce82310ed1 0x6be07081af120a 0x167a0d9c00710ed))))) (q (q (q (q (w 0x114c01340898112 0xb161bb80b08463 0xeba118c4510461 0x20ac013404b8096) (w 0x14fa165c95512a2 0x62425442cf8ad6 0xb4616285568313 0x1552169c567125d)) (q (w 0x1a9216bc557016e 0x104361404f809e 0x2216dc89b090a 0xe4c34a402f805e) (w 0x15d433c42dd8d26 0xb7e1cb82cd0d9e 0x207a171c7e514f1 0xb8e17185110046))) (q (q (w 0x19da173c0fd0eed 0x269a176c1db03aa 0x11342aa42ef8152 0xbfe1e58aec85e3) (w 0x15643d7816713c9 0x2b44010815482cf 0xb1a0aac3710a22 0x6120aac1550492)) (q (w 0x15f43584185821e 0x1baa124c6c50e3a 0x1a84163ca090fce 0x1e5c0a389ed148a) (w 0x28e432b86550bb2 0x6fc0d3430193a6 0x1adc08786a30e46 0x278c18087170e0a)))) (q (q (q (w 0xb1e4eb82c6834f 0x55600e832502a9 0x20dc093820715d5 0x119402380b50022) (w 0x4cc0bb851f0026 0x3f425585110042 0x11e00582fb003a 0x176450a8aa1028d)) (q (w 0x41c32b80a30b8a 0x5d441b81850f9e 0x11c221808700a6 0x278c28f8013084e) (w 0x8409984ed0a3a 0x7407e84ab0a22 0x11e005800905f6 0x285455081590d51))) (q (q (w 0x195c32a85c50f2e 0x20dc38e81070a8a 0x4c043805302ea 0x12ac27682fb003a) (w 0x21e005800901fa 0x4402881ff024d 0x21c1ed87770f4e 0x146005800901fa)) (q (w 0x4409382070491 0x14440bb851f0026 0x2c17d80fd0956 0x280c0354087803a) (w 0x1ae41681cd15be 0x81c15780a5023d 0x20dc0d3821f00d6 0x21c17589cd00a6)))))) (q (q (q (q (q (w 0x4cc010804700a2 0x1ccc255851102ee 0x4c00482fb01fa 0x14744f1851f003a) (w 0x27640db40478016 0x1463558675148e 0x8a433f895f0cf5 0x1464f1848500a2)) (q (w 0x291435a82670d11 0x8bc0d381ad00a2 0x12a408184ed105a 0x14e4e689e3095a) (w 0x27344168051034d 0x1c6c0c5815b00a3 0x273402982d90e3a 0x2c4f1851f0026))) (q (q (w 0xb8a029c51d003a 0x230c09a84ad0206 0x1442035c007118e 0x54c3da80230042) (w 0x1da010c00b003a 0x4c53b85110046 0x1de0058155003a 0x28544f6874101e9)) (q (w 0x16ec2e2879715a6 0x41c07b86570caa 0x48c0e8820701ae 0xb94008871d024e) (w 0x1dc09a810101d6 0x20b428e89e309da 0x14c01080130a3e 0x74005804700d6)))) (q (q (q (w 0x5641d0868480ef 0x282c1fc805f019e 0x46c12b810702c2 0x4c28e82070232) (w 0x79c40b4087803a 0x45a051c7410466 0x26bc05186c50ada 0x28e342882d01ae)) (q (w 0x237a05ac18f01a1 0x1b143a081e711de 0x4a40c380b5020e 0x21c00886850146) (w 0x1c740808a77028a 0x12ac00984a905ca 0x14c003802100ee 0x11c0aa801d00d6))) (q (q (w 0x14744f184e70016 0x1e28e871b0a3e 0x572010c9af022d 0x2d41fb805d00e2) (w 0x63c5058175000a 0x35419a8136808f 0x740ba83db008e 0x11e103852d000a)) (q (w 0x119405b80ab0565 0x8c151406b81aa 0x1741a54005800a 0x14013888900e3) (w 0x47418840498092 0x1401382e9005a 0x87c035895d06ce 0x11c02483e1034e))))) (q (q (q (q (w 0x1474296815b0772 0x1c005801d0026 0x1a0a016c18d040e 0xb1c350404780a2) (w 0x69c0238a450d6a 0x11640024047939a 0x222406a8070800b 0x56c0238005004e)) (q (w 0x2c00e80130a3a 0xb42b680070a3e 0x2b0c0764005831a 0x271c4ff80110252) (w 0x115417988c90052 0xc28f800b0a3a 0xa60028207000e 0x440ad80210251))) (q (q (w 0x86103856d02ea 0x26040bf80cd055d 0x26bc0768015007a 0x81c001851f0016) (w 0x9c22c88c8805b 0xb409482050022 0x1401080530052 0x2c00e8013040e)) (q (w 0xe00380030a3e 0xdc36282e10d61 0x74009871b0d0a 0xc28e89e30a3e) (w 0x1a5c0b586928007 0x19cc0f3868e800b 0x6cc05c400785da 0xa60cb869c8043)))) (q (q (q (w 0x192435881911161 0x17cc23786510bca 0x1bcc2ba838d0bde 0x6e4384800b0906) (w 0x1474528871b0e3a 0x8e403f402d88ce 0x192423988e90176 0x1e042f986510c1e)) (q (w 0xf3c21585750bde 0x1a7406b8168808f 0x8942dd81d50362 0xae451a81990c92) (w 0x1bcc00580130d62 0xb436b8011008e 0xdc28e871b14a2 0x4e0d2871d08ce))) (q (q (w 0x6aa016c0b702fd 0xf0c02b40478f76 0x9d40b685488093 0x10a40b889d280a3) (w 0x1f52029c39f08ce 0x22ba02bc02709fe 0x1ae1df838b0f06 0xe2c1df87c5115d)) (q (w 0x1de5128a1480e3 0x1c12043c17300ad 0x141411840a3837e 0x2ae2b285590aae) (w 0x2d64a8829703e1 0x1b1205dc3c503b1 0x20436240cd8496 0x1c74342869d1352))))))) (q (q (q (q (q (q (w 0x101c31140818e36 0xf0421b81dc819f 0x285437585c7008a 0x34605386f70d42) (w 0x1bdc38184290dd5 0x1b7c01b82a081af 0x13400440eb8cf6 0x260378008809b)) (q (w 0x94a037c4fd09a1 0xf3c06040ed8892 0x3d60f382aa8183 0x492080c19f1189) (w 0x65c0dd41038776 0x4661ec828c822f 0x11ca08dc2310ab1 0xf1a04cc4350132))) (q (q (w 0xcfc298411d84da 0x18d43cb841300d6 0x2d4055406b915e 0x2d61c980ba8157) (w 0x151a05dc2eb0231 0x23d208cc43b04da 0x10fc490411f8efe 0x4961e783048247)) (q (w 0x1832093c77f1219 0x8c42aa4133880e 0x4de2278940826b 0x15940b381150461) (w 0x5161ed86e6822b 0x159408dc7e90235 0x1d603a870c828f 0x18b416685ed0a6d)))) (q (q (q (w 0x80c08d870882a7 0xb6442441558aca 0x22628d80890b92 0x5660f581df0ce5) (w 0x258a0aec8671355 0x1b9a08ac11507be 0x67c56a4161855a 0x1c2434e81610906)) (q (w 0x1ac42a0810f07be 0x54a0b0c3db022a 0x88c4b086d31332 0x1ac400e86c50e36) (w 0xa1408a83df0772 0x5540b085650156 0xf7c41441538a3a 0x54e1ed81530dc6))) (q (q (w 0xa24027822105b5 0x109c16c87af0196 0x16e42d187ff074e 0x2242e185c71136) (w 0x150408780450ec2 0x73a027c82d04c2 0x1a6c49c82cd090a 0x7429186910d2a)) (q (w 0x255a044c541021e 0x7540274161948a 0x20b44c48089028a 0xf7c1ed83b90aca) (w 0x1fb408a86b102aa 0x8c4049404f82a6 0x15940278295052e 0x13e28f815302aa))))) (q (q (q (q (w 0x8c4228817d02b9 0x1f42ab885b08a6 0x155a03ec565051e 0x25e42aa40898aca) (w 0x22604485650127 0x2512049c0930aad 0x8c208ac9c905ae 0x26220a2c555154e)) (q (w 0x54e03e86b10332 0x155c2aa82910461 0x5540a9882c82ab 0x15940a241538aca) (w 0x16dc11481e4828b 0x1ac42a0810f0b22 0x1d4360415d850e 0x57424186f10dc6))) (q (q (w 0x155c2aa8231050e 0x14744c4894b119a 0x740448153028a 0x244203ac56502aa) (w 0x147c03a40898726 0x5160c18a0c80eb 0x23720a9c5650ab1 0x11f41ff8007114e)) (q (w 0xa6446680a91486 0x60c02785650156 0x1ac428f807502a6 0x2a425a40079312) (w 0x14dc1ff847d08f2 0x18b452185910c86 0x13c2b288cd100a 0x147c03a81530306)))) (q (q (q (w 0x6642a0894b021e 0x2ae00389890d62 0x57629b88a70c91 0x148c49c81610dd5) (w 0x5720b0c9890a3a 0x43c28f81611486 0x1ac40cc85411296 0xffc28e89e31312)) (q (w 0x2a414b81d108fa 0x2ac28380270a5a 0x9840278565000e 0x1e03a81530306) (w 0x23c21183510619 0x9c1c0809108f2 0x147400382930ede 0x159400e81530306))) (q (q (w 0xc3a003c075009e 0x324007842306a2 0x9c1c0809108f2 0x156437d87df0306) (w 0x13c160801d0a3a 0x1e03a80070aca 0x87c11482150d61 0x17c20380d8811f)) (q (w 0x1ac403e821d0d2a 0x16542f28199032e 0x23c29986490c86 0x2624466810f13c6) (w 0x252c00e85410a3a 0x20140be8553084e 0x1c11885050a12 0x8c177400780ea)))))) (q (q (q (q (q (w 0x246003896280fb 0x51c118807d004d 0x159404885090a0e 0x1e0038075009e) (w 0x13e37985750d09 0x15542ab82910fc9 0x1f6114860880eb 0x19b2048c4010435)) (q (w 0x16ec07a80df02b6 0x22c37988e90c92 0x20407982330d62 0x1a142978a1d0d8a) (w 0x1f52054c5410a3e 0x13b43ec80ef015a 0x71c0858109143a 0x287448387b704f6))) (q (q (w 0x292a054c0a903fa 0x147c50e80a902b6 0x9bc2dd80c48153 0x1ac415c89f500fa) (w 0x7540cb80370a5e 0x239c260805a8157 0x6e436b83d30542 0xe3420386230dce)) (q (w 0x65c055808b0de6 0x1c4450e80a90d3a 0x233428f8685006e 0x2a62b388ec80b7) (w 0x1bcc16981250d61 0x2ae00386ff003a 0x75405587fd0d89 0x1c37f869d032e)))) (q (q (q (w 0x13b428e871b0d0a 0x2ae02d871d0a3e 0x2ac05483330d89 0x1c6c201851f0d0a) (w 0x1c37986ff0a3a 0x16c276871d003a 0x17cc32482d48153 0x1bfc14d837c8157)) (q (w 0x5fa062c0ab015b 0xbcc1d8855d0166 0xdcc3a440b38952 0x24e2b380928193) (w 0x37e3a4802d09c9 0x3be46586290bf1 0xbf207ac1f91385 0x42637583c10b42))) (q (q (w 0x1bcc34e80cf0dcd 0x42e0b28ab8819f 0x16c4f1897d0359 0x16e4114804080b7) (w 0xa6c18140418332 0x16ba092c1990906 0x125c0308131044e 0x6644378439090e)) (q (w 0x13842e685b90452 0x1bc2030c4dd09be 0x1e5c114812511d2 0x1a540ad8666824b) (w 0x8a40cc807d11a6 0x18429b41318b72 0x1e5c114838d080e 0x2272030c1250262))))) (q (q (q (q (w 0x104362412583a2 0x199444886628083 0x4c40ad869c8263 0x1e0401b807d11a6) (w 0x14b41ed83df0772 0x4942b681990452 0x104030800b0b72 0x14bc52888188083)) (q (w 0x197a020c0410f2e 0x1860d2815903aa 0x4d2016c0d50059 0x13f406ac557050e) (w 0x27438c41258ad2 0x4c602082290332 0x45a012c1510049 0x104c428411783a6))) (q (q (w 0x3a43b38210826b 0x147c28e867f0e06 0x51e27e80930d7e 0x1f9423085270165) (w 0xf141d440b389fa 0x12a406480de82a7 0x37e21481528193 0x2cc20180b50dcd)) (q (w 0x1c00e814702e6 0x2d627e80930d8a 0xc6442684db00dd 0x183c3cb85fd07d2) (w 0x100c06183c508e6 0x1434786970d26 0x2cc00e80b505ba 0x13f404987b502e6)))) (q (q (q (w 0x984430406f800e 0x30c0a98117084e 0x2d428f867c816b 0x1bbc36f80ff0d2a) (w 0x2cc00e806f0d7a 0xb6425580f102e6 0x13f404987b50952 0x147c344406f800e)) (q (w 0x1c0c37b86a101be 0x1c00e806f0dd6 0x2cc07884a905b2 0x3240b987b50956) (w 0x3ec077406f89fa 0x1b3407486eb01ae 0x147428f80808127 0x4ca040c15b00de))) (q (q (w 0x1a5401b83c1086e 0x4c37f40b38d26 0xa0c1ed80139312 0x2d603784a909fe) (w 0x129c26c825f09a5 0x2b205cc0b90282 0x15b44d340ad81d2 0x4c063844f07b6)) (q (w 0x2d41798173004e 0x2d603780810372 0x195c061c5f30159 0x150a064c6f90a86) (w 0x1c6a002c743000a 0x1ac400286550082 0x14744c480c90116 0x1bac08187028193))))))))) (q (q (q (q (q (q (q (q (w 0x24a06bc04104de 0x22c05380e9092a 0x38c0cb80d70d62 0x1c7432b86550bb2) (w 0x1bc0ad851d1312 0x2b2049c0b50d9a 0x10451240d78116 0x26243c080d70d62)) (q (w 0x12a416c80930a8e 0x56c05a80c909da 0x24e28e806f0e3a 0x1b3404985f901b5) (w 0x32427684a905b2 0x1bc38e815b016a 0x24e05a806f13a6 0x12a455d81b50c05))) (q (q (w 0xadc4d781288193 0x9c06380ed031e 0x3f456c80c909fe 0x8a449540c98042) (w 0x254159826101a2 0x2561c2847f07fe 0x98406882290579 0x25604a825d0566)) (q (w 0x2e417a82c302a1 0x31c04a84ed0952 0x4401080fd004e 0x13fc02e8024812b) (w 0x5cc35880c9012a 0x56c4c4851d0e3a 0x8407e856d00de 0x2d428f80930022)))) (q (q (q (w 0x962138081040e 0x22c06782510dd5 0x262428e871d004a 0x9605a806f02b6) (w 0x4240ea87810549 0x1a8437580fb05fa 0x1c7404580a7019e 0x1bc0ad851d1312)) (q (w 0x3c42b6852d0772 0x147c04980110042 0x940408207016a 0x33c51280d08043) (w 0x9453b80c8804b 0x262438e81730042 0x56c05a851d0a3e 0x24c2b6801100de))) (q (q (w 0x26a008c081040e 0x192415485f3006e 0x87c0a585350166 0x29c37c80e9042e) (w 0x96444b808b0012 0x147c4c4871d09a6 0x5cc02b802302b6 0x5d44e6851d00de)) (q (w 0xb9416c80b50102 0x8625580fd0022 0x2cc075897b0551 0x2410b821f0296) (w 0x171402080768013 0x1ac400286570caa 0x2ab40cb8494800b 0x3a405389cd1596))))) (q (q (q (q (w 0x150c32b86550be6 0x960ba871d0df2 0x1c74012808b0009 0x13ac010400582ea) (w 0x13b42548017002a 0x147c0ad80b5000a 0x44037851d1312 0xc9c21240178102)) (q (w 0xbc02a808d07ee 0x180a012c08b1466 0x2444b402f9336 0x136c12f84d904b2) (w 0x3a401780190042 0xf401280a70df2 0xb9407e89cd002e 0x13b425484ab05b2))) (q (q (w 0x5d402b8023000a 0x56c04080b50022 0x5cc28e89890a3e 0x1e2a002c06f0e3a) (w 0x261c68401079a 0x1c84214801d0de9 0x14c2008c7010dd2 0x2a438c40178c5a)) (q (w 0x862f387388033 0xc7a011c0530dcd 0x95416740218042 0x20840168900804b) (w 0xcc01c8750805b 0xce01186fe805f 0xe61ad859706fd 0x253a01ec15b0015)))) (q (q (q (w 0x176430040538896 0x1b7456540558cae 0x69420580330c56 0x19242f980410caa) (w 0x1bfc4c4871d11a2 0x17651c871c80af 0x10ac37981b90015 0x10432a805700ba)) (q (w 0x262437f871d0d62 0x1a7431186e680af 0x22c37989890816 0x4c37f871d00ae) (w 0x102c297805a8027 0x22c06640578dfe 0x102c019810b0a3e 0x6e437f871d0a5e))) (q (q (w 0x250c097827680b7 0x12b406984ed09fe 0x43202ec1890952 0x13b425582b1027a) (w 0xb9402a854309f2 0x277c045805d05d2 0x102c01980570a3e 0x16c00986ff0e3a)) (q (w 0x125c15040558372 0xf3c01b81b703c2 0x65c1c6840b00c2 0x1bcc28f86850d3a) (w 0x1bfc00980550016 0x1fec40186b88027 0x196430986570be6 0x156205871d0856)))))) (q (q (q (q (q (w 0x1bca02bc08b1571 0x19543cb805700aa 0x249c35c40558816 0x53c03f405b8d22) (w 0x11cc2988535012e 0x1794307864907d6 0x1fec2f787810be6 0xe34215805b0796)) (q (w 0x16e02a871d0816 0x834105807900c9 0x14641c886c50446 0x3dc1398397073a) (w 0x1541e582cd110a 0x17cc04581070d62 0x184c32185cb0c92 0x16c37980570c9a))) (q (q (w 0x1bfc205871d0026 0x22c2f586b080ab 0x15c327858500aa 0x1bfc205805b0de6) (w 0x16ec03e40558026 0x1a7437f88d10c92 0x147c04586b10d0a 0x2a4408801680af)) (q (w 0x195c2f9809080b7 0x17bc42c835e80bb 0x16c25f80910d3a 0x10ac1c6840b00ba) (w 0x1bcc00984a10e3a 0x44202dc6ff00ae 0xf3c436405d8ff6 0x1b4c24189310b36)))) (q (q (q (w 0x10ac0fa838d0ff6 0x1bfc205871d10b2 0xc6426d84d080c3 0x19241f4853100cb) (w 0x102c02e80610c0a 0x10ac2a184ed071a 0x5a02ec71d0dfe 0x19241f4853100ca)) (q (w 0x1742f785f30bca 0xe34205854309da 0x17637f871d0856 0x165435681970479) (w 0x1b4c2c984830baa 0xcdc03d814f0ff6 0x14c429a83e907d6 0x19542f987970bfa))) (q (q (w 0xa7c205805d0cae 0x1bfc38e842b071a 0x15c379805b0d3a 0x13a009c01300aa) (w 0x10435880558116 0x10632b86550be6 0xe3402788391161 0x87c358808b0de6)) (q (w 0x104205853511a2 0x10638e851f1312 0x19242f9851f00a9 0x1922027c6ff0082) (w 0x102c4c4804110fe 0xf437940418dfe 0x1ac4020838d114a 0x4e009851f009e))))) (q (q (q (q (w 0x14a4165862d0189 0x7437f840b0a5e 0x192201ec0131312 0x5e404788e90186) (w 0x117c3f28947038e 0x262400e86f30a5e 0x25b201ec03d0026 0x2b5c05685f30c92)) (q (w 0x1bfc205852f007a 0xf64c48013003a 0x1062ac898505a1 0x13e14281fd0ace) (w 0x74297851f0199 0xf6009803d009e 0x1f641ee82eb0095 0x2ac16f400f801e))) (q (q (w 0x147c1e7840b0a5e 0x74379838d0dfe 0x3c0dc806f0c5a 0x14bc3a7400f8026) (w 0x3c025c033007a 0x13e384800f8a3e 0x190c02f85e501b1 0xa440be8017043a)) (q (w 0x11bc35880750b12 0x1cfc21387e50906 0x1bcc1c686ff0816 0x12c3428013003a) (w 0x65c17f404b809e 0xe34205869d0dae 0x1bcc37f804f0096 0x1a1401e8013003a)))) (q (q (q (w 0x1bfc20581b68097 0x4c00e86f3071a 0x1a142418029009f 0x124c0234029807a) (w 0x65c15381d3009e 0x102c01486990d82 0x3c342804b0ace 0x147c37f8013007a)) (q (w 0xf7c0d08968801f 0x9a456d4013801e 0x4dc05e4029832e 0x1e5c02980290d3a) (w 0x5d434286c5068a 0xf7c003871d0026 0x147c04586f3080e 0x1ee41a24013801e))) (q (q (w 0x1b9c34286c50b5a 0x147c04586f3080e 0x33c38e40298026 0x110201ec00f000e) (w 0xa44c4803d07be 0x4e007808b0026 0x1c00981750209 0x3cc3624029801e)) (q (w 0x1ac400780070e3a 0x1e4c480130052 0xe00580050005 0x2622005c0070fb1) (w 0x1c4b1400f806e 0x1b5a002c62d000a 0x3c00282a107a6 0x2c00186f3000e))))))) (q (q (q (q (q (q (w 0x18cc32880988007 0xfa2002c63b0c26 0x15ea003c31b080a 0x14c429a88b90676) (w 0x192432b883508e2 0x7140e5400b8c22 0x4e0af8142801f 0x18cc3d1806b0b19)) (q (w 0x8c42b840298a4a 0x90c37d82f8807b 0x1f6a023c56901aa 0x11b40d1404b832e) (w 0x11b43f2404f8ac6 0x156140886080a7 0x2332000c19d0001 0x2b541d240038006))) (q (q (w 0x2a9c3f240578726 0x6043f2405b8aaa 0x1042ac805b038e 0x14c0274041850a) (w 0x240401e8860809f 0xc447403d8006 0x16e001872a80a7 0x1b1a02ec2311589)) (q (w 0xc4dc869f03b6 0x4ec16182b080bf 0x8c43d5817b1276 0x7600e8821016e) (w 0x1a1a030c003041d 0xc37440658006 0x1be001871880d7 0x1b1a03ac0030d3d)))) (q (q (q (w 0xc38040778006 0x1ee001819480f3 0x222a03ec00304f1 0xc0f6407f8006) (w 0xe00180108103 0x2632008c3fd0de5 0xf54037408b83de 0x23e2b08114811b)) (q (w 0x1a031c20100c5 0x75c0254007871a 0x24619386f28097 0x1bca049c32d0de5) (w 0xcac379409588aa 0x26620c86f2812f 0x1bca04dc41b0de5 0x110c37940a7883a))) (q (q (w 0x2ae22286f28153 0x1bca056c4490de5 0x107c37940b388b2 0x1ce03986f2816b) (w 0x1bca036c06d0de5 0xfc4379406980d2 0x2e621086f2816f 0x1bca05ec3290de5)) (q (w 0xfdc37940c3953a 0x31e1fa86f2818b 0x3a064c3fb0de5 0x10bc024400f8386) (w 0x272400e89008093 0xf200ec4fd0ac2 0x158408d403d82e6 0x2cc04a8026819b))))) (q (q (q (q (w 0x20401f8058812b 0x10ac005405980f2 0x1e440180768017 0x3460398216819f) (w 0x34e04c80a70035 0x31a06ac0c30189 0x1b406440d78136 0x36615f80748193)) (q (w 0x31a06dc091018d 0x38e04b80df8156 0x192074c09709a1 0x36606c82bf03aa) (w 0x3ae26880910035 0x29f2074c4ff01d1 0x4e450b84a3016e 0x34401340b7856a))) (q (q (w 0x8fc07489030946 0x3a604b80c681a3 0x1b12076c0f500b5 0x3c3ca40ef83e6) (w 0x2f406f400f907a 0x1adc09586ec817b 0x22206fc6cb0d46 0x1a74373819f090a)) (q (w 0x1b9a044c6b10e22 0x1ac2078c71d11ea 0x14a079c71d04ca 0x7a40c940ed81da) (w 0x60cd800081eb 0x3de4f3850702a9 0x6c06a806d027d 0x35c0488093049a)))) (q (q (q (w 0x138c07540d78136 0x9c03980c481d7 0x3fe28084ff01f7 0x26c07f81c901ad) (w 0x40e056802681af 0x3fe28084ff01fe 0x9c127806d070d 0x2b405581c901d6)) (q (w 0x35e04d80d701fe 0x6a424885b5017d 0xb240d780e10002 0x16e42c282fd006e) (w 0x18d431e819d0f02 0x44c07a8525111a 0x14c34283bf090a 0x637386c50e22))) (q (q (w 0x87205fc52100de 0x2924026817d0eae 0x238414e83b311ca 0xf6420882e7089e) (w 0x2fc02d805305d6 0xe2c01d40bf80fa 0x1ac03286b1103a 0x403b801900fe)) (q (w 0x605f85210e3a 0x23402682370d39 0x3bc35883b3084e 0xa74175841105ce) (w 0x1c741ec805b00a6 0x1f405f800100de 0x96c13580f08003 0x6625f84a101ae)))))) (q (q (q (q (q (w 0x22ba01dc11f115d 0x46400c404d81de 0x19441b2805b01ae 0xefc29286330b3a) (w 0x35c02d40198dce 0x18cc3288019121a 0x148434280f50a4a 0x437389db077e)) (q (w 0x1f6a00cc06f0d8a 0x26dc319819f0e96 0x1ac407985250d3a 0x14c1df80ef0f6a) (w 0x128427684bf023a 0x1e9402640018002 0x1b9c000804d8cae 0x6362805b0032))) (q (q (w 0x1b9c026881d0d61 0x1bc00c80010d8a 0xbac14640018e3a 0x400cc3d900b6) (w 0x49c457400180fa 0x2b4062404d8dce 0x280435b406580e6 0x1bfc25c800c80e7)) (q (w 0x18d42dc87810226 0x1a14362863b0b52 0x14c030808b0a4a 0x1bc000800d8a42) (w 0x1fe05a80da8003 0x1d2c43d803f0101 0x1401c403f8c66 0x10240b1403988e2)))) (q (q (q (w 0x22e1c787388103 0x1fc06280b90035 0x37415d8020817f 0x2041cb83e903ea) (w 0x17f4328835f0c26 0x18cc31d80050f02 0x16215838d0c6a 0x8604787730199)) (q (w 0x16a040c85d0161 0x70403e40218042 0x158407b80cc811f 0x3d404481708163) (w 0x148406682610d0a 0x76000801d0162 0x11341788145011d 0x3344fd8561003a))) (q (q (w 0x8402d80010162 0x22da00ec06f0002 0x740064021805e 0x1e43c08574801b) (w 0xc3c2402f82e2 0x33a03ac07500d6 0x1dc03a8059084e 0x1660b880790802)) (q (w 0x153403580030be1 0x16942fc860f00b2 0x1e42008077005e 0x34290868502e2) (w 0x602d8001003a 0x1ac4373826f0425 0x14a001c71d0d3a 0xdc1cd400d9152))))) (q (q (q (q (w 0x1a4271401d890a 0x2b403f80c5004a 0x960008053010e 0x14fc10b806709c5) (w 0xbe000824504fe 0x9402980870006 0x1a140cb801d0e22 0x42b5869d13b6)) (q (w 0xe03e852101b2 0x1a7437386230d09 0xc04d83ff0a42 0x27c12d40038e3a) (w 0x1c400f816f06c6 0x1b9c21b804d0076 0x4454880c803b 0x1f2001c05b0006))) (q (q (w 0xe04680030032 0x7e51c842b0dfd 0x138c00d8139016d 0x6e00080b9016a) (w 0xbc0648097004d 0x429d84e30f92 0x25c04040258036 0x5403680c9017e)) (q (w 0xfa00ac001048a 0x12017c237084e 0x36429286ff0802 0x3a407d400580c2) (w 0x540e480ea8077 0xec04a885d058a 0x1400d802510a6 0x12fc0018001048a)))) (q (q (q (w 0x18cc328801e802b 0x6e03080d90a4a 0x149431986511471 0x54001806101b2) (w 0x242c0498010803f 0xb9c44c808704e2 0x7c213805b0023 0xc00a82f70036)) (q (w 0x1494319859d0c02 0x56001806101b2 0x10040fa80070071 0x17f400286ff0856) (w 0x184c31986510c6a 0x18406c85250c76 0x5342798886800b 0x10c40580c10a86))) (q (q (w 0x65c0288037013a 0x36434e87110d0a 0x12c482808a800f 0x12140cb80370606) (w 0x36434e87110d0a 0x1c21a84330b72 0x18d42dc87810dfe 0x184c319874b0ca2)) (q (w 0x18406c85250c76 0x14c29080150006 0x1e04a803a8007 0x16c00188a90001) (w 0x2cc145400380a6 0x1c72008c01105d6 0x158c01640038006 0x11402b40158002)))))))) (q (q (q (q (q (q (w 0x8c3738711090a 0x13c00a86ff0e4e 0x65c0008171008e 0x16c00186850d3a) (w 0x158c0fd8040802b 0x3e402e401b8002 0x400180150036 0x6037852100a6)) (q (w 0x352001c0a90821 0xa200ac0c70126 0x18cc2ce86510246 0x4d4010401b8a4a) (w 0x145c28a8489090e 0x86000871a803f 0x4c402989070d61 0x8e29286350042))) (q (q (w 0x1a7400f812d0dcd 0x1e040118021087a 0x149431a85b90f2e 0x2343428019003f) (w 0x16c03e868503de 0x191424d857e8033 0x1b14119808d006e 0x6434280f50042)) (q (w 0x5c00280108033 0x7c52887970e62 0x14c03e84b90c6a 0x1a1438e80610a4a) (w 0x1600080210032 0x2637f80370011 0x18d452888e30d89 0x5c400280610a4a)))) (q (q (q (w 0x8400c86850012 0x16c34281ef0002 0xa4c01e400580de 0x291a004c001010e) (w 0x452840198002 0x8e0008156803f 0x28a012c001037d 0x38c01340018002)) (q (w 0x124349402780ca 0xb60d280048053 0xd2005c4030015 0x18ac3ed85990142) (w 0x9bc0cf86510e96 0x1d3408040358d26 0xb40054037915e 0x18d43cb898e8017))) (q (q (w 0x1b9c120869c8073 0x166439c40338066 0x8b413787db0af2 0x8641158273081e) (w 0x1e5c37686e10d26 0x18cc3a586510c6a 0x29ca01ec7270a4a 0x5c0008019005e)) (q (w 0x149431a879700b6 0xdc01486968003 0x9408781208033 0xf400c87050d46) (w 0x149200cc5250c6a 0xe4292402580f6 0x36006805a8053 0x2e38e800b0dfd))))) (q (q (q (q (w 0x1ac200ec01d0e39 0x6602d807b0032 0xac034809100c5 0xbe00280c5018e) (w 0xe643fa8035021d 0x29c04c80630062 0x2b4358802f07fe 0x16c008807b010e)) (q (w 0x4400c800508ce 0x18cc31a8781001a 0xbe02d807b0a4a 0x14a018c0370d39) (w 0x2ec00e402f805e 0xa7c02d84a10016 0x1a72005c5250f4a 0x194402d86b10ef6))) (q (q (w 0x7638e86330e96 0x12fc017807b0015 0xc000400b80b6 0xd2000c05b00f6) (w 0x1214039402f8062 0xbc37687170d46 0x400c84670d62 0x16c03d85250c66)) (q (w 0x5a000c00b001a 0x1e5c000800d880e 0x2c03d85250c6a 0x3b4002400180b6) (w 0x6631680288017 0xa603d81710ca6 0x1494319859d0065 0xc4092800c8063)))) (q (q (q (w 0x149431a87970052 0x4005807b02e2 0x7dc007400180b6 0x16c029800b800a) (w 0xbac00e8024801b 0x37a007c05b001a 0x2ae400f8467005e 0x18d431987970e96)) (q (w 0x1ac4007800d0002 0x1e5c55c8407113e 0x36000889f0c6a 0x101c44f87991571) (w 0x1f4000800d02e2 0x361c5801a8003 0x82007c4f50a89 0x2ac08140018002))) (q (q (w 0x78c454805a8037 0x407780530002 0x7610080048003 0x12012c0e50009) (w 0x8fc002402981ce 0xc61238004805f 0x12016c02d0af5 0x1e4c0024033956a)) (q (w 0xde42b8004806b 0x14c2002c0d10009 0x4f401b403987fe 0x21a4011403d84fa) (w 0x9c0a484271482 0x14c41ff840b0076 0x401e800509b6 0x9407e8a9a8047)))))) (q (q (q (q (w 0x1c26d8038804b 0x312002c03d000a 0x3a003c3870036 0xcfc016400f84d6) (w 0x854036823a8037 0x1802013c031042e 0x263a016c6330b3a 0xe620388d90932)) (q (w 0x16c03d805f0031 0x400280228033 0x20c00d400580b6 0x101c474853111b2) (w 0x82414f800511ce 0x1602d807b0002 0x2ba00dc60b0f19 0x4e401484db1432))) (q (q (w 0x34c2988031004e 0x109c00a83ff0132 0x94008802d0036 0x1e5c02d800b0002) (w 0x18cc2ce86510c6a 0x1674002871d0072 0x18d431987810f2e 0x2c34e807b04c6)) (q (w 0x32a002c07d00b6 0xcc06182e5017a 0x7c03280070056 0x1e5c00b83ff080e) (w 0xbc48382630c6a 0x1ec002807d0002 0x34373400780b6 0x1bfc11a800f0006)))) (q (q (q (w 0x194438e87110d8a 0x64042840b0c66 0x2c32281bd0a4a 0x18b403d800701de) (w 0xe02d807d000a 0x21c017885d00a9 0x1602d80010012 0xdc0198ab10025)) (q (w 0xa04023802b014a 0x4017801d006a 0x3bc0de400180b6 0x1ec20380050002) (w 0xc0b8805b00fa 0x37802100a6 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h42 h50 h52 h56 h58 h59 h61 h64 h76 h114 h120 h122 h123 h125
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u12 := (R (R (R Z4028 u56 56) u76 76) u120 120)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1412,(R u42 Z2330 42),Z3733⟩,⟨(R u6 Z648 6),Z1564,Z2486,Z4057⟩,⟨Z931,Z1800,Z2845,Z4144⟩,⟨(R u71 Z1155 71),Z2042,Z3333,(R u71 Z1155 71)⟩⟩,⟨⟨(R u71 Z311 71),Z1482,Z2365,Z3823⟩,⟨(R u7 Z704 7),(R Z1609 u64 64),Z2594,Z4075⟩,⟨(R Z999 u116 116),Z1879,(R u122 (R u121 Z2979 121) 122),Z4166⟩,⟨(R u57 Z1231 57),Z2185,Z3390,(R u57 Z1231 57)⟩⟩,⟨⟨(R u12 Z478 12),Z1509,Z2404,Z3868⟩,⟨(R u12 Z752 12),(R u65 Z1673 65),Z2701,Z4096⟩,⟨(R Z1051 u69 69),(R u6 Z1925 6),Z3211,(R Z1051 u69 69)⟩,⟨(R Z1348 u59 59),(R u42 (R u12 Z2227 12) 42),Z3572,(R Z1348 u59 59)⟩⟩,⟨⟨Z590,Z1534,Z2427,Z4035⟩,⟨(R u50 Z863 50),Z1773,(R u50 Z2771 50),Z4124⟩,⟨Z1105,(R u7 Z1976 7),Z3293,Z1105⟩,⟨Z1384,(R (R Z2271 u76 76) u106 106),Z3616,Z1384⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1428,(R u42 Z2340 42),Z3756⟩,⟨(R u70 Z664 70),Z1570,(R u57 (R u50 Z2497 50) 57),Z4061⟩,⟨Z939,Z1832,Z2850,(R (R Z4154 u56 56) u120 120)⟩,⟨(R (R Z1186 u8 8) u56 56),(R (R Z2062 u72 72) u120 120),Z3352,(R (R Z1186 u8 8) u56 56)⟩⟩,⟨⟨Z391,Z1488,Z2383,Z3835⟩,⟨(R u71 Z720 71),Z1619,(R (R (R Z2641 u113 113) u116 116) u123 123),Z4080⟩,⟨(R Z1003 u116 116),Z1889,(R u122 Z3091 122),(R Z1003 u116 116)⟩,⟨Z1274,(R Z2195 u59 59),Z3437,Z1274⟩⟩,⟨⟨Z493,Z1513,Z2412,Z3876⟩,⟨Z781,(R u50 (R u42 Z1701 42) 50),(R Z2725 u61 61),Z4100⟩,⟨(R u6 Z1067 6),(R u70 Z1941 70),(R (R Z3236 u59 59) u64 64),(R u6 Z1067 6)⟩,⟨(R (R Z1371 u89 89) u123 123),(R u12 Z2233 12),Z3579,(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨Z610,Z1541,Z2436,Z4040⟩,⟨(R Z892 u66 66),Z1778,(R (R Z2801 u114 114) u120 120),Z4129⟩,⟨(R u7 Z1126 7),(R u71 Z1993 71),Z3300,(R u7 Z1126 7)⟩,⟨Z1388,(R Z2297 u61 61),Z3665,Z1388⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z1457,Z2345,Z3760⟩,⟨(R u70 Z676 70),Z1575,(R u57 Z2505 57),Z4065⟩,⟨(R Z950 u67 67),(R Z1848 u116 116),(R Z2856 u120 120),(R (R Z4158 u56 56) u120 120)⟩,⟨(R (R Z1213 u72 72) u120 120),(R u57 (R u42 Z2074 42) 57),Z3376,(R (R Z1213 u72 72) u120 120)⟩⟩,⟨⟨Z421,Z1493,Z2389,Z3854⟩,⟨(R u71 Z727 71),Z1635,(R (R Z2646 u113 113) u123 123),(R (R Z4086 u56 56) u120 120)⟩,⟨(R Z1027 u5 5),(R Z1901 u69 69),(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z1027 u5 5)⟩,⟨(R Z1294 u58 58),(R (R Z2219 u105 105) u123 123),Z3519,(R Z1294 u58 58)⟩⟩,⟨⟨(R (R Z521 u67 67) u76 76),Z1518,Z2416,Z3880⟩,⟨(R u65 Z824 65),Z1720,(R (R Z2747 u113 113) u125 125),Z4105⟩,⟨(R u70 Z1089 70),(R u70 Z1949 70),Z3247,(R u70 Z1089 70)⟩,⟨Z1375,(R u42 Z2237 42),Z3596,Z1375⟩⟩,⟨⟨Z619,Z1549,(R Z2456 u64 64),Z4047⟩,⟨Z898,Z1786,Z2819,Z4134⟩,⟨(R u71 Z1139 71),(R u71 Z2000 71),(R Z3316 u120 120),(R u71 Z1139 71)⟩,⟨Z1393,Z2311,Z3708,Z1393⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z1478 u125 125),Z2357,Z3787⟩,⟨(R u7 Z694 7),Z1581,(R u52 (R u50 Z2553 50) 52),Z4071⟩,⟨Z979,Z1852,(R u57 Z2928 57),(R (R Z4162 u56 56) u120 120)⟩,⟨(R u57 Z1223 57),(R (R u42 Z2140 42) u58 58),Z3384,(R u57 Z1223 57)⟩⟩,⟨⟨(R u42 Z440 42),Z1499,Z2396,Z3861⟩,⟨Z735,Z1640,(R u52 (R u50 Z2661 50) 52),Z4090⟩,⟨Z1039,(R u6 Z1918 6),(R (R Z3184 u58 58) u64 64),Z1039⟩,⟨(R Z1344 u59 59),Z2223,Z3564,(R Z1344 u59 59)⟩⟩,⟨⟨(R u12 Z550 12),Z1529,Z2421,Z3885⟩,⟨Z847,Z1746,(R (R Z2752 u113 113) u125 125),Z4110⟩,⟨(R u70 Z1097 70),Z1958,(R (R Z3260 u123 123) u125 125),(R u70 Z1097 70)⟩,⟨Z1380,Z2254,Z3610,Z1380⟩⟩,⟨⟨(R u6 Z638 6),Z1555,Z2482,Z4051⟩,⟨Z925,(R Z1796 u67 67),Z2824,Z4139⟩,⟨(R u71 Z1148 71),Z2005,Z3320,(R u71 Z1148 71)⟩,⟨Z1405,(R Z2326 u125 125),Z3718,Z1405⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1414,Z2332,Z3735⟩,⟨(R u6 Z650 6),Z1565,(R u57 (R u50 Z2490 50) 57),Z4058⟩,⟨Z933,Z1801,Z2846,Z4145⟩,⟨(R u71 Z1156 71),Z2048,Z3337,(R u71 Z1156 71)⟩⟩,⟨⟨(R u71 Z312 71),Z1485,(R Z2380 u106 106),Z3824⟩,⟨(R u7 Z706 7),(R Z1610 u64 64),(R u52 Z2600 52),Z4076⟩,⟨(R Z1000 u116 116),Z1880,Z3052,Z4167⟩,⟨(R u57 Z1232 57),(R Z2191 u59 59),Z3410,(R u57 Z1232 57)⟩⟩,⟨⟨(R u12 Z480 12),Z1510,Z2409,Z3873⟩,⟨(R u12 Z758 12),(R u65 Z1679 65),Z2704,Z4097⟩,⟨(R Z1053 u69 69),(R u70 Z1935 70),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z1053 u69 69)⟩,⟨Z1354,Z2229,Z3574,Z1354⟩⟩,⟨⟨Z599,Z1535,Z2430,Z4036⟩,⟨Z872,Z1774,Z2787,Z4126⟩,⟨(R u7 Z1118 7),(R u7 Z1977 7),Z3294,(R u7 Z1118 7)⟩,⟨(R u12 Z1385 12),(R (R Z2272 u76 76) u106 106),Z3619,(R u12 Z1385 12)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z1450 u61 61),(R u42 Z2341 42),Z3757⟩,⟨(R u70 Z667 70),Z1571,(R u57 Z2499 57),Z4062⟩,⟨Z942,Z1834,(R Z2853 u120 120),Z4155⟩,⟨Z1191,(R u57 (R u42 Z2067 42) 57),Z3372,Z1191⟩⟩,⟨⟨(R u65 Z399 65),Z1490,Z2385,Z3837⟩,⟨(R u71 Z721 71),Z1620,(R (R (R Z2642 u113 113) u116 116) u123 123),Z4082⟩,⟨Z1004,Z1892,(R u122 Z3094 122),Z1004⟩,⟨(R Z1291 u58 58),Z2201,Z3443,(R Z1291 u58 58)⟩⟩,⟨⟨Z513,Z1514,Z2413,Z3877⟩,⟨(R (R Z786 u72 72) u76 76),(R u42 Z1704 42),Z2729,Z4101⟩,⟨(R u6 Z1073 6),(R u70 Z1944 70),(R (R Z3237 u59 59) u61 61),(R u6 Z1073 6)⟩,⟨(R (R Z1372 u89 89) u123 123),(R u42 Z2234 42),Z3589,(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨Z613,Z1543,Z2439,Z4042⟩,⟨(R (R Z895 u66 66) u114 114),Z1780,(R (R Z2805 u114 114) u120 120),Z4130⟩,⟨(R u7 Z1127 7),(R u71 Z1994 71),Z3306,(R u7 Z1127 7)⟩,⟨(R u12 Z1389 12),(R Z2299 u61 61),Z3689,(R u12 Z1389 12)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1468,(R u42 Z2346 42),Z3762⟩,⟨(R u70 Z677 70),Z1576,(R u52 (R u50 Z2545 50) 52),Z4067⟩,⟨Z951,(R Z1849 u116 116),(R Z2857 u120 120),Z4159⟩,⟨(R (R Z1214 u72 72) u120 120),(R u57 Z2076 57),Z3378,(R (R Z1214 u72 72) u120 120)⟩⟩,⟨⟨(R u42 Z431 42),Z1494,Z2390,Z3858⟩,⟨(R u71 Z729 71),Z1636,(R u52 (R u50 Z2649 50) 52),Z4087⟩,⟨Z1032,Z1905,(R (R (R Z3180 u58 58) u61 61) u64 64),Z1032⟩,⟨(R Z1295 u58 58),(R (R Z2220 u105 105) u123 123),Z3524,(R Z1295 u58 58)⟩⟩,⟨⟨(R (R Z522 u67 67) u76 76),Z1519,Z2418,Z3881⟩,⟨(R u65 Z830 65),(R (R (R Z1743 u66 66) u106 106) u114 114),(R (R Z2748 u113 113) u125 125),Z4107⟩,⟨(R u70 Z1091 70),(R u70 Z1950 70),Z3257,(R u70 Z1091 70)⟩,⟨Z1376,(R u42 (R u12 Z2238 12) 42),Z3602,Z1376⟩⟩,⟨⟨Z622,Z1550,(R Z2458 u64 64),Z4048⟩,⟨Z907,Z1789,Z2820,(R (R Z4136 u56 56) u120 120)⟩,⟨(R u71 Z1142 71),(R u71 Z2002 71),Z3317,(R u71 Z1142 71)⟩,⟨(R u12 Z1394 12),Z2317,Z3710,(R u12 Z1394 12)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z1479 u89 89) u125 125),Z2358,Z3801⟩,⟨(R u7 Z695 7),Z1585,(R u52 (R u50 Z2554 50) 52),Z4072⟩,⟨Z982,Z1860,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R (R Z4163 u56 56) u120 120)⟩,⟨(R u57 Z1225 57),(R (R u42 Z2141 42) u58 58),Z3385,(R u57 Z1225 57)⟩⟩,⟨⟨(R (R (R Z469 u66 66) u76 76) u106 106),Z1500,Z2398,Z3863⟩,⟨(R u12 Z746 12),(R u1 Z1647 1),(R u52 (R u50 Z2662 50) 52),Z4092⟩,⟨Z1041,(R u6 Z1921 6),(R u122 Z3195 122),Z1041⟩,⟨(R Z1345 u59 59),(R u42 Z2224 42),Z3566,(R Z1345 u59 59)⟩⟩,⟨⟨(R u12 Z551 12),Z1530,Z2422,Z3886⟩,⟨(R u50 Z854 50),Z1754,Z2753,Z4111⟩,⟨(R u70 Z1100 70),(R u7 Z1967 7),(R Z3262 u123 123),(R u70 Z1100 70)⟩,⟨(R u12 Z1381 12),Z2255,Z3613,(R u12 Z1381 12)⟩⟩,⟨⟨(R u6 Z641 6),Z1561,Z2483,Z4053⟩,⟨Z926,(R Z1797 u67 67),(R Z2829 u56 56),Z4141⟩,⟨(R u71 Z1150 71),Z2016,Z3321,(R u71 Z1150 71)⟩,⟨Z1406,(R (R Z2327 u105 105) u125 125),Z3719,Z1406⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1416,(R u42 Z2334 42),Z3737⟩,⟨(R u6 Z653 6),Z1567,(R u57 (R u50 Z2493 50) 57),(R (R Z4059 u56 56) u120 120)⟩,⟨Z935,(R u52 Z1802 52),Z2847,Z4146⟩,⟨Z1158,(R (R Z2060 u72 72) u120 120),Z3339,Z1158⟩⟩,⟨⟨(R u71 Z313 71),Z1486,(R Z2381 u106 106),Z3830⟩,⟨(R u71 Z714 71),(R Z1613 u64 64),(R Z2620 u59 59),Z4077⟩,⟨(R Z1001 u116 116),Z1883,(R (R (R Z3075 u58 58) u59 59) u64 64),(R Z1001 u116 116)⟩,⟨Z1269,(R Z2193 u59 59),Z3433,Z1269⟩⟩,⟨⟨(R u12 Z484 12),Z1511,Z2410,Z3874⟩,⟨(R Z763 u8 8),(R (R Z1687 u105 105) u113 113),(R Z2721 u61 61),(R (R Z4098 u56 56) u120 120)⟩,⟨(R Z1056 u69 69),(R u70 Z1938 70),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z1056 u69 69)⟩,⟨Z1365,(R u12 Z2230 12),Z3575,Z1365⟩⟩,⟨⟨(R Z602 u5 5),Z1538,Z2433,Z4038⟩,⟨Z873,Z1775,Z2788,Z4127⟩,⟨(R u7 Z1120 7),(R u7 Z1978 7),Z3296,(R u7 Z1120 7)⟩,⟨Z1386,(R (R Z2275 u76 76) u106 106),Z3620,Z1386⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R Z1451 u61 61),(R u42 Z2342 42),Z3758⟩,⟨(R u70 Z668 70),Z1572,(R u57 Z2502 57),Z4063⟩,⟨(R Z945 u67 67),(R Z1846 u116 116),(R Z2854 u120 120),Z4156⟩,⟨Z1194,(R u57 (R u42 Z2070 42) 57),Z3373,Z1194⟩⟩,⟨⟨(R u65 Z405 65),Z1491,Z2387,Z3840⟩,⟨(R u71 Z723 71),Z1626,(R (R (R Z2644 u113 113) u116 116) u123 123),Z4084⟩,⟨Z1008,Z1895,(R (R Z3103 u116 116) u123 123),Z1008⟩,⟨(R Z1292 u58 58),Z2214,Z3469,(R Z1292 u58 58)⟩⟩,⟨⟨Z516,Z1516,Z2414,Z3878⟩,⟨(R (R Z787 u72 72) u76 76),(R u50 (R u42 Z1707 42) 50),Z2736,Z4103⟩,⟨(R u6 Z1074 6),(R u70 Z1946 70),Z3245,(R u6 Z1074 6)⟩,⟨(R Z1373 u123 123),(R u42 Z2235 42),Z3591,(R Z1373 u123 123)⟩⟩,⟨⟨Z616,Z1544,Z2442,(R (R Z4044 u56 56) u120 120)⟩,⟨(R (R Z896 u66 66) u114 114),Z1783,Z2806,Z4131⟩,⟨(R u7 Z1129 7),(R u71 Z1997 71),Z3309,(R u7 Z1129 7)⟩,⟨Z1390,Z2304,Z3696,Z1390⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z1476 u89 89) u125 125),(R u42 Z2348 42),Z3763⟩,⟨(R u70 Z679 70),Z1578,(R u50 Z2547 50),Z4068⟩,⟨Z952,(R Z1850 u116 116),(R u57 Z2926 57),Z4160⟩,⟨(R (R Z1215 u72 72) u120 120),(R u42 Z2124 42),Z3380,(R (R Z1215 u72 72) u120 120)⟩⟩,⟨⟨(R u12 Z433 12),Z1496,Z2392,Z3859⟩,⟨(R u71 Z730 71),Z1637,(R u52 (R u50 Z2650 50) 52),Z4088⟩,⟨Z1034,(R u6 Z1912 6),(R (R (R Z3181 u58 58) u61 61) u64 64),Z1034⟩,⟨(R Z1316 u89 89),(R Z2221 u123 123),Z3547,(R Z1316 u89 89)⟩⟩,⟨⟨(R (R Z525 u67 67) u76 76),Z1522,Z2419,Z3882⟩,⟨(R (R Z840 u89 89) u113 113),(R (R (R Z1744 u66 66) u106 106) u114 114),(R Z2750 u125 125),Z4108⟩,⟨(R u70 Z1093 70),(R u70 Z1951 70),(R (R Z3258 u123 123) u125 125),(R u70 Z1093 70)⟩,⟨(R u12 Z1378 12),(R u42 (R u12 Z2239 12) 42),Z3603,(R u12 Z1378 12)⟩⟩,⟨⟨Z625,Z1552,Z2470,Z4049⟩,⟨Z913,(R Z1794 u67 67),Z2821,Z4137⟩,⟨(R u71 Z1144 71),(R u71 Z2003 71),Z3318,(R u71 Z1144 71)⟩,⟨(R u12 Z1395 12),(R (R Z2323 u105 105) u125 125),Z3713,(R u12 Z1395 12)⟩⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z1480 u89 89) u125 125),Z2359,Z3803⟩,⟨(R u7 Z701 7),Z1586,(R u52 (R u50 Z2557 50) 52),(R (R Z4073 u56 56) u120 120)⟩,⟨Z983,(R Z1874 u5 5),(R u122 (R u121 Z2973 121) 122),(R (R Z4164 u56 56) u120 120)⟩,⟨(R u57 Z1226 57),(R (R u42 Z2143 42) u58 58),Z3386,(R u57 Z1226 57)⟩⟩,⟨⟨(R (R (R Z473 u66 66) u76 76) u106 106),Z1502,Z2399,Z3864⟩,⟨Z749,(R u1 Z1650 1),(R u52 (R u50 Z2663 50) 52),Z4093⟩,⟨Z1045,(R u6 Z1923 6),(R u122 Z3196 122),Z1045⟩,⟨(R Z1346 u59 59),(R u42 Z2225 42),Z3569,(R Z1346 u59 59)⟩⟩,⟨⟨(R u12 Z553 12),Z1532,Z2424,Z4032⟩,⟨Z856,Z1760,(R u50 Z2758 50),Z4112⟩,⟨(R u70 Z1102 70),(R u7 Z1968 7),(R (R Z3263 u123 123) u125 125),(R u70 Z1102 70)⟩,⟨Z1382,Z2257,Z3614,Z1382⟩⟩,⟨⟨(R u6 Z644 6),Z1562,Z2484,Z4054⟩,⟨Z928,(R Z1798 u67 67),Z2843,Z4142⟩,⟨(R u71 Z1152 71),Z2022,Z3328,(R u71 Z1152 71)⟩,⟨Z1408,(R (R Z2328 u105 105) u125 125),Z3722,Z1408⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1419,(R u42 Z2335 42),Z3749⟩,⟨(R u70 Z661 70),Z1569,(R u57 (R u50 Z2496 50) 57),Z4060⟩,⟨Z937,Z1829,Z2849,Z4153⟩,⟨Z1163,(R (R Z2061 u72 72) u120 120),Z3341,Z1163⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1487,Z2382,Z3833⟩,⟨(R u71 Z717 71),Z1617,Z2639,Z4078⟩,⟨(R Z1002 u116 116),Z1886,(R u122 Z3090 122),(R Z1002 u116 116)⟩,⟨Z1272,(R Z2194 u59 59),Z3434,Z1272⟩⟩,⟨⟨Z490,Z1512,Z2411,Z3875⟩,⟨Z775,Z1693,(R Z2722 u61 61),Z4099⟩,⟨Z1057,(R u70 Z1940 70),(R (R (R Z3234 u59 59) u61 61) u64 64),Z1057⟩,⟨(R (R Z1370 u89 89) u123 123),(R u12 Z2232 12),Z3578,(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨Z609,Z1540,Z2435,Z4039⟩,⟨Z882,Z1777,(R (R Z2800 u114 114) u120 120),(R (R Z4128 u56 56) u120 120)⟩,⟨(R u7 Z1124 7),(R u71 Z1988 71),Z3297,(R u7 Z1124 7)⟩,⟨(R u12 Z1387 12),Z2276,Z3663,(R u12 Z1387 12)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R Z1453 u61 61),Z2343,Z3759⟩,⟨(R u70 Z674 70),Z1573,(R u57 Z2503 57),Z4064⟩,⟨(R Z947 u67 67),Z1847,(R Z2855 u120 120),Z4157⟩,⟨Z1200,(R u57 (R u42 Z2072 42) 57),Z3375,Z1200⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1492,Z2388,Z3841⟩,⟨(R u71 Z726 71),Z1634,(R (R Z2645 u116 116) u123 123),Z4085⟩,⟨(R Z1025 u5 5),(R Z1900 u69 69),Z3158,(R Z1025 u5 5)⟩,⟨(R Z1293 u58 58),(R (R Z2217 u105 105) u123 123),Z3517,(R Z1293 u58 58)⟩⟩,⟨⟨Z519,Z1517,Z2415,Z3879⟩,⟨(R u65 Z821 65),(R u50 (R u42 Z1710 42) 50),Z2742,Z4104⟩,⟨(R u6 Z1077 6),(R u70 Z1947 70),Z3246,(R u6 Z1077 6)⟩,⟨(R (R Z1374 u89 89) u123 123),(R u42 (R u12 Z2236 12) 42),Z3593,(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨Z618,Z1547,Z2444,Z4046⟩,⟨(R (R Z897 u66 66) u114 114),Z1784,Z2817,Z4132⟩,⟨(R u7 Z1130 7),(R u71 Z1999 71),(R Z3314 u120 120),(R u7 Z1130 7)⟩,⟨(R u12 Z1391 12),Z2306,Z3707,(R u12 Z1391 12)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z1477 u89 89) u125 125),Z2353,Z3778⟩,⟨(R u7 Z688 7),Z1579,(R u50 Z2548 50),Z4069⟩,⟨Z978,(R Z1851 u116 116),(R u57 Z2927 57),Z4161⟩,⟨(R u57 Z1220 57),(R (R u42 Z2138 42) u58 58),Z3382,(R u57 Z1220 57)⟩⟩,⟨⟨(R u42 (R u12 Z437 12) 42),Z1497,Z2394,Z3860⟩,⟨(R u71 Z732 71),Z1639,(R u52 (R u50 Z2651 50) 52),Z4089⟩,⟨Z1035,(R u6 Z1915 6),(R (R Z3183 u58 58) u61 61),Z1035⟩,⟨Z1322,(R (R Z2222 u105 105) u123 123),Z3563,Z1322⟩⟩,⟨⟨(R u12 Z528 12),Z1523,Z2420,Z3883⟩,⟨Z845,(R (R (R Z1745 u66 66) u106 106) u114 114),(R (R Z2751 u113 113) u125 125),(R (R Z4109 u56 56) u120 120)⟩,⟨(R u70 Z1095 70),Z1952,(R (R Z3259 u123 123) u125 125),(R u70 Z1095 70)⟩,⟨Z1379,(R u12 Z2242 12),Z3606,Z1379⟩⟩,⟨⟨(R Z627 u69 69),Z1553,Z2473,Z4050⟩,⟨Z916,(R Z1795 u67 67),Z2823,Z4138⟩,⟨(R u71 Z1146 71),(R u71 Z2004 71),Z3319,(R u71 Z1146 71)⟩,⟨Z1403,(R (R Z2325 u105 105) u125 125),Z3716,Z1403⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1481,Z2363,Z3806⟩,⟨(R u7 Z703 7),Z1587,(R (R u50 Z2566 50) u58 58),Z4074⟩,⟨Z991,(R Z1875 u5 5),(R u122 (R u121 Z2976 121) 122),Z4165⟩,⟨(R u57 Z1229 57),Z2170,Z3388,(R u57 Z1229 57)⟩⟩,⟨⟨Z474,Z1508,Z2401,Z3866⟩,⟨(R u12 Z751 12),(R u65 Z1670 65),Z2700,Z4094⟩,⟨Z1048,(R u6 Z1924 6),(R Z3208 u125 125),Z1048⟩,⟨(R Z1347 u59 59),(R u42 Z2226 42),Z3570,(R Z1347 u59 59)⟩⟩,⟨⟨Z580,Z1533,Z2425,Z4033⟩,⟨(R u50 Z860 50),Z1763,(R u50 Z2770 50),Z4123⟩,⟨(R u70 Z1103 70),(R u7 Z1974 7),Z3291,(R u70 Z1103 70)⟩,⟨(R u12 Z1383 12),Z2266,Z3615,(R u12 Z1383 12)⟩⟩,⟨⟨(R u6 Z647 6),Z1563,Z2485,Z4055⟩,⟨Z929,Z1799,Z2844,(R (R Z4143 u56 56) u120 120)⟩,⟨(R u71 Z1153 71),(R (R Z2034 u8 8) u56 56),Z3331,(R u71 Z1153 71)⟩,⟨Z1410,Z2329,Z3724,Z1410⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
