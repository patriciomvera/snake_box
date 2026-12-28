import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s2302602 : Store4 := (node (node (node (node (node (lf 286739) (lf 132504104607919) (lf 12765570287955624935450) (lf 3375461)) (node (lf 88520954929301) (lf 104466222637210) (lf 1612345298024710182) (lf 117660629778496)) (node (lf 106113677893785) (lf 9445602264933595480224) (lf 132507192058031) (lf 106113677893785)) (node (lf 8560118009301034123400) (lf 7315497029) (lf 3547567) (lf 8560118009301034123400))) (node (node (lf 630829) (lf 1387141674337452068) (lf 1810637) (lf 3441009)) (node (lf 10404224882845128286226) (lf 1564735) (lf 131957033337000) (lf 131956831289446)) (node (lf 2751766563) (lf 13758963909) (lf 1657386792527724592) (lf 2751766563)) (node (lf 1053937981860438178) (lf 7449862223) (lf 3227925) (lf 1053937981860438178))) (node (node (lf 5570224147) (lf 3825655849) (lf 17114587343) (lf 3359103)) (node (lf 4093878293) (lf 140200686117051) (lf 7584194667) (lf 4093878293)) (node (lf 56628003266595) (lf 963883583378350274) (lf 679987) (lf 56628003266595)) (node (lf 12684992677) (lf 16174948559) (lf 3309867) (lf 12684992677))) (node (node (lf 47832446984211) (lf 106115288719513) (lf 140752254009504) (lf 1376296)) (node (lf 4228112407) (lf 1581121) (lf 62129856897103) (lf 4228112407)) (node (lf 1035923583082487970) (lf 1663051) (lf 17249067249) (lf 1035923583082487970)) (node (lf 12819226795) (lf 52232641470535) (lf 3408193) (lf 12819226795)))) (node (node (node (lf 1597587) (lf 132504104607913) (lf 122060556427466) (lf 3539301)) (node (lf 88520954912905) (lf 4362575931) (lf 130857454854342) (lf 1572928)) (node (lf 864779649745649816) (lf 5033730115) (lf 131407411994831) (lf 864779649745649816)) (node (lf 10994520702001000833058) (lf 14832738507) (lf 3195149) (lf 10994520702001000833058))) (node (node (lf 1679533) (lf 11437260579666835947558) (lf 69825364451407) (lf 3391859)) (node (lf 120409073885339) (lf 69823350956087) (lf 13355938164705535475786) (lf 139653681234026)) (node (lf 335909) (lf 56630151028807) (lf 141303419347177) (lf 335909)) (node (lf 3020251173) (lf 16040730831) (lf 3244315) (lf 3020251173))) (node (node (lf 10403111059) (lf 3825655849) (lf 140202699612367) (lf 92369177608216)) (node (lf 10537361557) (lf 140200686117039) (lf 7584194605) (lf 10537361557)) (node (lf 10847144907794660253730) (lf 5436416069) (lf 69826438225983) (lf 10847144907794660253730)) (node (lf 3288719399) (lf 1080978823360118984) (lf 3391797) (lf 3288719399))) (node (node (lf 100615582834835) (lf 105565532782744) (lf 811043) (lf 126456051843126)) (node (lf 10805829783) (lf 11806208975238779568160) (lf 61030076833871) (lf 10805829783)) (node (lf 10920724715757726105608) (lf 120410416455883) (lf 141304291786944) (lf 10920724715757726105608)) (node (lf 16040583343) (lf 122609976533143) (lf 3342661) (lf 16040583343)))) (node (node (node (lf 40134926082057) (lf 450611) (lf 122060489179290) (lf 3457383)) (node (lf 828750302635278484) (lf 4362575901) (lf 130857387475110) (lf 1638472)) (node (lf 2886000675) (lf 111063963566275) (lf 140203773452495) (lf 2886000675)) (node (lf 102815948431523) (lf 15906513101) (lf 3326221) (lf 102815948431523))) (node (node (lf 1695903) (lf 105015642742935) (lf 12913148743045081579550) (lf 3408249)) (node (lf 120409073868947) (lf 69823216705583) (lf 131407546245323) (lf 120409073868947)) (node (lf 11275640994) (lf 127007083520195) (lf 9445818464107210014928) (lf 11275640994)) (node (lf 7315267629) (lf 14966972615) (lf 3359011) (lf 7315267629))) (node (node (lf 1946361877) (lf 3825541145) (lf 17248805085) (lf 117657945423896)) (node (lf 12684894365) (lf 140200551866551) (lf 131957302051020) (lf 12684894365)) (node (lf 100617059377319) (lf 114912455598217) (lf 141304358887647) (lf 100617059377319)) (node (lf 4228243499) (lf 6107586627) (lf 3408183) (lf 4228243499))) (node (node (lf 118209782161559) (lf 11584834534455804051498) (lf 7315677221) (lf 139650191573046)) (node (lf 14966579355) (lf 106115557171361) (lf 69826438291503) (lf 14966579355)) (node (lf 128104984289447) (lf 129207314768067) (lf 3219847) (lf 128104984289447)) (node (lf 35737416605737) (lf 122060220711062) (lf 3359063) (lf 35737416605737)))) (node (node (node (lf 13423018121) (lf 3959873587) (lf 14832853197) (lf 3285391)) (node (lf 1269787) (lf 105565801365676) (lf 132506789159081) (lf 1753174)) (node (lf 11476967587) (lf 1459208065542299714) (lf 1974385) (lf 11476967587)) (node (lf 129204361715875) (lf 6375989323) (lf 3260687) (lf 129204361715875))) (node (node (lf 1812111379) (lf 855785096552431766) (lf 14967070879) (lf 3539321)) (node (lf 4093878299) (lf 96111964126363120197550110) (lf 130857723322538) (lf 4093878299)) (node (lf 30239321546787) (lf 118211393151171) (lf 9445818464106941382832) (lf 30239321546787)) (node (lf 12684992683) (lf 1513254010252525640) (lf 3457321) (lf 12684992683))) (node (node (lf 85772108734610) (lf 4362543145) (lf 122060556337312) (lf 100066832859176)) (node (lf 1302559) (lf 140200551833759) (lf 1957999) (lf 1302559)) (node (lf 127005338427555) (lf 936859236700815496) (lf 140754603065534) (lf 127005338427555)) (node (lf 7449600047) (lf 14765555860) (lf 3277117) (lf 7449600047))) (node (node (lf 963857191877664914) (lf 105016045559963) (lf 195720318058532) (lf 128655343566906)) (node (lf 1297054836638056472) (lf 141300197630113) (lf 132507192090831) (lf 1297054836638056472)) (node (lf 6789194545579406164104) (lf 6241755211) (lf 3350935) (lf 6789194545579406164104)) (node (lf 97318524526761) (lf 598041) (lf 3244381) (lf 97318524526761))))) (node (node (node (node (lf 548899) (lf 106114751766697) (lf 12765561280206010400794) (lf 3391845)) (node (lf 84122774184073) (lf 103366643761306) (lf 131407277777095) (lf 126456722931776)) (node (lf 10805813401) (lf 9445602264933327044768) (lf 140203907735759) (lf 10805813401)) (node (lf 8560118009301034107016) (lf 7315628109) (lf 3383707) (lf 8560118009301034107016))) (node (node (lf 147339658756124) (lf 1387141674337452052) (lf 1810589) (lf 3457393)) (node (lf 10404368998033204142098) (lf 35738356244535) (lf 1925227) (lf 1884262)) (node (lf 303139) (lf 112163609419970) (lf 141303419363561) (lf 303139)) (node (lf 1053944579064422562) (lf 14027448523) (lf 3227927) (lf 1053944579064422562))) (node (node (lf 3422773267) (lf 3825655833) (lf 17114587295) (lf 3383707)) (node (lf 6241361941) (lf 106115691372719) (lf 7315742797) (lf 6241361941)) (node (lf 56628540137507) (lf 1035941177416278210) (lf 203416228479026) (lf 56628540137507)) (node (lf 15906218149) (lf 14027432137) (lf 3178801) (lf 15906218149))) (node (node (lf 47832447049751) (lf 101717107875993) (lf 843875) (lf 105565330604086)) (node (lf 6375596055) (lf 35738356260913) (lf 69826572574799) (lf 6375596055)) (node (lf 1035927981531652258) (lf 58829979623499) (lf 141304358904001) (lf 1035927981531652258)) (node (lf 16040452267) (lf 52232641470487) (lf 3440961) (lf 16040452267)))) (node (node (node (lf 1597603) (lf 864788446912544936) (lf 122060556427418) (lf 3359079)) (node (lf 101715631349909) (lf 4094124077) (lf 130857454854310) (lf 139650862661696)) (node (lf 1335331) (lf 13356277955) (lf 131407411994799) (lf 1335331)) (node (lf 10994736874783114616866) (lf 15906480331) (lf 3244301) (lf 10994736874783114616866))) (node (node (lf 13691617436) (lf 11437260579666835947542) (lf 69825364451359) (lf 3424627)) (node (lf 102815008776339) (lf 69823350956079) (lf 13355938164705535475754) (lf 1966192)) (node (lf 368677) (lf 56630687899719) (lf 132507057856721) (lf 368677)) (node (lf 4094009387) (lf 13893198023) (lf 3277083) (lf 4094009387))) (node (node (lf 84672462880915) (lf 3825655833) (lf 140202699612319) (lf 100065759117336)) (node (lf 12684861595) (lf 140200686117023) (lf 13429734148749316948012) (lf 12684861595)) (node (lf 10847144912193109418018) (lf 44535120437257) (lf 210015244632158) (lf 10847144912193109418018)) (node (lf 4228259887) (lf 6107619411) (lf 3424565) (lf 4228259887))) (node (node (lf 118207768879251) (lf 1531963) (lf 7181492323) (lf 128655075131446)) (node (lf 14966595743) (lf 11806208975238511067168) (lf 69826438324303) (lf 14966595743)) (node (lf 10920724719606218145800) (lf 129207314784459) (lf 3162371) (lf 10920724719606218145800)) (node (lf 8781505959783715651750) (lf 14899929286) (lf 3162443) (lf 8781505959783715651750)))) (node (node (node (lf 145140366901257) (lf 483379) (lf 1810525) (lf 3391851)) (node (lf 828746454143238280) (lf 11658630518499585654812) (lf 132506789404873) (lf 139651399532616)) (node (lf 3422871587) (lf 1613893) (lf 140203773452463) (lf 3422871587)) (node (lf 129204227498147) (lf 14832738501) (lf 3162383) (lf 129204227498147))) (node (node (lf 1695919) (lf 104465954168998) (lf 14967070935) (lf 3424633)) (node (lf 837756402579759250) (lf 69823216705567) (lf 130307900137643) (lf 837756402579759250)) (node (lf 11544076450) (lf 118211393167559) (lf 9445818464107210014896) (lf 11544076450)) (node (lf 7315365933) (lf 16040714439) (lf 3211559) (lf 7315365933))) (node (node (lf 1243008891927830546) (lf 466985) (lf 14966988961) (lf 128653061865496)) (node (lf 12684861589) (lf 140200551866543) (lf 131957302050988) (lf 12684861589)) (node (lf 127005338443943) (lf 128106595131529) (lf 141304358887615) (lf 127005338443943)) (node (lf 7449468971) (lf 6107586579) (lf 3391803) (lf 7449468971))) (node (node (lf 118208171532435) (lf 11584834534455804051482) (lf 195720318304324) (lf 109963645616186)) (node (lf 12819095703) (lf 141300197728441) (lf 110620845065368920025317422) (lf 12819095703)) (node (lf 128104447402121) (lf 981897982156300482) (lf 3227907) (lf 128104447402121)) (node (lf 62126769446953) (lf 122060220711062) (lf 3359067) (lf 62126769446953)))) (node (node (node (lf 13423149193) (lf 3959840787) (lf 14832853149) (lf 3309935)) (node (lf 50031738724379) (lf 105565801365660) (lf 131957033582792) (lf 139652339056726)) (node (lf 11476983971) (lf 112713432342723) (lf 1657386792662171728) (lf 11476983971)) (node (lf 129205167055019) (lf 7449731147) (lf 3293455) (lf 129205167055019))) (node (node (lf 3422724115) (lf 104465886920854) (lf 14967038159) (lf 3187075)) (node (lf 2214830101) (lf 106115691405495) (lf 129758144315562) (lf 2214830101)) (node (lf 56627600613411) (lf 127007486173379) (lf 9445818463007429755056) (lf 56627600613411)) (node (lf 15906218155) (lf 114912858317001) (lf 3522857) (lf 15906218155))) (node (node (lf 1237015) (lf 4362543129) (lf 140752388325536) (lf 102265856147496)) (node (lf 4228128799) (lf 7084410014100092207262) (lf 62129856929895) (lf 4228128799)) (node (lf 127005875298467) (lf 1044945627757707400) (lf 140754602934462) (lf 127005875298467)) (node (lf 11879702699) (lf 6376054867) (lf 3309885) (lf 11879702699))) (node (node (lf 963870386419851410) (lf 103916399583387) (lf 1892455) (lf 131953878499386)) (node (lf 106113677910169) (lf 7121298999747529801888) (lf 132507192090799) (lf 106113677910169)) (node (lf 8560118009301034123428) (lf 7315497035) (lf 3416479) (lf 8560118009301034123428)) (node (lf 132503030849709) (lf 1794139) (lf 3342685) (lf 132503030849709))))) (node (node (node (node (lf 141841429446674) (lf 132503030833321) (lf 12765570287405265141786) (lf 3424613)) (node (lf 101715094462613) (lf 104466155389082) (lf 131407277777063) (lf 128655746220096)) (node (lf 12953329821) (lf 9445602263833815416992) (lf 140203907735727) (lf 12953329821)) (node (lf 1400875) (lf 14027432139) (lf 3227913) (lf 1400875))) (node (node (lf 1417373) (lf 1387139474911428628) (lf 1826911) (lf 3482023)) (node (lf 120407194837147) (lf 69823350956091) (lf 61030211084363) (lf 131957099724906)) (node (lf 3020234789) (lf 1630279) (lf 132507192074449) (lf 3020234789)) (node (lf 1417261) (lf 14027448519) (lf 3162395) (lf 1417261))) (node (node (lf 10134659219) (lf 466999) (lf 122610245099727) (lf 3408255)) (node (lf 6241624093) (lf 106115691372703) (lf 7315742765) (lf 6241624093)) (node (lf 56628540203047) (lf 1035945575865442498) (lf 3080248) (lf 56628540203047)) (node (lf 15906349229) (lf 16174948557) (lf 3211569) (lf 15906349229))) (node (node (lf 10256777031044749778962) (lf 106115288604825) (lf 876643) (lf 109963377180726)) (node (lf 6375858207) (lf 35738221944865) (lf 69826572574767) (lf 6375858207)) (node (lf 1384489) (lf 58829979639883) (lf 17249067201) (lf 1384489)) (node (lf 12819226791) (lf 47834326425623) (lf 3522881) (lf 12819226791)))) (node (node (node (lf 13020446866) (lf 1080969475564880044) (lf 999920078253801626) (lf 3408231)) (node (lf 101715094446217) (lf 4094124061) (lf 127558852591782) (lf 117661166649416)) (node (lf 2617548835) (lf 13624713411) (lf 140203773485263) (lf 2617548835)) (node (lf 102816082665643) (lf 14027432133) (lf 3260685) (lf 102816082665643))) (node (node (lf 148439304618014) (lf 11437233557518980268054) (lf 69825364418639) (lf 3252619)) (node (lf 120407194820755) (lf 69823350956063) (lf 13355929156955920744490) (lf 139654083887216)) (node (lf 95119098552483) (lf 56630687883331) (lf 141303419314385) (lf 95119098552483)) (node (lf 3288703013) (lf 14966972619) (lf 3211553) (lf 3288703013))) (node (node (lf 1220629) (lf 4362543145) (lf 140202699579599) (lf 105563317338136)) (node (lf 14832345243) (lf 105015911309487) (lf 132507057873101) (lf 14832345243)) (node (lf 100616656707747) (lf 128106595147973) (lf 210015244632126) (lf 100616656707747)) (node (lf 7449485359) (lf 5839151171) (lf 3522869) (lf 7449485359))) (node (node (lf 100615985504407) (lf 34638710399019) (lf 6913024035) (lf 131953610063926)) (node (lf 10671579287) (lf 11806208974138999439392) (lf 69826438324271) (lf 10671579287)) (node (lf 10920724719606218129416) (lf 120410416439491) (lf 3187075) (lf 10920724719606218129416)) (node (lf 1450033) (lf 14899929238) (lf 3195211) (lf 1450033)))) (node (node (node (lf 110512261243017) (lf 417827) (lf 191321264979996) (lf 3441003)) (node (lf 828750302635278472) (lf 106115557187757) (lf 132506789404841) (lf 128657222615126)) (node (lf 87650737709102135901454371) (lf 4899512387) (lf 8855513644349823500462) (lf 87650737709102135901454371)) (node (lf 129205167038635) (lf 15906480325) (lf 3211535) (lf 129205167038635))) (node (node (lf 13825851550) (lf 104465954168982) (lf 14967070927) (lf 3449251)) (node (lf 981871590655615122) (lf 69823216672815) (lf 131407411765419) (lf 981871590655615122)) (node (lf 11544101029) (lf 127007486189767) (lf 8892402629997261095088) (lf 11544101029)) (node (lf 11879686315) (lf 16040845519) (lf 3227943) (lf 11879686315))) (node (node (lf 10268876947) (lf 466969) (lf 17248805025) (lf 131951596797976)) (node (lf 14832345237) (lf 140200551866527) (lf 130307833036972) (lf 14832345237)) (node (lf 127005875314855) (lf 128107132035209) (lf 141304358756543) (lf 127005875314855)) (node (lf 4228243495) (lf 1810629) (lf 3440955) (lf 4228243495))) (node (node (lf 118209782145171) (lf 11584834534455803985946) (lf 195720318304292) (lf 117660227125306)) (node (lf 14966579351) (lf 141300197728433) (lf 132507192090855) (lf 14966579351)) (node (lf 128105521160357) (lf 1053955576194228418) (lf 3293443) (lf 128105521160357)) (node (lf 11216124826914795126824) (lf 712777) (lf 3391835) (lf 11216124826914795126824)))) (node (node (node (lf 368669) (lf 3825623077) (lf 14832853197) (lf 3342703)) (node (lf 50031738740763) (lf 103916332482716) (lf 131957033582760) (lf 1785946)) (node (lf 93469629776035) (lf 13490495683) (lf 1657386792662171696) (lf 93469629776035)) (node (lf 129205167022243) (lf 6375989319) (lf 3326223) (lf 129205167022243))) (node (node (lf 5570207763) (lf 1515577) (lf 17114587351) (lf 3219847)) (node (lf 4093911069) (lf 106115691405487) (lf 130857655943338) (lf 4093911069)) (node (lf 56628003282983) (lf 127008023044291) (lf 811091) (lf 56628003282983)) (node (lf 11879686309) (lf 14027448521) (lf 3195179) (lf 11879686309))) (node (node (lf 30238247673875) (lf 3825541145) (lf 1153043565163184288) (lf 105564391079976)) (node (lf 6375612447) (lf 9371810785588751483038) (lf 69826572574827) (lf 6375612447)) (node (lf 127005875364007) (lf 1044949476249747592) (lf 1153061708313116862) (lf 127005875364007)) (node (lf 12819243183) (lf 5839151175) (lf 3277119) (lf 12819243183))) (node (node (lf 1253401) (lf 105015911211163) (lf 1612349146651181126) (lf 1523770)) (node (lf 10805829785) (lf 9445602264933595545776) (lf 140203907735783) (lf 10805829785)) (node (lf 8560081976655523119240) (lf 7315529805) (lf 3449251) (lf 8560081976655523119240)) (node (lf 106114751783081) (lf 12765570287955625001034) (lf 3318163) (lf 106114751783081))))) (node (node (node (node (lf 1335443) (lf 132504104607917) (lf 122610245001371) (lf 3457381)) (node (lf 88520954929289) (lf 1548349) (lf 131407143297191) (lf 131954281152576)) (node (lf 12953329817) (lf 4765294659) (lf 140203773485287) (lf 12953329817)) (node (lf 58827831861283) (lf 13758980293) (lf 3178765) (lf 58827831861283))) (node (node (lf 1679517) (lf 1387141674337337364) (lf 69825364451415) (lf 3359091)) (node (lf 120407060603027) (lf 35738356211743) (lf 61030076801067) (lf 1917034)) (node (lf 3020234789) (lf 56629748359235) (lf 132507191877809) (lf 3020234789)) (node (lf 3288703019) (lf 14966989007) (lf 3195163) (lf 3288703019))) (node (node (lf 10403094675) (lf 4362543159) (lf 140202699612375) (lf 3441023)) (node (lf 10805813403) (lf 140200686117047) (lf 7584194637) (lf 10805813403)) (node (lf 10846928735012546469922) (lf 1646665) (lf 2089087) (lf 10846928735012546469922)) (node (lf 8707709976289488486564) (lf 16174948553) (lf 3309873) (lf 8707709976289488486564))) (node (node (lf 87421443301523) (lf 105565532897448) (lf 811075) (lf 117659958689846)) (node (lf 10805829787) (lf 11806208975238779568176) (lf 69826438324327) (lf 10805829787)) (node (lf 10920724719606218145828) (lf 12175256455500821782594) (lf 17248952513) (lf 10920724719606218145828)) (node (lf 16040452263) (lf 12617996332616565440534) (lf 3178821) (lf 16040452263)))) (node (node (node (lf 1122313) (lf 1080969475564880040) (lf 120960977551514) (lf 3424615)) (node (lf 720660063086346376) (lf 4362575917) (lf 1071984270166769830) (lf 128656283091016)) (node (lf 2885984291) (lf 13624729795) (lf 140203773485231) (lf 2885984291)) (node (lf 129204361732267) (lf 14832771277) (lf 3293453) (lf 129204361732267))) (node (node (lf 1433759) (lf 105015777091751) (lf 69825364418591) (lf 3375481)) (node (lf 120409073901723) (lf 69823216705591) (lf 13355938164155175485482) (lf 2080894)) (node (lf 94569275629730) (lf 56630687948871) (lf 141303419314353) (lf 94569275629730)) (node (lf 4094042157) (lf 16040714443) (lf 3277089) (lf 4094042157))) (node (node (lf 1677893651) (lf 532537) (lf 140202699579551) (lf 109961363914776)) (node (lf 10805813397) (lf 105015911309471) (lf 132507057873069) (lf 10805813397)) (node (lf 127004935774371) (lf 128107132035269) (lf 210015244501054) (lf 127004935774371)) (node (lf 3154468903) (lf 5839151123) (lf 3359031) (lf 3154468903))) (node (node (lf 118208171548823) (lf 34638710399003) (lf 7181459523) (lf 1490998)) (node (lf 12819095707) (lf 141300197744801) (lf 69826438291535) (lf 12819095707)) (node (lf 128104447402149) (lf 129207314800843) (lf 3195139) (lf 128104447402149)) (node (lf 62126769446959) (lf 14430027926) (lf 3342673) (lf 62126769446959)))) (node (node (node (lf 11275534473) (lf 417811) (lf 1810651) (lf 3342701)) (node (lf 828750302635262088) (lf 106115557187741) (lf 128108608430249) (lf 131955757547606)) (node (lf 11208532131) (lf 5167980613) (lf 9372026984762097385646) (lf 11208532131)) (node (lf 102816082649251) (lf 15906611405) (lf 3244303) (lf 102816082649251))) (node (node (lf 1543675923) (lf 101167352037526) (lf 17114587355) (lf 3473785)) (node (lf 1946378261) (lf 69823216672799) (lf 130857723322570) (lf 1946378261)) (node (lf 1368103) (lf 127008023060679) (lf 9445818464107209818288) (lf 1368103)) (node (lf 11611234469) (lf 1712209) (lf 3309863) (lf 11611234469))) (node (node (lf 10537345173) (lf 35737953443865) (lf 140752388325584) (lf 1245208)) (node (lf 14832607389) (lf 140200551833775) (lf 131957301805228) (lf 14832607389)) (node (lf 100617059360931) (lf 1044949476249747652) (lf 140754603065566) (lf 100617059360931)) (node (lf 7449468967) (lf 1613973) (lf 3178813) (lf 7449468967))) (node (node (lf 118209782210711) (lf 11584834533905444192282) (lf 195719646969892) (lf 126456320278586)) (node (lf 14966841503) (lf 141300197695649) (lf 140203907735787) (lf 14966841503)) (node (lf 128105521225897) (lf 5167996997) (lf 3326211) (lf 128105521225897)) (node (lf 11216124835161333678124) (lf 712729) (lf 3440987) (lf 11216124835161333678124)))) (node (node (node (lf 630813) (lf 4093943829) (lf 14832853149) (lf 3375473)) (node (lf 50031738707987) (lf 105565801250972) (lf 128108541313192) (lf 128658296356966)) (node (lf 1351717) (lf 13758931139) (lf 1657386792661942320) (lf 1351717)) (node (lf 837765199746654370) (lf 7449731143) (lf 3195157) (lf 837765199746654370))) (node (node (lf 1812127763) (lf 4362543159) (lf 14967038111) (lf 3416479)) (node (lf 6241394717) (lf 106115691405471) (lf 1941613) (lf 6241394717)) (node (lf 56628540153895) (lf 127008023109831) (lf 811059) (lf 56628540153895)) (node (lf 12685025453) (lf 132505178595529) (lf 3244331) (lf 12685025453))) (node (node (lf 47832447000599) (lf 106115288719529) (lf 140752388227232) (lf 126455112319016)) (node (lf 6375596059) (lf 9371806279240076607646) (lf 69826572574823) (lf 6375596059)) (node (lf 819750800968704162) (lf 1044949476249731208) (lf 140203706269886) (lf 819750800968704162)) (node (lf 11745452199) (lf 6376054855) (lf 3350935) (lf 11745452199))) (node (node (lf 18143619751945) (lf 104466222637226) (lf 1612349146651181094) (lf 109964048269376)) (node (lf 12953329823) (lf 9445602264933595545760) (lf 132507192058063) (lf 12953329823)) (node (lf 8560118005452542083208) (lf 6241755205) (lf 3482023) (lf 8560118005452542083208)) (node (lf 132503030849705) (lf 12765570287955625000986) (lf 3342687) (lf 132503030849705))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ac6122824f0cc5 0x1ace33283f50ccd 0x1ad633182590cb1 0x151431386430c5d) (w 0x165401646b78a86 0x15bc31e85948d73 0x51435dc005005a 0xdb418841458286)) (q (w 0x1af619b83ea8623 0x102235fc2af0a99 0x173a360c36f0892 0x1b0e31785cf8c86) (w 0x8c2b5863b0b0d 0x15ac00246c5800a 0x8c2b885888ad7 0xaa2cac5950b13))) (q (q (w 0x12e425e81c50716 0x1b2609f82288d8f 0x181a365c05f0455 0x2c420546078afe) (w 0xb54227855e8d9b 0x184631286108d9f 0x180c368c63f0c61 0x1b5618984768da7)) (q (w 0xd236bc465095d 0x130425546d983d2 0xecc01a46db88ca 0xecc36c46dd8a26) (w 0x17ac31d85e68db3 0x15bc23380048bcf 0x118c23a45718ae2 0x1b7e321860a8bd7)))) (q (q (q (w 0x1232368c6d10b91 0x18d432346e1866e 0x1b9619b83ee8dc7 0x11da2dac62d0b69) (w 0x15ec30186e788c6 0x18d431046e98c62 0x1b7c31746218c66 0x1bb632186408dd7)) (q (w 0x1bc62a686ef8c5e 0x18c431f85c90449 0x17362c085cc8de7 0xfb237ac4170815) (w 0x10941f646f7887a 0x1bee21f83ec8df3 0x11fa2bfc57f0b71 0xc0a2dcc6370c22))) (q (q (w 0x138c2a546fd8412 0x169e31e85a68dff 0x1c062a783a10a99 0x1c0e2be86330a89) (w 0x1c1631986350bc5 0x160c383c62f0a89 0x18ec2d246418c82 0x1c26320854e8b4b)) (q (w 0xfc2319c57d0c65 0x137c378470b866e 0x18fc30146f18a8a 0x1c3e21983ec8e1b) (w 0x1722320c6410a95 0x1bcc2a247118c7e 0x1c4e2eb82928de7 0x122238ac1e50069))))) (q (q (q (q (w 0x14442ab4717866e 0x1c6e0aa848a8e33 0x1c7623184df08fd 0x11f238fc4630901) (w 0x1c8e26f872188c6 0x152a392c6ed0c01 0x16042dd472789de 0x160c305871e8b77)) (q (w 0x84411247078e0e 0xb42bc859c8e53 0x17722cec5ff0af3 0xb415c85990c32) (w 0x17760f9816c8573 0x153a2f8c6430be1 0x18c42a245ff8552 0x122a396c57b0e57))) (q (q (w 0x1cb42e4472f826e 0x1cb631b85448b93 0x252398c3350911 0x156a399c265020e) (w 0x3cc1804735858e 0x97c11940e981d2 0x14040ac848a8e6f 0xa6c01282988e73)) (q (w 0x166c2fe861a8533 0xc0a14dc02d09e6 0x15b42b5461b858e 0x15b62c380228ad7) (w 0x8822c3c4970911 0x1cee12782130512 0xd9a39ec0510445 0x12be25784ab06f6)))) (q (q (q (w 0xb239fc2110455 0x18f42b745958b2a 0x119426084728adf 0x1d0e18b84728e83) (w 0x8aa3a2c4e708fd 0x139c23e47478432 0x16062c085e48e93 0x11d22f2c46508e9)) (q (w 0x15ee318857b0c06 0x152a301c4d90aad 0x7cc28e474b89ba 0x1d3e09482248e9b) (w 0x89a3a8c32506b1 0x189c2a147538252 0xa2413945838b06 0x118c0a1847e8c4f))) (q (q (w 0x1d5603880948287 0x1d5e03882610129 0x191c3acc6350c1d 0x1d7609f847e8eb7) (w 0x152a3afc4bf08e5 0x15f6307857d0c8e 0x882307c1290bd5 0x11ac23e47618422)) (q (w 0x4a4110476389b6 0x187e321861e8ecb 0xb23b3c24f0a89 0x13042f245978b2e) (w 0x1dae19587208ed3 0x5b23b6c2a50a99 0x1894311434b8696 0x18960a7848a8c47)))))) (q (q (q (q (q (w 0x18aa2bec57d0e45 0x137c2a1854b0dc6 0x1bbc2a5462b88c6 0x181631a86048dc7) (w 0x14823b7c5070aad 0x84c110452183e6 0x1dce18683748ee3 0x1a7a2c9c63b0b25)) (q (w 0x155a31dc46308ca 0x141429c4775887a 0xb4c2ac477783fe 0x3cc1f647798a0a) (w 0x150e31485428ef7 0x153a314c6d10441 0x56c11d46d1885e 0x86415782728efb))) (q (q (w 0x1e060aa82328eff 0x1346268802909a5 0xa1413f80cb0d8d 0x1b1e231847e89a7) (w 0x1e0e2b383c70a71 0x1cca305c61f0c15 0x111c2af461f802a 0x1e160ce827e8e67)) (q (w 0x157a3c3c3c308b1 0x46c13f478989b2 0x1e3608c81328f17 0x123c7c19b04fd) (w 0x12643c1456f8ade 0x17f42c747918412 0x75c114458f8046 0x164c016479383b2)))) (q (q (q (w 0x1334267802a8b27 0x184e31f86128f2b 0x25a2e5c6350b95 0x90c3654635802a) (w 0xdbc28484b68487 0x1e661b784b68f2f 0x8323cdc33f0921 0xe1c3b9420d836a)) (q (w 0x1e360db878c8ee7 0x122b9c5730009 0x15dc00245758aea 0x15de2c68022800b) (w 0x8a2c5c58b0045 0x166401640238b22 0xb62cd802c8b1b 0x17ca08ac5b10229))) (q (q (w 0x190c08a45918c86 0x166631f85d2822b 0x150a2cdc63f0be9 0x18f42cf45438c7e) (w 0x16c631e85bc8b3f 0x16122dec63d0bd9 0x18b42d045858c5a 0x168e31685a28b43)) (q (w 0x15da2b9c62d0ae5 0x18642c645778c32 0x15d62fe85748b1b 0x12016c5fd0059) (w 0x177c01140058bbe 0x8360ed820c8047 0x4ba2e9c1270bd5 0x6ec25e412f836e))))) (q (q (q (q (w 0x9343b241b7896e 0x46409745df8426 0x12dc0db84d68233 0x12041f2822c825f) (w 0xf96231813f0a86 0x17b6186831f025d 0x2ca2f9c2af0a9d 0x11ac3a245f581e2)) (q (w 0x12f40db819e8bfb 0x12e230cc033075a 0x1242316c19d0f2a 0x79c08e463d82b2) (w 0x440b6463f83c6 0x924324464384ba 0x97432546498496 0x134a12ec6490cb2))) (q (q (w 0x113c01a4649833a 0x8a23b2c44d0e8b 0xa242ef479d8432 0x94c12286588bbf) (w 0x93c129865c8cb3 0x168e2d185968f3f 0x150a2e9c4c50ba5 0x16842c547a18426)) (q (w 0x27e04f86c48b43 0x1652362c2530a89 0x16222cac2b30562 0x1e8e23a86b90986) (w 0x1aea3d2c2af0455 0x2761e983d1013a 0x5b40b5810d0295 0x1e9e092822082d7)))) (q (q (q (w 0x7cc17347a98516 0x4f409d86ba8f57 0x11bc1e885428f5b 0x1ebe03883ec88df) (w 0x185a3d8c79f0a89 0x16223d9c4cb0046 0x1c9c23b86b90702 0x1ed609484630c1e)) (q (w 0x2423dbc3d30ae5 0x84c3d4409180e2 0x12223dcc2530f53 0xeb43b947bb89ea) (w 0x1efe09484788f7b 0x172609485c90ee1 0x1e8e23284ed0f45 0x12e23e0c2870b91))) (q (q (w 0x168c03247c38326 0x59a032c22b0f26 0xd22d1c1cd03ae 0x16c37c47c5867e) (w 0x1f1e0f683028df3 0x15c23e4c4690295 0x124c38b457188d2 0x129e253818a8e2f)) (q (w 0x14ea3e5c2530b91 0x168402947cd840e 0x17562e585d48f9f 0x9c413a821b0145) (w 0x9d610c87a48437 0x1e9615982b10d71 0x1cf6109828d0e79 0x1f460c5811102d1))))))) (q (q (q (q (q (q (w 0x9da3e9c1210449 0x4a43d147d58316 0x1514361879c8f47 0x11c02c46c3827e) (w 0x57424847d78192 0x1f6e078840e8fb3 0x10123d1c4eb0f45 0x10221bcc3ff06f2)) (q (w 0xd3419147db8fb6 0xa942a747dd8616 0x1cf43d485888fbf 0x84c3a7425184a2) (w 0xc341c383228e9f 0x11b409d847e8fc3 0x11d402785708fc7 0x1f9609484c7044a))) (q (q (w 0x94c109825184a2 0xbea3f3c7110e1a 0x9840b581ed0f82 0x1f9c32b8013020e) (w 0x18dc2c285b50afe 0x15143d285970c62 0x19bc12984df09c6 0xacc15083470d56)) (q (w 0x1f062a582b1055e 0x4c23a87c902d1 0xa342ca87e5098e 0x15fc3dc81290b92) (w 0x16142da870d0e22 0x1e942cb86310c6e 0x1a1c26f84e30a8a 0x84c2a587c10f3e)))) (q (q (q (w 0xac415782b3068e 0x18cc3624687854a 0x1a1e34387c18c8e 0x1a1e34387c10a9d) (w 0x10b43e0c6bd0d31 0x1f942ca47c9884a 0x84c3e487e58f4a 0x1f26129873d0f72)) (q (w 0x1a8c3f2839d0e45 0x94c109873d0f92 0x1c443dc86110e1a 0xa1c0f682fa8f93) (w 0xedc2e481ed8a3e 0x109c34e841708b2 0x15241508253084a 0x19bc32b8261020e))) (q (q (w 0x1ebc34c47e5855e 0x19bc3e486570fca 0x1f263118425055e 0x84c21782510d71) (w 0x94621287c104a6 0x26409487d104ed 0x16c400984170816 0x165c35c869d0b0a)) (q (w 0xd1c109842f084e 0x2663dc8253084a 0x4dc038879d0cdd 0x1a6419b849107e2) (w 0x1a8c12886570132 0x136426e84df09ca 0x1bb43e487010a9a 0x1c442cc857f0b9e))))) (q (q (q (q (w 0x18c431b862f0e1a 0x109435586c504a6 0x94614487aa8133 0x1a1e34380990ad1) (w 0x1a623d5c3f50d21 0x41c13087ab0eaa 0x17cc33783f90cae 0x18bc37686910036)) (q (w 0x7b411147558d8a 0x25c22c804d076e 0x15243378261082e 0x1c4410982a1055e) (w 0x1a7432b8107084a 0xdac1e441ed884e 0x105c204845906de 0x7b42a684dd0d4e))) (q (q (w 0x94c35584270d3a 0x7b632b8107084a 0x1942e0803f0fa9 0x38c0eb84dd005a) (w 0x1e7435f81390e02 0x1d5c33782af0456 0x195c08381ed0d32 0x1bb43d4875507f2)) (q (w 0x1c442cc86230b9e 0x94c31886370c5e 0x84c35586c50d22 0x4e634385690036) (w 0x41c13087c702d5 0x16d43f386570026 0x138c2cb86b90b0a 0xacc158866f09be)))) (q (q (q (w 0x153c2f9854b0542 0x18dc317857f0dda 0x1aac36282530c62 0x7da0b5c3470272) (w 0x5a60b681690392 0x5aa2a4c4dd0a99 0x1c1412840998132 0x1aac34486c5054a)) (q (w 0x26604c816b84a6 0xbfa128c1070ead 0xfc217fc10704c2 0x8ac1e4805b074a) (w 0x117c337838f055e 0x41c34c825108b6 0x1bb41fc865703da 0x18bc21286230b9e))) (q (q (w 0x1d5412986310c6e 0x4e410986c50d22 0x2660b580990036 0x4e63a087250e95) (w 0x10fc0b5c43b0069 0x26604c866083db 0xd021c7c1290ed1 0x10c2343c30f0756)) (q (w 0x41c22d44318b3a 0x41c13080908b3b 0x43c0d4818a8123 0x105c34e410f84e2) (w 0x1b1636a83d88353 0x7dc0b346d58a7a 0x11a42d985c50296 0x6a436a85430ae2)))))) (q (q (q (q (q (w 0x15fc318870d0a32 0x94c3a741f78c6e 0x171631887110b67 0x13c10f87b503ed) (w 0xacc10985c5009a 0x94c15282b1055e 0x18c4386828b051a 0x13410f86c48b8b)) (q (w 0x100429e84130b66 0x17dc137839b080a 0x100210fc6470a96 0x13cc1b184ad0706) (w 0x15bc09081150f5a 0xde429e83d307a2 0x1e942ca85790c3a 0x1c3438885c5043e))) (q (q (w 0x146410986310c5e 0xa2c14682b10566 0x18542fb826d04de 0x94c2a286470a96) (w 0x1b5401b83e6843f 0x4a4112804d03ee 0x1c4438682530352 0x84c31785f10c62)) (q (w 0x94432b40378516 0x24432b41f78d32 0x13433786890d32 0xe7c01b8129044a) (w 0xac4157821309de 0x1c442a58253054a 0x1ed427940378c62 0x18c4386854b0a32)))) (q (q (q (w 0x152c3d185790c3a 0xa34318870d0c8e 0xdc14582b10566 0x1b1201bc21f0c8e) (w 0x104c0948225009a 0xe6c20284010a7a 0x1f4c2b7409184a6 0xde41e983d100a6)) (q (w 0x2443d285950b3e 0x18c43868711006e 0xa2c14682530426 0x191c2a585f704de) (w 0x1c0c1298545043e 0x81c29b403784a6 0x195c2b382fe8123 0x172210fc66f0d12))) (q (q (w 0xde1298099006e 0x115c1e383f90d21 0x11d41c0847684a3 0x10a43d285950ae2) (w 0x159c02782510352 0x1c441128689043e 0x4a42a286310e1a 0x84c143828d0516)) (q (w 0x94c15282af0542 0xdc12985c9084a 0x11402c40378132 0x41c1308096843f) (w 0x9b61e2846084a3 0x122a137c4290a95 0x754116428b89ea 0x39435c42b18456))))) (q (q (q (q (w 0x8542a142ff873a 0xddc18c436388d2 0x3ae075810886f3 0x11d4200c53f0441) (w 0x73c0888188880b 0x13ce0738458839f 0x146e28d86210a89 0x6e614081b90509)) (q (w 0xd122b7c5430ba1 0xcbc35d45958616 0x9426a45b3865a 0x4ac2f244d5804e) (w 0x17261d6840e8b8b 0x15122f2c1f302cd 0xd7a2bdc1290af6 0x41c18245f7878e))) (q (q (w 0x18760cd84b88c2b 0xad615a87930a99 0x1886095828f0441 0x1b160a882c30471) (w 0x2f617580bd05cd 0x4fc12485b90a89 0x1594221855a8b73 0xc241b346d58596)) (q (w 0xa4c2bb85d88e07 0x176601c80a08aef 0xadc11580e30a9d 0xade1d5849081c7) (w 0x1b6a275c4eb0b25 0x18c11546db89ba 0x1c16108823f054e 0x1d3e0cd82d30509)))) (q (q (q (w 0x11f23aac1df0971 0x6b41734757873a 0x1e9a0d6c28f0442 0x11042ab4769851e) (w 0x7260e482e68f27 0x44e089810d0441 0x11620e4c1d50391 0x1c438747a381fe)) (q (w 0x157c291855a8f4b 0x36c06e854e8f4f 0x10241da84b681b7 0x1ea6213854e81bb) (w 0x11da3dac2d10ab1 0x15323e0c31508ce 0x79c3aa47c789ce 0x1dc11d416182c2))) (q (q (w 0x7c409381668eab 0xa3c09582268f93 0x1f4e24a871a8fa3 0x89230ec50b0c39) (w 0x11fa3eac123042a 0x15122d1c13d0b46 0x18a612282110c52 0x152a3f2c0cb0165)) (q (w 0xe5419147e7884e 0x17262e4840a872b 0x1fa62a286d30e81 0x1182200c4710801) (w 0x1ae2238c3c70ace 0x153438080db039a 0x1fb60a9848a8fd7 0xf1c22b47ef892a)))))))) (q (q (q (q (q (q (q (w 0x1ede1e887b68fe3 0x35e1cb80d70055 0x12a23f9c19d0975 0x82429944a98982) (w 0x1fde18784b68feb 0x16541af47f9868a 0x14fc112459586ba 0x11403d47fb88ee)) (q (w 0x1b2a022c097012a 0x103a365c5430ba2 0x12942a547fd8162 0x1b4c23b44a587fa) (w 0x20060d882e68fff 0x1772401c3710811 0x1e0212bc01104ae 0xc3c1a145dd84be))) (q (q (w 0x60408b81328687 0x13242b641178306 0x56c09a811c8f03 0x201e156854e900b) (w 0x20260d881b305d9 0x11ca121c2110485 0x202e31884630e1a 0x203619b84930f75)) (q (w 0x13c42a681d50d8d 0x11a4086847483ab 0x203e108822c821b 0xba417681cb03e9) (w 0x1c3438884048397 0x1d1e15187469023 0x12e2396c6070e59 0xb441194813833a)))) (q (q (q (w 0x1d8611f8760902b 0x12a40bc2af0f39 0x1cc401a481980aa 0xd6c1d2835e8e63) (w 0xd0e1d583429037 0x1b121bcc30906f1 0x141c24846c584be 0x1fbe28087ee903b)) (q (w 0x18623a4c46b0e91 0x9343b44619876a 0x12a623284a88ed3 0x2622bdc2530af5) (w 0x59401b40998a8e 0x207e064802a806f 0x2622e2c4c50b89 0x79c01a482182ca))) (q (q (w 0x209607986d89047 0x1562199c33307d5 0x14342ab48278a1e 0x20ae16b88269053) (w 0x134a416c0d3053d 0x544119482f8336 0x20ce23184729063 0x20d62ad88250aad)) (q (w 0x2ca41bc0490165 0x20e62088409019a 0xdd241dc1290cb5 0xe6c14d43898712) (w 0x153c2a583fd03b2 0xf9a0ecc6ed0b22 0xe6e217854f01c2 0x14da021c0430141))))) (q (q (q (q (w 0x28622981050f2a 0x32105c1b50415 0x106c205406780ce 0x1cc006442f814a) (w 0x164624c853a80e7 0x100c1fe80df0bb1 0x20f62b085568bb3 0x1fd241fc2450a89)) (q (w 0x10ec19947f58ace 0x210e21283ea9083 0xfaa141c0a90505 0x47c0e34845867e) (w 0x20de0768836908f 0x8ea424c5130abd 0x125c370484b80ea 0xdac217802a8dc3))) (q (q (w 0x12dc0f1819e885f 0x108c015419f8976 0x164c389484d8842 0x3840d782e30182) (w 0x59c1108225073e 0x1204114822d0b46 0x173c2dd85cd0d8e 0x11dc30086090dbe)) (q (w 0x90409f84630252 0x9fc0f1855e81c3 0x2094245416785a6 0x16b20d7c237091a) (w 0x208c11d422d8b3e 0x32c05a42418ab2 0xd40b381e3050a 0x1dc2af83eb0766)))) (q (q (q (w 0x59e37b843d00ea 0x1ada099c1c10265 0xaa171c213049e 0x8821cfc41f083a) (w 0x107609585eb0366 0xd220fc0a90055 0x12dc25d81e309f2 0x168e27d80348b3f)) (q (w 0x6cc40044f989f2 0x1534380829a8b5b 0x16ee15d82328537 0xa5e14b82950055) (w 0x1d9a296c52d08b5 0xd22e6c6470c66 0x108c3ca41998332 0x118407584568847))) (q (q (w 0x96c125866281d7 0x1934123864a8497 0xdac015424b8496 0x96e20584090152) (w 0x18062978529038d 0x180410784d1038d 0xc401580b506de 0x55411b46098066)) (q (w 0x13ae27684ea8cc7 0x157a217c439085d 0x1d941f944ed85a2 0x144428980348dbf) (w 0x33c1e484588e27 0x14443cd4765804e 0xd2400c15b006a 0xfca412c50b0a12)))))) (q (q (q (q (q (w 0x6bc2ee484f80ea 0x214e1e4846090a3 0x55412f849510a1 0x215619e849090a3) (w 0x323aac2d90ea9 0x1d54425871310aa 0x1c4e03b87128eab 0x8e242ac33d0019)) (q (w 0x1b7a42bc2d900da 0x215a36fc0350672 0x54411d485784c6 0x1c4c36c83f090b3) (w 0xfc62ad855705b2 0x3436f82310921 0xb642a988010f8a 0x21541f9423185ae))) (q (q (w 0x8c42af87130efa 0x157c243884a8463 0xb643e243f3909e 0xfce42783f305ae) (w 0x8c61f9823107e1 0x8c422685130e89 0x156416b803487e3 0x8c4226844f07e2)) (q (w 0x1d541f4863c87e3 0x15443a2815d0476 0x8c422683f10aaa 0xfc603482688463) (w 0xd204dc09b013d 0x141c2af409f80de 0x17243b9840e87e7 0x7f41618302889b)))) (q (q (q (w 0x9b62b3826c889f 0x1b1c243c6eb0a89 0x3b4024807a8aa3 0x3cc07682848aab) (w 0x1bae0a282288dbf 0x99c0bb8175038d 0x1ec01581090126 0xd4c13e80a908b2)) (q (w 0xc8c2e483eb07ae 0x10241b483ab0746 0xb44018800b000e 0x115a0bbc4490582) (w 0x9e42e44713869e 0x844114417782ee 0x1abc09c86a68e8b 0x10d420447558d56))) (q (q (w 0x1c9639284728efb 0x115c22c82ef0ad1 0x17243be84070746 0x844070417782ee) (w 0x38635186610cde 0x115a400c60508ed 0x1ffc2a2484b8ac2 0x47c3ffc79f0c76)) (q (w 0x126422b85670c12 0xdbc1d183230926 0x1c189840906d2 0x9e4054827d0016) (w 0x5de21a81770b92 0x1162304c46b08fd 0x1a9a427c45705de 0x17223a0c6ab0e82))))) (q (q (q (q (w 0x1c19180270166 0x215601881770016 0x201242dc0c90165 0x10d422c4805892e) (w 0x1c2e480b3018e 0x5dc42a834f0062 0x17262b3853682ef 0x21560f481e10971)) (q (w 0x1fa242ec56908ad 0x1a2c3568671048e 0x92c2a2468b8d52 0x1a9c26086aa8497) (w 0x191c302874090bf 0xd2430c6af0a9e 0x472431c2d305aa 0x219e0f28865832e))) (q (q (w 0x1dcc434c4370811 0x1aaa435c85502ee 0x113209cc6a70272 0x1c19180270166) (w 0x1a6a436c02f0016 0xaa349c69307ea 0x9143f4469b820a 0x19c635486ad0ce2)) (q (w 0x10cc03c82370272 0x12640ba8635084a 0x216c0638025026a 0x21ac189844d0166) (w 0x1c0bb87731072 0x7940f0886d023a 0x102a0f2c855005e 0xd2354c0f701de)))) (q (q (q (w 0x7960bb86a903ca 0x1ab634883f50d31 0x1a2a41cc4950269 0xa441c81398272) (w 0xaf400583130646 0x1dcc2048425059a 0x1aa401a886705a6 0x4e2345c1e502ee)) (q (w 0xb34189868b0926 0xaf43b98409084a 0x5dc354803505a6 0x18cc41f413983ca) (w 0x1a4c2a786470d66 0x1ffa345c4250866 0xc8424c802b108e 0x4e4430868b0626))) (q (q (w 0x7740f082a10626 0xd416682d3057a 0x102421280a90d52 0x113413c81770ee6) (w 0x1aa401a885503ca 0xe3429b413982ee 0x1a242ef866082ef 0x151431887110cfa)) (q (w 0x216c04b41e58f3e 0x216a04bc04900f2 0x1c243574279808e 0x1c2621a80348d17) (w 0x71a3ffc131038d 0x12642b181310532 0x124424e48398a5e 0x424049822f04c6))))))) (q (q (q (q (q (q (w 0x3bc13c82c708b2 0x8bc2b282da845f 0x29c01585571072 0x340d183530092) (w 0xe8c01983ab0646 0x1dcc1c383af061a 0x113407781390812 0x139c351422f886e)) (q (w 0x1e241cc6a7058f 0xc2c1a0483f8092 0xcc3b98408908f 0x1a041fa867e90b7) (w 0x79412784990cff 0x10cc21282a10d16 0x1aa411782dd10b6 0x218611e868a8d03))) (q (q (w 0x1d52423c34d108d 0x109434088678626 0x8bc35482dd10b6 0x1d419c800c85bb) (w 0x1d61f683eb006a 0x102219cc4450069 0xb742b387f10fc2 0xb7435482c30e12)) (q (w 0x32c4308304888b 0x774150844d0166 0x114c21286a905be 0xd3c1c683230012) (w 0x77416e85670a6e 0x111416f81e910b6 0x213a0eec6a9045e 0x1c2420487730746)))) (q (q (q (w 0xaa0f4c6a90586 0x10944334305863e 0x7a416f885b088b 0x1aa411782dd03ba) (w 0x7a6186800c83bb 0x1a2a117c2cd0e11 0x8bc43484250d62 0x7a420486a90542)) (q (w 0x77409c844d0162 0x8bc15e8708845f 0x113405881e90812 0x77609c86a903ba) (w 0x189a117c03305b5 0x26433e42dd8426 0xd41d687fc85bf 0x1b340f48408875b))) (q (q (w 0x114e42a81dc83d3 0xd2313c31d0019 0xd2340c40906de 0x77435486810c32) (w 0x115a30cc4530272 0x96c0ca84b90aa6 0x154e0ee8619069e 0x115c17785230ad1)) (q (w 0xd3c2a984b908b2 0x96c20481950fc2 0x12ea177c61903ba 0x189c3f0840f04fa) (w 0x114c1d681dd0272 0x4e6354861905de 0x104406680ef0165 0x9f6248863a83bb))))) (q (q (q (q (w 0x19bc35186c30cc1 0xdc40ee42ef8cfa 0x111c1f541dd8012 0x19bc121865688a7) (w 0x1b642ab42438d32 0x1af2229c44708a6 0x126419145538672 0x189e40c800c8c33)) (q (w 0x1a9209cc4170271 0x1a7a340c6a109ce 0x1a0634084df09ba 0x1a2412482a305dd) (w 0xbbe33e86610cde 0x1e9a350c2010a6d 0x1a12352c139086e 0x1a2233cc679054a))) (q (q (w 0x1022361c67d054a 0xe4e3f083230726 0x1c09881a30c01 0x31c14c802b0166) (w 0xc401987f108b2 0x1dcc1c383a30932 0x105c204840b0726 0x19bc27386be8747)) (q (w 0x206633e86a30d4e 0x1c4a1f1c3e30a85 0xe8c1c98567082e 0x19f4157866e8747) (w 0x18bc3768818909f 0x216c12e854490b7 0x216e0ae823a84bb 0x21862078837006a)))) (q (q (q (w 0x103c41b88590069 0x1dcc21c8861093e 0x213c3454861886a 0x193a32cc65910cf) (w 0x1aca327c65107ea 0x21843498867048a 0x109409c8323004e 0x1a941d18433082e)) (q (w 0x1bb4163854a8ca3 0x1a2c2a286790c5e 0x11c233cc79f058f 0x8f41194693820e) (w 0x152c32386330a8a 0xac04884d91046 0x19e42b38471020a 0x10d435784250642))) (q (q (w 0xbba430c4170872 0x97411e8045020e 0x126443086af10ce 0x19441a9834f0926) (w 0xe8c21284390866 0xd212ec6a50272 0xe8e119800d02ae 0x32328c2a30cdd)) (q (w 0x13d425b46a58f86 0x15123e1c7e1093e 0x10e438946e98dd2 0xfc400648618a46) (w 0xbbc1f8c23b0466 0x12e41b7819902c2 0xaa0b0c4f9096e 0x29605280ad0d4a)))))) (q (q (q (q (q (w 0xdac05284390815 0x58443080a58fb6 0x97409c87c30926 0x17d4003819e82c3) (w 0xa41c38393081e 0x58430c8499004e 0x12e20b0c41704ba 0x24434d41998332)) (q (w 0x1ba2048c56708e2 0x196c41d867704a6 0x1f841a78090833f 0x58412e84b706d6) (w 0x11c2048c25d09f2 0x1f6c3f0825d81fe 0x24620b81610122 0x19c20b0c3af0ee5))) (q (q (w 0x1c942a5465b8cb2 0x10943aa46818d02 0x1f8418984090d37 0x1ba621983ea8d4b) (w 0x10dc2af81610811 0x8d4003815e8e4b 0x41417b88370166 0xc401984910ad2)) (q (w 0x1dcc0b0871308b2 0xd3c1a6849d0812 0x2014006415f8942 0x20dc02481e3004a) (w 0xd40ae885b0922 0x109407884350cb6 0xc4c392844d02be 0x12841a6849d0272)))) (q (q (q (w 0x54c248415f8122 0x98c41f434d8a26 0x196e0a882330476 0x20623aac3d50e49) (w 0x5e408f88010c8e 0x8d4003867102c6 0x31c17b88370166 0x1c4c22c856905f2)) (q (w 0x1dcc31d80310066 0x102c1a9834f092e 0xf5418983930812 0x196c01a41638eaa) (w 0xbe4340867085f3 0x103c35284970c76 0x10e421a84330ee6 0x57c3aa8163084a))) (q (q (w 0x217c09c831307aa 0x1b1c351415f8122 0x12e20b1c6370c22 0x4721eac50f031e) (w 0x6640064681825a 0x1bb42a586ae8d4b 0x17cc33446c78c5e 0x17cc33d46778cee)) (q (w 0x1abc33b84df0cda 0x19b631786c70dda 0xd433bc3d50055 0xdac22c80e7018e) (w 0xe4c204840b069e 0x19ee20b84370d82 0x1bb4357884f0a99 0x95432547558c5e))))) (q (q (q (q (w 0x13643aa8545048a 0xd411a818f0972 0x41c17b802b106e 0xdbc1b58459018e) (w 0x1024205834f0ad2 0x105c09c83930e26 0x63e048815f0cf6 0x142c25c81df0921)) (q (w 0x10cc21a8847006a 0x12ea17bc15f031e 0x19f2325c4b703c6 0x1cdc35786890fbe) (w 0x1514317866d0dda 0x76c3c68179047a 0x91433741db83be 0x151411e82330cdb))) (q (q (w 0x12e426c81e70d8e 0x12741a9803503b6 0x109421a82f70936 0x57c33d8139031e) (w 0xd3c27940918122 0x24421c83930816 0x8642a14091882e 0xd4053867682bf)) (q (w 0x63e1b7877c814f 0x103206ec36f01b9 0x320edc0f501da 0xfdc34640498092) (w 0x8ea17bc64f07f2 0x1022206c233010a 0x177c34144f38866 0x57411945df8cbe)))) (q (q (q (w 0x1e60ed80788c9f 0x76e25b864b0a2d 0x190228bc4371095 0x219401a425984b2) (w 0x1a2427382588cbf 0xa1212cc6610d46 0xaa43344677833a 0x4a433046698d06)) (q (w 0x1a0e0b781ea8cf7 0xd2346c1910239 0x1b1e21a865f02b2 0xf5c03d809301d5) (w 0x56c0ac82670aa6 0xa540e085690d1a 0xc84015819104fe 0x2bc2508353069e))) (q (q (w 0x1ee22680a90162 0x1ec24b869b0725 0x11340588725001a 0x1ee04881390626) (w 0xc8c01481350d8d 0x1f6c24a87fd001a 0x1ec24983930fc2 0x1b34006407b8122)) (q (w 0x3d41eb804a81d7 0x3ac00680b1075a 0x3ae03d80910c3a 0xa120acc7fd0019) (w 0x3ac0ce8035015e 0x4e403d87970c3a 0xe1c20f407b8122 0x562075c4090816))))))))) (q (q (q (q (q (q (q (q (w 0x56604881e90f7a 0x21720f4c1390e49 0x3ac0c8827f052a 0x1c221a9c49b069e) (w 0x197a20fc27f032e 0x11141a9444d886a 0x7a404881590272 0x19ec23b435380f6)) (q (w 0x1ec4318870d0c76 0x64413f82950aa7 0xc4c1c980eb0932 0x1ec04881590272) (w 0xe8c07040eb86a6 0x1c21a826d05e2 0x9ac18982950056 0x1ef420780a90fb6))) (q (q (w 0x1132070c3130aa6 0x38413f878b0232 0xd4c03d81590272 0x24407587bd0fb6) (w 0xc0c08382f681c3 0x172426c8641047a 0x13cc35781198ace 0x109409c829f0412)) (q (w 0x3ac3de840f0152 0xa424c81e90122 0xd4c0708619071a 0x1f6c0ac8139083e) (w 0x38604880eb0f7a 0x34324863f0069 0x4e413f86cd0382 0x102c057840906de)))) (q (q (q (w 0x384048825b032a 0x12e07a804a81d7 0x566207827b0975 0xa020c8c7db0b3d) (w 0x76e0ed81e9880e 0x34c006804b0759 0xa140ca819b0056 0x12e0ac84070cee)) (q (w 0x24409c81e90321 0xeb2069c0eb01c2 0x66c25a800d014a 0x2960ac8407050a) (w 0x2943f984070ced 0x4e404880e101d6 0x10dc0ed40a581a6 0x29409c809101d6))) (q (q (w 0x1ee07080dd00f6 0x1ec0ac83870095 0x384048813901d6 0x37432580348097) (w 0x5dc015407b8fb6 0x19aa048c18d03c6 0x139c37686850bfe 0x1a2c320862f0cd2)) (q (w 0x29635786b10a8a 0x5e403c808708c1 0x1494320823d0472 0x7fc0a881eb09b2) (w 0x4641c6829680f3 0x4cc3578079014a 0x127c0ff809104fe 0x2a400580090272))))) (q (q (q (q (w 0x12c186807b081e 0x71c14b855280f3 0xac098818d03f6 0xd403c831b0932) (w 0x2c18984350866 0x1f6c03d80a9084a 0x1e6025830d081e 0x21e1d383b50a6d)) (q (w 0xd404381b504fd 0x7ec04881c6810f 0x2c0988305010e 0xf5c04982f6810f) (w 0x574219855504ce 0xac14b81bf03d6 0xd4280827b0036 0x125409c8087086a))) (q (q (w 0x1f6c20780a90926 0x24603c804b061a 0xa41c686a1053d 0x10d401a85010122) (w 0x1f6c0548139010e 0x1254025830d081e 0x17fc337402980f2 0x151431786ed0d12)) (q (w 0x91c124865c80f3 0x1abc03c80878d6a 0x2460c6870880f3 0x4c418d802b0c02) (w 0x71a069c00b093e 0xd4182818d0d06 0x148c09c80d3086a 0x5440f540d38a5e)))) (q (q (q (w 0x154c0528435006a 0xc7c14b40a5884a 0x14bc2918139014a 0x2a4069827b0626) (w 0xac04881c6814b 0x2a418f800b0262 0x24605284950a5e 0xd40f5815d00f1)) (q (w 0x1f6c2128297086a 0xc7c186840f04f6 0x24424a852f0a46 0x103c09c8029014a) (w 0x12c186807b0fb6 0x12c186807b088a 0x17e02f880e8053 0xd2014c4370051))) (q (q (w 0x10d418080798402 0xce404b40918ace 0x8d4119817302a2 0x1abc163823d0d62) (w 0x196204bc425093e 0x10d401a85010fb2 0x25c24a86af084a 0x17d406380910616)) (q (w 0x1ec20780090fca 0x12c014830d0fb6 0x19e435740978272 0x24404b84930932) (w 0x31c3ed87e5084a 0x1ec20780090bea 0x4e40258029061a 0x97c43386708123)))))) (q (q (q (q (q (w 0xd40fe82fb047a 0x128204bc425086a 0x1f941898097063a 0x25e00485f5018e) (w 0x2962b4843510a5 0x15a4052834f08c1 0x1f6c09c8091012e 0x17d4063802700f6)) (q (w 0xc3420780290012 0x1162014c4370096 0xa4204407b8a5a 0x1a9a014c04b061a) (w 0x1d34330404b88ca 0x25e12786408123 0x19f2014c4170051 0x2bc20840a58ca2))) (q (q (w 0x1f1c35140d3806a 0x1ec431786ed0d4e 0x3861b6803481bb 0x48410a813b0229) (w 0x4560dc839e81d7 0x1e3a08cc4fb105d 0x454366412190aa 0x1d8c35541158162)) (q (w 0xcac34c41318d4e 0xe7c20541398d22 0xa540dd827e8277 0x104420d883682b3) (w 0x1a400641738812 0x5de02683d880d3 0xc1c0e783670dad 0x11dc26185b10b7a)))) (q (q (q (w 0x17142bd839d05fe 0x1d2433d826b0556 0x198412c88390bfa 0x1a8c35386c30d12) (w 0x18dc38686130c22 0xfec06e87b10c62 0xaec13f40dd8c76 0x39401b82b8831b)) (q (w 0x210a0c8c7c7073a 0x105c3f841b5864a 0x6fe2f483188377 0x184437681910e91) (w 0x18dc317813d027e 0x94c2a286410aa2 0x1a8c35386611072 0x1c0a06ec0dd05c2))) (q (q (w 0x1d7c014413d8732 0xe0c23941918626 0x15602a800c839f 0xa4084819907b2) (w 0x148c2b380c701ce 0x1ec0c788030a52 0x76e20b86f50fe2 0x189a074c0e907d9)) (q (w 0xdc420380170106 0x1fe40cc84b706b2 0xf6421984390b46 0xf1c20b81db031e) (w 0x20e06e8029093e 0x1c3438888330bbd 0xa0c3d8819f0c62 0x103c1ec84b30626))))) (q (q (q (q (w 0x41406380cf01a2 0x1e541cf84bf08c2 0x20c26785290a56 0xe7c12d408381ba) (w 0x13bc197847c81bb 0x6661328614831f 0x67e0968193038d 0x1ec3eb80fd04f1)) (q (w 0x1a420e3c3d90816 0xfaa0edc0830932 0x10cc27981e98686 0x76c1fa8699082e) (w 0xb9a041c0830932 0x2820edc289049e 0x160a050c20109f6 0x20c35741eb8426))) (q (q (w 0xf601e80528107 0x7ee20c83c308ad 0x217c0bc81c10241 0x154428d8137097e) (w 0xd426f824f03f2 0x22c35186ab0d12 0x164073881f0166 0xd5437a80cf008e)) (q (w 0x115c1ec83b7077a 0x105c389845b03f6 0x1a2426f809680b3 0x16421286a30d56) (w 0x20c2b4849b093a 0x22e0ce811c80b3 0x1f5a04bc2450e7d 0xf6422c86f5020e)))) (q (q (q (w 0x33e20b83210786 0x20da090c7a50cd9 0x1e340e08555031a 0x41c00a8179012a) (w 0x207c3eb820304ca 0x4dc37a83eb0192 0x1c8c38e83d9064a 0x18dc38686110322)) (q (w 0x33c20b84630c62 0x1bd4161865a819f 0x116403683bd006a 0x41c00a87a5012a) (w 0x95412286570cde 0x105c0678545047a 0x16424d849d084a 0x1b8a067c0830d56))) (q (q (w 0x195a0c6c6ab09be 0x48609081c184aa 0x1cdc1de82c30069 0x1c74192813706b2) (w 0x18143ac81910e46 0x19bc036854b0c8e 0x41c00a8095048a 0x48434c83f70cae)) (q (w 0x33c0c68545047a 0x127423186ab09be 0x1a8c02c80830936 0x6dc06e40598d5e) (w 0x25621b883c8107 0x162067c05909ee 0x192400640dd8ac2 0x994181412185a6))))))) (q (q (q (q (q (q (w 0x114c223877a831b 0x71a0dbc4470f4e 0x105c0dd84090fc2 0x7e602c843701ba) (w 0x5120fdc5050069 0x12042a183cd079e 0xcac108870509d2 0x1a4433786990ed6)) (q (w 0x184431886a30d12 0x151431785cf0c6e 0x1ccc199886283ff 0x198410883e48403) (w 0x1e7c35186990cde 0x173c31b86110c62 0x13b410087b10c5e 0x1844301876a8403))) (q (q (w 0x1a5412785450c6e 0x8e634f86850d1e 0x1ac428b852509d9 0x7fa124c4370a8a) (w 0x1dac12784d909da 0x1a8c34486910d32 0x8e412486370c22 0x33c31d8437082e)) (q (w 0x16406e81b703f2 0x140c43187a6819f 0x126402c81f90402 0x33e02c8437019e) (w 0x2bc2ae850303f5 0x10243f081c70582 0x10dc20b86f50376 0x33e02c80cf0ac6)))) (q (q (q (w 0xd2041c36f0105 0x45400640dd81ce 0x105c360411585aa 0x9e41ec41b780b2) (w 0x7e620b86f5038f 0x6dc26880290062 0x543a841b7819e 0x7fe10182fa83f7)) (q (w 0x67a100c0ef0abd 0xa64096811d02e2 0x7e421780ad001a 0x1bd425884b50052) (w 0x47620b84091006 0x64430386370ecd 0x1a24100846303f2 0x159437a811d0d46))) (q (q (w 0x476067849d00b2 0xbc07785150abd 0x134401486f503f2 0x6dc0678059023a) (w 0x27e04f83ec80b3 0x1c4c22d80e703f1 0x126c02c84170dea 0x10bc2044059819e)) (q (w 0x14343cc40cf873e 0xc40178514823b 0x6461bf81ce82e3 0x8ba0cfc2d70abd) (w 0xebc1ba41b78062 0x1d34305875c839f 0x8be1c283c883f3 0x8e635584df0d5d))))) (q (q (q (q (w 0x1c0a06bc1c501ad 0xddc09e424986ee 0x9660ae87c4827b 0x200a12dc25f089d) (w 0x11b407541dd83ba 0x486287812081d7 0x2820b3c2d102cd 0x3543b240a188aa)) (q (w 0x99e017865a81ab 0x29a01bc547006d 0x18437540a7823a 0x29a030c22b00c6) (w 0xb244134063815a 0x4841b884bc814f 0x34a08ec50f0336 0xbc225811506e2))) (q (q (w 0x1d3a069c0af0cee 0x34a08ac11d0162 0xb542ad40d385aa 0x4860dc81a0823b) (w 0x24634480910d55 0x19bc33084db03f1 0x1cfa0fcc6890d4e 0xb34418422b847e)) (q (w 0x10441c4840a847f 0x9ee03b803484db 0x1aaa141c2c10ab5 0x36c17441f983f2) (w 0xebc1d5848881b7 0x12344118488852b 0xb0619d8310853f 0xa7c38a86d90915)))) (q (q (q (w 0x65426784b8858f 0x77c0f1848a85ab 0x486090828485cf 0xbc61d883b50911) (w 0xbee34482a90cdd 0x2122182c7390069 0x144c31e42d385a6 0x2e00580350682)) (q (w 0x1fb2186c50b0979 0x112438c43118a16 0x18ec0fc86a28633 0x68c3ff41f990be) (w 0xc6e0a9848e8347 0xdd41368027106d 0xa5401a417382e6 0x105c37a8409015e))) (q (q (w 0x20f2136c43705a6 0x144415b431f89fa 0x384006800b029e 0x1bd420486cd015e) (w 0x128421b82d3082e 0xb0401a400b84da 0x2c27e809481c3 0x19f416e86888017)) (q (w 0x156c0778034812b 0xbc0e3426d8632 0xadc01a42c18816 0x157c07782db02aa) (w 0x1a9a15bc40b0812 0xb6e30986ab0952 0x151417b88570d61 0x121401a82db0c62)))))) (q (q (q (q (q (w 0x159415b84d90a22 0xd843f082c104da 0x10dc00584090816 0x68a005c4170942) (w 0x2a0d1c0070532 0xb1a005c437063e 0x102414a840b01de 0x374117845884db)) (q (w 0x21242af85610a22 0x1bd4204826d0ab6 0x2e0058437082e 0x3bc1a087151039) (w 0x1bd4360880307e6 0x2e0058417086e 0x1b740b988630e65 0x1ba4076833f067a))) (q (q (w 0x2c223870f0dea 0x5ce2bd866081bb 0xd2115c22b0cdd 0x111c16980830d9e) (w 0x3cc0e340838a0e 0xe4c20b870f0dea 0x111c1f9808303ba 0xf62005c0dd0016)) (q (w 0xbe411d8269010a 0xebc0b088230466 0x512041c4ed05a2 0x5c41004085854e) (w 0x5162b2828281bb 0x10241a186e90d59 0x2e21b800b082e 0x5c61bc85e70491)))) (q (q (q (w 0x4c20e3c2d30069 0x217c0b986a303f6 0x91424341dd8c76 0x146a0eec66f03ba) (w 0x77433783b7048a 0x1a8c35384db10be 0xda401a41dd8d56 0xd620fdc43705a6)) (q (w 0xef419a84590112 0xb4c07081fb06ea 0x105c1ec87d70812 0x10dc37a80af0016) (w 0x7743d780828113 0x1f5c0578089028a 0x10dc20483d90dea 0x1512041c00b082e))) (q (q (w 0x2341ad40898d62 0x2242068235090a 0x73c16d83310c62 0x11642af83c309b2) (w 0x3f436a80dd01de 0x1f5c0418279106e 0x2c37a83d90192 0x10dc20b840906c2)) (q (w 0x22627681f88107 0xa5404481a30165 0x4240158015041e 0x11641ae8565018e) (w 0xcc1de83ab08ae 0x5843b980290062 0x102426880830642 0x2c20b84370dea))))) (q (q (q (q (w 0xc616b88588053 0x4bc26b83710d49 0x2ca013c027004a 0x17a041c02f022a) (w 0x1a6432b866f04aa 0x22639086a280bf 0x1c5416387dd0921 0x31e00a85948167)) (q (w 0x18e03183d50275 0xbc28780270105 0x20e11a82ee804f 0xd141ad8015011a) (w 0x3b41f986f700b2 0xd406986d501de 0x200c01383d90fae 0x1bd400584170d82))) (q (q (w 0x92a02cc029086e 0x1a0409b814d02c6 0x32413480828193 0xf5c2af808f09b2) (w 0x116422d83510aca 0x39c076819307e6 0x34c067800d0d52 0x200c0138059006a)) (q (w 0x1bd400584170d82 0x1512013c029086e 0x2cc35186b11016 0x157c25f82c905ae) (w 0xd4189850f00c6 0x9c02380ad07b2 0x10241b586f50d82 0x9e0148437082e)))) (q (q (q (w 0xa616b81570475 0x11e0a9801502f9 0x9c21b85610375 0x125c18d400b8016) (w 0x1660f5862e804f 0x1504123808500c1 0xa243e54061879e 0x714068829c80c7)) (q (w 0x20e17e8303052e 0x632042c6090d4d 0x1cbc11440ad81f6 0x326168855a8167) (w 0x12a2067c50f033d 0x20d41f540d189ba 0xed422f40d38dee 0x13c11240e18752))) (q (q (w 0x602027c255042e 0x18d2073c15303fa 0xa442b640ef8202 0xca435d40fb8ad6) (w 0x131c3c04101864e 0x6e441682808213 0xa7c07a83ee822b 0xa7a097c3eb05e2)) (q (w 0x3209dc3e901ea 0x1ae037806b060a 0x23a0a2c4210f0d 0xd720a9c0570206) (w 0x11fa0abc3c70932 0x15cc3d6859709e2 0x58629f8215042e 0x88406081b30aed)))))))) (q (q (q (q (q (q (q (w 0x11044144163844a 0x99437e418d806a 0x88406087ce8327 0x609180010faa) (w 0x9d20abc01502ad 0x1bb42e785f30df2 0x18c42cd84a4833f 0x1ada0d1c62f0dda)) (q (w 0x86433341b988c6 0xfdc32b41bb8cea 0xd20e7c699038b 0xa2a0eec50109fe) (w 0xc020fcc155092a 0x1a620fdc297057e 0xafc01a41fd884e 0x83e178829e8403))) (q (q (w 0xfaa114c4c10a35 0x4ba117c3ef0276 0x10fc3d14249867a 0x19541fb86968497) (w 0xcc418e835684db 0xb2c164803484f3 0x564066802a8507 0x137c3f340cd8502)) (q (w 0x12f41c5837282b3 0x14243cd428b8972 0x8642b7879c852b 0xec407a8034852f) (w 0x110422180348533 0xa7e2208034853b 0x1f543e880fb044d 0x1cd436a829e81f7)))) (q (q (q (w 0xe5c06b80cc853f 0xa9e1658300819b 0x1b8214bc2a3052d 0x143c01a42a3829e) (w 0xe5425b42b78a1a 0x1cc215fc7e10bda 0xb0618880350a12 0x63641582d90319)) (q (w 0x1aba08ec11d0069 0x20ac14f42c785f6 0x10f43c4429f8aca 0x95c34842cb8472) (w 0x95e35586610d12 0x2d2003c0070169 0x2c400640098012 0x36055800c8163))) (q (q (w 0x59a055c507096d 0x3c406e40b58016 0x1861e6806081bb 0xf241d2843b07d5) (w 0x5262db814881e3 0x634415829d0ab5 0xb4e155854c82cf 0xab436842d789ca)) (q (w 0xa3c095840485b3 0x7342c942db8992 0x12643bb42ef8742 0x41c130830285e3) (w 0x34e21e80d284c3 0x1bfa17cc05b07cd 0x97c0d742fb885a 0x4ba17ec1550bba))))) (q (q (q (q (w 0x159c0c9412f866e 0x10ac4034193820e 0x89418981768603 0x18c438687110f7e) (w 0x38a18cc5450a7e 0x8ca18dc2450422 0x13bc3ab41af835e 0x3fc15342338e4e)) (q (w 0xc7e2b2861a854f 0x12602480ed0011 0x12602480ed000d 0xd2076c29d0ab9) (w 0xf62161c2c3058a 0xcfc0354327909a 0x1bc107406b867a 0x2132037c3ef07d6))) (q (q (w 0xefc1ae4207840e 0x12540aa848e841f 0xcae03b86fa8653 0x159c29383c503f5) (w 0xa742ab41fb81fe 0xce62b087790667 0x164219dc84d0b39 0x21343f8433f878e)) (q (w 0x159c104833e8683 0x24e02a8092867f 0x11f206dc2ad01b5 0xa5a0ebc48103ae) (w 0x57c3324297827e 0x1aac36d86a682bf 0x47614e811c855b 0x82e173820b0a69)))) (q (q (q (w 0xb9e27184290c81 0x4521a1c4970e35 0x13ac13741158fae 0x5aa137c3010b26) (w 0x1c419587af0d8a 0x8e611c86a282d7 0x9fc16782cd0069 0x82e10584b8859f)) (q (w 0x3aa1a2c61d0069 0x29c19940eb830e 0xcca053c6d509f2 0x159428385590592) (w 0x96612c848a830f 0xb2635788390111 0x2b203bc0771049 0x3d4079833b0406))) (q (q (w 0x994083861f008a 0x140c08e40ad802a 0x4762b083390ef2 0x3fc15380d708b9) (w 0xcfc1048503006a 0xf1c3bb829d0f22 0xf0401a42a78932 0xce615087448667)) (q (w 0x6040c1814f0265 0xcdc037413385ea 0x10f435e42f5892e 0x116404083d8869f) (w 0x9dc0d584a686a3 0xfc2e085430efe 0xe84032802d0082 0xabc13a82b501c6)))))) (q (q (q (q (q (w 0x166410c86bf0be6 0x10624b82c0807f 0x13dc415818d01d9 0x38e37786be80cb) (w 0x3561f680d5043d 0x195a076c5bd0d71 0x13fc09d418d84ae 0x1c5c35e86e50926)) (q (w 0x3f4033808e8277 0x165c2da814680cf 0xc841dd835e811f 0x5fc0de818081fb) (w 0x534034809282ff 0xac40d831d02fe 0x24e00a826301fa 0x83a07ec1290de5))) (q (q (w 0x1b4c23c414d866a 0x994077417f8a8a 0x3f612980fc81df 0x85c23b8005037d) (w 0x194a002c53f042a 0x9b43f4869507ee 0x15e02b80ee8303 0x122077c5750291)) (q (w 0x8c2f741498196 0x16342d741ab8772 0x169c35c41bd81f2 0x1f040b040a38146) (w 0x6661048198837f 0x8e01185fb0829 0x11ca107c43d09d9 0x75c0474257862a)))) (q (q (q (w 0x19a136c4630e3e 0x11c0a7803500aa 0x28a023c01502fa 0x74c06f8039016e) (w 0x1664111827105ba 0x84c2f185e10b96 0x52413f40a38512 0x134c0cd829c829f)) (q (w 0xaf4100417d87e6 0x9c610882b48403 0xa12157c3cf0a85 0xad616781498292) (w 0x1efc094834b0a41 0x32c00342bd83e6 0xa5416185dc800f 0x85c2b9429582aa))) (q (q (w 0x16240d3821a8583 0xa943f582e50b4e 0x44400184ae834f 0xe043d94003828e) (w 0x16cc10b82ae8223 0x8840608108828f 0x86e094857b01fa 0x1e2a152c24f0c41)) (q (w 0x6f20a4c11b0292 0x2f417587010602 0x1a7205ec5e30c8e 0xfdc32641bd8016) (w 0xb3e14e83f2855f 0xa1216ec29d0abd 0x212003c27f000e 0x8f428886a3090e))))) (q (q (q (q (w 0x8ec11a81371046 0x1a042c4d905a2 0x9402442e58dbe 0x372012c1210342) (w 0x46c0038285023a 0x484012814e800f 0x9040f182b4804b 0xcc168800b0f6a)) (q (w 0x1cb42394049805e 0x114442f83d90626 0x9a40048055023a 0x9fc14282f30196) (w 0xc40f381df09da 0x2c01780490052 0xb4411a823d0476 0x21416e40098c76))) (q (q (w 0xb44090811d01ba 0x8ec00580070012 0x57414e400785a2 0x2600382d10476) (w 0x32426c85650121 0x18dc311800909da 0x8d411e885f0a8a 0x1c168823b02aa)) (q (w 0x78c1074007823a 0x1c1688033056a 0x103408a40098016 0x8f408e81808053) (w 0xa41ec8313102a 0x2422881df0aca 0xcc15a81e309da 0x124005800705a2)))) (q (q (q (w 0xc2c13e81728013 0xf64004806904c6 0x65c08e885f0052 0x159422881df102a) (w 0xcc15a81e309da 0x124005800705a2 0x184c26c84aa8013 0x12c2a2863105ba)) (q (w 0x20540c2823d0d4e 0x24012814905ca 0xb44005811d10be 0x15840324007800e) (w 0x962b080a68013 0xbe27b85610f25 0xc635982470cfd 0x1caa019c1bb0d6d))) (q (q (w 0xcc1fa867302be 0xcc1e586988067 0x2c34e803108c6 0x126406340318eea) (w 0x1b2c33086570067 0x11ec1238463052e 0x1972024c219078e 0xabc01980870d92)) (q (w 0x12423185430ba2 0xf1c23d866f0432 0x1dd4005869d0796 0xa8401788630062) (w 0x13dc0048561004a 0x13dc2b087750d32 0xbe01788630cfa 0x2074186830f0515))))))) (q (q (q (q (q (q (w 0x3dc14e871503c2 0x1a8a005c00b0ede 0x240db800b005e 0x47427b8561004a) (w 0x2627b85610ab2 0x2e33e80630cc1 0xff420180df0085 0x1c41318236804b)) (q (w 0xc61278688805f 0x1ebc0f68151005d 0x98c0388662805f 0x10e2b182a68067) (w 0x532024c49705f9 0x7b403a40638926 0x1a612782da80cb 0x9c2038c2f30265))) (q (q (w 0xdac34e4085848a 0x2461b8869c810f 0x1a72053c36f0d39 0x10cc34e40c78836) (w 0x32e21a869c8193 0x1a7206ec4390d39 0x2a434e40af815e 0x2c6058869c8153)) (q (w 0x1a7206fc40b0d39 0x10ec42240f78812 0x962a08024822b 0x562000c2150001) (w 0x116208dc7230eb6 0x772063c103018e 0x4b429a805500ce 0x9e410280470386)))) (q (q (q (w 0x55c19a8015078e 0x14741be851e80cf 0x4860ad81ae8207 0x10f408a86cf038d) (w 0x4ce18882ce825b 0x162a0a4c3490451 0x504001414d8f6e 0x11ac2fe8143031e)) (q (w 0x50607f81dc8007 0x50e1ae83b30b29 0x8d20a7c0b101bd 0x19f20acc64f04f6) (w 0x19820adc66f000e 0x32c07b415d84a6 0x29c25b40cb814e 0x57e1c883c8814f))) (q (q (w 0x126408b81c30305 0x1ac1f64117802a 0x7b404f406b80de 0x2b403881fe80df) (w 0x3d407981450056 0x14240534045808a 0x27e30e806e80e3 0x5408380450c3d)) (q (w 0x11602b82f5092e 0x2c2048c091096d 0x29e05480910c5a 0x5e40bd84990031) (w 0x1a4c10382608033 0x2c63eb83d8815b 0x13e207ac5410805 0x51a053c0a7015e))))) (q (q (q (q (w 0x131c3a1414586c6 0x426148810882f3 0x147a0bdc2150581 0x37401a41818356) (w 0x6160bd82208307 0x1af20c7c215011d 0xcdc013819783da 0x5161f08144804f)) (q (w 0x23c08681090225 0x1c4438685930436 0x1792047c5450c62 0x18dc1b1857f0296) (w 0x42612681290c62 0x72414881030301 0x1f640cb410383de 0x1dc385410d866e))) (q (q (w 0x142c0f64077821a 0x37a03bc10d00ee 0x151206ec0af01ba 0x43c39d405980b2) (w 0x11d2086c2130512 0x43e23284c5024e 0x44e095828f0ec1 0x35608a86bd01a9)) (q (w 0x3bc13a805d007d 0xb14181403f902e 0x168401e405d81fe 0x1dc41128317051a) (w 0x1c34388810f08ee 0x1af201ec12908ca 0x3241f640ff8192 0x54419985c8821f)))) (q (q (q (w 0x97c02e801909f2 0x7b200cc5670412 0xf1c3f884610142 0x2a43ca80a680bb) (w 0xf0414140a181be 0x82413281168153 0x1240ae4117867e 0xa7c00341278cda)) (q (w 0xf1c24985308253 0x18c03c878282a3 0x1a4c12e801703ba 0x124c10540638926) (w 0x1e420c0c4f5078e 0x7720a0c4710282 0xa620cbc6e500e6 0xac06381530fde))) (q (q (w 0x19c0ab835f0642 0xae1e38495002a 0x19e06180c5044d 0x8c2fc81b30309) (w 0x18c34887c1082a 0x1c4403383830826 0x1aac2a286310e1a 0x124c2fb40c38cf6)) (q (w 0x58c01e8582818b 0x1a443e0801102f6 0x5a4189800f018a 0x162c23285c708ee) (w 0x1c4438687b30b1e 0xfe40fb400f8d56 0x1a4400d8011884e 0x13d429e815107fa)))))) (q (q (q (q (q (w 0xe041bd86a708ee 0xf62b384bf0986 0x18c1e387cd1099 0x195a063c5670926) (w 0x146026805104a2 0x2e42a0801107fd 0x1c440288227044a 0x7da008c6310b36)) (q (w 0x3c0d883f50c86 0x31c348801b0022 0x18bc17084bf007a 0x15fc318859b0e1a) (w 0x198435585450c6e 0x27a008c67b0186 0x1a644278657022a 0xfd4353829b07f2))) (q (q (w 0x31c00786910986 0x15fc17084bf08f6 0x21433086ab0c6e 0x18bc37685cf0636) (w 0x1ca431480c10366 0x19bc2a286310e22 0x8a007c0110cf6 0xb4c137401180ce)) (q (w 0xc043d9856d09d6 0xaac21486ba8037 0x3d417483ff0612 0x2dc05d8541042a) (w 0x1d4c11084770076 0x4400d82910802 0x18c42cd87110e1a 0x1bb418086390b02)))) (q (q (q (w 0xfc2011c5450c5e 0x22c27a84910fee 0x4d435382a1026e 0x69426285ad0f92) (w 0xee3448661097e 0x100c2d480390ae5 0x14f423484670bb2 0xe0c1bd84770ff6)) (q (w 0xb1a01ec01f0702 0x8c34485ad0076 0x166c2bf8581007a 0x18e4135870d0e22) (w 0x151400586310c6e 0x1aac330867b0d12 0x74c0c5400f801e 0xe401b82770a9a))) (q (q (w 0x17042ed856b0526 0xe6060858f0ada 0x1a6201dc1a5064d 0xff43488427101a) (w 0xf61bf8377062e 0x1984170803b0071 0x18bc37686310b32 0xc9a01dc04d0a8a)) (q (w 0xec344800b05aa 0x166c408804d007a 0x18c418980fd09ea 0x12c232846908ce) (w 0x15140bf853d0a7e 0x1aac330867b02e6 0x5dc07e400f801e 0x3c357403b8626))))) (q (q (w 0x3e41168052801f 0x1da411382ed042e 0xf600e812503e2 0x7ec2a280e30cf9) (w 0x1fd429d84d903ba 0x14610484950ace 0x1aac25f88510cde 0x7e413786a680a7)) (q (w 0x72c16382ab0b86 0x6c14880bf05d2 0x1bb434486ab02ca 0x6e31c85810c5e) (w 0x44c35381f90cdd 0x68c0ec4067898a 0x22e31783cb084e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11363536653766042607640),(1,4036922220120091741518917294767021599110791203),(2,13134424093639729111076),(3,140203437547703),(4,17114734827),(5,12483625025),(6,873801142920011931),(7,9371986413324868476984),(8,11363613225955629563940),(12,596758434229749565610913988760),(13,34439464838702425334200970769261420168348369879084),(17,21103766332859582900242415884737781796),(18,856739739850376759401481920540),(19,1071983719337238697),(20,7084405511050287693973),(21,8892371085554187706458),(22,222656339492894),(23,118209782292633),(24,1572921),(25,1040449723704877209),(27,69823216705577),(28,34896852981152532688353643371356803137439313182741),(29,120950909976617),(30,6491133663879992760165348403298328),(31,38094646287240815200119074717605523513105096966178),(32,1058472919515340958),(33,1148550409621086377),(34,69822882543158361446490265),(35,4706091018612433559108895506727065),(36,1040442027794686121),(37,1917027),(39,169327206801427),(40,596758434082175605321836724279),(41,69822587287135450257268792),(42,106663500783765),(43,905329639316234393),(44,53881573171256),(46,77380144844446668326248641),(47,1396233544444084262),(48,767553957406898157618555445287),(49,8892371096001695981736),(50,968374536876867742),(51,93096180481394404426784813),(52,1603450799718408237),(53,8892375605650046771353),(55,118211325837465),(56,1062978720179544154),(57,968380583385489559),(58,8191322743263917785246),(59,1058472920455127223),(60,1085480772847411358),(61,1085495618200895648),(65,77379997130867645116514480),(66,1720545490481111087),(67,129206375243866),(68,196828017311814),(69,7646782891200603035253369320693790),(71,18777333309741387807834440291664060446),(72,1071986469458436186),(73,70125335395019149645414553),(74,1414235848593358874),(75,170428463505430),(76,131952670662715),(77,27505866598602031528951835),(78,27506124907062259125338139),(79,71335294367427490045452441),(80,8892389111500992110682),(81,6510928334176216541605315110985784),(82,102266795728959),(83,8892393622245230207066),(84,1148550410157957311),(85,1148547663124029642),(86,77380144691309435910807705),(87,102815008776282),(88,120959433662616),(89,767594764003532456677125578802),(90,140202162479287),(94,8518926497809140816864032328106008),(98,1085494517279785096),(100,14967038042),(101,129207381909594),(102,1067474620675244219),(103,1148547112495407279),(104,1630372891680661578),(105,17181958359),(106,8855477608954727694485),(107,15906611389),(109,115464222261397151128420383),(110,120958829715546),(111,122060555894874),(112,140753529069728),(115,70126220802706440843501704),(116,77379443778085029596758175),(117,15237492546673026867235),(118,181974409265182),(119,30830043577578349324943378),(120,1080982122096328904),(123,122060556288090),(125,762594036225629909786361495570),(126,3355779092),(127,127008023060570),(128,31132533399492327435911186),(129,500948815519637470450995222385139565035559),(132,7647196363475697462664972550389801),(134,777519442954066024312785559598),(135,14429634650),(136,4132561623149070090268),(138,15503909071),(139,1085478024068276377),(140,1085496715564769455),(141,4685981958111075426374),(142,17114734779),(144,1044962119492493475),(147,127007083470905),(148,140200686084279),(150,1148548762367090875),(151,127558852731081),(152,1612420623698288710),(153,9408897951063155916969),(156,117661166788679),(157,132506655056073),(158,1486240109874995269),(160,8892371096001695981737),(161,72241878047169870420320392),(162,1032473126219851954212311515166),(163,1032473126219815916617521709086),(164,4169459615446141018168),(166,3357681261968605069340),(167,8191345267310241005658),(172,8523364149236147355831),(173,140203436490806),(174,1376313),(175,1080994216724250824),(176,886403455323485637546479001630),(177,762604010232572109452470534180),(179,140754603040951),(181,968380035039043737),(184,405366852450582597),(185,11275173986),(188,1603343596328165449),(189,26642759731),(190,9408911463511305470139),(192,72846488553457118199939240),(193,122609372348506),(195,140203505017025),(198,89469365989463429378932772),(199,23576045960554101986353182),(200,195719647174733),(201,1085473625820438681),(203,72846599215898365854761122),(204,9445818439364976648345),(207,15237978948626922537015),(211,520003631430117401962870302020495412019228),(212,1810522),(214,96725429056287803458338861),(218,14429184071),(220,56630352216114),(222,2089050),(223,59490173663661788003478824006415843358),(224,1245241),(226,1245271),(231,1753240),(234,1720571878760570927),(235,1612345298024710191),(237,1441187619047694384),(238,132507192058014),(242,12886425768),(244,1035949974515966152),(245,227055728476219),(246,14967038126),(254,117656267776091),(256,113262651236539),(262,131954281685163),(269,117277168205929072751427625),(271,85772108750997),(277,1396215944405565462),(279,1044962121573056710),(280,140203236450487),(281,14094924830806597451855),(284,139654084739183),(287,842274297670394025),(289,1396233544444084286),(292,127558852731075),(293,990910129481719967),(299,1603340847549063235),(300,71939646596770361905701022),(301,9445602261084432310432),(302,1085488469965807775),(307,7896062248093947863195),(310,886396200846194710691126198302),(316,1044962121103253699),(330,8671010164367865340073),(333,945824577541351404649922805790),(334,17114587310),(337,1040449724912836771),(338,169329153163309),(342,1630435022207967274),(344,11437233557518980341782),(347,140203773485214),(348,23576414949485369715179550),(350,7464808236916466008840430229585961),(351,1080994768224846021),(353,113262651236535),(355,139650863120447),(356,1612428320280723526),(357,1080982120820498535),(359,1148547113099444398),(363,1720444884227727407),(364,1720444882482896927),(366,140203706007726),(367,131953878958207),(369,53881573220411),(371,572019281190576184),(375,1751961284318208030),(376,77380661380295731948413097),(379,14362935448),(380,12618253041643951898694),(381,1720444884227907663),(383,1765463285496799278),(384,1720444882751332383),(386,8892375605648972603550),(392,1058473471284469929),(396,8117053835621542731812),(397,1720545490481111071),(399,9408708773487305949344),(403,13154746516),(404,8892402627246200119465),(405,14429905055),(412,1396220891603853350),(413,1153043563350950041),(415,1085497266058829993),(416,1153054010657808556),(417,1071983718397567145),(418,8707921675710759395486),(422,1148544911861473449),(423,140203236450505),(424,8191345275007426306199),(433,27985068067),(455,195720653922345),(458,130305551278274),(461,115465033918148490453106719),(497,15385025962469889556503),(526,13135468945795038199853),(529,132507057873117),(536,3505286745255513014302),(567,1878059874593038386),(618,15906717853),(636,132507192090782),(673,229254751731762),(676,1720444884228071486),(696,26374594578),(700,224855362748446),(702,4685981961960171487302),(703,3481897),(704,3547457),(706,3252489),(707,1071983718397690025),(709,217708402933788),(710,220457316237342),(713,213860246470686),(715,217708537167902),(716,3416379),(717,3416411),(718,1153043565163061401),(722,3186971),(730,3252519),(732,495452590436704297),(733,869297544769233062),(734,3219787),(738,23891632173),(740,8892402629995650359472),(742,3137601),(743,3383607),(745,1603340298128564265),(746,2580789),(748,7018411948854286449054533474811925),(754,89464679908407982143356964),(757,195720318345252),(760,3383639),(767,1720444882952658999),(775,195720318345257),(776,3481959),(777,3416427),(782,1062978720179380399),(783,905329639316201622),(785,3481969),(786,1071984270166532259),(788,4026982436),(789,4685981958111276711986),(793,3449209),(800,69826371108920),(822,1491001),(829,1376293),(835,117661368910023),(854,1753288),(860,215509513912350),(865,105565599555647),(879,102815747006615),(883,195719982514212),(886,3383679),(888,572019281995743288),(891,17114521750),(892,14429184023),(896,210015244378174),(899,56629546909734),(902,3416421),(904,3416373),(910,1612358493171146790),(912,196819964190790),(913,1612358493171146822),(917,3407928),(926,1387141124581466137),(928,195729177788484),(931,11437274092115052650518),(933,1720444884228071518),(935,1148547110146531482),(942,13208364209366475661353),(949,1612349146651091017),(950,1720444884026400827),(962,1058450378654703779),(964,140202632265839),(966,1400997),(968,1085498365570457769),(976,229254751731771),(980,1720444882751512638),(981,1638487),(984,25234505896),(985,4132561623149539852316),(987,218259165700130),(988,169328750469161),(989,1085496718383702214),(991,195720318058537),(992,195717969240100),(994,1040449724778659998),(997,4027015209),(1000,1387144423116480532),(1001,1085498367583641769),(1002,169328549060628),(1007,1720444882952659003),(1008,13624737989),(1009,1612349146650714147),(1011,1720444884026613847),(1015,132506654728361),(1028,11806407135271382786080),(1031,1396146674501730326),(1032,1878060422268387364),(1033,1071986469458370723),(1034,1148520721666203814),(1038,1148547113099509926),(1040,131949918642217),(1042,131407411994782),(1047,1071985916682657967),(1052,128658296529007),(1056,14430101705),(1060,1148544913472209071),(1062,1810604),(1063,102266796236863),(1064,1085494516742807721),(1071,16108044397),(1073,140201558532283)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2302602,get4 s2302602 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2302602 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x9e41518197004d 0x6a013c495078e 0x1f4c337401b8706 0x1bb432085ff09b2) (w 0x195a05bc5450c5e 0x109403580b987f2 0x9e0138691016e 0x19c00d808b0d32)) (q (w 0x18bc38886ed0602 0x125423d85450c62 0x3c02986890d56 0xd40f680e88037) (w 0x13411187ef050e 0x454124839507b2 0x50434883f50d32 0x18c43888209092a))) (q (q (w 0x12b2029c6ab0ace 0x16fc2cb818906ca 0x48c1e587b7007e 0x1a9c23a854308de) (w 0x21340d284cf0096 0x59423d805100a6 0x184c38682110d56 0x1bb4042831b0c62)) (q (w 0x19bc00d862f0b9e 0x1514355800f10a2 0x8ec19282f88037 0xa8416381550652) (w 0x109c3f387a909b2 0xfe2f886ed0796 0xfc34c8495004d 0x151434486ab0c5e)))) (q (q (q (w 0xfb2007c00f0036 0x18943e281ed00e6 0x92427a87bb0622 0x24c01a401b892a) (w 0x5402280e700da 0x9e13280570c3e 0x1ab2007c00f0d5d 0xf6201fc1a900c6)) (q (w 0x4141918045843e 0x167422d833d078a 0x3241f583ed08ae 0x1aac2b38063007e) (w 0x11201fc00f0352 0x1ac1f684d5072a 0x1ab4064801b0492 0x21440a0866f00a2))) (q (q (w 0x3c0d486ab092a 0x48402a401b807e 0x3141ec8017011a 0x5e24983c704f2) (w 0xc4c23b81810095 0x85c07d4017802e 0xc4c1ec804d044a 0x12c35384770986)) (q (w 0x1a443e086890e22 0x19ec2a286310e1a 0x204c0c1814e807f 0x13d403880910c3a) (w 0x19ec00b803e808b 0x12fc2a286310e1a 0x17fc1f18096802f 0xfe33782c70422))))) (q (q (q (q (w 0x12fc022804b002e 0x173c00586310352 0x1a242a2862f0dda 0x5e29f803a8017) (w 0x1a64005831902e5 0x2e0d486610cf6 0xf64058808100f5 0x3dc05787e1060a)) (q (w 0xee0d4814f01be 0xfac1f6833d03ca 0x2c07f80c9022a 0x2e355801b001e) (w 0x1a2434c87d3007d 0x6b42ea81a6807f 0x170c0fa801d0042 0x36c17481cd05de))) (q (q (w 0x1f7c38080a303b6 0x84c14485cd0eda 0x76344867d0d86 0x86015813b039d) (w 0xb1c23280850535 0x1f4c01f82d90cde 0xae344847b0d32 0x45408782490075)) (q (w 0x1bb42e7802b0192 0x842a286310c5e 0x12540d480dd03ba 0x6c0058165003a) (w 0x1c41a2400b801e 0x1abc00586aa801f 0x1dc0fe83fc8017 0x1423b866f0612)))) (q (q (q (w 0x4429f85410422 0xd1c26384c902c6 0xddc2d285d88023 0x69414980390bae) (w 0x3041ec8413109a 0x119c18980fd009a 0x204429e853f08d2 0x26400881730f7e)) (q (w 0x166c2cc87110a32 0x1a9c33d862f0dda 0x18c43868661071e 0x422008c00b0a8a) (w 0x15c410d85410422 0x16142da8013009e 0x165c0b685930d72 0x4416b81f30602))) (q (q (w 0xd1c23d86610cf6 0x15fc318871105ce 0x151431786ed0c6e 0x4bc34c40118016) (w 0x9c32b83f70027 0xb1a00dc011092e 0x1f9c3d484d90686 0x18bc376801b0026)) (q (w 0x4600884970a8a 0x4e195882504b1 0x1e14006819b0f89 0x18a4143828104fe) (w 0x8bc10080130cde 0xfd434c81150492 0x16d4000814a801b 0x2f42cb84c70552)))))) (q (q (q (q (q (w 0xb5c18082bd0bca 0x1a2403e81f300d2 0xe3c353800d031a 0x1284330867b05be) (w 0x1c3431982e708f6 0x15fc31186310e22 0x151431786ed0c6e 0x44348800b0a32)) (q (w 0x1d0426e81488003 0x18c438685190d4e 0x1cc0ce86de801b 0xc440f6803507da) (w 0x65419340138492 0x27c25c81ed01aa 0xd200dc1150c3a 0x80441780cd0496))) (q (q (w 0x45415f801b02be 0x120c0f683ea8037 0x19f4009801b0a16 0x45414a866f033e) (w 0x431783f50d32 0x442a28691001a 0x2e2006c00b0a32 0x4e34c866f0066)) (q (w 0xaa42ff86f9012d 0x1a241fa86990026 0x1bb43488001001a 0x442a2862f0b9e) (w 0x5cc00b87be8003 0x1a9c00784bf0cc2 0x198416f838f01ba 0x1514318870d0a32)))) (q (q (q (w 0x3600081a90016 0x1a9c3a0817101a1 0x374020400f8a32 0x9c121884f0023) (w 0x125c07f81a90092 0x19f4361810c8027 0x170400880178d12 0x1a2416b82d9005a)) (q (w 0xbec00784a30026 0x1c3434880ff0d32 0x18c430985990e22 0x151431785cf0dda) (w 0x3400081a90016 0x4f407280ec801b 0x1d2c2a481d10732 0x1a9c3a082ad01a2))) (q (q (w 0x3c41a8400f8a32 0x37c04387e10162 0x1a64064810f01ee 0x341a383f50352) (w 0x18bc376800f0a32 0x1514318870d0c26 0x6357800b0002 0x1a62005c28d0f95)) (q (w 0x3e2b0800d81a6 0x19f400783cb00b1 0x2402581bd023a 0x7ac108815a801f) (w 0x46318862f0a86 0x3e000800f0d55 0x128419a886302f9 0x179409b881d0916))))) (q (q (q (q (w 0x61c283868903ca 0x198433d838f0d4e 0x4dc02f40138a32 0xcc419a80470916) (w 0x125c1a783430b0e 0xb3c19c866e8037 0x20741a6813702aa 0x16c3a3866e8043)) (q (w 0x4b437b82310cfa 0x83400d80210d0e 0x141c34484b90f1a 0x12fc42f80ab030e) (w 0xa84424806e8037 0xa3439e82730cae 0x8621e81bd0136 0x19bc40782b101dd))) (q (q (w 0x162c010867d000e 0xd3c02d869102f2 0x1edc34c81150dee 0x15041e583d307a2) (w 0x11d42e281230022 0x6f423d804b0d4e 0x18c42cc87110e1a 0x860b2862f0b9e)) (q (w 0x19bc15082110165 0x141c24b83430266 0x16c052822a804f 0x1ab437b812d0462) (w 0x61c2838689004e 0x4009801b0042 0x173c31b857f0a32 0x1514318870d0c5e)))) (q (q (q (w 0x8c2184001801e 0x39401b82b9028e 0x1d743f185d30982 0xb2435386410a9a) (w 0x1abc11981d51072 0x1c34373838108c6 0x1ee43d9400f8d46 0x2b40e2400b8016)) (q (w 0x1a64108866f0ace 0x1a441cd81be8027 0x198434c80130272 0x150435184630466) (w 0x204c08c80648027 0xaec009832b09f2 0xb840b182110cde 0x1464005867d097e))) (q (q (w 0x19ec37383810946 0x5b2009c6610d46 0x20243e8803d00fe 0x185c265828f03e2) (w 0x29c06f401b8af2 0xc0434c81a90192 0x4c344801b05b2 0x12fc28c800b0cfa)) (q (w 0xe04231823303aa 0x1a8c330867b0dce 0x23c15c400b8946 0x190418380e502c2) (w 0x1c84378871d0b72 0x2c35588210472 0x1b9c0ea8233001e 0x184437685f10b02))))))) (q (q (q (q (q (q (w 0x18e438687110afe 0x5cc31886370c5e 0x1abc33d86610a8a 0x2e00086a308c6) (w 0x210401a82cd0231 0x7a407b400f8656 0x1e2009c1a90192 0x13e429885330782)) (q (w 0xc0a3401b8ace 0x165c2da86130fce 0xfac34c40038466 0x39417f85bd0006) (w 0x19042a68325084a 0x18c441c86a70592 0x18bc37686370c22 0xe35186af0a8a))) (q (q (w 0x13640c9879105ed 0x1a643d487e70542 0x1e4412e84f88043 0x9e20e84ca8047) (w 0x840d480230f55 0x1a642a2862f0dda 0x190407281448043 0x1aac11c87230de2)) (q (w 0xc31886990042 0x1abc31b861103aa 0x118c2a2862f0dda 0xcfa010c1650d46) (w 0x8e2b3805d0846 0x132c2a1825702f5 0x15e42cb86170f6e 0x48c38686a308c6)))) (q (q (q (w 0x1334041402b8256 0xbc12f80190542 0xc6c215866f0a9e 0x11ca00cc2090ace) (w 0x150c3d0802506f6 0x1edc00f83170322 0x16342cb802b0b56 0x118c08f81230032)) (q (w 0x128c2cd870d0d46 0x5ec013401f8a32 0x962bc85970c2e 0x5bc15985bb0cf9) (w 0x6c337854f02ea 0x36418d842b0032 0x1f0425f8381004a 0x1c3400f85eb08ee))) (q (q (w 0x7542e786310e22 0x1bb431b86110466 0x1a8c23185450c5e 0x1a4400985190946) (w 0x6d432040138046 0x4c35582390e46 0x18440ea80030042 0x18bc37686af0c6e)) (q (w 0x59435184630a8a 0x84403085428027 0x118c0a3870704da 0x173c31b86110c62) (w 0x44200cc5450c5e 0x8842f584770182 0x85409187d5054a 0xb6400c401b88c6))))) (q (q (q (q (w 0x18dc308823303aa 0x118c2a2862f0dda 0x4040078690803f 0x84410b866f04da) (w 0x1edc2e08543002e 0x1c441808597005a 0x118c11981d50b32 0x72007c6890946)) (q (w 0x3c0d480c90142 0x146400d801f0d32 0x184431887110e1a 0x151431786ed0c6e) (w 0x23a007c6890946 0x190407282a9031e 0x1aac11c86f10e3a 0xc0098689001e))) (q (q (w 0x184437681d50466 0x5942a286370c5e 0x1a8c23186af0016 0x45c34840038002) (w 0x2e1fb83f50cae 0x58c14680eb0299 0x18bc00885410442 0x130c2a286a7037a)) (q (w 0x1c34388860f0b8a 0x1a9c17086a308c6 0x19ec39586610012 0x117a007c0030002) (w 0x41c0c9843d0152 0xfe400586570d32 0x158400780430d22 0x443d8400b8006)))) (q (q (q (w 0x32004c00908c6 0x6f4004800d8796 0x8141a040098ac2 0xbc40a18539053a) (w 0x195c1e38499002a 0x1a641fa83f70d22 0x1a8c00480d30ac2 0x2c00185610002)) (q (w 0x19bc0b380068013 0x1e10982110cfa 0x1c0de800d0371 0xc00086a30aca) (w 0xadc228855e800f 0x8ec134806d07b2 0x59c16888150052 0x4dc09f83130cde))) (q (q (w 0x7942f286e710be 0x118c330867b02e6 0x1d3a005c6ab0d12 0x62006c2d104ce) (w 0x22406c832f0206 0x1e2415b876b08fe 0xb44006829d05ba 0xd8c33e82110cde)) (q (w 0xf2c17185430022 0x188c23181bd0d32 0x18e42c086370c22 0x1c4434486ab00d2) (w 0x5942a286310e1a 0x42c04e82e2801b 0x33c03a867d012a 0x3cc04b866f016a)))))) (q (q (q (q (w 0x75c16584e10542 0x16c19281310e42 0x3421e86f707d6 0x6f434486ab0016) (w 0x18442bf859908c6 0x1c3431785cf0c6e 0x2400385450c62 0x600080030d46)) (q (w 0x19b40ae816b0061 0x118406b85c88007 0x41c16183c101c2 0x433681930332) (w 0xc40e085670412 0x2003c00102ba 0x57400040098cda 0x195c12a80008017))) (q (q (w 0x3e14e833a801b 0x8fc06e80cb0069 0x5ac00440118352 0xf741ed857c8013) (w 0x183439140138d46 0x4c31587a107be 0x1c35582390d5e 0x5635184630426)) (q (w 0xc7c12d8203001d 0x433680150aca 0x2434c8265020e 0xcb408d40098cfa) (w 0x217c2638011000a 0x1c342a1821d08ea 0xd1c231866d000e 0x2241ef854a800b)))) (q (q (w 0x1a8c002860d0c8a 0x8e4357801304ca 0x1a64004866d0252 0x1c35580010006) (w 0x400186990f56 0x562001c00d0016 0x1ab400181150586 0x411e866d024e)) (q (w 0xc400040038006 0x6 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h50 h52 h58 h59 h61 h62 h64 h106 h112 h114 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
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
  have u2 := (R (R Z3935 u62 62) u126 126)
  have u66 := (R (R Z3936 u62 62) u126 126)
  have u3 := (R (R Z3975 u62 62) u126 126)
  have u67 := (R (R Z3976 u62 62) u126 126)
  have u8 := (R (R Z4011 u62 62) u126 126)
  have u72 := (R (R Z4012 u62 62) u126 126)
  have u26 := (R (R (R Z4061 u62 62) u90 90) u126 126)
  have u60 := (R (R (R Z4165 u62 62) u124 124) u126 126)
  have good : Claims4 f s2302602 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1198,(R Z2300 u61 61),Z3775⟩,⟨Z554,(R (R Z1477 u89 89) u125 125),(R (R Z2618 u52 52) u59 59),Z4092⟩,⟨Z777,Z1637,Z2839,Z777⟩,⟨Z1002,(R u6 Z1924 6),Z3339,Z1002⟩⟩,⟨⟨(R u6 Z263 6),(R (R u26 Z1291 26) u58 58),(R u112 (R u106 Z2366 106) 112),Z3828⟩,⟨(R Z601 u5 5),Z1534,(R (R Z2699 u114 114) u124 124),Z4154⟩,⟨(R u26 Z847 26),(R u106 Z1730 106),(R (R Z2885 u52 52) u64 64),(R u26 Z847 26)⟩,⟨(R Z1053 u69 69),(R u7 Z1978 7),Z3415,(R Z1053 u69 69)⟩⟩,⟨⟨(R u1 Z383 1),(R u26 Z1377 26),(R u112 Z2416 112),Z3880⟩,⟨(R u6 Z650 6),Z1564,(R u50 Z2754 50),(R u6 Z650 6)⟩,⟨Z911,(R Z1794 u67 67),(R u57 Z2928 57),Z911⟩,⟨(R u70 Z1100 70),(R u112 Z2045 112),Z3524,(R u70 Z1100 70)⟩⟩,⟨⟨Z490,Z1407,(R u112 (R Z2487 u108 108) 112),(R (R Z4046 u62 62) u126 126)⟩,⟨(R u7 Z703 7),Z1587,Z2812,(R u7 Z703 7)⟩,⟨(R Z947 u67 67),Z1852,(R u112 Z3298 112),(R Z947 u67 67)⟩,⟨(R u71 Z1150 71),Z2181,Z3615,(R u71 Z1150 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1207,(R (R Z2323 u105 105) u125 125),Z3783⟩,⟨Z564,(R u26 Z1482 26),(R (R Z2641 u113 113) u123 123),(R (R Z4100 u62 62) u126 126)⟩,⟨(R Z786 u72 72),(R u1 Z1647 1),Z2844,(R Z786 u72 72)⟩,⟨(R Z1025 u5 5),(R u70 Z1940 70),Z3373,(R Z1025 u5 5)⟩⟩,⟨⟨(R u70 Z279 70),(R Z1344 u59 59),Z2396,Z3835⟩,⟨Z616,Z1541,(R Z2721 u61 61),Z4161⟩,⟨(R u50 (R u26 Z860 26) 50),Z1752,Z2896,(R u50 (R u26 Z860 26) 50)⟩,⟨(R u6 Z1063 6),(R u71 Z1994 71),Z3445,(R u6 Z1063 6)⟩⟩,⟨⟨(R u65 Z405 65),(R u60 Z1384 60),Z2422,Z4015⟩,⟨(R u70 Z664 70),Z1569,(R u50 Z2766 50),(R u70 Z664 70)⟩,⟨(R Z921 u3 3),(R u44 Z1810 44),Z3231,(R Z921 u3 3)⟩,⟨(R u7 Z1116 7),(R Z2060 u72 72),Z3564,(R u7 Z1116 7)⟩⟩,⟨⟨Z503,(R (R Z1427 u90 90) u124 124),(R u57 (R u50 Z2497 50) 57),Z4071⟩,⟨(R u71 Z717 71),(R Z1610 u64 64),Z2818,(R u71 Z717 71)⟩,⟨(R Z975 u52 52),Z1880,(R (R Z3312 u124 124) u126 126),(R Z975 u52 52)⟩,⟨(R u71 Z1156 71),Z2214,Z3641,(R u71 Z1156 71)⟩⟩⟩,⟨⟨⟨Z161,(R u57 (R u26 Z1220 26) 57),(R (R Z2328 u105 105) u125 125),Z3789⟩,⟨(R Z576 u108 108),(R u26 Z1493 26),(R (R Z2646 u113 113) u123 123),(R (R Z4111 u62 62) u126 126)⟩,⟨(R u1 Z804 1),(R (R Z1687 u105 105) u113 113),Z2849,(R u1 Z804 1)⟩,⟨Z1035,(R u70 Z1947 70),Z3380,Z1035⟩⟩,⟨⟨(R u71 Z312 71),Z1365,(R Z2404 u48 48),Z3859⟩,⟨Z625,Z1549,Z2729,Z625⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),Z1775,Z2906,(R (R (R Z895 u66 66) u90 90) u114 114)⟩,⟨(R u6 Z1073 6),(R u71 Z2002 71),Z3477,(R u6 Z1073 6)⟩⟩,⟨⟨(R u26 Z433 26),(R u26 Z1389 26),(R u112 Z2464 112),Z4022⟩,⟨(R u70 Z673 70),Z1573,(R (R Z2800 u114 114) u126 126),(R u70 Z673 70)⟩,⟨Z929,Z1838,Z3245,Z929⟩,⟨(R u7 Z1124 7),(R u57 Z2081 57),Z3574,(R u7 Z1124 7)⟩⟩,⟨⟨Z510,(R Z1450 u61 61),(R u50 Z2548 50),Z4076⟩,⟨(R u71 Z727 71),Z1625,Z2824,(R u71 Z727 71)⟩,⟨Z984,Z1895,Z3320,Z984⟩,⟨Z1174,(R (R Z2221 u108 108) u123 123),Z3716,Z1174⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u57 Z1229 57),(R u112 Z2357 112),Z3823⟩,⟨Z580,(R (R Z1529 u90 90) u126 126),Z2692,(R (R Z4130 u62 62) u126 126)⟩,⟨(R u65 Z824 65),(R (R Z1715 u2 2) u42 42),Z2859,(R u65 Z824 65)⟩,⟨Z1043,(R u7 Z1973 7),Z3386,Z1043⟩⟩,⟨⟨(R u1 Z373 1),(R Z1373 u123 123),(R u112 Z2412 112),Z3864⟩,⟨(R u6 Z641 6),Z1555,(R (R Z2748 u113 113) u125 125),(R u6 Z641 6)⟩,⟨Z900,Z1783,Z2910,Z900⟩,⟨(R u70 Z1091 70),(R (R Z2033 u8 8) u48 48),Z3512,(R u70 Z1091 70)⟩⟩,⟨⟨(R (R Z468 u66 66) u90 90),(R u60 Z1393 60),(R u112 (R Z2483 u108 108) 112),Z4033⟩,⟨Z686,Z1579,Z2806,Z686⟩,⟨Z937,(R Z1847 u108 108),(R (R Z3259 u123 123) u125 125),Z937⟩,⟨(R u7 Z1130 7),(R (R u106 (R Z2165 u105 105) 106) u108 108),Z3602,(R u7 Z1130 7)⟩⟩,⟨⟨(R Z522 u67 67),Z1457,(R (R (R u50 Z2567 50) u52 52) u58 58),Z4085⟩,⟨(R (R Z761 u8 8) u48 48),Z1633,Z2835,(R (R Z761 u8 8) u48 48)⟩,⟨Z998,(R u6 Z1914 6),Z3328,Z998⟩,⟨Z1190,(R u60 (R u44 Z2243 44) 60),Z3745,Z1190⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1200,(R Z2301 u61 61),Z3776⟩,⟨Z555,(R (R Z1479 u89 89) u125 125),Z2626,Z4096⟩,⟨(R u112 Z778 112),Z1638,Z2840,(R u112 Z778 112)⟩,⟨Z1003,(R u6 Z1925 6),Z3341,Z1003⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u26 Z1292 26) u58 58),(R u112 (R u106 Z2368 106) 112),Z3829⟩,⟨(R Z602 u5 5),Z1535,Z2700,(R (R Z4156 u62 62) u126 126)⟩,⟨(R u50 (R u26 Z854 26) 50),(R (R Z1742 u66 66) u114 114),Z2890,(R u50 (R u26 Z854 26) 50)⟩,⟨(R Z1056 u69 69),(R u71 Z1988 71),Z3425,(R Z1056 u69 69)⟩⟩,⟨⟨(R u1 Z385 1),(R u26 Z1378 26),(R u112 Z2418 112),Z3881⟩,⟨(R u6 Z651 6),Z1565,(R u50 Z2759 50),(R u6 Z651 6)⟩,⟨Z913,(R Z1795 u67 67),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z913⟩,⟨(R u70 Z1102 70),(R u112 Z2048 112),Z3545,(R u70 Z1102 70)⟩⟩,⟨⟨Z493,Z1409,(R u57 (R u50 Z2490 50) 57),Z4064⟩,⟨(R u7 Z704 7),Z1589,Z2814,(R u7 Z704 7)⟩,⟨(R Z950 u67 67),Z1860,Z3299,(R Z950 u67 67)⟩,⟨(R u71 Z1152 71),Z2183,Z3616,(R u71 Z1152 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1210 u72 72),(R (R Z2325 u105 105) u125 125),Z3784⟩,⟨Z565,(R u26 Z1486 26),(R (R Z2642 u113 113) u123 123),Z4101⟩,⟨Z792,(R u65 Z1670 65),Z2845,Z792⟩,⟨(R Z1027 u5 5),(R u70 Z1941 70),Z3375,(R Z1027 u5 5)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z1345 u59 59),Z2398,Z3837⟩,⟨Z618,Z1543,(R Z2722 u61 61),(R (R Z4163 u62 62) u126 126)⟩,⟨(R u50 (R u26 Z863 26) 50),Z1754,Z2897,(R u50 (R u26 Z863 26) 50)⟩,⟨(R u6 Z1065 6),(R u71 Z1997 71),Z3446,(R u6 Z1065 6)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u60 Z1385 60),Z2424,Z4017⟩,⟨(R u70 Z667 70),Z1570,(R Z2777 u62 62),(R u70 Z667 70)⟩,⟨(R Z924 u3 3),Z1812,(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z924 u3 3)⟩,⟨(R u7 Z1118 7),(R u57 Z2076 57),Z3566,(R u7 Z1118 7)⟩⟩,⟨⟨Z504,Z1428,(R u57 Z2499 57),Z4072⟩,⟨(R u71 Z721 71),(R Z1612 u64 64),Z2820,(R u71 Z721 71)⟩,⟨(R Z976 u52 52),Z1886,Z3317,(R Z976 u52 52)⟩,⟨Z1158,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3661,Z1158⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u57 (R u26 Z1223 26) 57),Z2329,Z3803⟩,⟨(R Z577 u108 108),(R Z1505 u62 62),Z2679,Z4112⟩,⟨(R u1 Z806 1),Z1693,Z2850,(R u1 Z806 1)⟩,⟨Z1037,(R u70 Z1949 70),Z3382,Z1037⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1370 u89 89) u123 123),(R u112 Z2409 112),Z3860⟩,⟨(R Z627 u69 69),Z1550,Z2736,(R Z627 u69 69)⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),Z1777,Z2907,(R (R (R Z896 u66 66) u90 90) u114 114)⟩,⟨(R u6 Z1077 6),(R u71 Z2003 71),Z3500,(R u6 Z1077 6)⟩⟩,⟨⟨(R (R Z443 u2 2) u42 42),(R u60 (R u26 Z1390 26) 60),(R u112 Z2470 112),Z4027⟩,⟨(R u70 Z676 70),Z1575,(R (R Z2801 u114 114) u126 126),(R u70 Z676 70)⟩,⟨Z931,Z1841,Z3246,Z931⟩,⟨(R u7 Z1126 7),(R u57 Z2083 57),Z3591,(R u7 Z1126 7)⟩⟩,⟨⟨Z513,(R Z1451 u61 61),(R (R (R u50 Z2562 50) u52 52) u58 58),Z4078⟩,⟨(R u71 Z729 71),Z1626,Z2829,(R u71 Z729 71)⟩,⟨Z987,(R Z1900 u69 69),Z3321,Z987⟩,⟨Z1181,(R (R Z2222 u105 105) u123 123),Z3733,Z1181⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u57 Z1235 57),(R u112 Z2359 112),Z3824⟩,⟨Z590,(R (R Z1530 u90 90) u126 126),(R (R Z2694 u114 114) u124 124),Z4131⟩,⟨(R u65 Z830 65),Z1720,(R (R Z2880 u52 52) u64 64),(R u65 Z830 65)⟩,⟨Z1045,(R u7 Z1974 7),Z3388,Z1045⟩⟩,⟨⟨(R u1 Z376 1),(R (R Z1374 u89 89) u123 123),(R u112 Z2413 112),Z3866⟩,⟨(R u6 Z644 6),Z1561,(R (R Z2751 u113 113) u125 125),(R u6 Z644 6)⟩,⟨Z902,Z1784,Z2911,Z902⟩,⟨(R u70 Z1093 70),Z2038,Z3515,(R u70 Z1093 70)⟩⟩,⟨⟨Z474,(R u60 Z1394 60),(R u112 (R Z2484 u108 108) 112),Z4034⟩,⟨(R u7 Z694 7),Z1581,Z2807,(R u7 Z694 7)⟩,⟨Z939,(R Z1849 u108 108),(R (R Z3260 u123 123) u125 125),Z939⟩,⟨(R u71 Z1139 71),(R u44 Z2171 44),Z3603,(R u71 Z1139 71)⟩⟩,⟨⟨(R Z526 u67 67),Z1462,Z2594,Z4086⟩,⟨Z771,Z1634,Z2836,Z771⟩,⟨Z999,(R u6 Z1915 6),Z3331,Z999⟩,⟨Z1193,Z2276,Z3749,Z1193⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1202,(R Z2302 u61 61),Z3778⟩,⟨Z556,(R (R Z1480 u89 89) u125 125),Z2627,Z4097⟩,⟨(R u112 Z781 112),Z1639,Z2841,(R u112 Z781 112)⟩,⟨Z1004,(R u70 Z1935 70),Z3353,Z1004⟩⟩,⟨⟨(R u70 Z277 70),(R (R u26 Z1293 26) u58 58),Z2382,Z3830⟩,⟨Z610,Z1538,Z2703,Z4158⟩,⟨(R u26 Z856 26),Z1746,Z2891,(R u26 Z856 26)⟩,⟨Z1057,(R u71 Z1991 71),Z3441,Z1057⟩⟩,⟨⟨(R u65 Z396 65),(R u60 (R u26 Z1379 26) 60),Z2419,Z3882⟩,⟨(R u6 Z653 6),Z1566,(R u50 Z2760 50),(R u6 Z653 6)⟩,⟨Z916,(R Z1798 u67 67),(R (R u60 (R (R (R Z3074 u52 52) u58 58) u59 59) 60) u64 64),Z916⟩,⟨(R u70 Z1103 70),(R u112 Z2051 112),Z3546,(R u70 Z1103 70)⟩⟩,⟨⟨(R Z496 u3 3),Z1418,(R u57 (R u50 Z2493 50) 57),Z4065⟩,⟨(R u7 Z706 7),Z1601,Z2815,(R u7 Z706 7)⟩,⟨Z951,Z1866,(R u112 Z3300 112),Z951⟩,⟨(R u71 Z1153 71),Z2185,Z3619,(R u71 Z1153 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z1213 u72 72),(R Z2326 u125 125),Z3786⟩,⟨Z567,(R u26 Z1487 26),(R (R Z2644 u113 113) u123 123),Z4103⟩,⟨(R u1 Z795 1),(R u65 Z1673 65),Z2846,(R u1 Z795 1)⟩,⟨Z1032,(R u70 Z1944 70),Z3376,Z1032⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z1346 u59 59),Z2399,Z3854⟩,⟨Z619,Z1544,(R Z2725 u61 61),Z4164⟩,⟨Z872,Z1760,Z2902,Z872⟩,⟨(R u6 Z1069 6),(R u71 Z1999 71),Z3470,(R u6 Z1069 6)⟩⟩,⟨⟨Z421,(R u26 Z1386 26),Z2425,Z4019⟩,⟨(R u70 Z668 70),Z1571,Z2782,(R u70 Z668 70)⟩,⟨Z926,Z1828,(R (R (R Z3233 u59 59) u61 61) u64 64),Z926⟩,⟨(R u7 Z1120 7),(R u57 Z2078 57),Z3570,(R u7 Z1120 7)⟩⟩,⟨⟨Z506,Z1430,(R u57 Z2503 57),Z4073⟩,⟨(R u71 Z723 71),(R Z1613 u64 64),Z2821,(R u71 Z723 71)⟩,⟨(R Z977 u52 52),Z1889,Z3318,(R Z977 u52 52)⟩,⟨Z1163,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3663,Z1163⟩⟩⟩,⟨⟨⟨Z187,(R u57 (R u26 Z1225 26) 57),(R (R (R Z2355 u42 42) u48 48) u62 62),Z3805⟩,⟨(R Z578 u108 108),Z1509,Z2680,Z4127⟩,⟨Z814,(R u50 Z1696 50),Z2855,Z814⟩,⟨Z1039,(R u70 Z1950 70),Z3384,Z1039⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z1371 u89 89) u123 123),(R u112 Z2410 112),Z3861⟩,⟨(R Z628 u69 69),Z1552,Z2742,(R Z628 u69 69)⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),Z1778,Z2908,(R (R (R Z897 u66 66) u90 90) u114 114)⟩,⟨(R u70 Z1086 70),(R u71 Z2004 71),Z3501,(R u70 Z1086 70)⟩⟩,⟨⟨(R u106 Z451 106),(R u60 (R u26 Z1391 26) 60),(R u112 Z2471 112),Z4028⟩,⟨(R u70 Z677 70),Z1576,(R (R Z2804 u114 114) u126 126),(R u70 Z677 70)⟩,⟨Z933,Z1844,Z3247,Z933⟩,⟨(R u7 Z1127 7),(R u122 (R u106 Z2160 106) 122),Z3593,(R u7 Z1127 7)⟩⟩,⟨⟨Z516,(R Z1452 u61 61),(R (R (R u50 Z2563 50) u52 52) u58 58),Z4080⟩,⟨(R u71 Z730 71),Z1628,Z2833,(R u71 Z730 71)⟩,⟨Z992,(R Z1901 u69 69),Z3325,Z992⟩,⟨(R Z1186 u8 8),(R u60 (R u44 Z2231 44) 60),Z3735,(R Z1186 u8 8)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u26 Z1271 26),(R u106 Z2360 106),Z3825⟩,⟨Z596,(R (R Z1532 u90 90) u126 126),(R (R Z2695 u114 114) u124 124),(R (R Z4138 u62 62) u126 126)⟩,⟨(R (R Z840 u89 89) u113 113),(R u106 Z1721 106),(R (R Z2881 u52 52) u64 64),(R (R Z840 u89 89) u113 113)⟩,⟨Z1048,(R u7 Z1976 7),Z3390,Z1048⟩⟩,⟨⟨(R u1 Z377 1),Z1375,(R u112 Z2414 112),Z3868⟩,⟨(R u6 Z647 6),Z1562,(R (R Z2752 u113 113) u125 125),(R u6 Z647 6)⟩,⟨Z905,Z1786,(R u57 Z2926 57),Z905⟩,⟨(R u70 Z1095 70),(R u112 Z2042 112),Z3519,(R u70 Z1095 70)⟩⟩,⟨⟨Z477,(R u60 Z1395 60),(R u112 Z2485 112),Z4035⟩,⟨(R u7 Z695 7),Z1584,Z2808,(R u7 Z695 7)⟩,⟨Z942,(R Z1850 u108 108),(R Z3262 u123 123),Z942⟩,⟨(R u71 Z1144 71),(R u44 Z2172 44),Z3610,(R u71 Z1144 71)⟩⟩,⟨⟨Z527,Z1468,(R (R Z2615 u52 52) u59 59),(R (R Z4088 u62 62) u126 126)⟩,⟨(R u112 Z772 112),Z1635,Z2837,(R u112 Z772 112)⟩,⟨Z1000,(R u6 Z1921 6),Z3333,Z1000⟩,⟨Z1194,(R Z2297 u61 61),Z3756,Z1194⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1204,Z2317,Z3780⟩,⟨Z558,Z1481,Z2639,Z4098⟩,⟨(R u112 Z784 112),(R u1 Z1644 1),Z2843,(R u112 Z784 112)⟩,⟨Z1022,(R u70 Z1938 70),Z3372,Z1022⟩⟩,⟨⟨(R u70 Z278 70),(R (R u26 Z1295 26) u58 58),Z2394,Z3833⟩,⟨Z613,Z1540,Z2713,(R (R Z4160 u62 62) u126 126)⟩,⟨(R u50 Z858 50),Z1749,Z2895,(R u50 Z858 50)⟩,⟨(R u6 Z1060 6),(R u71 Z1993 71),Z3443,(R u6 Z1060 6)⟩⟩,⟨⟨(R u65 Z399 65),(R u60 Z1382 60),Z2420,Z3883⟩,⟨(R u70 Z661 70),Z1567,(R u50 Z2765 50),(R u70 Z661 70)⟩,⟨(R Z919 u3 3),Z1799,Z3211,(R Z919 u3 3)⟩,⟨Z1105,(R u112 Z2054 112),Z3550,Z1105⟩⟩,⟨⟨Z501,(R (R Z1423 u90 90) u124 124),(R u57 (R u50 Z2496 50) 57),Z4067⟩,⟨(R u71 Z714 71),(R Z1609 u64 64),Z2817,(R u71 Z714 71)⟩,⟨(R Z973 u52 52),(R Z1874 u5 5),(R u112 Z3310 112),(R Z973 u52 52)⟩,⟨(R u71 Z1155 71),(R Z2196 u59 59),Z3632,(R u71 Z1155 71)⟩⟩⟩,⟨⟨⟨Z141,(R Z1214 u72 72),(R (R Z2327 u105 105) u125 125),Z3787⟩,⟨(R Z575 u108 108),(R u26 Z1492 26),(R Z2645 u123 123),Z4108⟩,⟨(R u1 Z798 1),(R u65 Z1679 65),Z2847,(R u1 Z798 1)⟩,⟨Z1034,(R u70 Z1946 70),Z3378,Z1034⟩⟩,⟨⟨(R u71 Z311 71),Z1353,Z2401,Z3858⟩,⟨Z622,Z1547,(R Z2726 u61 61),(R (R Z4167 u62 62) u126 126)⟩,⟨(R (R Z892 u66 66) u90 90),Z1763,Z2903,(R (R Z892 u66 66) u90 90)⟩,⟨(R u6 Z1071 6),(R u71 Z2000 71),Z3472,(R u6 Z1071 6)⟩⟩,⟨⟨(R u26 Z424 26),(R u60 (R u26 Z1388 26) 60),Z2427,Z4020⟩,⟨(R u70 Z670 70),Z1572,Z2783,(R u70 Z670 70)⟩,⟨Z928,Z1837,(R (R (R Z3234 u59 59) u61 61) u64 64),Z928⟩,⟨(R u7 Z1122 7),(R u57 Z2080 57),Z3572,(R u7 Z1122 7)⟩⟩,⟨⟨Z507,Z1431,(R u57 Z2505 57),(R (R Z4075 u62 62) u126 126)⟩,⟨(R u71 Z726 71),Z1623,Z2823,(R u71 Z726 71)⟩,⟨Z981,Z1892,Z3319,Z981⟩,⟨Z1172,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3696,Z1172⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u57 (R u26 Z1226 26) 57),(R u112 (R u106 Z2356 106) 112),Z3817⟩,⟨(R Z579 u108 108),Z1510,Z2683,Z4128⟩,⟨(R u65 Z821 65),(R u50 Z1705 50),Z2857,(R u65 Z821 65)⟩,⟨Z1041,(R u70 Z1951 70),Z3385,Z1041⟩⟩,⟨⟨(R u1 Z370 1),(R (R Z1372 u89 89) u123 123),(R u112 Z2411 112),Z3862⟩,⟨(R u6 Z638 6),Z1553,(R (R Z2747 u113 113) u125 125),(R u6 Z638 6)⟩,⟨Z898,Z1780,Z2909,Z898⟩,⟨(R u70 Z1089 70),Z2011,Z3505,(R u70 Z1089 70)⟩⟩,⟨⟨(R u106 Z460 106),Z1392,(R u112 (R Z2482 u108 108) 112),(R (R Z4030 u62 62) u126 126)⟩,⟨(R u70 Z679 70),Z1578,(R (R Z2805 u114 114) u126 126),(R u70 Z679 70)⟩,⟨Z935,(R Z1846 u108 108),(R (R Z3258 u123 123) u125 125),Z935⟩,⟨(R u7 Z1129 7),(R u122 (R u106 Z2163 106) 122),Z3598,(R u7 Z1129 7)⟩⟩,⟨⟨Z519,(R Z1454 u61 61),(R (R (R u50 Z2565 50) u52 52) u58 58),Z4084⟩,⟨(R u71 Z732 71),Z1632,Z2834,(R u71 Z732 71)⟩,⟨Z995,(R u6 Z1912 6),Z3327,Z995⟩,⟨(R Z1187 u8 8),(R u60 (R u44 Z2233 44) 60),Z3737,(R Z1187 u8 8)⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u26 Z1286 26),(R u106 Z2362 106),Z3826⟩,⟨Z599,(R (R Z1533 u90 90) u126 126),(R (R Z2697 u114 114) u124 124),Z4153⟩,⟨Z845,(R u106 Z1724 106),(R (R Z2884 u52 52) u64 64),Z845⟩,⟨(R Z1051 u69 69),(R u7 Z1977 7),Z3413,(R Z1051 u69 69)⟩⟩,⟨⟨(R u1 Z379 1),(R u26 Z1376 26),(R u112 Z2415 112),Z3875⟩,⟨(R u6 Z648 6),Z1563,Z2753,(R u6 Z648 6)⟩,⟨Z907,Z1789,(R u57 Z2927 57),Z907⟩,⟨(R u70 Z1097 70),Z2043,Z3521,(R u70 Z1097 70)⟩⟩,⟨⟨Z484,Z1406,(R u112 (R Z2486 u108 108) 112),Z4042⟩,⟨(R u7 Z701 7),Z1586,Z2811,(R u7 Z701 7)⟩,⟨(R Z945 u67 67),(R Z1851 u108 108),(R (R Z3263 u123 123) u125 125),(R Z945 u67 67)⟩,⟨(R u71 Z1148 71),(R u44 Z2175 44),Z3613,(R u71 Z1148 71)⟩⟩,⟨⟨Z538,(R (R Z1476 u89 89) u125 125),(R (R Z2616 u52 52) u59 59),Z4090⟩,⟨(R u112 Z775 112),Z1636,Z2838,(R u112 Z775 112)⟩,⟨Z1001,(R u6 Z1923 6),Z3335,Z1001⟩,⟨Z1196,(R Z2299 u61 61),Z3757,Z1196⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
