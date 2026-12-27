import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s2457315 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3318163) (lf 286725) (lf 286725)) (lf 101716168335525) (lf 118211393151171) (lf 1892455)) (node (node (lf 1433745) (lf 13422362629) (lf 1433745) (lf 1433745)) (lf 11879702699) (lf 7449747535) (lf 17114718439)) (node (node (lf 963870386419851398) (lf 14630469649) (lf 963870386419851398) (lf 963870386419851398)) (lf 3825639465) (lf 119311441649815) (lf 140754602934462)) (node (node (lf 14966579351) (lf 136351925076026) (lf 14966579351) (lf 14966579351)) (lf 8523341871) (lf 105181121517887267174711324) (lf 3309867))) (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (lf 58827831894059) (lf 119311039013001) (lf 991305)) (node (node (lf 1450129) (lf 17046683653) (lf 1450129) (lf 1450129)) (lf 11879702701) (lf 16040845519) (lf 17248919729)) (node (node (lf 102815008792731) (lf 13422362648) (lf 102815008792731) (lf 102815008792731)) (lf 1531963) (lf 5973385289) (lf 3416479)) (node (node (lf 6644097059) (lf 138552693194836) (lf 6644097059) (lf 6644097059)) (lf 140200551833759) (lf 8523604055) (lf 3522871))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (lf 1053944579064422562) (lf 129206375243971) (lf 131407411765419)) (node (node (lf 1220629) (lf 14227767303) (lf 1220629) (lf 1220629)) (lf 29140480991253) (lf 5839151123) (lf 1745077)) (node (node (lf 4093911069) (lf 126455112319016) (lf 4093911069) (lf 4093911069)) (lf 4094124085) (lf 51133398212635) (lf 3211535)) (node (node (lf 95119098552483) (lf 139653412798566) (lf 95119098552483) (lf 95119098552483)) (lf 4765294659) (lf 140202699579599) (lf 3178821))) (node (node (node (lf 1679505) (lf 1105925) (lf 1679505) (lf 1679505)) (lf 12685025453) (lf 7315497029) (lf 15906726061)) (node (node (lf 1237015) (lf 196625) (lf 1237015) (lf 1237015)) (lf 105015777091735) (lf 121510599237781) (lf 17249050845)) (node (node (lf 2214846491) (lf 102266795671606) (lf 2214846491) (lf 2214846491)) (lf 103916399665325) (lf 6241869909) (lf 3490073)) (node (lf 100617059377319) (lf 117111747322053) (lf 876643) (lf 3342673)))) (node (node (node (node (lf 548899) (lf 3490145) (lf 548899) (lf 548899)) (lf 101716705222793) (lf 7896134315035445444742) (lf 131407143297191)) (node (node (lf 1695879) (lf 14362001413) (lf 1695879) (lf 1695879)) (lf 11745452199) (lf 6375989319) (lf 17114718383)) (node (node (lf 84628054252196339615170568) (lf 15704342545) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 66524279119913) (lf 118761685827734) (lf 17249067257)) (node (node (lf 2214846489) (lf 117661166649416) (lf 2214846489) (lf 2214846489)) (lf 69823216705591) (lf 139103053766861) (lf 3260721))) (node (node (node (lf 565253) (lf 3391859) (lf 565253) (lf 565253)) (lf 96218878664867) (lf 972888033719779464) (lf 1925227)) (node (node (lf 1812111379) (lf 196615) (lf 1812111379) (lf 1812111379)) (lf 3691421747) (lf 5436465225) (lf 1153052362329948336)) (node (node (lf 120409073885339) (lf 15435874328) (lf 120409073885339) (lf 120409073885339)) (lf 11584834534455804051482) (lf 66526426865689) (lf 3547567)) (node (node (lf 11208532131) (lf 128657222615126) (lf 11208532131) (lf 11208532131)) (lf 1144019321196232862) (lf 52232909938767) (lf 3522875))) (node (node (node (lf 79791760605864921497911300) (lf 3416479) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4094009387) (lf 129207314800843) (lf 129758144315562)) (node (node (lf 29139004497941) (lf 14630469639) (lf 29139004497941) (lf 29139004497941)) (lf 11363464594523139899412) (lf 1744981) (lf 17249018073)) (node (node (lf 6241624093) (lf 139649252048936) (lf 6241624093) (lf 6241624093)) (lf 33539064504349) (lf 12765570287955625000986) (lf 3326223)) (node (node (lf 810742502202318980) (lf 138555109113976) (lf 810742502202318980) (lf 810742502202318980)) (lf 6644392003) (lf 1144036915261587614) (lf 3227975))) (node (node (node (lf 1417373) (lf 1089553) (lf 1417373) (lf 1417373)) (lf 15906349229) (lf 14832738507) (lf 61030076833871)) (node (node (lf 47832446984211) (lf 12080021521) (lf 47832446984211) (lf 47832446984211)) (lf 101167352037526) (lf 14295802005) (lf 16980484285)) (node (node (lf 2080595991) (lf 119858981978166) (lf 2080595991) (lf 2080595991)) (lf 1135011022429913260) (lf 51133398294605) (lf 3244315)) (node (lf 127005338427555) (lf 47834058006599) (lf 6913024067) (lf 3424597)))) (node (node (node (node (lf 1597573) (lf 3408231) (lf 1597573) (lf 1597573)) (lf 828755251310133384) (lf 44535120453701) (lf 15503769766)) (node (node (lf 927837191354318982) (lf 15435874309) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452263) (lf 14027448523) (lf 140203773485263)) (node (node (lf 50029725442067) (lf 16912449553) (lf 50029725442067) (lf 50029725442067)) (lf 8120639513) (lf 5973401685) (lf 3187075)) (node (node (lf 270361) (lf 136352864600136) (lf 270361) (lf 270361)) (lf 69823216672799) (lf 1135028616763637916) (lf 3424565))) (node (node (node (lf 1613957) (lf 3539315) (lf 1613957) (lf 1613957)) (lf 129205167038635) (lf 58829979623499) (lf 59930565173291)) (node (node (lf 3422740499) (lf 12080021511) (lf 3422740499) (lf 3422740499)) (lf 3959873587) (lf 14027432137) (lf 811059)) (node (node (lf 120409073868947) (lf 17046683672) (lf 120409073868947) (lf 120409073868947)) (lf 105016045559979) (lf 66526426767385) (lf 3326217)) (node (node (lf 1351717) (lf 126458467762266) (lf 1351717) (lf 1351717)) (lf 4228325409) (lf 69825364451359) (lf 3350935))) (node (node (node (lf 368657) (lf 3539325) (lf 368657) (lf 368657)) (lf 7315267629) (lf 1679437) (lf 7315742797)) (node (node (lf 83417800140907063963435012) (lf 15704342535) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1499191) (lf 51132995510293) (lf 2072701)) (node (node (lf 14832345243) (lf 116560312827956) (lf 14832345243) (lf 14832345243)) (lf 4094074925) (lf 122610379350171) (lf 3277077)) (node (lf 56628003266595) (lf 111063963566275) (lf 6376005665) (lf 3244363))) (node (node (node (lf 253969) (lf 11274616837) (lf 253969) (lf 253969)) (lf 3288719399) (lf 15906513101) (lf 69826438291535)) (node (node (lf 84023517546408279781031942) (lf 12482723857) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3825655861) (lf 52232641470487) (lf 210015244632126)) (node (node (lf 6375596055) (lf 138550679928886) (lf 6375596055) (lf 6375596055)) (lf 1564735) (lf 68725718605853) (lf 3359011)) (node (lf 8486285992611741450374) (lf 98530627489893313900199942) (lf 893027) (lf 3408215)))) (node (node (node (node (lf 1335443) (lf 3359083) (lf 1335443) (lf 1335443)) (lf 25841543503907) (lf 114912455614661) (lf 843849)) (node (node (lf 401425) (lf 16643981317) (lf 401425) (lf 401425)) (lf 3288719405) (lf 14966972619) (lf 17248936173)) (node (node (lf 10404224882845128286226) (lf 11274616856) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614297257) (lf 5973401673) (lf 3260675)) (node (node (lf 2617548835) (lf 119860995244116) (lf 2617548835) (lf 2617548835)) (lf 140200551866551) (lf 6376087631) (lf 3359031))) (node (node (node (lf 319495) (lf 3424633) (lf 319495) (lf 319495)) (lf 129205167022243) (lf 12175328513094859710530) (lf 13355929156955920744490)) (node (node (lf 10134659219) (lf 12482723847) (lf 10134659219) (lf 10134659219)) (lf 3959840787) (lf 5704933443) (lf 2040021)) (node (node (lf 2214830107) (lf 109962437656616) (lf 2214830107) (lf 2214830107)) (lf 855787295844155546) (lf 136354006221012) (lf 3260685)) (node (node (lf 3557072931) (lf 139652607492186) (lf 3557072931) (lf 3557072931)) (lf 1441185969645944864) (lf 140202699612375) (lf 3473729))) (node (node (node (lf 630829) (lf 3441023) (lf 630829) (lf 630829)) (lf 11879686315) (lf 5436448837) (lf 8389501005)) (node (node (lf 117108525670547) (lf 16912449543) (lf 117108525670547) (lf 117108525670547)) (lf 11437233557518980268054) (lf 12544200348022960848916) (lf 208915598639164)) (node (node (lf 14832345237) (lf 128654940913716) (lf 14832345237) (lf 14832345237)) (lf 8389107741) (lf 122060556427418) (lf 3277079)) (node (lf 88859811120685952352403462) (lf 5704851525) (lf 1585318752055590944) (lf 3440975))) (node (node (node (lf 647199) (lf 12214255621) (lf 647199) (lf 647199)) (lf 7449468971) (lf 1695823) (lf 16040943847)) (node (node (lf 118209782210711) (lf 14227767313) (lf 118209782210711) (lf 118209782210711)) (lf 3825655833) (lf 12617969311018801217558) (lf 141304358756543)) (node (node (lf 10671579287) (lf 117660227125306) (lf 10671579287) (lf 10671579287)) (lf 8523341883) (lf 8389369933) (lf 3457321)) (node (lf 26940786663433) (lf 127007083520195) (lf 892997) (lf 3391835))))) (node (node (node (node (node (lf 286727) (lf 3375457) (lf 286727) (lf 286727)) (lf 101716705222823) (lf 127007486173379) (lf 7449927751)) (node (node (lf 1695889) (lf 13422862408) (lf 1695889) (lf 1695889)) (lf 11879702695) (lf 5302214727) (lf 16040911055)) (node (node (lf 18143619768341) (lf 14630920282) (lf 18143619768341) (lf 18143619768341)) (lf 3825639449) (lf 122609976533143) (lf 140203706269886)) (node (node (lf 14966841503) (lf 138550948364346) (lf 14966841503) (lf 14966841503)) (lf 8523341855) (lf 121510733455565) (lf 3178801))) (node (node (node (lf 73733) (lf 3309935) (lf 73733) (lf 73733)) (lf 58827831861283) (lf 972891882211819716) (lf 991273)) (node (node (lf 1712273) (lf 17046741118) (lf 1712273) (lf 1712273)) (lf 11879702697) (lf 8781650092566125297862) (lf 140753462198480)) (node (node (lf 120407194837147) (lf 14227767320) (lf 120407194837147) (lf 120407194837147)) (lf 34638710399027) (lf 8120901717) (lf 3449251)) (node (node (lf 3422904355) (lf 139652204838996) (lf 3422904355) (lf 3422904355)) (lf 860289795624386718) (lf 6376054815) (lf 3359035))) (node (node (node (lf 1630343) (lf 3219847) (lf 1630343) (lf 1630343)) (lf 1417261) (lf 129207314784459) (lf 130857723322570)) (node (node (lf 29138736029715) (lf 14228185172) (lf 29138736029715) (lf 29138736029715)) (lf 11363464596172608782372) (lf 6107586627) (lf 138555109834932)) (node (node (lf 6241394717) (lf 128654135607336) (lf 6241394717) (lf 6241394717)) (lf 4094124077) (lf 52232909905947) (lf 3244303)) (node (node (lf 99517145063587) (lf 136355146301546) (lf 99517145063587) (lf 99517145063587)) (lf 5033730115) (lf 140202699579551) (lf 3227973))) (node (node (node (lf 1286277) (lf 1089543) (lf 1286277) (lf 1286277)) (lf 15906250925) (lf 7315628109) (lf 1135037413930401964)) (node (node (lf 47830433718291) (lf 1187864) (lf 47830433718291) (lf 47830433718291)) (lf 105015642742935) (lf 14564368533) (lf 17249050813)) (node (node (lf 2214846487) (lf 109963377180726) (lf 2214846487) (lf 2214846487)) (lf 103916399665309) (lf 6241869901) (lf 3522841)) (node (lf 127005338443943) (lf 918844288368394372) (lf 811075) (lf 3227987)))) (node (node (node (node (lf 9518817198302440767492) (lf 3514795) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6789194545579406164104) (lf 8486430125394151096454) (lf 15973802182)) (node (node (lf 1433759) (lf 14362386518) (lf 1433759) (lf 1433759)) (lf 12819226795) (lf 7449731143) (lf 140203773485287)) (node (node (lf 84628054252200188107210760) (lf 15704662122) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 66524279119897) (lf 999917878962077846) (lf 17249050873)) (node (node (lf 270367) (lf 119860189937736) (lf 270367) (lf 270367)) (lf 69823216705583) (lf 139103053766813) (lf 3309873))) (node (node (node (lf 1122437) (lf 3424627) (lf 1122437) (lf 1122437)) (lf 129204361732267) (lf 972891882211819656) (lf 61030211084363)) (node (node (lf 3422724115) (lf 1105944) (lf 3422724115) (lf 3422724115)) (lf 3959857203) (lf 5436448841) (lf 140753461969072)) (node (node (lf 102815008776339) (lf 15704342552) (lf 102815008776339) (lf 102815008776339)) (lf 11584834534455803985946) (lf 8120901705) (lf 3383707)) (node (node (lf 11476967587) (lf 136353804124246) (lf 11476967587) (lf 11476967587)) (lf 1144019320927797406) (lf 69825364451415) (lf 3178813))) (node (node (node (lf 756683911430455428) (lf 3441021) (lf 756683911430455428) (lf 756683911430455428)) (lf 7315234859) (lf 129207314768067) (lf 130857655943338)) (node (node (lf 46731190542357) (lf 14630838362) (lf 46731190542357) (lf 46731190542357)) (lf 11363464596172608667668) (lf 48933972369429) (lf 17249018041)) (node (node (lf 85837127663781805736280084) (lf 100067638165556) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570860085) (lf 12765570287955624935450) (lf 3178773)) (node (node (lf 1368103) (lf 139654620758136) (lf 1368103) (lf 1368103)) (lf 97322144410151951708749891) (lf 6376104025) (lf 3342663))) (node (node (node (lf 1679517) (lf 1187973) (lf 1679517) (lf 1679517)) (lf 8707709976289488486564) (lf 15906480331) (lf 61030076833839)) (node (node (lf 47832447049751) (lf 12080783412) (lf 47832447049751) (lf 47832447049751)) (lf 855785096552431766) (lf 990910679573102740) (lf 2089087)) (node (node (lf 4228112411) (lf 126456051843126) (lf 4228112411) (lf 4228112411)) (lf 1135011022429913244) (lf 68725718605909) (lf 3277083)) (node (lf 127005875298467) (lf 56630687899719) (lf 6913024035) (lf 3490133)))) (node (node (node (node (lf 1204359) (lf 3424615) (lf 1204359) (lf 1204359)) (lf 828759099802173576) (lf 5436416071) (lf 130857387475110)) (node (node (lf 1187857) (lf 15436128358) (lf 1187857) (lf 1187857)) (lf 16040583343) (lf 14027448519) (lf 140203773485231)) (node (node (lf 50031738724379) (lf 16912621692) (lf 50031738724379) (lf 50031738724379)) (lf 66524279021593) (lf 48934106603593) (lf 3195139)) (node (node (lf 10805821584) (lf 138551887888456) (lf 10805821584) (lf 10805821584)) (lf 96114251522628260181950494) (lf 1135028616360984732) (lf 3473717))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (lf 102816082649251) (lf 58829979639883) (lf 61030076801067)) (node (node (lf 5570224147) (lf 12080701492) (lf 5570224147) (lf 5570224147)) (lf 3691405347) (lf 941365585509941392) (lf 679987)) (node (node (lf 837756402579759250) (lf 98967321215016) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015911211163) (lf 119311441764553) (lf 3178765)) (node (node (lf 29139809902627) (lf 128657491050586) (lf 29139809902627) (lf 29139809902627)) (lf 4094107681) (lf 69825364418639) (lf 3375425))) (node (node (node (lf 630801) (lf 3359103) (lf 630801) (lf 630801)) (lf 4094009381) (lf 5436448843) (lf 7315742765)) (node (node (lf 83418980732527781374738436) (lf 15704580202) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 34638307680295) (lf 12544200349672429731908) (lf 68726792364093)) (node (node (lf 10805813397) (lf 117659824472116) (lf 10805813397) (lf 10805813397)) (lf 4094074909) (lf 121510733373595) (lf 3293461)) (node (lf 56628540137507) (lf 1613893) (lf 6241853473) (lf 3260747))) (node (node (node (lf 385041) (lf 11275378728) (lf 385041) (lf 385041)) (lf 4228259887) (lf 14832738501) (lf 69826438291503)) (node (node (lf 100615985488019) (lf 12483436602) (lf 100615985488019) (lf 100615985488019)) (lf 31339772813337) (lf 47834326425623) (lf 210015244501054)) (node (node (lf 6375858207) (lf 139650191573046) (lf 6375858207) (lf 6375858207)) (lf 4228341815) (lf 6241820749) (lf 3227943)) (node (lf 8486322024707295297670) (lf 98531217785703672605851654) (lf 811045) (lf 3424599)))) (node (node (node (node (lf 1597587) (lf 3391851) (lf 1597587) (lf 1597587)) (lf 32438747504683) (lf 119311039013063) (lf 843817)) (node (node (lf 663569) (lf 16644087928) (lf 663569) (lf 663569)) (lf 3288719401) (lf 16040714443) (lf 17248936113)) (node (node (lf 10404368998033204142098) (lf 12080021528) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614280873) (lf 8120901719) (lf 3293443)) (node (node (lf 2885984291) (lf 126458065109076) (lf 2885984291) (lf 2885984291)) (lf 140200551866543) (lf 8523604059) (lf 3408183))) (node (node (node (lf 581639) (lf 3449251) (lf 581639) (lf 581639)) (lf 837765199746654370) (lf 120410416455883) (lf 13355938164155175485482)) (node (node (lf 10403094675) (lf 12483354682) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 5704933395) (lf 2039989)) (node (node (lf 1946378261) (lf 116559507521576) (lf 1946378261) (lf 1946378261)) (lf 103366643761306) (lf 136354006204616) (lf 3293453)) (node (node (lf 29140078370853) (lf 128658296356966) (lf 29140078370853) (lf 29140078370853)) (lf 1441185969377509408) (lf 122610245099679) (lf 3522881))) (node (node (node (lf 9887797121271134814212) (lf 3473791) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11611234469) (lf 6241787981) (lf 8389500973)) (node (node (lf 810733704834072708) (lf 16912539772) (lf 810733704834072708) (lf 810733704834072708)) (lf 11437260579666835849238) (lf 12544200349672429617172) (lf 1711436585126035516)) (node (node (lf 14832607389) (lf 136351522422836) (lf 14832607389) (lf 14832607389)) (lf 68723570810925) (lf 120960977551514) (lf 3375385)) (node (lf 96218610196643) (lf 5704884293) (lf 1585318751787155488) (lf 3178833))) (node (node (node (lf 647215) (lf 12214902838) (lf 647215) (lf 647215)) (lf 4228243495) (lf 5436465227) (lf 17114718443)) (node (node (lf 819742003734659206) (lf 14228267092) (lf 819742003734659206) (lf 819742003734659206)) (lf 8120639543) (lf 12617996333166656798742) (lf 140203773386943)) (node (node (lf 12819095707) (lf 119859250413626) (lf 12819095707) (lf 12819095707)) (lf 4228309039) (lf 8389369885) (lf 3162411)) (node (lf 3288670245) (lf 118211393167559) (lf 892965) (lf 3440987))))) (node (node (node (node (node (lf 548871) (lf 3408225) (lf 548871) (lf 548871)) (lf 97318121824393) (lf 127008023044291) (lf 56631493189671)) (node (node (lf 1302663) (lf 14227767301) (lf 1302663) (lf 1302663)) (lf 12819243183) (lf 6375989323) (lf 16040911023)) (node (node (lf 48930482233365) (lf 15435874321) (lf 48930482233365) (lf 48930482233365)) (lf 8120639541) (lf 122060287959238) (lf 141304359002361)) (node (node (lf 8191210140627843104918) (lf 139650460008506) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638576148527) (lf 139103053766869) (lf 3211569))) (node (node (node (lf 172037) (lf 3482023) (lf 172037) (lf 172037)) (lf 10994520702001000833058) (lf 7969930299079227113608) (lf 598057)) (node (node (lf 1204243) (lf 1187847) (lf 1204243) (lf 1204243)) (lf 11879686313) (lf 1712209) (lf 140753462198448)) (node (node (lf 102814874558611) (lf 14362001432) (lf 102814874558611) (lf 102814874558611)) (lf 33539064487963) (lf 5973385241) (lf 3482023)) (node (node (lf 6644129827) (lf 119861129461846) (lf 6644129827) (lf 6644129827)) (lf 1144019321196298414) (lf 8523604047) (lf 3391803))) (node (node (node (lf 40134926082057) (lf 3375485) (lf 40134926082057) (lf 40134926082057)) (lf 3288703019) (lf 120410416439491) (lf 130857723322538)) (node (node (lf 46730922074131) (lf 14362001415) (lf 46730922074131) (lf 46730922074131)) (lf 11363464596172608782356) (lf 6107586579) (lf 2039929)) (node (node (lf 4093878293) (lf 136350717116456) (lf 4093878293) (lf 4093878293)) (lf 8389107771) (lf 50033349713947) (lf 3260687)) (node (node (lf 99517413531813) (lf 138554169589866) (lf 99517413531813) (lf 99517413531813)) (lf 6644342851) (lf 1004422578034032798) (lf 3162439))) (node (node (node (lf 1417349) (lf 1106053) (lf 1417349) (lf 1417349)) (lf 12684992677) (lf 14027432139) (lf 1957999)) (node (node (lf 47830836387863) (lf 11274616849) (lf 47830836387863) (lf 47830836387863)) (lf 104465954168998) (lf 14832804037) (lf 141304224653533)) (node (node (lf 4228128799) (lf 116560447045686) (lf 4228128799) (lf 4228128799)) (lf 139100906021037) (lf 8389369947) (lf 3162395)) (node (lf 127005875314855) (lf 954875284410613892) (lf 811043) (lf 3375445)))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 1204357) (lf 1204357)) (lf 828759099802173604) (lf 8486466157489704943750) (lf 15973802150)) (node (node (lf 1695903) (lf 14630469637) (lf 1695903) (lf 1695903)) (lf 16040452267) (lf 7449862223) (lf 131407411994831)) (node (node (lf 84628054252200188107194376) (lf 16643981329) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 3825541145) (lf 122060220711062) (lf 141304291885304)) (node (node (lf 2214830105) (lf 126457259802696) (lf 2214830105) (lf 2214830105)) (lf 69823216705567) (lf 1135028616763703500) (lf 3375413))) (node (node (node (lf 1220741) (lf 3473779) (lf 1220741) (lf 1220741)) (lf 102815948431523) (lf 972891882211803272) (lf 61030211084331)) (node (node (lf 5570207763) (lf 11274616839) (lf 5570207763) (lf 5570207763)) (lf 3557187619) (lf 12396576851988690042896) (lf 140753327751344)) (node (node (lf 120407194820755) (lf 16643981336) (lf 120407194820755) (lf 120407194820755)) (lf 11584825526706189451290) (lf 5973286937) (lf 3178761)) (node (node (lf 11476983971) (lf 138552827412566) (lf 11476983971) (lf 11476983971)) (lf 4228358201) (lf 52232909938719) (lf 3277117))) (node (node (node (lf 900799099506311300) (lf 3473789) (lf 900799099506311300) (lf 900799099506311300)) (lf 3288703013) (lf 981897982156300482) (lf 1941613)) (node (node (lf 46732801155093) (lf 15435874311) (lf 46732801155093) (lf 46732801155093)) (lf 12685090997) (lf 51132995624981) (lf 16711884985)) (node (node (lf 10537361557) (lf 102266661453876) (lf 10537361557) (lf 10537361557)) (lf 68723570860077) (lf 12765561280206010400794) (lf 3195157)) (node (node (lf 56628540153895) (lf 139654889193596) (lf 56628540153895) (lf 56628540153895)) (lf 13624713411) (lf 6376103969) (lf 3162443))) (node (node (node (lf 1679533) (lf 196613) (lf 1679533) (lf 1679533)) (lf 1433647) (lf 14027432133) (lf 69826438324303)) (node (node (lf 84022336846697872777953286) (lf 12214255633) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 104465886920854) (lf 1761367) (lf 69826438225983)) (node (node (lf 6375596059) (lf 128655075131446) (lf 6375596059) (lf 6375596059)) (lf 1135011022429847708) (lf 51133398294557) (lf 3391773)) (node (lf 127005875364007) (lf 56630687883331) (lf 7181459523) (lf 3539285)))) (node (node (node (node (lf 1335431) (lf 3178857) (lf 1335431) (lf 1335431)) (lf 828759099802157192) (lf 44535120453641) (lf 130857387475110)) (node (node (lf 139273) (lf 15704342533) (lf 139273) (lf 139273)) (lf 8781505959783715651750) (lf 14966989007) (lf 140203773452495)) (node (node (lf 50031738740763) (lf 17046683665) (lf 50031738740763) (lf 50031738740763)) (lf 101717107974313) (lf 66526426882133) (lf 3219847)) (node (node (lf 10805805200) (lf 139651399532616) (lf 10805805200) (lf 10805805200)) (lf 105015911309487) (lf 1826911) (lf 3506485))) (node (node (node (lf 73735) (lf 3375481) (lf 73735) (lf 73735)) (lf 129204361715875) (lf 58829979607107) (lf 13355938164705535475786)) (node (node (lf 3422773267) (lf 12214255623) (lf 3422773267) (lf 3422773267)) (lf 3691405331) (lf 5839167571) (lf 203416228479026)) (node (node (lf 981871590655615122) (lf 100066832859176) (lf 981871590655615122) (lf 981871590655615122)) (lf 104466222637226) (lf 136903762043093) (lf 3195149)) (node (node (lf 29140078338083) (lf 136354072559706) (lf 29140078338083) (lf 29140078338083)) (lf 1441185969646010416) (lf 69825364418591) (lf 3408193))) (node (node (node (lf 368669) (lf 3383707) (lf 368669) (lf 368669)) (lf 7315234853) (lf 5167996997) (lf 68726792478797)) (node (node (lf 83418980840616371454885892) (lf 16643981319) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11437260579666835947558) (lf 12544200349672429731860) (lf 208915598770268)) (node (node (lf 14832378013) (lf 119858847760436) (lf 14832378013) (lf 14832378013)) (lf 8389107765) (lf 122610245001371) (lf 3326229)) (node (lf 56628540203047) (lf 46734412128323) (lf 1585318752055656528) (lf 3342667))) (node (node (node (lf 647185) (lf 12080021509) (lf 647185) (lf 647185)) (lf 7449485359) (lf 15906611405) (lf 13503584176538450182190)) (node (node (lf 118208171532435) (lf 13422362641) (lf 118208171532435) (lf 118208171532435)) (lf 66524279136309) (lf 12617996333166656897094) (lf 1720444884026638398)) (node (node (lf 10805829783) (lf 109963645616186) (lf 10805829783) (lf 10805829783)) (lf 4228341807) (lf 8389369941) (lf 3309863)) (node (lf 1384489) (lf 113812943986883) (lf 7315677253) (lf 3490135)))) (node (node (node (node (lf 1597603) (lf 3441003) (lf 1597603) (lf 1597603)) (lf 58827026571307) (lf 114912455614601) (lf 8121016393)) (node (node (lf 1187977) (lf 16912449541) (lf 1187977) (lf 1187977)) (lf 3288703017) (lf 14966972615) (lf 16040730801)) (node (node (lf 10404369013426501148690) (lf 12214255640) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 136351858475188) (lf 5973401625) (lf 3326211)) (node (node (lf 2886000675) (lf 128657088397396) (lf 2886000675) (lf 2886000675)) (lf 140200551866527) (lf 6376087583) (lf 3424567))) (node (node (node (lf 1122439) (lf 3506553) (lf 1122439) (lf 1122439)) (lf 1053937981860438178) (lf 129206509478091) (lf 131407546245323)) (node (node (lf 10403111059) (lf 13422362631) (lf 10403111059) (lf 10403111059)) (lf 33538661834789) (lf 6107619411) (lf 2072789)) (node (node (lf 6241361947) (lf 117659019165736) (lf 6241361947) (lf 6241361947)) (lf 104466155389082) (lf 1794139) (lf 3326221)) (node (node (lf 3557105701) (lf 136354877866086) (lf 3557105701) (lf 3557105701)) (lf 1441184869865881632) (lf 140202699612367) (lf 3547567))) (node (node (node (lf 1286289) (lf 3506559) (lf 1286289) (lf 1286289)) (lf 12684992683) (lf 7315529805) (lf 16980484331)) (node (node (lf 7822230220957683957892) (lf 17046683655) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11437260579116744491030) (lf 121510599237829) (lf 1711436585126035516)) (node (node (lf 8117414157133615939732) (lf 138550545711156) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570810909) (lf 122060489179290) (lf 3408153)) (node (lf 100616656707747) (lf 97926090784102505085681668) (lf 1585317652275527712) (lf 3211601))) (node (node (node (lf 9961593105864873607174) (lf 12482723845) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449468967) (lf 5436465223) (lf 16040943823)) (node (node (lf 963857191810515078) (lf 14362001425) (lf 963857191810515078) (lf 963857191810515078)) (lf 66524279136297) (lf 12617996332616565440534) (lf 140754603065566)) (node (node (lf 14966579355) (lf 126456320278586) (lf 14966579355) (lf 14966579355)) (lf 4228309023) (lf 68725718556749) (lf 3195179)) (node (lf 89462576903014139050622984) (lf 127007486189767) (lf 7315431461) (lf 3490139))))) (node (node (node (node (node (lf 286739) (lf 3440993) (lf 286739) (lf 286739)) (lf 97318121808009) (lf 127008023109831) (lf 13208364209366475784230)) (node (node (lf 1433735) (lf 14228168788) (lf 1433735) (lf 1433735)) (lf 16040468655) (lf 7449731147) (lf 17114718415)) (node (node (lf 84628054252200188107210772) (lf 15436226662) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 31339638497305) (lf 122060287959190) (lf 17249067261)) (node (node (lf 2214846489) (lf 116561655005256) (lf 2214846489) (lf 2214846489)) (lf 34638576148511) (lf 121510733455517) (lf 3244337))) (node (node (node (lf 303109) (lf 3359091) (lf 303109) (lf 303109)) (lf 10994736874783114616866) (lf 936859236700815496) (lf 1621361843396739112)) (node (node (lf 1543675923) (lf 1105937) (lf 1543675923) (lf 1543675923)) (lf 797232803100295312) (lf 5436465229) (lf 130857723101360)) (node (node (lf 120407060603027) (lf 14630469656) (lf 120407060603027) (lf 120407060603027)) (lf 11584834534455804051498) (lf 48933972287513) (lf 3514795)) (node (node (lf 87650737709102135901454371) (lf 126458199326806) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1144019321196298398) (lf 8523603999) (lf 3440955))) (node (node (node (lf 79791760533807327459983364) (lf 3391869) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3020251173) (lf 129206509461699) (lf 1071986469458493610)) (node (node (lf 46732801122323) (lf 14362402902) (lf 46732801122323) (lf 46732801122323)) (lf 11363446580124630417428) (lf 102157552558725185994768402) (lf 206716306915384)) (node (node (lf 6241361941) (lf 138549740404776) (lf 6241361941) (lf 6241361941)) (lf 33539064504365) (lf 12765570287955625001034) (lf 3293455)) (node (node (lf 810742502000967812) (lf 139653681234026) (lf 810742502000967812) (lf 810742502000967812)) (lf 5033746499) (lf 1144036915530023070) (lf 3211591))) (node (node (node (lf 1679493) (lf 1187845) (lf 1679493) (lf 1679493)) (lf 15906218149) (lf 13758980293) (lf 69826438324327)) (node (node (lf 47832447000599) (lf 11275477032) (lf 47832447000599) (lf 47832447000599)) (lf 104465954168982) (lf 14832803989) (lf 16980484317)) (node (node (lf 6375612447) (lf 117659958689846) (lf 6375612447) (lf 6375612447)) (lf 139100906021021) (lf 6241869853) (lf 3195163)) (node (lf 100617059360931) (lf 1630279) (lf 7181492323) (lf 3391829)))) (node (node (node (node (lf 1335429) (lf 3424613) (lf 1335429) (lf 1335429)) (lf 792726454291169416) (lf 1646665) (lf 130857387475110)) (node (node (lf 1695919) (lf 14630821978) (lf 1695919) (lf 1695919)) (lf 12819226791) (lf 100949364644900102929465414) (lf 131407411994799)) (node (node (lf 1269787) (lf 16644186232) (lf 1269787) (lf 1269787)) (lf 8120639529) (lf 1777753) (lf 3162371)) (node (node (lf 270365) (lf 128656283091016) (lf 270365) (lf 270365)) (lf 69823216672815) (lf 1135028616763703452) (lf 3391797))) (node (node (node (lf 1351813) (lf 3506547) (lf 1351813) (lf 1351813)) (lf 129204227498147) (lf 1663051) (lf 59930565173323)) (node (node (lf 1812127763) (lf 11275395112) (lf 1812127763) (lf 1812127763)) (lf 3557187603) (lf 14027448521) (lf 811091)) (node (node (lf 120409073901723) (lf 16912449560) (lf 120409073901723) (lf 120409073901723)) (lf 11584834533905444192282) (lf 8120901657) (lf 3211529)) (node (node (lf 93469629776035) (lf 139652339056726) (lf 93469629776035) (lf 93469629776035)) (lf 4228358177) (lf 69825364451407) (lf 3309887))) (node (node (node (lf 237585) (lf 3506557) (lf 237585) (lf 237585)) (lf 4094042157) (lf 1053955576194228418) (lf 8389501035)) (node (node (lf 46732801187861) (lf 15436144742) (lf 46732801187861) (lf 46732801187861)) (lf 846777897163456660) (lf 46734814781461) (lf 140754200232120)) (node (node (lf 12684861595) (lf 109963242962996) (lf 12684861595) (lf 12684861595)) (lf 68723570860061) (lf 122610379350219) (lf 3227925)) (node (lf 30239724199971) (lf 13624729795) (lf 6376071201) (lf 3195211))) (node (node (node (lf 918828892453732484) (lf 1089560) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288719403) (lf 14832771277) (lf 69826438324271)) (node (node (lf 84023517438318590189256710) (lf 12215001142) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1515577) (lf 52232775721043) (lf 210015244632158)) (node (node (lf 4228112407) (lf 136351656640566) (lf 4228112407) (lf 4228112407)) (lf 1135011022027194524) (lf 68725718605901) (lf 3522845)) (node (lf 6715398561535624495238) (lf 56630687948871) (lf 7181459491) (lf 3359063)))) (node (node (node (node (lf 1597575) (lf 3342697) (lf 1597575) (lf 1597575)) (lf 1400875) (lf 5436416009) (lf 991335)) (node (node (lf 270353) (lf 15704563818) (lf 270353) (lf 270353)) (lf 1450033) (lf 13893198023) (lf 140203773452463)) (node (node (lf 50031738707987) (lf 17046839422) (lf 50031738707987) (lf 50031738707987)) (lf 136901614297269) (lf 48934106603545) (lf 3227907)) (node (node (lf 1335331) (lf 117661971955796) (lf 1335331) (lf 1335331)) (lf 105015911309471) (lf 6376087639) (lf 3522869))) (node (node (node (lf 188423) (lf 3408249) (lf 188423) (lf 188423)) (lf 129205167055019) (lf 12175256455500821782594) (lf 13355938164705535475754)) (node (node (lf 5570256915) (lf 12214919222) (lf 5570256915) (lf 5570256915)) (lf 3959840803) (lf 6107603027) (lf 2072825)) (node (node (lf 1286173) (lf 102265856147496) (lf 1286173) (lf 1286173)) (lf 104466222637210) (lf 136903762043081) (lf 3244301)) (node (node (lf 3020202019) (lf 138553095848026) (lf 3020202019) (lf 3020202019)) (lf 1441185969646010400) (lf 122610245099727) (lf 3440961))) (node (node (node (lf 630813) (lf 3408255) (lf 630813) (lf 630813)) (lf 7315365933) (lf 7315497035) (lf 68726792478765)) (node (node (lf 99516339626131) (lf 16644104312) (lf 99516339626131) (lf 99516339626131)) (lf 11437260579666835947542) (lf 12544182333624451366932) (lf 208915598770236)) (node (node (lf 12684861589) (lf 126455917625396) (lf 12684861589) (lf 12684861589)) (lf 8389107757) (lf 122060556427466) (lf 3227927)) (node (lf 88858040197222780681601030) (lf 5704818755) (lf 1585318752055656480) (lf 3408207))) (node (node (node (lf 385055) (lf 12080685108) (lf 385055) (lf 385055)) (lf 4228243499) (lf 8707854109071898132676) (lf 13503516619794991923246)) (node (node (lf 118209782145171) (lf 13422960712) (lf 118209782145171) (lf 118209782145171)) (lf 3825655849) (lf 12617996333166656897046) (lf 1720444884026638398)) (node (node (lf 12819112095) (lf 116560715481146) (lf 12819112095) (lf 12819112095)) (lf 4228341791) (lf 6241820701) (lf 3375401)) (node (lf 26940786663461) (lf 118210990497987) (lf 7315677221) (lf 3359067)))) (node (node (node (node (lf 873787397950718084) (lf 3457387) (lf 873787397950718084) (lf 873787397950718084)) (lf 58827831877675) (lf 119310502125705) (lf 8121016361)) (node (node (lf 1319057) (lf 16912523388) (lf 1319057) (lf 1319057)) (lf 11215841098488869093392) (lf 16040714439) (lf 17248919761)) (node (node (lf 87421711769747) (lf 12482723864) (lf 87421711769747) (lf 87421711769747)) (lf 136351858458792) (lf 66526426882073) (lf 3350935)) (node (node (lf 3422871587) (lf 136353669906516) (lf 3422871587) (lf 3422871587)) (lf 140200551833775) (lf 6376054863) (lf 3506487))) (node (node (node (lf 1237127) (lf 3539321) (lf 1237127) (lf 1237127)) (lf 1053944578930204834) (lf 120410282221763) (lf 130307900137643)) (node (node (lf 84672462880915) (lf 13422878792) (lf 84672462880915) (lf 84672462880915)) (lf 33538661834773) (lf 5839151171) (lf 2072757)) (node (node (lf 2214830101) (lf 119858042454056) (lf 2214830101) (lf 2214830101)) (lf 1548349) (lf 51133398278171) (lf 3162383)) (node (node (lf 3557138469) (lf 138553901154406) (lf 3557138469) (lf 3557138469)) (lf 1597507) (lf 140202699612319) (lf 3391811))) (node (node (node (lf 1417361) (lf 3539327) (lf 1417361) (lf 1417361)) (lf 15906218155) (lf 6241755205) (lf 15906726093)) (node (node (lf 954862087519248516) (lf 17046757502) (lf 954862087519248516) (lf 954862087519248516)) (lf 105015777091751) (lf 14832836821) (lf 17249050861)) (node (node (lf 1302559) (lf 139650057355316) (lf 1302559) (lf 1302559)) (lf 95509714816837451367415836) (lf 1810525) (lf 3424537)) (node (lf 127004935774371) (lf 117111478853827) (lf 843875) (lf 3244369))) (node (node (node (lf 1302673) (lf 12483338298) (lf 1302673) (lf 1302673)) (lf 7449600047) (lf 6376005711) (lf 16040943791)) (node (node (lf 963870385950048390) (lf 14362484822) (lf 963870385950048390) (lf 963870385950048390)) (lf 66524279136281) (lf 122610110881943) (lf 140754603065534)) (node (node (lf 12819095703) (lf 128655343566906) (lf 12819095703) (lf 12819095703)) (lf 8523341879) (lf 68725718556701) (lf 3260715)) (node (lf 97318121824421) (lf 127008023060679) (lf 1603340847549022244) (lf 3178845))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x273e4cf85111355 0x273c291851b132d 0xbec182894a939f 0x146c295898893a3) (w 0x2756187893493a7 0x275e1ff81e50c21 0x212a4ecc3cd0c85 0x1d0403e49db8e46)) (q (w 0x1c4c421874093bb 0x7544efc00b00fa 0x11141e849e183a6 0x14121fac3f513c7) (w 0xd5436b49e587fe 0x27a61c486f093cf 0x11244f5c5bd0aad 0x27be42087da93db))) (q (q (w 0x1cfa4f8c7050dfd 0x1c1437e49ef93de 0x27ce42a87988e0b 0x16c38788410e65) (w 0x19224fbc00b13eb 0x1c3c00549f98896 0x16c38a87348e1f 0x6ba4fec74113f7)) (q (w 0x11ac03749ff851e 0x2806322864b04d2 0x27d2501c58900dd 0x1f924fac00b037e) (w 0x1c4c0054a058e56 0x282633d86fe940f 0x282e390878f0589 0x28362878505139d)))) (q (q (q (w 0x1fba507c4750c85 0x39c16b4a11940a 0x285609885589427 0x1bf250bc7070dfd) (w 0x170c3814a198e0e 0x3a44f04a1b873a 0x212441b4a1d81d6 0x288634386fc943f)) (q (w 0x1c1c3804a238e0e 0x289e2f0863a944b 0x242514c7090df9 0x215440c4a2b8526) (w 0x279c31a8a2d908a 0x18d2517c5e10c9e 0x192a518c5e10c9e 0x8e43254a338cf2))) (q (q (w 0x28ae24f8a2a946b 0x28de3e688410f81 0xb5a51cc26f0449 0x1e7416283b70206) (w 0x1cac391878d0f66 0x28ee154885310b2 0x1c5438985e30015 0xaac1a582c2947b)) (q (w 0x1dfe410877e947f 0xffc3084a418ed6 0x291618b82e89487 0x1aaa50fca1f0f1d) (w 0x14cc2844a478d02 0x292e25b84d69493 0x12f42d483ef09e9 0x1f2641987c88b53))))) (q (q (q (q (w 0x1fcc526c83b10b1 0x29461ff8a48949f 0x294e0138025058d 0x1cac3d14a558556) (w 0x1dca52bc3270f47 0x159436c47739066 0x296e2dc850c94b3 0x20d452ec85510a5)) (q (w 0x1f9a530c6f114bf 0x202c3ca4a639092 0xb1c533c7eb14cb 0x29ae39387ea94d3) (w 0x1b1a536c31505d1 0x20dc3634a6f94be 0x1f9c539c72114e3 0x29de30b889094eb))) (q (q (w 0x15723cbc7290f2d 0x29cc3c74a798896 0x214c3784a73858e 0x20d43634a7b8e56) (w 0x141a53fc72b14fb 0x166c3794a818b2a 0x2a164f9878c9507 0x292e01480251495)) (q (w 0x211a543c1e505d1 0x2a2e41b8a899092 0x136a546c6810dfd 0x11242ae4a8f8aea) (w 0x21544134a918b6e 0x1de2549c6b50f1a 0xd1436c47258e4a 0x9425a84d68ef3)))) (q (q (q (w 0x214c3794a958052 0x122c3774a978e56 0x2a5c3c64a9989ea 0x1d9e42187669537) (w 0x2a7603e811b0e82 0x2a7e379848d0de1 0x21d2550c1830755 0x20ec3db4aa38d76)) (q (w 0x14944424aa59072 0x1d964208764954f 0x2a9a554c7231071 0xffc53b4aa78d72) (w 0x21543d94aab9492 0x2aac44047b38f32 0x2aae2948531110a 0x1bc2303c6670c0d))) (q (q (w 0x202c3b04a4d949a 0x2032557c83d155b 0x21243c7480d9092 0x2ac641e86c68f1f) (w 0x176c240c4810ddd 0x1e3c3da4ab38b4a 0x28165028852956b 0x201a551c3031545)) (q (w 0xa3c04847238e46 0x2ae63c7875c956f 0x94011810d0596 0x29744014abb804e) (w 0x2afe1ff860a957b 0x1bca560c6950df9 0xe6419b4ac38b42 0x2b1e0f2860c958b)))))) (q (q (q (q (q (w 0x1e42564c9db0fd1 0x2b2e36c89db93b6 0x2aaa566c6710ddd 0x2a9c44c888901c2) (w 0x2aae098833c954f 0x432553c51d154d 0x1adc44e4acf8322 0x1c843f384db0aea)) (q (w 0x8c0c8810d0eba 0x1ae44428029004a 0x21244024ad1954e 0x165c2a44ad38fce) (w 0xd2c1944ad5897a 0x2b661b88ac295af 0x1d22551caa315a1 0x2b3a38fc07d0e3e))) (q (q (w 0x1b1c41e87270ec2 0x2a3a393c0250046 0x12023a4c029004a 0x2a9c393448188fe) (w 0x1c9e55188990622 0x9c01282a914e5 0x29ce50286ee8ec3 0x13d2547c8550fdd)) (q (w 0x20ec3f94aa39422 0x2a9e52784f48fe7 0x2b461f585a11586 0x296256dc37f0de5) (w 0x168456d4add86aa 0x2b8633d8a2895bf 0x1b54571ca5d1089 0x2b9e393886c95cb)))) (q (q (q (w 0x1bc2574c1cb0c19 0x298c41b4aeb86fe 0x2bbe0e582d495db 0x1832578c60d06e6) (w 0xf9c30a4af38d02 0x2bde0f582e895eb 0x182a57cc1db0425 0xbec3634afb8d06)) (q (w 0x2a5257fc83715fb 0xc143634b018a2a 0x2c161fe860a9607 0x26d2501c58b1405) (w 0x186c49c4b078b36 0x18944a04b098c32 0x432584cb09131a 0x189447b4b0b808a))) (q (q (w 0x28c33186ac961b 0x1aaa587c05f00c2 0x11cc1f24b118d0a 0x184434281ee9627) (w 0x2c5600e84050c16 0x1a1434180f90121 0x101458a860b0a1a 0x2c5e2038afa962b)) (q (w 0x1a1458cc1e90c19 0x2c760f282129637 0x17844de86791385 0x1a41b44b1f8bbe) (w 0x119c1f2436986d6 0x21043e6436b879a 0x10d421889f68f9b 0x15242a38113022e))))) (q (q (q (q (w 0x208a590c21f0446 0x1f433b87471002 0x2c9606682c49647 0x2c3a593c3550db1) (w 0x193c36a4b0f8142 0x2cae1f584f49653 0x23da387c7110e1d 0x1a0438647118c42)) (q (w 0x2c3c30b89070d4e 0x198c05180a10d8a 0x1352596c06100be 0x2cc625a8b2f819a) (w 0x2cb448786c90d59 0x284030805f0cc6 0x7944774b2d8146 0xc2c3634b338426))) (q (q (w 0x28c05086ac966b 0x1cce399805a966f 0x2cb437186e9166d 0x1ba619a88f28dc7) (w 0x28c0508707148d 0xdc41bc86e891e7 0x199431b86f1042e 0x28435686ab0c9a)) (q (w 0x1ab642988190146 0xdfc47f89d711dd 0x199437786f10b42 0x214c35686df0d4e) (w 0x245c2f080a30142 0x23dc4738a7f11e6 0xc1448586210c46 0x1afc47586b7121e)))) (q (q (q (w 0xaac1a082c28d5b 0x241a53fc3051033 0x1b8c3568b398c2e 0x143c59686b7121e) (w 0x1b8e1a083b68d5b 0xb12596c1910bb5 0x193c4f34b3b8192 0x18dc22b8436967b)) (q (w 0xaa416b463b8c76 0x94c12683bc967f 0x23cc33186a69683 0x284030805f0d02) (w 0xf9c27c48f38146 0x27f64fe807c9687 0xf5c5034b45831e 0x210c38947158e2a))) (q (q (w 0x63406481068e27 0xb54526879c940f 0x2d1e15886b4949b 0x1d6a5a4c64f0dad) (w 0x243a5a5c79910aa 0xdcc16b4b4d8c46 0x193c36d4b4f81ce 0x2d4e25f870e96a3)) (q (w 0x8525aac2ef0d8d 0x2d5e050809d0632 0x41a5acc2b105ad 0x2b2436d4b5b8322) (w 0x2d7625a857509aa 0x156a5afc5a10ddd 0x1ca43dd4b61889e 0x1eee42f83b70e53))))))) (q (q (q (q (q (q (w 0x1b1a5b1c44f0ab9 0x7ac3084b658622 0x2da60f5861496cf 0x27417782ff1665) (w 0x6242ed4b338142 0x2db625a84d496d7 0x1e325b7c31905d1 0xc6458e4b71951e)) (q (w 0x134a5b9c0a1013a 0x19943534b75896a 0x2de61ec84d296ef 0x13da5b8cb710589) (w 0x2a3c41a4b7b81ce 0x2dfe0c885d696fb 0x2db43f38721100a 0xb1a3f3c511019a))) (q (q (w 0x200c2eb4b81837a 0x64427b87ef0e56 0x2a8c5b64b8381ce 0x175c39188389547) (w 0x1c8e18881910d8e 0x134a5c2c31111c5 0xfac1ec84f51422 0x21244144a11896a)) (q (w 0x202c3cf4b878fe2 0x1b9c59b4b898fea 0x1742c986e18dc2 0x14a45b24b3780c2) (w 0x1cac4298ada96cb 0x29d653a84d49717 0x1e72409c83b1025 0x334163479d9076)))) (q (q (q (w 0x2e3e2928b7e971b 0x2741ff85370855 0x185c4874b918146 0x16e437085909727) (w 0x1c8a02ec05d00c2 0xebc2eb45918a5e 0x1c8e15482c28dc3 0x171a5cac1bd0585)) (q (w 0x2cdc041807f0b0a 0x2e665448804972f 0x2cda5cdc5d70db2 0x1c343544b9d8d72) (w 0x1bbc36a86650c9a 0x1cac3908853108e 0x28c0508835106e 0x2e7448b85950abe))) (q (q (w 0x17602e8b971226 0x2e74487852f11c5 0x214e57186ee8e57 0x2e74487872b0d8d) (w 0x2b8c36c405d80ba 0x243c5c2805c8e57 0x188c473405d973a 0x21443cb82c2970b)) (q (w 0x2e7636c81bd172f 0x174041807f0b91 0x1fc2c285c4973f 0x17602e8b370106) (w 0x1c8639088470da9 0x284355867b161d 0x2e7c02e8b0f8146 0x243c2c888e280bb))))) (q (q (q (q (w 0x16542af805d0e12 0xd2c36c405d973e 0x2e7e320844e966f 0x2d8a5d0ca2d0c6d) (w 0x20225d1c01b0262 0x2ccc47348099016 0x2af42eb43138626 0x1d0e3a1807c9667)) (q (w 0x287616b8a1d05a9 0x2dec1bf8b8905ad 0x1bc25d2c0e705f2 0x29941624ba786f2) (w 0x2bb426947eb8fd6 0x2bb60ef860c94cb 0x243a5d4c51f11c5 0x1a0437e4b399672))) (q (q (w 0x136a5d6c7071757 0x2f45b14baf87b2 0x3842864bb18036 0x1ab633c86ac9767) (w 0xb5a3d0c7bd0f41 0x27925dac84b0f3a 0xbc45da4bb78a66 0x15725dac2a9164e)) (q (w 0x20ec3af4bb9879e 0x203e41d880e8ebf 0x182a3f4c83b0fd1 0xe641764bbb8cf2) (w 0x2efe15582c2977b 0x3b43a288210eb1 0x2e1c27a4bc180fa 0xf342274bc38d6a)))) (q (q (q (w 0x1cfe420873e978b 0x2d1e5a38b8716f5 0x2e1e2ef85e11375 0x2425e3c619130d) (w 0x170c3804bc991ae 0xaa44b04bcb8742 0x12dc5bc4bcd8556 0x1a243554b798a42)) (q (w 0xe6c37f4bcf8546 0x2ada5e9c68917a3 0x20a435a4ab78082 0x2f561b982d49053) (w 0x2f6617b8bd78562 0x25fa238c4710965 0x14445ba4bdb868a 0x176c23e84f497bb))) (q (q (w 0x166c2c84bdf8b3e 0xe5c5154be18ac2 0x124c24f86a697c7 0x16d43794be58812) (w 0x1b640a085d697cf 0x2fa642588070af6 0xe961d3808b0749 0xca21d3c1eb05d9)) (q (w 0xb925f5c2b10712 0x21043e24bed83ca 0xcd40a78a008f8b 0x185c4cd4a01867a) (w 0x20ec42c86ee97df 0x12f44cc48399072 0x2fce30e898697e3 0x42a5fac44707a1)))))) (q (q (q (q (q (w 0x16e43814aaf955e 0x2fe6297810a97ef 0x1f25fdc2390669 0x2ff625689ef93de) (w 0x1b3a5ffc6670ddd 0x211c36b4c018a6e 0x159436a48479092 0x301611e83349807)) (q (w 0x71a603c1ad0669 0x53406e4c098356 0x1acc5bd40dd8176 0x303619f83349817) (w 0x1f0a607c2370669 0x157c2ab47c39066 0x1c4e389800a9823 0x13ea609ca890fe1))) (q (q (w 0x39c17982d91712 0x15944cc4b898552 0x305e25e84f4982b 0x1cee02d88010e75) (w 0xb1260cc1470589 0x1bca064c0c906ba 0x30761c88c1b8b4e 0x307e13f827d05a9)) (q (w 0xd741ad857900b5 0x1b62610c6d70daa 0x8f2611c57b06ba 0x1cfc03e4c2584be) (w 0x197c330806e8e7f 0x30a60618106984f 0x20da615c17d066d 0x195402d4847908e)))) (q (q (q (w 0x210c39a8c210cae 0x308c336807d0e82 0x1d0631089868e6b 0x266240dc8491035) (w 0x20ec3c84c218b56 0x211e42386c68f23 0x284a40fc825103d 0x1124608482585e6)) (q (w 0x30b6036836e9823 0xeda617c15b0b26 0x184a618c1910606 0xb5c0e586b31686) (w 0x21543cc87ef05b6 0x147c07386c7106a 0xdae018836a8f33 0x3723f7c4671789))) (q (q (w 0xbc0e340dd805a 0xf8e01883e2838f 0x7c21f2c03107c9 0x1040f941f18082) (w 0x72601781c883e7 0x7ba06fc02d01bd 0xfc07f41ef8082 0x40601f810081ff)) (q (w 0x3ea07ec03f01f9 0x10c51540fb807e 0x28e61228a389457 0x652026c03d0099) (w 0xf40254195813e 0x27e04f81928097 0x36a0c9c0a1054d 0x28c25940db805a))))) (q (q (q (q (w 0x102e021840a854f 0x1032204c0430811 0xc4589440d8086 0x11c605184708967) (w 0x342589c25b1811 0x8c02440d1804a 0x12b604d84ac8093 0xf72023c023008d)) (q (w 0xec1f943dd8052 0xfc601d83f087e7 0x75a0ecc03903b1 0xdc07641d78072) (w 0x3c601b80f081db 0x34a06ac02501a9 0x26414f40d3804a 0x3be01b80ee853f))) (q (q (w 0x1d82581c51b1605 0x10c5f1476185ea 0x181e2f386069687 0x2f92503c303140d) (w 0xe44f04bc58086 0x2c5600b8b1493c3 0x1e6251dc2f31475 0x1c5c005479985fe)) (q (w 0x1c6638c800a8e2f 0x2a38dc71b0015 0x1ce402d400b8e3a 0x1cde39b805a8e3b) (w 0x1f202dc73d00b5 0x1d1c03e47398e8a 0x1cf63b7814a80fb 0x69a0a5c76d0295)))) (q (q (q (w 0x1efc1e541a78ee2 0x1d163ec848e8797 0x131a247c7d7091d 0x20b435a44c78fc6) (w 0x1db641386b48e8f 0x1ad23b7c82b0d69 0x20c435a4771905e 0x1efe40587f48d6b)) (q (w 0x1d8a3ebc80b0ff9 0x1ef43d447638f7a 0x1cf63de873c8f53 0x69a3dec8550fed) (w 0x21543b641a790aa 0x1e9642487a48edb 0x52a3ecc8490ff1 0x21241e5414b9092))) (q (q (w 0x1f8e42488288797 0x1dea3b7c83b0edd 0x210c3a6477b9082 0x1df6421877c8e9b) (w 0x1d3a3e7c8430f9d 0x20cc3ab474f9066 0x1c5e41987168eaf 0x1e22263c833098d)) (q (w 0x20843e947899042 0x1c6641087188fa7 0x1ce238ec8210e39 0x20043a947399042) (w 0x1c6e400871a8ea7 0x1d5203ec80100f9 0x1ec439847558f62 0x2e3d8800a8e63)))))))) (q (q (q (q (q (q (q (w 0x7a02dc7b100b5 0x22400f403f807e 0x1ec6430801e8113 0x7a019c033003d) (w 0x10400f403d807a 0x10e021801e8083 0x7a042c085003d 0x229c00f4087810e)) (q (w 0x1fde465801e8feb 0x7a3fcc8bb003d 0x233c00f47fd915e 0x202e455801e9003) (w 0x7a410c8b3003d 0x234c00f4827917e 0x20ae46f801e9053 0x7a416c8d7003d))) (q (q (w 0x22dc00f482f91b6 0x20ce461801e9063 0x24200fc8c7003d 0x5404840138026) (w 0x5e00b8090802b 0x122048c8650121 0xd40234049806a 0x12604a8048808f)) (q (w 0x132023c095008d 0xac025404d8056 0x20ee0178b128097 0xca3d8c0210f61) (w 0xac01e403390c6 0x1fd643487f4807b 0x1fda048c86b0121 0x21fc3fc47f7911e)))) (q (q (q (w 0x1ff643987fc8ff3 0x202a400c8931001 0x21dc410480b90de 0x209e44188269043) (w 0x20aa414c8971051 0x226c416482b9146 0x20be44f882e905b 0x20ca418c87b1061)) (q (w 0x222c00f4833910e 0x21062898a10803f 0xef2421c51116b9 0x192a424c191061a) (w 0x2e5242ac64304be 0x1ba430c2ab0602 0x21962a7858710aa 0xb62435c1bd147d))) (q (q (w 0x10430a44f389e6 0x146c4ad487f8086 0x1474496488392a6 0x15943fb488b9356) (w 0x225e28d801e911f 0x227e28d852f1249 0x2192453c2590c89 0x25a202ec05d0b06)) (q (w 0x2472432c92701ce 0x2462455c30d05ee 0x22ae455893505f2 0x1092445c89f1115) (w 0x14b44c8442587c2 0x14bc49048af925a 0x3f2457c8af0a56 0x22c2e448b38302))))) (q (q (q (q (w 0x22ee1c486f2916f 0x2d2245fcadb12c1 0x193c4e348c3868a 0x232e1bc86f2918f) (w 0x127420648bf917e 0x234e0c885d8919f 0x142246bc1810201 0x190a46dc043007e)) (q (w 0x309c32248df984e 0x7a430a4a118472 0xa3414881ae9627 0x2e56311894896bb) (w 0x25b25f1c5651371 0x39c27d4be58c9e 0x2bf45458b489813 0x30ce41688311052))) (q (q (w 0xca261ac617134d 0x280261bc97f06e6 0xd141da4c398472 0x26d261ec3731877) (w 0x8ac3234c3f8aca 0x310e15882d49883 0x31164d785971371 0x31142cd85a11349)) (q (w 0x21861a08860988b 0x311e49982f51269 0x311c17e83091295 0xc3c182893285fb) (w 0x312625e84f6988f 0x312e4ee874d01a1 0x2772626c5e513bd 0x188c49b4c4f8ece)))) (q (q (q (w 0xde454d886098a3 0x314e5ca89ca9537 0x254a5c0c0cd1701 0x24f262ac9550b2e) (w 0x186c4de4c578c46 0x316e1ed84d298b3 0x2c3e54c5d8ae6 0x120e01d848307e6)) (q (w 0x24923e5c7e310ad 0x1adc4a34c5f8a4a 0x318e3ab874298c3 0x120a632c51d1245) (w 0x1da2633c5df0bca 0x4641568c698e2e 0x13dc63381690fc6 0x188c4da4c6789ea))) (q (q (w 0x31b615587e298d7 0x267a62bcc571355 0x31c649d8c6f8c46 0x256a639c6231281) (w 0x31de4998c758c46 0x5c00980150fed 0x1a2c4bf49039206 0x31e62ef85e112fa)) (q (w 0x1f642a48c670a8d 0x26c04b85da98cf 0x31f63a7873698f7 0x1f2a63fc11713ed) (w 0x1c643a84c818562 0x27f2642c0d31907 0x1bba643c38d0716 0x179c33387e310ae)))))) (q (q (q (q (q (w 0x322e1c482d69913 0x46c069874f0ed1 0xedc09c80a902c2 0x323616283291862) (w 0xb52647c29b13f9 0x217a648c2b105ee 0x14644c34c938e52 0x2c841934c958a22)) (q (w 0x1752590c7a70ff6 0x4544ef4c979012 0xb0a64cc4c50986 0x1b1a64dc3470376) (w 0x6042e34c9d8612 0x2edc5288abf0942 0x12ae25585d4993f 0xb12650c4a50ba9))) (q (q (w 0x130c3f14ca38682 0x23344fe4ca58bda 0x1ae44e448cd920a 0x251a653c6bd0c46) (w 0x1c5a653cca70d7a 0x14945974ca9898a 0x3132655c919165f 0x4541e4838b090e)) (q (w 0x151c37986ef022e 0x1ef452e876d0a92 0x23941558cab0fca 0x158425b88ad10e2) (w 0x313649f859b1276 0x1c3a655c625130d 0x10e2656c4b90976 0x166c54d4caf88f6)))) (q (q (q (w 0x32ce35b89b51963 0xc1c0668a69165d 0x2a16542886094d3 0x32c66598cb1136d) (w 0x326a659c6231899 0x15cc4fd4c9b8556 0x32cc6584cb58aee 0x24c2626cca7189a)) (q (w 0x252415581bd14d2 0x26e44d18561096e 0x217a534cca7189a 0x1f6c2564c4d8f52) (w 0x134c1ec894e994f 0x257435b8c749963 0x29a65348c759266 0x1d0a659c3071245))) (q (q (w 0x4e414d80d30e9e 0xed461883b70152 0x2a7209cc2c50652 0xd046464a9d84f2) (w 0x21643c882ab06f2 0x217c39488570f4a 0x1adc35c89a0991b 0xde41a08138996f)) (q (w 0x188c49d41398556 0x32ee32886369973 0x4e265ec6bd18e1 0x20fc3c787a50e52) (w 0x188c4e44139906e 0x208c33b4cbf928e 0xb1409d83288cef 0x5c00980409983))))) (q (q (q (q (w 0x32dc65e8cbe9987 0x46c1378c4e996f 0xc9c16283b50152 0xaac1bc83410652) (w 0x215c3d288590f22 0xb12627c85f0e52 0xaac1a48cbd819e 0x331e25a876e998b)) (q (w 0x46c3b58789053d 0xb1403d8cc98152 0xd0462783b50652 0x215c3d282ab06f2) (w 0x1e44662885f0e52 0x62c1db4c4f90b2 0x12d427b4ccb8682 0x332c0df8c4e999b))) (q (q (w 0x22b4472853d177e 0x21643c8834106f2 0x1912627c85f0e52 0x2ad4162422f845e) (w 0x1dba55ac0cd1862 0x20622f6c4b90bda 0x290411348198f22 0x21644654ccf8236)) (q (w 0x2a7240cc1bd1032 0xb141948327018e 0x16943c787a5198a 0x1bc437988370b4e) (w 0xde41a08c4f0d8e 0x239445689450a46 0x1b1a627c2ab0a7a 0x12042ea4cd18a46)))) (q (q (q (w 0xca454e832699a7 0x22a436388370f4a 0x3ba66ac92d11c2 0x318e16b8c1f18c6) (w 0x335e35b81bd189d 0xedc2e786c71259 0x1e5c3c7883f0f6a 0x313c40c8cd7177e)) (q (w 0xde41a08ab50d6e 0x2aa43d348198556 0x335e311892c989f 0xf5625c83d509a5) (w 0x336625d80c714e9 0x156266dc27913f9 0x337e1948cdd821e 0x270a670c5251259))) (q (q (w 0xc1c4964ce38bc2 0x206435b830919cb 0x24e6310893899cf 0x2514674c30b1231) (w 0x206635b881919ce 0x272a673c7eb16d9 0x33ae4a486230d6e 0x26ba676c37312e5)) (q (w 0xd0455a4cef896a 0x29a440c8cea99e3 0x6f453f4819996e 0x1bcc0708a8094d3) (w 0x2a063cd885705ae 0xf52675c1ad0475 0x1d0c38b8733196a 0x3c2679c73f13ba))))))) (q (q (q (q (q (q (w 0x12ec3894cf5815e 0x32d45978cf78972 0xc1c1bc8cf099f3 0x20644a389cd125e) (w 0x333240cc2ab196e 0x179451e4cb78b42 0x33ee1ff8614947b 0x33f639983d50e25)) (q (w 0x31d267fc5e112b1 0x33f44ee4c759032 0x16946694cfd8e7e 0x22a4680ccfd19a7) (w 0x1e444354d0391c2 0x2cdc683c84b1a0b 0x2b32685c5751a13 0x2a62553c5b3154e))) (q (q (w 0x31c6804a998b66 0xb1446a890d0366 0x33445df8cc51936 0x2aa43c882ab0696) (w 0x213c404884514ba 0x2cdc42587e90e92 0x31c26a4d018aea 0x6cc67b4d0d8976)) (q (w 0x46c06782c909aa 0x27743b38d0d1a1f 0x340418488d5121a 0x1fa4155834b0e92) (w 0x15d459b884b0f22 0xb14063811a9a23 0x3382689c2ab198a 0x14f46888ce18a46)))) (q (q (q (w 0x25146748cd09a23 0x2cdc4258aa91a22 0x34462d285a70aea 0xb140d980cd1a05) (w 0xaac5df8cc51936 0x169c37882790f22 0x340e3f48d0d0de6 0x1ce44ee876b1a1d)) (q (w 0x345606782c89a1f 0xc1c47088a91a1d 0x1e4429e82ab1a06 0x16942d386f104f2) (w 0x340e3f48d0d0de6 0xb2426a819b19ed 0x27743b5811b019e 0x340c47288ad0e72))) (q (q (w 0x1fa429e87491a1a 0x213c404884b0f22 0x1e8c19382790652 0x169c378834b0556) (w 0x211452e86f30b4a 0x89a3a4c575166e 0x1dac3b7877f0c66 0xb1468981b30996)) (q (w 0x1e441558bbf1936 0xbbc36744cb84f2 0x14f41a584cb1a07 0x344a265c50f1096) (w 0x22b439c876b1a06 0x1d2428784cb11ca 0x9e42d385a51a22 0xca419386f10de6))))) (q (q (q (q (w 0x21143c887a314ba 0xd2c2ba8b371096 0x1e32265c53d0556 0x1d2664d824b14ae) (w 0x6ec08d80c70591 0x694319822700aa 0x1dbc3d18329064e 0xaac42588450f22)) (q (w 0x295e32d873280ab 0x9e41938d050f4d 0x2162681c2ab0696 0x344e3798d0f9a0a) (w 0x132e63a83790995 0x24c268bc1650bad 0x25246858d19860e 0x46a265cc750996))) (q (q (w 0xb1438e80a90ed6 0x13da685c2ab1936 0x27da68dc4c1015e 0x1cd43774d1d8366) (w 0x27743c085a5044e 0x6cc4fd873b065a 0xd2c5df8c9b1a16 0x308c1c5838d0556)) (q (w 0x21643d38b370af2 0x92c66e832c9a3f 0x16542d289dd13f6 0xe2c1c682ab0696) (w 0x17c405b876c9a43 0x191410b832d0236 0x14f4155871d0ed6 0x19943d3864d071a)))) (q (q (q (w 0x270c32d88590dde 0x1b1c69086ef0e6a 0x157c611838b071a 0xd2c36b8b370af2) (w 0x20fc3c688590f4e 0x347e29e8d1f0f2e 0x27745668abf1379 0x1bbc332865b13f6)) (q (w 0x14bc2e5888b115e 0xe3468f85790dae 0xd2c59b8c230716 0x89a68fccd710b2) (w 0x17343c086ef0c5a 0x342c085873b065a 0x20f43c78aad1936 0x235429786c7106e))) (q (q (w 0x347c01b8003006a 0xe2c1c6853d0556 0x15e41a586d71846 0x335c42c87a7166e) (w 0x1e5455681088007 0x22643938a530a5e 0x335c00180250046 0x188c48640038556)) (q (w 0x42468280028213 0x33d461440039a0e 0x27ec125832d0236 0x277455d876b0eb2) (w 0x16942d085cd0e72 0xe2c1c4838d0556 0x18c631882268c5b 0x13da393c6671379)))))) (q (q (q (q (q (w 0x89a3cac0a70982 0x1cd408d832d0372 0x1ccc377876b0ef6 0x954061862d0e3a) (w 0x1b5c5df82c50af2 0x29745568b371846 0x20f4544878f0f4a 0x14bc3638837106a)) (q (w 0xe34155834b1232 0x22b443888e50716 0x12ae2bc84aa8c5b 0x213c614c8090bad) (w 0x15e42d38d0a99af 0x2cdc61183290de6 0x2a243c787a514ba 0xaac1a58837106a))) (q (q (w 0x341663e80d299eb 0xca23a4c2ab0e91 0x215c3c887a51a16 0x277468186f110b2) (w 0x1b5c2bc874913f6 0x169c155834b166e 0x30c54e4d038b4a 0xca419386f11a0f)) (q (w 0x1e443d18a5d058a 0xd2c681884b108a 0x347e2d285a70556 0x348661189db0191) (w 0x343c37989231a3e 0x23e4442853d0556 0x1e8c6604d0f9182 0x308c42588450f22)))) (q (q (q (w 0x32ce6598d0e9983 0x33d468186c711a9 0x21b267acb370b96 0x172c2e68cf51576) (w 0x12b255dcb370696 0x343e2ed810b008a 0x14f40848abb1a25 0x2545fc890c9577)) (q (w 0x131c0028d1f012e 0x3c411386330ede 0x1d3c3ab877f01a6 0x169c08d87690ed6) (w 0x1bcc0d980a904f2 0xca41938ac30de2 0x294c5df8c9b058a 0x1d7c3c887a314ba))) (q (q (w 0xb4455d884b108a 0x2aee29e82ab0696 0x22643b0c76110f1 0x2fe659b8cf50b96) (w 0xb5c4b7852f1a1d 0x1e40b4816101a6 0x2a468587dd0e9e 0xb1419489fb0e6e)) (q (w 0x1e743d2880914a6 0x215c42e875f0f22 0x4245fc86f310b2 0x2cdc36b85790e92) (w 0x1d2629e82ab0696 0x24345fcc52f1669 0x1dbc26380051a3e 0x1dfc06982270c66))))) (q (q (q (q (w 0x46c3b4876b0e9e 0x6cc05482790b4e 0xc9c56186f10de6 0x2efc64d82c50652) (w 0x2aa43d18a5d14a6 0x1d2442588450f22 0x14f4155834b1576 0xaac1a58cc0800b)) (q (w 0x131c35c8004898f 0x1ae449646339966 0x294e00a882c8e93 0x1d2255dc0a901a5) (w 0x32cc3198309060e 0x1bc412a8cda8c67 0x1e9452e8bbf064e 0xaac41b88350f1e))) (q (q (w 0x1b1c35c89448e93 0x1b5c2bc85cb0e92 0x21c4472834b166e 0x16942d384c7115a) (w 0x1bc40548a9c9967 0x29741628329064e 0x212c42287910f46 0xd2c2d385a51966)) (q (w 0x131c45688e50556 0x2d2403b82269967 0x1c743c0876b0236 0x66c05485790e76) (w 0x2cdc1948327048e 0x2a243d28bbf058a 0x1bcc42c88570f22 0xaac1a584c71966)))) (q (q (q (w 0x1ff2659c87111ca 0xc0c48c4cc1802a 0xde4319893b1966 0x18ce265853d18ea) (w 0x42a659c7670235 0x268a66dc16f02ca 0x1ae44e54cf58d72 0x18cc4d189490c46)) (q (w 0x2bc08d44cb8996 0xf244ef40af82d2 0x1dbc0d980c7090e 0x2efc16286ef0a8e) (w 0x1ef452e859b096e 0x226446a890d0f22 0x148c4258845136a 0xd2c2ba8d01166e))) (q (q (w 0x31bc1c5838d0556 0x18ce58386f28793 0x21145548a5d19a2 0x2c1e2ba8b371096) (w 0x2cdc680cae30de5 0x1bca685c5650b36 0x1e5c52e88511a06 0x2324480886b0f1a)) (q (w 0xde42638d0b111a 0x2462464c4cb18ea 0x342a681c6c70a5e 0x2324687c93f06f2) (w 0x3052464c4cb18ea 0xc044644c158aea 0x23262658c751a1e 0x3422687c51b135d))))))))) (q (q (q (q (q (q (q (q (w 0x252468c894917c6 0x344e08185d697c7 0x31d426588c917c5 0x23262ba87788997) (w 0x4c00b80151041 0x6441db4be391d6 0x246c691c3451a33 0xde446488510e52)) (q (w 0x349623282a69193 0x246a693c6a30c86 0x232649988c9061a 0x34a642b8a890ef1) (w 0x27f2695c65b0dad 0x3640ae4d2d88ba 0x34c62658c769a5f 0x348a699c52f0d8d))) (q (q (w 0xac46454d3586f2 0x254435c8d309917 0x132c63a895f1192 0xe341c589dc8997) (w 0x232635c89508717 0xd3436b824b064d 0x34c6291892c869b 0xc243638a1f1989)) (q (w 0xd0466a4d37925a 0xaac496830919b2 0x34dc2d285a70a7a 0x31bc69883790de2) (w 0x335610b864498df 0x31be48c8c6f1195 0x1774086875f100d 0x34c604d8097012a)))) (q (q (q (w 0xde4678c2ab19e1 0xd2459d4d37860e 0x4e459a4b3b8556 0x23e4460899f0a5e) (w 0x16942d383071a6e 0x20dc3c78ca29a73 0xc2c2918b35019a 0xaac69c89451276)) (q (w 0x29a2637cc6f1196 0x148c64e88370f1e 0x328e491892d14d3 0x327269cc46313f5) (w 0x23e4460899f0272 0x169c65183071a6e 0x277209cc5cb0b4a 0xca41248279196a))) (q (q (w 0x32d41c586f1065e 0x1e3c3d282c5068e 0xc2c59a80cd106e 0x24ec2ac810f1232) (w 0x239443888ad128a 0x169c2d285cb0272 0x4e62af82ab0b2a 0x232a124c3491831)) (q (w 0x26d209ccc6f0272 0x166c49f899914d2 0x20f44048c7a865f 0x4e419788ca868f) (w 0x31c0b68a9c8273 0xaac1628329064e 0xd263118918865f 0x26fa124c2ab0491))))) (q (q (q (q (w 0xd04194438b8c3e 0x1564087837914d3 0xaac311893f0b0a 0x1e942cd85950272) (w 0xc2c29786c7106e 0x1ed254eccbf0692 0x30c41948c198f4a 0x24b4637c2ab0682)) (q (w 0x16142ac810f06f2 0x166c54e89c9136a 0x1b1a09cc1390b2a 0x2ec06d4347868e) (w 0x182c4d34a9d829a 0x328e2178642993b 0x34de2ed845b0bad 0x156a69dc1ed0c19))) (q (q (w 0x4e44654d3d82fa 0x34fe31189468273 0x2bd26a0c4050c15 0x3b427e4d438396) (w 0x2aa45fc83489a8b 0xc04646434990b2 0x14f46a4c9451a8f 0xd2609c83490992)) (q (w 0xa7c06987530f15 0x934089811704de 0xca419383b5058a 0x311c1bc834114fe) (w 0x1e9442c87910556 0x24fc42f872910ae 0xd245fc84c90c46 0xd2609c88591552)))) (q (q (q (w 0xde43a9c3411861 0xd2454d89449a97 0x166c1a48d489537 0xd2609c84c91536) (w 0x148c54dcc470d8d 0x216455486231276 0x21643c88b809a93 0x25144cf82ab125a)) (q (w 0x353605783289703 0x4e41a48d491701 0xd246a4894519ca 0xc00241398272) (w 0x1600184c70992 0x1d22001c0030791 0x2a2459b86d70af2 0xd26263834b106e))) (q (q (w 0xd241e4cbf91231 0x18b43798a9f0b4e 0x22b443888e50a7a 0x212c5548d028693) (w 0xd2449f8565166e 0x1b5a1a4c1390c46 0x1e445448a3f0bf6 0xd2c1a4885910ae)) (q (w 0x188425643498272 0x18b613c8d10898f 0xc261a4830919d1 0x25140028c3f1a11) (w 0x1bc431686f2800b 0x1e8c52e8329064e 0x2c1c2ba8b37108a 0xaac0028003133e)))))) (q (q (q (q (q (w 0x34a001c9450696 0x339400140058e9e 0xe18489450272 0xa09ccd3d0aad) (w 0xc9a184c4cb0e16 0x1e9459d82c51a0e 0x31bc3db87b50f22 0xaac18383411a96)) (q (w 0x1bc448888d90a7a 0x24bc37985a7153e 0x14f41bc83091a8e 0x329411343498992) (w 0x34c3a5877b0e1e 0x1d263de88028c5b 0x44c08b829b0c59 0xca46a583b50366))) (q (q (w 0x2efc1628c9b064e 0x217c3c887a50e52 0xc04379885910ae 0x26dc2cd83790682) (w 0xd2418488d9113a 0x279214dc2ab0992 0x12d427a43098a6e 0xc04678892e8693)) (q (w 0xa6c38589a106f2 0xc63080030996 0x132e1818cf08537 0x159459b462d9232) (w 0x2cdc5cc85d48e9f 0x9401382c88ef7 0x2c1e25f84f4915b 0x2e0642887291a45)))) (q (q (q (w 0x34c2001c6b90005 0x23e42ba80cd0a4a 0x31be4ed82c498c3 0x347a64dc3071649) (w 0x348468588851182 0x31861838c610556 0x326c672c9db166d 0x6cc68a4c9b8aea)) (q (w 0x15425d8cf70236 0x1ce44ee87810ed6 0x212c3c888ad00fa 0x1e8c19382790652) (w 0x22a447082ab108a 0x318464686f280ab 0xaac64d83071a16 0x318649188ad8696))) (q (q (w 0x2a7c378816d00a9 0x1e8c52e83290de6 0x31842ba8b37108a 0xc1bc8d0b115a) (w 0x15614d834b0556 0x18b214dca890f35 0x154001893b06f2 0x1563c882c48007)) (q (w 0x3ba0d2c1a50c61 0x51c2eb462d814e 0x6440694631831e 0x318666b8b36915b) (w 0x214459b857519e9 0x188c4e5886b0f2e 0x2e642ec4c8d9292 0x20641808c8c9733))))) (q (q (q (q (w 0x2552001c0031292 0xde468c48198b36 0x326e0018c76991b 0xf8e1e6846707c5) (w 0x20245b68d131999 0x1b62674c7e90fe6 0x23221a7c57b069e 0x189449948c98aea)) (q (w 0x33d61868d3499e3 0x1de442887291236 0x24cc63a8c9b1192 0x134a001c00312be) (w 0x16c3f04c758ad2 0x340e2f387e29937 0x341e01d803709f1 0x2c92684c5e10ed9))) (q (q (w 0x29ac3b84b258606 0x34463d488509a17 0x344e42287bd0a8d 0x89a53dca7b1089) (w 0x3332123c19b048e 0x287c1624d158a2a 0x14a629480cd166a 0x1bba50fc4b70a91)) (q (w 0x19e43064d198b5e 0x16be2d78acc9a3f 0x348600a8017007d 0x34c606182af0589) (w 0x34f616b827b05b1 0x1226244817313b9 0x13526a3c17901f5 0x15ac533c2c514ce)))) (q (q (q (w 0x27ec2444d498696 0xc5c17244898076 0x179415687e29a9f 0xd6e1ad8d2a9aa3) (w 0x1dba4fac1b913e9 0x1ba695c5e5055a 0x15642ae815b08d2 0x355622a83dc9aa7)) (q (w 0xb0a6abc3990669 0x97419e4d598d62 0x282c3cd4d5b866e 0x2cc26aec2d71417) (w 0x186c4a44d5f8a2e 0x156a6b1c9c11ac3 0x15845974d658252 0xfbc4ef4d67896e))) (q (q (w 0x1a43314d6987da 0xd5c36e4d6b80d6 0x168445f4d6d8cb6 0x35c60bd83a29adf) (w 0x21126b9c4990ab5 0xf5c4fb4d758eda 0x2b4c2eb4d7787b6 0x35ee2d58ada9af3)) (q (w 0x145c0668b7116f5 0xd541624b71896a 0x35fe30d87fc9afb 0x1c3a6c0c3031015) (w 0x21ba6c1c5e30bca 0x20b26c2c5950b22 0x17d42694d878d8e 0x2afa2faca630fc6))))))) (q (q (q (q (q (q (w 0x188c3fe4d898cf2 0x2a242fa86d49b17 0x363629188868beb 0x363e3638a8b164d) (w 0x1bc26c8c2370c89 0xb0a6c9c38f183e 0x2db26cac1bf06a2 0x2db26cbc149028a)) (q (w 0x365c1db8143027e 0x116422d8b749b2f 0x366628a8b6c88b7 0x306a6cdc30b0a51) (w 0xddc665438d871a 0x367619f88469997 0x35226cfc76d1069 0x190419e4d49819a))) (q (q (w 0xb626d0c12f0aba 0x3ac27b4da393e6 0x345e2d18d169b4b 0x2426a4c4b71a91) (w 0x2a2c6684091846e 0x36a61e184369b4f 0x2c826d5c64f108d 0x14543634dad8ede)) (q (w 0x1eb638e87ac9b5f 0xdc46d8c10f066d 0x36ce2cd86f30a92 0x13e26dac52f10dd) (w 0x2426dbc6c716fa 0x2a408c409188f2 0xb5c0b886f29b73 0x3341ee43918722)))) (q (q (q (w 0x11e3e0872d008e 0x1b5a6ddc66d0e7d 0x14944054c6f98de 0x36f6008800d001e) (w 0x2cc25d7c527175d 0x1fae06685170fd6 0x15cc2bb83510911 0xb5c69e8ccd09f2)) (q (w 0x27cc5478b31058a 0x1d743ad8a630f1e 0x8406684b5020e 0x64415482f110d2) (w 0x122643d80e70a3a 0x20ca598c0fb0a19 0x212c5934d3d8d72 0x370616287911b7f))) (q (q (w 0x370e1aa80cd0aea 0x3435b882f1a7a 0xaa41788011001e 0x11fc6964d3d90f6) (w 0x842c886dd0bba 0x644297886910c6 0x27740488c329a5b 0x15e444789fb025e)) (q (w 0x1fe419a83371a5a 0xdc41b9837b06fa 0xdbc1618c311682 0x8436883550192) (w 0x21a4431806500c6 0x64415482f10576 0x202441b878f1512 0x2cd441f8729107a))))) (q (q (q (q (w 0x34f4416852f10f6 0x18e008800f001a 0x155c3818479173d 0x27ec2dc833513ba) (w 0x7c19f83510fee 0x14a42b085730aee 0x157c35e88870912 0x21a4431802100ce)) (q (w 0x34f441682a905e2 0x228c1be837b06e2 0x21ec1b987f906fe 0x3c0088063105e) (w 0x16545124067801a 0x228c03385910123 0x20b443d837106fe 0x44031882f1a7a))) (q (q (w 0x20ca033c00d001e 0x43406680c98d7a 0xa5c10587fd03f2 0x19c16a83bb0396) (w 0x2ab43948063105e 0x20d441e883f13e6 0xbc2978191166a 0xc7415482f10056)) (q (w 0x34f4416887b0576 0x18e008800f001a 0x1c5a033ca8b15f9 0xb427541f987ae) (w 0xdcc371402d8062 0x2a941db420b85e2 0xd4c65e44898d8e 0x6ee0dd8d1c8a53)))) (q (q (q (w 0xbc41be80eb05ad 0x18c43740eb8552 0x15ce1aa83b480c7 0x1b8e11b839b0679) (w 0x2c9a3fbc6171059 0x8dc19e4aa59512 0x32f62ba8b26973f 0x122268ec575166d)) (q (w 0x34b628d8353031e 0xed269ec1e30c25 0x9361a882c3049a 0x371625b856b09a9) (w 0x2db41ed8c7d01a1 0x39c0748d9717ba 0x18c43d88690042 0x7c6c2850698fb))) (q (q (w 0x298c5448d6d18fa 0x33442ba8523106e 0x1afc360882f110e 0x21dc008800f001a) (w 0x21ec16b80e100c6 0x371e35d889a98fb 0x31f6031887718fa 0x21da6e4c56b0db1)) (q (w 0x1b1a6e5c0630d76 0x20b46c6c6c11b1a 0x31f43db8aa91b96 0x21dc008800f001a) (w 0x363443b4c7d80c6 0x20fc6e6cdc700c6 0x18c43b8c7d0f42 0x21ec17d8dc698fb)))))) (q (q (q (q (q (w 0x31f46e3c06310ee 0x20bc2ba8d8498fb 0x20b436088870d7e 0x3403188770d76) (w 0x30326c2c011001e 0x1a2433d8c33047a 0x221c2918d850e06 0x1aec360882f105a)) (q (w 0x18c43b80650d7e 0x1fe41bf88a306e2 0x3c43d8c7d06e6 0x134a606c00d0022) (w 0x1cdc531871707ae 0x36342918659106e 0xd641ab86bb105a 0x8400686d90daa))) (q (q (w 0x21a44318011001e 0x1acc6e3806310ee 0x21ec60682b3056a 0x212c5548dcc981b) (w 0x371c0318877181a 0x31f63608832981b 0x44007800d181a 0x221a606c06310ee)) (q (w 0x157c0168d858aea 0x21dc35f882f181a 0x34007801100c6 0xedc0c8886e805b) (w 0x2a242ba86d8981b 0x1afc4178afd106e 0xb4287806310ee 0x3c0068dcb105a)))) (q (q (q (w 0x21dc63e887b0022 0x34008800f00c6 0x1a2433d823c98fb 0x15d42eb85950e06) (w 0x2bf441e880900ca 0xb428786bf105e 0xcd41d78dcb105a 0x1fe41bf88a306e2)) (q (w 0x44007887b06e6 0xcfc3608887001a 0x196031887718fa 0x1afc41786c11b09) (w 0x3c008806310ee 0x20dc54486d5001a 0xb42878dc70d8e 0x1afc4178dcb105a))) (q (q (w 0x3c008806310ee 0x11fc256487b801a 0x6442c8847f8bba 0x1b1c41e880910de) (w 0x20b4016850f1b8e 0x27ec3ee86d31b96 0x841ab887b0cb2 0x21dc35f882f06b2)) (q (w 0x34007801100c6 0x372c416862110d2 0x18e008800f001a 0x21ee15a84bb0fc5) (w 0x3032451cd8b1059 0x1b1c41f872900c6 0x194016850f1b8e 0x3c0068dcb105a))))) (q (q (q (q (w 0x9c41da402d8022 0x67c0cc82c280c7 0x18e13d806280cb 0x1b5c0ccca890f69) (w 0x5940b386f2833f 0x1a442de870282cf 0x9ee25a84f884e3 0x188c43981e50421)) (q (w 0xac01786171126 0x31f61778c0d805a 0x11246c2c67d0c85 0x1aec6c088209b17) (w 0x3c0068c7d1136 0x165c27b489b8022 0x30344164c7d897a 0x44006800f181b))) (q (q (w 0x36362d586f29b03 0x36026e3c3990dfd 0x1acc5974d818d72 0x1fa44058dcb9b86) (w 0x226c2ba8b271096 0x1aec4108d81110e 0x221e007800d0022 0x221c6c0c6b7105d)) (q (w 0x221e007800d0022 0x30326e5c5751b95 0x3c0068011110e 0xabc156870e910f) (w 0x1a9a431c8630042 0x1bc2606c4a5052e 0x16cc5664dcd8cce 0x374607c82ec9b9f)))) (q (q (q (w 0x44007800d1afd 0x35fc18c87f69aff 0x3c006802d110e 0x102c28647f78022) (w 0x12f42cb84f49aff 0x6fc1654dd387d6 0x6340864dd586a2 0x218c39687330092)) (q (w 0x135c1ed83d907ae 0x33443480210d66 0x109c34e8612831b 0x7c41383ff041e) (w 0xbc26b84b50c42 0xac008800f001a 0x298c01681e50062 0x1cbc0248ace8057))) (q (q (w 0xac1ed83d913f6 0x298c3c7818d0a52 0x21cc06688690042 0x20b444d86c68043) (w 0x3401688870632 0x82015c011001e 0xac41b883d155a 0x344398319105a)) (q (w 0x226c0168011001e 0x863fb8893110e 0x340078dcb1b01 0xaec0fa831f0022) (w 0xbe44d8021110e 0x1e5c16583551b01 0x6f418f802f0fda 0x3c006802103ea)))))))) (q (q (q (q (q (q (q (w 0xaec443889b0022 0xa744244021819a 0x1ed441b802b0ffa 0x841a88dd50f1e) (w 0x226c008800f001a 0x1ae418f4021819a 0x193c4148679158e 0xb4008800f001a)) (q (w 0x2aa435c8d868057 0x226c008800f001a 0xc642589e6805f 0x224c443802b005e) (w 0x20ba015c2bb0fee 0x84419802b0d7a 0x860068011001e 0x30c2015c17901f9))) (q (q (w 0xc54451402f86e2 0x340108877062e 0xb44438011001e 0xb63478d908043) (w 0x28fa010c02110dd 0x36d4416418d99ca 0x44007800d0d72 0x44007800d1066)) (q (w 0x36f4010400d8042 0xc64367400d801a 0x4607c82e6801f 0xb1a010c0e7020d) (w 0x1fe2163c1b9055a 0xaa41558831177a 0x1a760068041007e 0x185c40086790c1d)))) (q (q (q (w 0x183e00680410086 0x1fde1ed83d713e9 0x175236ec3550db9 0x12d45d247fd8b42) (w 0x96e12d823a90c7 0x1852120c24104d5 0x179c3b748698cca 0x21ce0a7813290df)) (q (w 0x21de18881910911 0x113a233c4670899 0x16ac377488788d6 0x33e439780489127) (w 0x6441638dd5021a 0x34037489b819a 0x228e0068a0280df 0x28024fac00d184d))) (q (q (w 0x3443f4a01801a 0x10e006804290ff 0x10246dc00d11b5 0x340444041801a) (w 0xfe006803e8113 0x172042c00d0109 0x3446f405d801a 0x21e006808691bf)) (q (w 0x2842501c00d1871 0x346614a11801a 0x2e960068d20959f 0x2c1a006c00d1aa5) (w 0x22cc1764b078782 0x36e0ab80da984f 0x30e60c785770bad 0xaa4661c2f105a9))))) (q (q (q (q (w 0x5c009880a99cb 0x1daa405c8e3002a 0x2db23e9c4390fa6 0x14440678c3915a6) (w 0x34866b9855899f3 0x1c5a6a9c5f71ab1 0x25c26acc87b0566 0x27725eac98317aa)) (q (w 0x1bc454f816704ea 0x1b1c2e783b69ae7 0x212c4288aa90e52 0x17342e584889b03) (w 0x36066c086d90913 0x5400980171061 0x5044fe4d8791de 0x12ac2ea85d70952))) (q (q (w 0x36460f1860c8957 0x28f408c82b70fc5 0x1d0c4ee876b0e2e 0x2a409d827f0e72) (w 0x287c379848702d6 0x32a251ec7d90a8e 0x56c0374ca98986 0x27fc5004db588ea)) (q (w 0xfca4ffc63d04ce 0x168437784f50916 0xd841b1806e8917 0x375e11c86489b7b) (w 0x176a279c6b309e5 0xc4c4714dd9895a 0x2e160f28b848627 0x238c60488ef05da)))) (q (q (q (w 0x13ec07086f306e2 0x1b1c41a8a5d151e 0x27421583e70626 0x185c2d089070146) (w 0x156a189cba90e22 0x6641db47118262 0x376e3ee84ac9753 0xb1264dcc9b0959)) (q (w 0x4c419d4ddd8696 0x37860c485d69bbf 0x284a6f1c44b0aad 0xd1436b4de586fe) (w 0x2a3c52e8a989bcf 0x3942da84f69533 0x37ae13e86f09bd3 0x291a6f6c1ad0679))) (q (q (w 0xb6a523c0a30142 0x15fc36c4def85f6 0x13da6f9c3591be3 0xb126fac6f302de) (w 0x50c1db4df78552 0x1fcc42c8ade9bf3 0x6c45c688e29bf7 0xaa467281cb041e)) (q (w 0x1e44050809d05e2 0x1aec4754dfd8f3a 0x1ae447d8dfd1bff 0x380e35c88fa9c03) (w 0x380442c4dfd9bfa 0xdfc37888ef06fe 0x2bac4774e0191de 0x10ac1ff88fe95d7)))))) (q (q (q (q (q (w 0x143c28d890711ee 0x2aa436386170c42 0x243c17d8aeb10b2 0x23bc051809d1c02) (w 0x23dc55f88fe95d7 0x185c310851b120e 0x1b7c3864e018d8e 0x28c05086ab0d4e)) (q (w 0xf3c20546df8dd6 0x38162cd8ada8817 0x2bac33286c50dbd 0x8540d482128dbf) (w 0xc20d4c0a1013a 0x3812018c37f1bfa 0x37fa6fec56515ca 0x1c2c32689130062))) (q (q (w 0x1b7c48786ab0d4e 0x28c0508aeb0cca 0x186c483403191de 0x2e5c4f346df8cf2) (w 0xbdc0de82a906aa 0xc4473864d1bfe 0x323c1dd470b91de 0x5242bc85cd06ae)) (q (w 0x1b5c60e8adb153e 0x2a2452e87290daa 0x380441b8835107e 0x198c36f870b121e) (w 0x17c43380610c9a 0xbdc1bf88a50126 0x244c477803111ce 0x1b7e36f86a68127)))) (q (q (q (w 0x239c04980a30142 0x2845bb470b8062 0x85c37448678146 0x1b5c31b833f068a) (w 0x1bc442b8a891036 0x1c2c48585e110ce 0x204375807f0756 0x24c48988ef06fe)) (q (w 0x193c36f890a8dd3 0x28448980930dd2 0x24e01888e70146 0x1b7e42c87f31999) (w 0x239c5a686b70125 0x144465b40318062 0x23ec65e8be28127 0x1adc35c86bb1226))) (q (q (w 0x1ba6040807f0106 0x238c385c3031b95 0x244c5f1884b0fd2 0x20c35b86bb0dd2) (w 0x2c7203fc08100fe 0x185c4738907062a 0x27435d890f0c46 0x275c47b40818142)) (q (w 0x185c31088e7120e 0x2c3447340838c46 0x20c4878b731722 0x2d5c0d481c68143) (w 0x241c30d88e70632 0x204041890f0142 0x1fc701405f80be 0x241c3568ac680ff))))) (q (q (q (q (w 0x188c30b831311ce 0x17c47f807f121e 0x93c14f40318062 0x118c22e85dc80bf) (w 0x94412b83bc80ff 0x13d460986d48103 0x20e2d084b50aea 0x1bc2050c5750da9)) (q (w 0xaa441241a98e56 0x39c52888fe8627 0x2bcc48b46ad81c2 0x72c57946e98062) (w 0x291a412c031122e 0x229648788678e12 0x239e01889170c42 0x219e0188867122d))) (q (q (w 0x1ab447dc2a905b1 0x23fe17c8d328d5b 0x27cc35686c111d5 0x23bc17c88ff106a) (w 0x243c47388f7104a 0x2e1437446ad90ce 0x1ab6433890f0d5a 0x1ba601888f3122d)) (q (w 0xfe429c83e50859 0x274030860b157e 0x239c47b86c50146 0x245c374868b0d5a) (w 0xc448b88a50062 0x245a04ecb3900c3 0x2743848031161e 0x2e4a018c031122e)))) (q (q (q (w 0xc403089070d6e 0xef4139829e8063 0xdcc5ac4061876e 0xc601888e2813b) (w 0xd7a051c2390c89 0x13cc5bd42738f5a 0x1ab61bf8ce489e7 0x2b32374c34b0dad)) (q (w 0xbcc16247ad8b4a 0xd2c6374825819a 0x212c674884e90cf 0x15d46d386d4914b) (w 0x239e1cc82e491c7 0x23ae2cd85650ba9 0x1c8a477c18b1689 0x23ce1aa872385e2))) (q (q (w 0x310a47bc57517b9 0x167c27a48ff8712 0x1d8e3b187ec920f 0x26844e680931359) (w 0x243e00a8ace9217 0x25ba489c031156d 0x21fa48bc9710d6e 0xc40098017002a)) (q (w 0xae05e802a948f 0x200255bcb05148d 0xc400a8013002e 0x2b3605e8d469003) (w 0x102a0d5c1ab04b5 0xa24675425b892e 0x69612581a48817 0x1852125c3c31aa9))))))) (q (q (q (q (q (q (w 0x1a146c84acf8d16 0x120e1e3848295d7 0x2332586c3031b85 0xbcc5b848cd9122) (w 0x2c761558d48961f 0x1fda59cc03b1ad1 0x1ac46ac47f7804e 0x2d1625e8c668d63)) (q (w 0x16362c6806b0b1d 0x37922c7c2a9161d 0xc44874b0f85f2 0x2d365868924921f) (w 0x243a5abc0f90a0d 0x127c28242918522 0x170438087030d92 0x2e9436682e896b3))) (q (q (w 0x5400b801311b6 0xc41d0839f1226 0x2dce0bf8a2a96e3 0x24ba5bbc2850425) (w 0x1ae44d08b7b8996 0x2e1635d86b712ba 0x10a4215846d07c9 0x2e4630d894688db)) (q (w 0x1adc4df82e50632 0x5c009882e9727 0x264a5cbc031002a 0x282c5094c678c32) (w 0x284c5a581069417 0xaa407380cd0322 0x1412647c2f10a22 0x163c4974cb787f6)))) (q (q (q (w 0x3336189892e8b1f 0x2e5a674c6930dfd 0x1adc3808b590b86 0x170434886fc96b3) (w 0xe741a0898299d7 0x33a61cf8ce89a8f 0x1adc1cc8b851305 0x12dc5494b8586e2)) (q (w 0x16e406689b7058a 0xbc42c789ad125e 0x2b842ca82a90bbe 0x1aec4ae86b91342) (w 0x1b1435b8b85122e 0xfb43d08a1c8b1f 0x14445e186b507de 0x12dc6d64d49896a))) (q (q (w 0x26b42dc89b70ac2 0x2f4c4c182f11a92 0xdc448888d9113a 0x33326aac5950552) (w 0x26b425a86b50f42 0x60c6aa8b970b82 0x355615483710bbe 0x31c0ea855f19f9)) (q (w 0xb542ac81b9037e 0x26dc3918529058a 0x167c3cb87a114d6 0x352435a87710b2e) (w 0x236444e84b50a22 0xbc415485df1222 0x141c29b8c6699fb 0x5fc0bd8cfd135a))))) (q (q (q (q (w 0xa4c3438b9702be 0x163c4e28d550dfa 0x245c1b886b91342 0x1adc4ae86c5170a) (w 0x323c497458f8d76 0x1a1c37e85c1135a 0xd044c1839b172e 0x245c2c78d4706e2)) (q (w 0x1ae44d086c5170a 0x163e35b86bb12ba 0xc6419e81ad03e1 0x260c5c982e7170b) (w 0x257415482ab12e2 0x2e5c0be81810d76 0x2cbc4974b938d6e 0x15845c9877114d6))) (q (q (w 0x26b42df84b5136e 0x12843448b59172e 0x26842c786ff0e02 0x177c35d895d0d72) (w 0xdba2c7c6b7137e 0x8dc5004a6b82ae 0xc0c5ad4a018062 0x7841724b59819a)) (q (w 0x6446bc8b2e96b7 0x11cc2c94b938a4a 0xdac2ae855702a2 0x163e384858e88e7) (w 0x33f64ab870b1251 0x4c5d24d479336 0xdcc6914d558062 0x246c4a68d5985f2)))) (q (q (q (w 0x2f40994d699296 0x369e03485929af3 0x15742ab81510265 0x370e6ba86d49b5b) (w 0x11a42274dcb896a 0x10340bd8bb89bcb 0x1c0434086871456 0x257c4aa87091452)) (q (w 0x13d42ca85a10b2e 0x144425a87bf07ce 0x1aec35c895112a6 0xac44a54bb98062) (w 0xac46e14dff929a 0x2552701c94d1c03 0xca421785410aba 0x21143d38a310db6))) (q (q (w 0x1d1c3b6876f103e 0x25344a582b1068a 0x193c1ce817b0742 0x1a1c5c3895917c6) (w 0x1adc4ae8ae10d02 0xa4c33283710d76 0x1b6e30c894e8a83 0x2c8a703c61912ad)) (q (w 0x1bbc2a3827f090e 0x382652e87bd0de6 0x379a705c5171235 0x2b8c4654e0d9512) (w 0x2532708cde71c1f 0x232c4a64e13866e 0x1bc4ff80869c2b 0x112c22181290262)))))) (q (q (q (q (q (w 0x182c4ab49ff8062 0x386613283349c2f 0x27fc322829316ba 0x2f8c0378821046a) (w 0x4bc22484430896 0x27fe01881310252 0x1aec35b836f0669 0x28a44af4b5d8466)) (q (w 0x1aec70b89590cce 0x15ac2ab89549c37 0x257435c89510abe 0x244a70ec6bb0d6e) (w 0x60c306860b093a 0x38862178a309c3f 0x2572429c8531651 0x232635d86b71192))) (q (q (w 0x1adc4ae866510a5 0x388e46485950d76 0x1aec35b885312b9 0x2552712c8c90b2a) (w 0x2afc2dd894f16f2 0x212c42787e91772 0x1ae44a88be30daa 0x232435b895d0c9e)) (q (w 0x255c711860b093a 0x389e35d8e250cce 0xc4108aab1299 0x1aec2e485c7080a) (w 0x2bac58d8289093a 0x182c70f8e270116 0x389433389570c1a 0x388e35d895f1c46)))) (q (q (q (w 0x370a712ca5d174d 0x6740eb8cf705a6 0x1dcc1f386070c36 0x14dc4ee87430a0a) (w 0x214c4a781730b4a 0x255c4a986191b9a 0x1994342863716be 0x178447488751162)) (q (w 0x212c409826d1c46 0x211452e884d103e 0x1ae44a885750daa 0x1adc4ae864f12be) (w 0x1b45ae41738d76 0x2f42c98dad0086 0xfdc2ab855d02a2 0x166c282850712aa))) (q (q (w 0x214c1b8842f12a6 0x199c6e68a3116be 0x213440f808b1c46 0x15d436a884514ba) (w 0x257432786b912a2 0xb4e35d895f0d6e 0x204e55f8bb90c15 0xb4c5af853712a5)) (q (w 0x213c40989570cce 0x15d436a884514ba 0x193c4af86b912a2 0x5cc35d86b712ba) (w 0x1894575893282e7 0x5cc4a7861912ae 0x4b405f41738d76 0x77c10842d381ea))))) (q (q (q (q (w 0x1b34202804d0086 0x1b3601885070a1a 0x113c33283cf1c35 0x156421784691462) (w 0xb4c36681790aba 0x24cc58b895517c6 0x6c44a980c1096e 0x2f7426d84d30c4a)) (q (w 0x203c3f4881f0bfe 0x1b54290884b109a 0x193c2f086290aea 0x5cc71186b712ba) (w 0x1ae44a8894f07b2 0x28b459446cd8d76 0x1564217855f1462 0x2b8c6f34a2d8aba))) (q (q (w 0x1b347034b5d974e 0x2062366c6bb129e 0x25442ba8853145a 0x199c35b895d0d72) (w 0x5e44af89e512ae 0x5cc28283fb17c6 0x1b3429b85070d76 0xf9c70d41739c46)) (q (w 0x144442980830cca 0x5cc4a985750b42 0x1ae44a8895f1c46 0x1adc4ae864f0c52) (w 0x14dc12d41738d76 0x141c286855d0d9b 0x12d425b895312aa 0x2f8c2a0817f02f6)))) (q (q (q (w 0x1c0434086870d12 0x1c2435c89511452 0x252a2a0c6bb02e6 0x1bfc4a68b711c02) (w 0x2f8c25b868917a6 0x16e42e085c312aa 0x193c2f086b912a2 0x232438486b712ba)) (q (w 0x5ce35d81730a82 0x246c0c88cd71651 0x23242ca86b712ba 0x150435c89510a22) (w 0x1aec0b989530d76 0x252c1cd8e0282e7 0x25742e08b7117c6 0x60c46486bb0d6e))) (q (q (w 0x2296452891a8a83 0x191424c828b17c5 0x1aec0b989590c86 0x16e44aa49e58306) (w 0x150425a84b712a6 0x150635d86b912a2 0x23242ca88a50da9 0x257435c89510a22)) (q (w 0x15044a986bb0d6e 0x255c2ef89e50c9a 0x1aec38486ff1c3e 0x9fc09f8c4a8a83) (w 0x175c3ca816f0206 0x2db40498b5f1586 0x1fcc52e8a991012 0x212c422884f0fd2)))))))))) (w 0x22c425a86d50a22 0x165447486b912a2 0x25742a0895f1192 0xb7c6bb0d6e))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,139650057699387),(2,14647093112288856678418),(5,15089733908562725355524),(6,8191340760960827867280),(7,1153058408301519017),(8,968378385838825631),(9,927837191354343568),(10,927837191689978000),(11,927848737300267152),(15,963876983758012502),(16,693273021577830176428665282580),(21,14362566807),(22,1062978720179380399),(23,1441256888145977369),(24,145),(25,106663500726279),(30,106663500726409),(31,106663500767378),(32,106663836401810),(33,109414427410578),(35,960664442732669702551944470537),(36,145140367032329),(37,11275468937),(38,13422952585),(42,15532428756830967447572),(45,15089778950057228369924),(46,8781708647608557986005),(47,1369127825113989160),(48,96725281459813916304801824),(49,1441184869865873447),(50,11363464596172608692259),(51,209465085984823),(55,112161730035856),(62,14942214005766452543494),(63,1585326998124339232),(64,1441211807900737568),(65,38388006945220047791628358),(66,106663500832914),(67,106664373272722),(68,113812473921682),(72,140204712640607),(73,1540300897388240918),(78,1396148323836420118),(79,1319070),(80,208915598770261),(81,1071986469458370723),(87,1270064574820999191),(100,1139517369225461844),(104,10182836931263069331474),(105,10182981046451145187346),(106,10182981059645553156114),(109,103915929641106),(110,116560313409685),(111,116560313417877),(117,1396163716932083743),(118,10256632915856673923090),(119,10256777031044749778962),(120,10256777044239291965458),(125,100066162565266),(126,117658348609682),(127,117659959222418),(128,117659959279767),(132,16643334161),(156,120960977551519),(165,126033911165968225795260436),(179,210015244001311),(183,9187550528021465849908),(185,16710983732),(198,4612100382032457539620),(201,97318457409704),(202,1319068),(204,3121473),(207,176480005750844),(210,1342132618984276011),(211,124825206662251983023669283),(212,4686036005154961473596),(213,102266259726501),(221,12629004730224578821920678820347691012),(227,98967590576290),(228,98967590600869),(235,10846928735012546469922),(236,10847144912193109418018),(247,819750800968704162),(248,1035923583082487970),(249,1035927981531652258),(252,119989023854011543407607812),(261,1441184320042999840),(279,1071986469458256035),(288,4787228079226556281432398798028962),(291,1342130966160039973),(292,11363613216609780801565),(293,1459212463790161989),(294,96725429042773705840017453),(301,126457461932231),(312,1148547112294277310),(313,2515206976177037316018260806860804),(317,12617969311019002544150),(328,131405465313438),(333,3121463),(335,1369121227842879528),(339,114912791199944),(355,1387139475112747028),(361,986406526565646483),(382,819754099503210553),(388,1121523315708190921),(393,11437373172956055117849),(407,1925044882429983957060518835195988198909772343714011807750),(419,544987237864374289),(420,12617996333166656921670),(422,114859537981652103437107245),(423,208915598368797),(429,208915598319661),(436,138551150198964),(437,14228742341),(453,1135033558257049641),(454,210015244214303),(456,115463853326510728799469599),(466,139650796044470),(467,1040435979809480854),(484,1693445826988646440),(485,126034132625999394608021571),(490,12544200349672429690947),(494,11953868503918762827842),(497,13624737989),(498,116561924366530),(504,12027664488512367419458),(505,12027736546106405347394),(506,986402131338100931),(516,963883583378350274),(517,102266125508775),(518,1035945575865442498),(530,65289853509026811628535944),(557,12544182334724164427853),(563,981897982089142466),(566,7969948313477736579208),(568,130306155331784),(569,1135029166586626245),(575,871611340931051095933804150816),(576,210015244394575),(577,30830375736082308503060484),(580,4464539958933763620920),(581,63477574189989474574814636437068644418),(583,125732343947000001010942022),(597,32154429945816230233684603901816223710809642024964),(598,1513254010252525640),(601,121510263562434),(611,1513276000686424140),(613,382840057146810393),(633,56830784599541612548205444186784448537),(660,11363577186163293044765),(672,1148554810150871092),(697,11806479191216153337904),(710,138553297944788),(711,140204444532860),(712,66526762467353),(724,12618036867212637823055),(727,1720444883556851791),(758,1896074272699867186),(762,126035128795223068785655858),(771,13208440772759499882534),(775,1058452575932792953),(790,10256777031044749778965),(792,1585318751786737685),(793,14094429484876976554046),(797,7343049350197241128486661276581930),(827,14905469169396917846062),(846,9408713264989821378611),(854,1396185707164639270),(856,1032561981787847661557481783300),(858,237501088940082),(870,9187514495933093601479),(877,109963243216948),(878,1711436585126035509),(879,14130629347210840154134),(880,12986931216839938138173),(881,1148547110146531482),(884,1711436585125765173),(898,1148557009912447198),(901,1531292598487392281),(903,14351864145614343290884),(904,990912328102273171),(905,14499438098204019703812),(906,118780098034396914232901636),(907,14647012050793696116740),(908,14794586003383372529668),(909,14942159955973048942596),(910,14794631044877875544068),(911,15089787958356128956422),(912,229256563884124),(913,1387141674270367780),(914,3481897),(915,9150620958301275152491),(916,3547457),(917,210564866080828),(920,3350793),(921,14315015698961427202052),(922,517250301749835605489713145393023891324932),(923,14610163604140780027908),(924,14794640053176776130566),(925,14942204997467551956996),(926,130869614444426742494085140),(927,14351918195407746891782),(928,116561655308372),(929,14610172612439680614406),(930,126941269766614630185648198),(931,233103042428978),(932,2892123),(934,3219733),(935,1711436583984914485),(937,1441185969578876953),(938,3350805),(939,3252503),(943,3449113),(944,819721658540924933),(945,2793753),(946,3186971),(947,3219739),(950,227055728476210),(951,231453774987314),(952,235302065684530),(953,3252519),(956,208915598639163),(957,37782400265222568704172085),(958,3219755),(959,3285291),(964,3285297),(967,3416373),(968,3449141),(970,12617996333166656397331),(971,3547445),(972,71939609207815877536702489),(974,3449143),(976,3547447),(977,3383611),(978,3416379),(980,3547451),(982,210015244574799),(984,106663500726277),(985,2629943),(989,1724912746170351648),(990,3383643),(991,3514711),(993,3252549),(994,3187015),(996,3252551),(997,210563054059570),(998,3187019),(999,3219787),(1001,10441334570166161858626),(1003,3514715),(1004,3416411),(1009,229254751731762),(1011,3468402264857574285337),(1012,3449173),(1013,227807264501303328064137478169),(1015,128656686538949),(1017,3449175),(1018,106663500726289),(1019,210470662604424519479910858758),(1020,873800593164091450),(1022,12987079835627641561168),(1024,1035941175671111782),(1028,3514721),(1029,113261375897624),(1030,3416421),(1031,3449189),(1033,15828427942407398039604),(1036,981883683336871988),(1037,3416427),(1039,3481963),(1040,873797294629208116),(1042,93090424327065194845323289),(1043,900826588974825544),(1044,1053948976305422442),(1045,1144020968852832382),(1046,1116999371088609400),(1047,1135013769598091388),(1048,873798394140835894),(1049,954869784503271508),(1052,207266465562718),(1053,12080996517),(1056,3800452668132514504777),(1057,4612172455021604470804),(1059,4612231013361833705528),(1060,1441184869328953369),(1065,4686036005155968368732),(1066,130857655943341),(1072,169328750534697),(1073,314465182982266350483381043225),(1074,981884780365406231),(1075,37782916625420250870333460),(1076,127006881923183),(1077,11363757331797856657449),(1079,1896074273907949618),(1081,851282594758877330),(1083,544983937584693273),(1085,1878054926387961875),(1087,1071983717927633042),(1089,1117010367412379700),(1091,1067481768373346498),(1093,16644751449),(1095,8043654203535315148893),(1097,1720444884026613847),(1099,7896080250945638703193),(1101,31060344489173134911379908952382594646057523658756),(1103,14362288217),(1105,1139532216457855120),(1107,1071986469458288813),(1109,12215189561),(1110,10182981049200192692242),(1111,16644636761),(1113,122609909031058),(1115,1144036915261587631),(1117,1720444882952609847),(1119,1720477324451766366),(1121,208915598762043),(1123,1144042956669296749),(1124,16710869044),(1125,210015244501051),(1126,569483248557709473859642834972),(1127,1035950524204638402),(1129,1585318752055590937),(1131,122609909285015),(1133,972895730032459922),(1135,1071985917487710352),(1137,563016481123246136),(1139,1148520721666203814),(1141,12987079853769784754256),(1143,193141617416390632146481496068),(1145,1387177408398270500),(1147,1531292598621872196),(1149,11437233557519181594646),(1151,11437553315291949621286),(1153,981897980142665818),(1155,12617969311018801291334),(1157,103372529658065006959230998),(1159,113261375971486),(1161,113262516822174),(1163,100063880609846),(1180,109962438058024),(1255,136353804877913),(1256,100067638714425),(1257,117661166936153),(1258,819747499278802998),(1259,1040449724912951465),(1260,1071986469458452675),(1261,3121461),(1262,14462598659850004201478),(1263,1582191371073917402547305542893572),(1264,2089281327771555914135819929124868),(1265,986402131136774339),(1266,9187550535176009801780),(1267,208915598770229),(1268,1720444884026351671),(1269,1148538865957069002),(1270,1148547112361484495),(1271,12433456811741953523718),(1272,1148557009912447166),(1273,3383607),(1274,130307899752592),(1275,1541626551262151142884897198227460),(1276,1062978719374139562),(1277,14499483139698522718212),(1278,1582216129875072045039775274549252),(1279,71032472490597289571868724),(1280,1071985916682657967),(1281,8781708629464333967504),(1282,3137877),(1283,10330573027183562006550),(1284,140754603040958),(1285,1764723158218520291320311362822164),(1286,1117014767607267417),(1287,1071985918763180234),(1288,8781708627813455855760),(1289,93694961032856553415655449),(1290,999920078253678739),(1291,140204713033918),(1292,140204713033950),(1293,1148548761293119647),(1294,3456755716564354659121853792878012350811127812),(1295,12765570287955625025562),(1296,140754602934479),(1297,140204712902863),(1298,140204712902846),(1299,1630363545428901930),(1300,140204444598494),(1301,1076469725167599760),(1303,563010433742094389),(1304,1630371791967707210),(1305,129208120066218),(1306,1071985917487964323),(1307,2711877),(1308,1342104578082299938),(1309,14130485216627453763609),(1310,312071340344536793053234263152011549192619384494931972),(1311,11363757331797856657444),(1312,2449691),(1313,127008023060646),(1314,1121496924677259414),(1315,1071983718733037726),(1316,968391031363518614),(1317,1531273906991308805),(1318,38387453335714659312222246),(1319,3137879),(1320,1040449725718405270),(1321,614080526323379183558149144696),(1322,1387141124581662725),(1323,117270416679571600038821892),(1324,208915598630972),(1325,1148538315932745878),(1326,3383679),(1327,3137913),(1328,207266465562686),(1329,3416405),(1330,13909259411126936551492),(1331,1866199586675567109017255218135060),(1332,11584834533905645584410),(1333,1135011022027194517),(1334,824258248953872534),(1335,210564597612600),(1336,228706539470904),(1337,187475256262750),(1338,36573400640615597048528916),(1339,15436029957),(1340,1058467972921188506),(1341,209465488818238),(1342,226507516215352),(1343,1387175209643450404),(1344,1030031402612367521627907743794),(1345,210015244476478),(1346,170978017976361),(1347,1040432681274646678),(1348,3416445),(1349,3121529),(1350,140754603008190),(1351,3383639),(1352,1058466323385409690),(1353,169881123831858),(1354,1531272257656758277),(1355,227057674731582),(1356,15237582610421116452943),(1357,1693452427213086808),(1358,12080865429),(1359,210015244378174),(1360,1144036913717887150),(1361,232760535926521445027263594516),(1362,229256563753013),(1363,38387195198408261932539974),(1364,3449209),(1365,986392784549527699),(1366,3514649),(1367,113944505377854945593835528),(1368,235303609237560),(1369,14094897809207826440224),(1370,25691961333322777471893529),(1371,1071983718397493406),(1372,2531609),(1373,10182981046451346538517),(1374,3137889),(1375,130857387614409),(1376,1153061707843354831),(1377,210015244443710),(1378,1148521271623344282),(1379,130857387352233),(1380,3121493),(1381,169882935853116),(1382,12215083159),(1383,1148547113099509926),(1384,38387195198408261932490814),(1385,2892117),(1386,1558296054712688666),(1387,94905288805022433649508378),(1388,210019539738711),(1389,210015244501047),(1390,208915598630965),(1391,210015244443703),(1392,140204444573918),(1393,3137917),(1394,210564866211932),(1395,188421),(1396,15973802023),(1397,15503581353),(1398,130857387237539),(1399,11437733460926311882802),(1400,93700532710676800060448818),(1401,17114652838),(1402,130857387212871),(1403,1040432681274597526),(1404,6789194548878142365832),(1405,15503843526),(1406,206716306915383),(1407,228706539470903),(1408,1531290399598616581),(1409,206716306907189),(1410,130857387548873),(1411,12617996333166656790595),(1412,15436677288),(1413,693273021061321334668216442900),(1414,562996686222671897),(1415,11437553330685045260313),(1416,1153048512159940783),(1417,1071983718196175011),(1418,8523395679381676687504),(1419,15503909071),(1420,130857387286691),(1421,15503581347),(1422,309512516130751096919064748057),(1423,136355481845859),(1424,38365611197765780921311502653806152128594427559940),(1425,274854729019061305799199555590),(1426,11363577188362316300313),(1427,208915598639157),(1428,208915598762076),(1429,103366958029716727928602697),(1430,1585318751787155481),(1431,12544200348022960726041),(1432,8191322751510791831698),(1433,1724930340504141856),(1434,1693419986250801177),(1435,1711436584052023349),(1436,2089303612203088261587729672962052),(1437,11363460092572981239833),(1438,208915598762037),(1439,11437260579666835972118),(1440,1441182670104338464),(1441,8818439988574923710608),(1442,2556458485534353883641903864349976313585440539251493093380),(1443,242664660703714292890232872985),(1444,208915598762044),(1445,2547993),(1446,7895769460785814085682),(1447,93694961019345754533543961),(1448,1711436585058926652),(1449,117571246064808974679588868),(1450,206720602153048),(1451,999917878961954975),(1452,10330573044777358663702),(1453,855785096552505513),(1454,572025879535648827),(1455,210015244632151),(1456,70730278001249820706619546),(1457,70730351788226115544826010),(1458,206716306890777),(1459,127006882062499),(1460,1071983718196240547),(1461,12986931214640377749529),(1462,12544200349672563974164),(1463,1121496923871953046),(1465,1076469725167542416),(1466,12544200349672563974212),(1467,7047484994707095077000),(1468,1531274456948449353),(1469,9297717506236813369397),(1470,3088727),(1471,1585318752055656473),(1472,14056981968208919986201),(1473,28413151358217949630881817),(1474,5050889501158213557734320394002586),(1475,15705358435),(1476,232759326963731764562383650841),(1477,227057674731575),(1478,93090424309049696622772249),(1479,1585318752055631897),(1480,138549740404839),(1481,3468402263757861330969),(1482,139649252049017),(1483,1135020367473262716),(1484,1715923141249335328),(1485,4612109407375801679904),(1486,37782326334113491792052265),(1487,1058450378587496602),(1488,14056914439506498437162),(1489,70730351788226115544768659),(1490,7600842271575050961040),(1491,210015244632123),(1492,1715905546915610656),(1493,140754603008222),(1494,140204712976606),(1495,12544200348022356516884),(1496,70730351788226115544473747),(1497,122060220710935),(1498,4612100383681657872406),(1499,1040453574143418569),(1501,15772475590),(1502,1148520721598955670),(1503,11363464597822077575204),(1504,1582161660512826952449269436645382),(1505,29622150964808873643917362),(1506,8707827083075684679856),(1507,116561655160916),(1508,9150512897751291920504),(1509,1153061706769293471),(1510,102266795630643),(1511,1153061706299465897),(1512,1153061708312830127),(1513,140754602647727),(1514,767598993546580010801077567526),(1515,1396148323836420134),(1516,1396148323769196582),(1517,1053944575775555645),(1519,106398090095398386175434784),(1520,572023679237136409),(1521,927840490963058740),(1522,1053942376752324662),(1523,1720444882482872351),(1524,1891580569281298461),(1525,11585127268431583174682),(1526,1040435979876753577),(1527,126458065264724),(1528,981901272838471763),(1529,954873080286339156),(1530,1058459725174702275),(1531,1148548761561784510),(1532,206716306628633),(1533,1058450378654703779),(1534,200569863221943473470368251910),(1535,1720444883825385566),(1536,1153058408234557624),(1537,208915598770267),(1538,70729171056983362311127202),(1539,855787295844130979),(1540,103366625961301252495564825),(1541,103366625961301251488899097),(1542,130857722060849),(1543,1058450378654703791),(1544,1058467972921286749),(1545,3121495),(1546,119860995530845),(1547,12617996334815991488582),(1548,2629947),(1549,210015244238879),(1550,210015244181535),(1551,11437481256048577101871),(1552,8043735249083731468372),(1553,208915598319645),(1554,1067481766225600674),(1555,8228211731660604227730),(1556,1932095923363184672),(1557,1004407183126257823),(1558,1135019818724262044),(1559,1135028616360861876),(1560,1441185969645985817),(1561,5030616996283617418923328731283516),(1562,126458199482454),(1563,777497073694332478412865028122),(1564,1585318751787196445),(1565,11806479191216354689072),(1566,11806479189566885912624),(1567,1117012562744901725),(1568,8781713157803979694253),(1569,11437260581316170539046),(1570,139652608213087),(1571,98967321780281),(1572,12617996334815991488534),(1574,3137851),(1575,3088699),(1576,102265856663610),(1577,139654621102206),(1578,981902378591313972),(1579,136353804517462),(1580,136354877866025),(1581,12544200349672429731917),(1582,1531272257522516045),(1583,117653717565525),(1584,37782400265222567294836768),(1585,28317832031714857941190544562782150670487830790150),(1586,116554205945940),(1587,138551887888487),(1588,10441154401987918348292),(1589,136354072313897),(1590,1878054926186668085),(1591,37782916629923850497703956),(1592,136353670299732),(1593,126455112474726),(1594,102762052371028396944760900),(1595,136351522816052),(1596,1148549309102055482),(1597,193520355442705),(1598,1540281106246066198),(1599,123875410563966681466545386598760192196612),(1600,1724932538856071223),(1601,10219793473103403728900),(1602,1703885825068828578298268649308164),(1603,21103076649220553042591711637287256068),(1604,4685954936513512489010),(1605,11437553315291949621270),(1606,11806488197316097802265),(1607,3210116308882340356121),(1608,11437260581316103315494),(1609,3137857),(1610,116561655046231),(1611,1932095923363184720),(1612,15121652085187000624538223610226065412),(1613,200569863221943472370722406404),(1614,1071974372346740822),(1615,9371986440819572383945),(1616,1585381974108504152),(1617,130857723322443),(1618,1878059874593038386),(1619,1747441190875791432),(1620,14647124667723489001476),(1621,116561655005225),(1622,14351949740946371952644),(1623,12175328514744127152194),(1624,841859679646281564475512995892),(1625,14499546182396724600850),(1626,14499559723433250127876),(1627,999917878962151625),(1628,116559507824724),(1629,13355938164155175510058),(1630,208915598581813),(1631,138555109474428),(1632,510089935508051612032952303656),(1633,11437260579116945915942),(1634,11363577187812761837597),(1635,1896069325031907378),(1636,1825538196356770724629394328084501),(1637,1441184320110108703),(1638,93701048737641097364693045),(1639,17614096474918247351157474233877225490),(1640,206716306890808),(1641,14094897809208094949455),(1642,130857723322411),(1644,36573400640615595303673875),(1645,84628054283738580041015304),(1646,122060556427291),(1647,777493448171761139395330531378),(1648,16643727445),(1649,136355146301539),(1650,1396149973036736550),(1651,1866199587280140699289012062797844),(1652,1153061708111470767),(1653,1153061708111732943),(1654,1144014369366466619),(1655,1144031961552691283),(1656,98967321387060),(1657,31057891141779388018424301542543539786455239933956),(1658,11806488233050225582105),(1659,14499523693536048365572),(1660,3468402264857574285341),(1661,1071983719337238694),(1662,12544821897001226256469),(1663,128654940856372),(1664,209465488687166),(1665,1878059875398467634),(1666,1703910586891928834940339568640004),(1667,1540279456911474695),(1668,227056332455986),(1669,187473309876274),(1670,12544200349672429494291),(1671,1144031961552986201),(1672,3121467),(1673,14056842373115293614154),(1674,12618117933655130808342),(1675,12986922207441593032735),(1676,1720444884026613839),(1677,12617996333166656446483),(1678,1711436583582261301),(1679,15772475558),(1680,120960977592474),(1681,11806479191216354689049),(1682,114912791191752),(1683,9445804952208748953800),(1684,210564866080827),(1685,231452701007907),(1686,4464503913093911715869),(1687,66498779238544706291056787),(1688,11363464596172608577555),(1689,206716306653209),(1690,11806488233050225704985),(1691,1585318751787130912),(1692,118780983586204341577580548),(1693,130857387352239),(1694,1071983718196175017),(1695,138549740404857),(1696,130857387614403),(1697,130857386434599),(1698,56830135562433993278825028779537268754),(1699,12544821914597103476838),(1700,1148621784032353830243593430835855448751521796),(1701,1441221703706779673),(1702,6369374840931900075437193016082455),(1703,1121500773102297254),(1704,229253677752355),(1705,11363685296194319745077),(1706,113261375897751),(1707,1148521271623344298),(1708,1441220604195168281),(1709,104466155413658),(1710,153522700824964436900500914196),(1711,12544200349122673680409),(1712,139649252048999),(1713,139653413142654),(1714,990912328102273181),(1715,1531273906789720089),(1716,11806753976772442693684),(1717,138554371817629),(1718,208915598639149),(1719,1720477324451766359),(1720,860289795624386715),(1721,970660447901263577446470516742),(1722,209463542431794),(1723,1724175665335251888982071854546948),(1724,837756402579759255),(1725,1720444882751512631),(1726,11363757330148387864596),(1727,69521425950597087592202390),(1728,4612231006213263294520),(1729,1751954682080706564),(1730,129758144356554),(1731,927841590474686518),(1732,129208120172745),(1733,129758144454863),(1734,1720444882751512638),(1735,4612231004565740650549),(1736,130857387286697),(1737,115463853326510728799469615),(1738,1387139475112869933),(1739,841895944026646574139248672797),(1740,12544330956260780974100),(1741,4464494904794943995929),(1742,6973432276343333781560),(1743,207264519176242),(1744,72241988691608263229661343),(1745,15237262836703147900950),(1746,103366625961301253300871199),(1747,1135028616360984749),(1748,12175256455500821782597),(1749,4612231012812077891640),(1750,8191340768108593004690),(1751,1693419986183954488),(1752,104466222637083),(1753,945890769034245210116815806546),(1754,1067474620406661264),(1755,36573253062157757671997462),(1756,10404224882845128286229),(1757,963155738054457713162245505030),(1758,918838240383246480),(1759,230905831194677),(1760,37782326334113491792052244),(1761,4612172461069388365874),(1762,12544348970109601751060),(1763,1153061708312830135),(1764,1711436583985127484),(1765,37782916801080429829070898),(1766,1720444883825385534),(1767,1720444883556819023),(1768,968378385771577503),(1769,12618036867212637823049),(1770,1387139475112828948),(1771,1062978718233223331),(1772,871611340894139587890317426720),(1773,1765455589385273416),(1774,93091900062088041737895956),(1775,986391685037899923),(1776,12986931216839937875993),(1777,1058467972988494019),(1778,1053963822665654466),(1779,208915598770235),(1780,103367843446410118131081241),(1781,1720444880805027879),(1782,855786744746107034),(1783,11437526295343385591830),(1784,1711436583582269469),(1785,208915598581789),(1786,945889557857503962288917987359),(1787,11363464596172743024660),(1788,11806335076028345942045),(1789,188574767702071),(1790,572025879401291831),(1791,837769598329061427),(1792,37782916801080429493313591),(1794,210015244476471),(1796,562167573798011413349219853654847337398278),(1797,810696867033292852),(1798,229256563884091),(1799,209465488687163),(1800,572025879401316411),(1801,7010609523705957007412),(1802,14094150240809358442548),(1803,1071965575045759028),(1804,855786745148817573),(1806,1121518366562689076),(1807,130857387679935),(1808,1630414673927848043),(1810,227057674862651)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457315,get4 s2457315 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457315 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11640b383d917f9 0x175466985d709a6 0x23a435c89511162 0x1bbc379827f1192) (w 0x1aec2a0895f0b2a 0x2294292891a914b 0x212c3f486b912a2 0x211452e884f1012)) (q (w 0x1adc4ae88c90daa 0xde44a648a58d76 0x16dc2dd8be31402 0x254445284b712aa) (w 0x254c0b989590d72 0x2974379837102de 0x165446486d5108a 0x1adc4ae854112be))) (q (q (w 0x1b2c106416f8d76 0x2534452c0030d4a 0x15041448281046e 0x5bc32686451076) (w 0x28b635d817312b2 0x1b643bc833f1c25 0x252c56d88571512 0x23242ca86cb05ce)) (q (w 0x25744f2854112be 0x2f8c0be81810d6e 0x19343218499145a 0x1aec0b9895902de) (w 0x2e2e5c5884496e3 0x165419b833f0db2 0x25742a0895f1192 0x2f8c0be89e50d6e)))) (q (q (q (w 0x19343218499145a 0x1aec0b9895902de 0x253469488ba9773 0x257c46485951772) (w 0x1aec35b895d0a82 0x1a9412c81928a83 0x15044a582e70632 0x28b45f1818116e2)) (q (w 0x190c32289e50932 0x5cc4ac816f0c9a 0x644614416f8d76 0x246c42e85250a83) (w 0x254433d895f0dde 0x1aec0b989590d72 0x5bc33288c90b2a 0x6040c182e682df))) (q (q (w 0x27965c586d49193 0x2552516c0031299 0x12446924b71896e 0x255a5dcc6a31717) (w 0x2a025eec6bb0db6 0x32b41c482b10fc6 0x236c19b8197129a 0x5fc399800d1296)) (q (w 0x4dc09180f901ea 0x964226806f17c6 0x1a8c35284b10502 0x254445882ef0d96) (w 0x177c47488750d72 0xfec2838ae112be 0x5bc29b850507ee 0x1adc4ae865b0cb2))))) (q (q (q (q (w 0x5cc4ac864d0c8a 0xb5a365c0310d76 0x27a442c879d05f2 0xcf44a683890562) (w 0x5e40bf891b1296 0x19fc3208be301f2 0x2564570895f0cca 0x141c07086bb02e6)) (q (w 0x5bc29b850507f6 0x35a40cc87789853 0x3d446d8239129a 0x141c0b9895901f2) (w 0x1adc4ae857502de 0x312e35c86bb12a2 0xa044a6820d0005 0x312c5f182370512))) (q (q (w 0x30a432286cb1076 0x1aec0b9895915c2 0x14dc28283f707f6 0x27a2365c64d02de) (w 0x8e425b894d1902 0x252c2ae88db12aa 0x2f8c07c817901ea 0x190c32486650cfe)) (q (w 0x1ae44a8864d0d96 0x2564570895f0bbe 0xfec28386bb02e6 0x5bc29b850507ee) (w 0x29744f4894c8d97 0x252c46d88450472 0x387407c80f50daa 0x199433f864117c6)))) (q (q (q (w 0x2b844af86b712ba 0x141c35d817312b2 0x2dc46e149e982de 0x1ae44a88e1d0aba) (w 0x5bc2ef86b712ba 0x9f43a14b718d76 0x1c5c16e86f1153e 0x12ec25c879d14ba)) (q (w 0x1b546e1884b108a 0x312e2ac89549853 0xac4614855f0ad6 0x8e44a68c298712) (w 0x3d44a588db032e 0x22c40af80f902f2 0x23a443a86b912a2 0x257c2ef86b712ba))) (q (q (w 0x1aec0b9895915c2 0x32060b7850701c2 0xac45b8863f1149 0x208407b80bd1296) (w 0x8d41448281129a 0x27a46408be3046e 0x5cc4ac8ae11076 0x22960b785070d76)) (q (w 0xb7454f8c1d13c1 0x211425c879d14ba 0x157c36a8dc31096 0x254405280bd0ab2) (w 0x257447488750d72 0x2b844af85df0d6e 0x1aec0b9895902de 0x91414f40a581c2)))))) (q (q (q (q (q (w 0x1f419583b90f16 0x16940c887a30e52 0x384442288510b4e 0xb941b88de7068a) (w 0x6bc0e481f50632 0x2f456688db03ce 0x257c47488b1021e 0x9b428386b712ba)) (q (w 0x14141fb891b0cc2 0x2b8429b867f0c8a 0x1aec0b7817312b2 0x134c15c871493d3) (w 0x2925b8ccf71b86 0x208407b894b0712 0x27745b88197056e 0x2974404838d19a6))) (q (q (w 0x211442785250fd2 0x15642af86d51096 0x2544458891b13d2 0x257447488750d72) (w 0x2b844af85df0d6e 0x197c226826d0a0e 0x229433f864b0c8a 0x14141fd83f70d96)) (q (w 0x5cc4ac853702de 0x3419d40a58d76 0x1134052894d13fe 0x191432586610cbe) (w 0x22940b989590cfe 0x14141fd83f70d96 0xc429b86bb02de 0x25340cb8c28814b)))) (q (q (q (w 0x5fc4a5833d11b6 0x57c07c817901ea 0x1b2c45280a517c6 0x141407083fb07ee) (w 0x22c45ee85370a0e 0x23a443a86b912a2 0x255c2ef86b712ba 0x25640b78ae112be)) (q (w 0x2552052c6bb02e6 0x25442b58e1d0892 0x256435b895d0d72 0x1b2e0b786bb02e6) (w 0x82601882090095 0x5141f7865b1935 0x1b5436c87fd07b6 0x20245ba8b6d09ea))) (q (q (w 0x21743f487f31512 0x144425a885910ae 0x22962ba85a11082 0x190c4a689ff066d) (w 0x193419f832312aa 0x1b5436c83d7147a 0x1f8c191cb7516da 0x177c4588a631512)) (q (w 0x14442d08575096a 0x2d7c3328ac306e2 0x21d44748957114a 0x1adc4ae86b912a2) (w 0x25640b78ae112be 0x1aec052895302e6 0x116c56486d493d3 0x1c7c3f084ad0cb2))))) (q (q (q (q (w 0x27a440287fd1a2e 0x2b0c5af8dcf0ce6 0x16842888841114a 0x255c05289530aea) (w 0x21d435c89511162 0x5bc570895f11d2 0x1adc4ae817312b2 0xc8c2fa40a58d76)) (q (w 0x19e447488751162 0x1bbc3f88a8914c6 0x1fcc42c86f306e2 0x1ae44a884b509ea) (w 0x25740528bbb07ce 0x5bc570895f0d6e 0x15d435d817312b2 0x1ae44a886b712ba))) (q (q (w 0x1ae44a88e0b0d76 0x149c48d43238d76 0x2afc4a786b912a2 0x5cc4ac80a50cf2) (w 0x2804516445b8d76 0x2b844898be315d6 0x256433c860d02de 0xc8c4a98b1702e6)) (q (w 0x33c238fc0a50d76 0x141c07a88db03be 0x2eec202860d02de 0x29433c8abf129e) (w 0xc8c4a9817312b2 0x213a38fc71f0d76 0x246c32686d50a82 0x116c35c89510aea)))) (q (q (q (w 0x1adc4ae832312a6 0x1c7c3648d270d76 0xc8c4a98b17157e 0x2940b989590cf2) (w 0x5fc05f43238d76 0x340ac83370a83 0x21403789ff0ab2 0x964205844d17c6)) (q (w 0xf3c2328289035a 0x5bc32186450d4a 0x2eec24986790c1a 0x1aec052817312b2) (w 0x204c427471f8062 0x25742af86d508e2 0x2eec24986790d6e 0x5cc4ac864d014a))) (q (q (w 0x2c6c41048138d76 0x1564091812717c6 0x5bc1e7844d1026 0x27d40528bbb0926) (w 0x1aec0b989590cbe 0x116c65848138062 0x16ac25b8953157e 0x4843f4855d12aa)) (q (w 0xa24205884b17c6 0x204c70e8a330daa 0x1c7c326866113ea 0x257435c89510926) (w 0x5bc570895f0d6e 0x256433c860d1776 0xc8c35d80a502e6 0x77c00144938062))))))) (q (q (q (q (q (q (w 0x16844a982d3010a 0x18fc0ac833b129a 0x15742ac800d079e 0x257c2cd89550246) (w 0x18345dd816f15c2 0x1a8c4fa86610646 0x256405286790926 0xb4e01886bb02e6)) (q (w 0x144c42587e916e9 0x254c4a786d507b2 0x2f8c58b83fd0d96 0x1aac326828305a6) (w 0x1ae44a884930d46 0x18345dd86b712ba 0x2940b989590cf2 0xdfc16e42d38d76))) (q (q (w 0x18944998ac71296 0x1fa43ce84d30d66 0x18340e586d51096 0x116c35b895d0aea) (w 0xf64364850701c2 0x16844a98abf129e 0x5bc570895f05a6 0x256405286790646)) (q (w 0x1aec35c895102e6 0x116e07a808485bb 0x191414481ad17c6 0x101428382dd0c9a) (w 0x1b242d08953162e 0x2b844af832305a6 0x19e43068bbb02de 0x1aec052817312b2)))) (q (q (q (w 0x5be310894e814b 0x5ce052862112b5 0x255a169c61712ad 0x2944ad86171c3e) (w 0x1b54608895485bb 0x5b46dc43239806 0xb4a249c54d0a8e 0x1b2e052895b0c16)) (q (w 0x2944ad83fd05a5 0x2944ad86cb02de 0x15940878c4a82df 0x1e943bc83290abe) (w 0x220a365c3451512 0x1b1c070850f0a0e 0x1b2c3cd883705ae 0x252c4a682fb0562))) (q (q (w 0x2944ad839f0736 0x14bc48d471f86e2 0x2086052895b1027 0x257438f816f17c5) (w 0x1b1c365883682df 0x25344a582b105f6 0x20840b7839d0742 0x25741b880a512b6)) (q (w 0x1b2c4108a7082df 0xbec15880a512b6 0xe741d0894d1296 0x5bc149868717c6) (w 0x25741b880a512b6 0xe841cf8be282df 0xb4c5d6816e8d97 0xb720b7c0a512b6))))) (q (q (q (q (w 0x3420b7c16f0df6 0xbec4a542dd9906 0xc4448d471f92b6 0x1b1c052895b1107) (w 0x27a640980a512b6 0xb4a4ffc0a512b6 0x256c149828f19f6 0xffc1694b71814a)) (q (w 0x2f8c0c1817f0a1a 0x2dc65b880a512b6 0x29740b78ad912bd 0xcea5eec9ff106a) (w 0x19943784c118252 0x312e2ca86f29853 0x2dc65b88bdd12a5 0x2dc65b88173129d))) (q (q (w 0x155c5eec4970c15 0x20dc5448b290abe 0x1bcc2ca866516e2 0x25743788dcd12ae) (w 0xdc44ff883514ba 0x1bcc40c816f12be 0x27fc41a8a5d06e2 0x2062640c16f12be)) (q (w 0x32044ac86430892 0x1bcc378866516e2 0x27fc41a8a5d06e2 0x2dc240cc16f12be) (w 0xdc437985950646 0x2064326883514ba 0x20dc544816f12be 0x182a191c95d13fe)))) (q (q (q (w 0x25646e689570cca 0x20d452e86f10646 0x5bc4af837113fe 0x155c6c689549903) (w 0x3204203849712a6 0xc8c4ac8dcd12ae 0x206432686d50abe 0xdc44ae86f30b2a)) (q (w 0x20dc544816f12be 0x2dc44ff883514ba 0xdc462585568647 0x20d452e816f12be) (w 0xc8e19186e713fe 0xc8c373ca8312a9 0x29740b7895f06e2 0x2dc2191c9ff106a))) (q (q (w 0x36144ac481995f6 0xdc440c89571b9a 0x20d452e816f12be 0x20661918b7113fe) (w 0x255c561840712a5 0x127c32189591b9a 0x257c1b883231032 0x27fc41a8a5d02de)) (q (w 0x373470b432396e2 0x29740b7895f06e2 0x125c24d89ff106a 0x1b9a40ccb710646) (w 0xc8c40c89590892 0x27fc41a8a5d16e2 0x5be1b8816f12be 0x1c0a191c1791af1)))))) (q (q (q (q (q (w 0x6c07e46e78d2e 0x2066045808f0812 0x8f24ffc0f705d9 0x1132223c01d088e) (w 0x1fe2226c497079e 0xc400a8013002e 0x2dc628c8b2a95f7 0xc8a615c1831855)) (q (w 0x296c2ab8c4b82a2 0x320e24d8c818aba 0xba43088b730c19 0x5c6604b738062) (w 0x15d45944c9b8062 0xdb60ad836c9963 0xbb2660c0311b79 0x2f2266bc6ff0522))) (q (q (w 0x2f2601885bd0b7e 0x294e018801714a5 0x1ba678c3031a61 0x345e01885870b06) (w 0x2bcc30583fd1225 0xff43094d258d02 0x2782694c6831a4f 0x36ba698c4b90976)) (q (w 0x1ba6bcc4b51b3e 0xc4515406f8062 0x136018804c9457 0x228a025c0310095) (w 0xc458a48a38062 0x27d601889f4962b 0x5a5a1c0311685 0xc400940178062)))) (q (q (q (w 0x5601880148027 0x280a46fc03111bd 0xc45084a038062 0x2e960188ba49423) (w 0x36d2006c0310019 0x185c63940318062 0x1bc454f8b2298e7 0x2d243278ba09647)) (q (w 0x309c3814ba18bc2 0x10c44fe4c278732 0xd9c1b2806e9b0b 0x8d611a801486cb) (w 0x2a4a1b3ce251089 0x2962549c8610bbe 0x186c4d34d9f9512 0xe7c3734db5927a))) (q (q (w 0xc4417d891c9b73 0x373e18c804a9b7b 0x1e743b785e91439 0x35cc0a18d38943b) (w 0xedc4f38b2704a2 0x1edc42588590ae6 0x110c037414386aa 0x9462ac85570252)) (q (w 0x36bc56183b10bad 0x213c5548a5d1012 0x15d42d0884b108a 0xecc5998ac29a73) (w 0x2b0a1d6c5a1075a 0x29744048e038dc2 0xeb46d78835107a 0x16842ba8d390db2))))) (q (q (q (q (w 0x1a1c6aa43ad8a36 0x36ea69ccbd30dfe 0xa8c3534dbb8cde 0xe643814e078cfe) (w 0x1a5434b8d549c17 0x7b41cf82e49c27 0x386e5448c029c2f 0xd146918d9f0f69)) (q (w 0xca42af8cdc9b3f 0x5400f4cdd8ef2 0x10a00fc0170026 0x387620284070026) (w 0x64a711c31517d9 0x98e35586a304c6 0x389634186851aa9 0x52713c0f70a19))) (q (q (w 0x38a625081830526 0x20ae00980171055 0x38ae0c184a10526 0x1852716c2850d51) (w 0xa443084e2f880a 0x38a67148e2a9c63 0x3742715c355076d 0x38bc01f4e338742)) (q (w 0x38cc17689ff1c26 0x389c2e0801293ff 0x38be20280429c27 0x349a71ac44b0c85) (w 0x7747194d278d2a 0x389c2e18e129c67 0xe7c1d080169c27 0x38e60f082ec9c6f)))) (q (q (q (w 0x285a71dc533196d 0x1d9408c4a178d12 0x38fe68883289c7b 0x2c4a720c34b0dd2) (w 0x7b417689ff0a06 0x24e6311893893ff 0xcf4615825d0479 0x17046aa425d82fa)) (q (w 0x390e5db8a510b86 0xe4a63fc11318fd 0x1a2c55f43938f5e 0x391634587028f5f) (w 0x12f42cb851b09e9 0x134c25b89a49c8f 0x1fbc2ad4e4996ea 0x1e6c2794d219a42))) (q (q (w 0x5441544f38fe2 0xe141c389dc9057 0xe1e6608c10870b 0x392e322865f13ea) (w 0x3936037844311bd 0x265a727cd9b1015 0x14446324c5f98be 0x343c4e54c5f98be)) (q (w 0x343e2d089aa98cb 0x26b2728c5a1134d 0x26fa729c9cd0b42 0x1c9c4e14e559722) (w 0x25e425a89768e4f 0x27241c589469caf 0x26742f3899a8717 0x255c3a989289cb3)))))))) (q (q (q (q (q (q (q (w 0xaac56b4e5b92fa 0x264428c89aa9cbb 0xc4c149d393a6 0x5360a681329cbf) (w 0x39861d0839f0029 0x398e149828b0c89 0x39964cd861b1275 0x399e1cd839d0029)) (q (w 0x33d2734c233035d 0x14bc4984e6b9926 0x264c30e89be9cdb 0x39c61aa88469cdf) (w 0x260c4ae8861128d 0x265430c89c09ce7 0x2ee05d814c9ceb 0x25ba0a6c00312ed))) (q (q (w 0x26fa73bc30505e2 0x3f273cc9c50cce 0x39ac4654e7b817a 0x39f620080429cd7) (w 0x16dc00b801311b5 0x3a0604783a29cff 0x29a252aca5510f9 0xaac1944a698556)) (q (w 0x1432741c98112b6 0xaac7204e85959a 0x4c24c87109d0f 0x5440bd81329d13) (w 0x5ec3f7855c9d17 0x3a2c2ae4e8d811a 0x3a3e28d89ac9d17 0xc9a149c2931c59)))) (q (q (q (w 0x2fc0424d119a22 0x247a716c17f02f6 0x24c2748c97901ce 0x3a4e4d1895f1726) (w 0x3a2e00d844b1d15 0x3a564c08b3712b5 0x34461a28d11166d 0x141274bcb5f12f1)) (q (w 0x39c5da4e998b72 0x257466689709d37 0x28ac37e4ccd935a 0x250a74ec5b91d32) (w 0x3a3274fc9bb0c3e 0x16844d44e8d8306 0x1b645948bda9d43 0x3a8e009813297b7))) (q (q (w 0x260a752c37912fd 0x18944a24ea786f2 0x14944cf4ea99322 0x243c1764eab925a) (w 0xbb25d2c013174a 0xe244b24ead83da 0x26a47528ac29d5f 0x37fe5e68dfe9d4b)) (q (w 0x264a758c37312e1 0x3ace4d689bf1656 0xb9275ac22f0109 0x3ad40374eb7863e) (w 0x191275ac123025a 0xd2c1964eb9846a 0x313662683269d77 0x1fba75ec37f12c1))))) (q (q (q (q (w 0x1c0c2ab8ebf8936 0x3b0e34b8d3c9d83 0x2e940f08e7b05d9 0x39ee30b89be974b) (w 0x1912762c12d0109 0x6ba115c6930456 0x185c4004ec78382 0x190c14686489d93)) (q (w 0x2e605c803e9d97 0x2c4e5238b1310fd 0x2592766c2b112dd 0x15d44cb4ecf86e6) (w 0x265c5b889869da3 0x79c1764b719336 0x8ae115806e9da7 0x89a76ac013024e))) (q (q (w 0x89e196832904ee 0x3a5a76bc5a112f1 0x33bc4d14e97974e 0x343e68789ca99df) (w 0x25da76cc37912f9 0x261276dc9830aea 0x2f401f4ced99da 0x243c6aa82ea9dbb)) (q (w 0xd141aa894c9dbf 0xd14593894c9dc3 0x7345ec4ee38db2 0xd9e1b3877897b3) (w 0x2dd2707ce0f0ef1 0x15d44df4ee594c6 0x3ba676889ac9dcf 0x265a775cee71335)))) (q (q (q (w 0x325664a89890a42 0x3bb65ec829b0ef1 0x269a45bc08f116d 0x39a400a4eef8126) (w 0x270c31189429cd3 0x540f38e689de3 0x199c4528b5e9de7 0x3bde2ba899c9deb)) (q (w 0x24a277cc2390679 0xdfc4b54efb8322 0x39a40f480149dfb 0x127425086149cd3) (w 0xbd417588309dff 0xbae01f804105de 0x3222780c37f12d9 0x1b8c7444f03896a))) (q (q (w 0x2f4a782c5bf0262 0x2b6c4b64f078e12 0x3c2e30c89bc9e13 0x12d45954f0d9322) (w 0x3c460f082949e1f 0x23ea789c37f12dd 0x6f449d4f1581ce 0x14ac4c34f1792a2)) (q (w 0x3c6e18f82e69e33 0x271278ec64f12fd 0x199c7844f1f8bc2 0x18944a14f218dde) (w 0x15d44b24f23931e 0x264c31289469e4b 0x8b6116833c9e4f 0x142e021803f0a15)))))) (q (q (q (q (q (w 0x260a4ecc67b13b1 0x2c9c4ac4eb19d62 0x24ec0e689649e53 0x3cae1bc8cec839b) (w 0x26ea796c35512b5 0x4bc2ae4f2f9652 0x9941b74f31802e 0x3cce54c88cc84cb)) (q (w 0xcdc19d828b0479 0x3cd62ae84691982 0x369a78cc5231e31 0x111400b4da780da) (w 0x3ce622280889e6f 0x1cfa79dcd5b1a2d 0x35546bf4f3d8ce6 0x19fc5004d7f802e))) (q (q (w 0x3d0612d850c9e7f 0x294a7a1ce631e7d 0xfd40444a538026 0x356c006833687eb) (w 0x56c2348592801b 0x356c19b855d1a2e 0x28527a2c131142a 0x1bc279ac1311e6a)) (q (w 0x4bc00a4ae595ca 0x3a827a3c33d052a 0x297454b8e511b9a 0xe5c1ca8014952f) (w 0x3d262de8a209d43 0x261a79ccf3913d5 0x304c5934f4b8aea 0x3d36094836e9827)))) (q (q (q (w 0x264a7a7c44f0e21 0x345c2ac4f519e96 0x3c4e78989ca9ea7 0xc9a7aac63f0675) (w 0x15727abc34b0556 0x207c42d415182a2 0xc3c188891890b7 0x3dc1fb80429eb3)) (q (w 0x157c71085569eb7 0x2cf44ab4e219652 0x206c5448e20967b 0x3d761a983b69c43) (w 0x9421aec35d1be1 0x37e436c4df19146 0x1ca441b8a8906b2 0x8c40374df9907e))) (q (q (w 0x15ec1ac86d89ebf 0x16942d389dd13f6 0x196c1ab86d69ec3 0xcd40948f5e9ec7) (w 0x148c47c4f5f866e 0xd3c6434f6598f6 0x3d9e0098c9a990f 0x12c41f0858308ed)) (q (w 0x3d7a23bc65f0886 0x14bc4704f699982 0x3db668b82509ed7 0x2774256818b0bb1) (w 0xe5c1ca8a529edf 0x27742568b6a9ee3 0x2dae02d89fb0fc2 0xcf42dd82370025))))) (q (q (q (q (w 0x3dce0988f451522 0x38d65018e351059 0x3d4e0978d5b1ea5 0x9aa7b7c7dd1edd) (w 0xd841528231038a 0x9ae1c3806e838b 0x4a1b0c1290ab9 0x20ca1c3cf450a82)) (q (w 0x56403745418aea 0x110c6eb4f758886 0x3dde3bc897c9baf 0x3ae27bcc44b10a9) (w 0x3dee6c580150cfe 0x113a7bec35b0e65 0xd2c4bf4f7f8112 0x3cf43784f8192b2))) (q (q (w 0x169c1a78c870e66 0x19840e2434f8b4a 0x15e432c86d4838b 0xb0616084d6990f) (w 0x27d42258d171ac9 0x280c71a882d0cc2 0x26c04b85dc9acb 0x3cf62d089889c6b)) (q (w 0x3e0e4bc82ab12a5 0x3e161a083050769 0x31064fa867f1881 0x1db27c3c4b512c9) (w 0xa2c19b4f898556 0x3e3660881291f17 0xcb619683770235 0x197c6eb4f8f864e)))) (q (q (q (w 0x247c3bc892e9baf 0x3e4e2bc86d49f23 0x24a27cac2f5167d 0x14bc4974f978a5e) (w 0x3e6e28d89a69f33 0x255a7cec8551ed9 0x4c40444f9f860a 0x3e8e35985289f43)) (q (w 0x1fda3ddc7bb1b99 0x4c4194fa5818e 0xe7473380171f4f 0x3eae3bc87f89f53) (w 0x26b4774877912f1 0x1bfc7a48e609f5b 0x3ec67d5882e9f5f 0x3ec251fca3f1ad1))) (q (q (w 0x326a7d8c013002e 0x21a64dc0130c46 0x827d9c39b1406 0x230c77b4fb58322) (w 0x1bfa461cbdb1db6 0x5c5b14fb7873e 0x12d47c44b639d46 0x26b47da892e9f73)) (q (w 0x3bdc4e24fbb92e2 0x3cee2a88f3a9f7b 0x335e1cc8d3919ad 0x379c193864d19a9) (w 0x33561a28a890f4a 0xe841cf8f4914a5 0x3efe5ec896e9a73 0x362a7e0c67b0df9))))))) (q (q (q (q (q (q (w 0x1c1c7e04fc393ea 0x3f1632e8e629f83 0x27b27cec4491f39 0x5462248fc302a2) (w 0xe6c6b28f3b1e09 0x25926b2cbc90d12 0x7364bb81cd1886 0x3dda782c4690ab9)) (q (w 0x3b7a7e3c99b1dce 0x3d140424fc98d12 0x3efc4de4fcb873a 0x3f3669c86fe9f7f) (w 0x1db27e7c4750aad 0x26b44b884b50562 0x283a7e8c9831342 0x112442a4a0f8886))) (q (q (w 0x3ae476a808690ab 0x157423485589d73 0x320a5d8c0bd1762 0xdcc6c34c83893e) (w 0x252c597891c9dab 0x290408d4fd392ca 0x9bc0b08cce9483 0x3a02667c3b5076e)) (q (w 0x3ed448f4e81811a 0x25b27dac96112f2 0x126c2274fd585f6 0x25345ac891e9faf) (w 0x3ee44994fd992ee 0x250c2f3893b127a 0x331c4d54fb99282 0x379c1b98e3e998f)))) (q (q (q (w 0x372a71fc2b1068a 0x31c6ae4dcb8aea 0x33c7d24d5d81d2 0x378c76285589f4b) (w 0x155c625855c9fb7 0x3f765118a529897 0x3f7e4ce86671345 0x3f864d786671351)) (q (w 0x3f8e282825b1895 0x2102757ceaf12ed 0x199c74b4fe58b42 0x3f8c2834fe79d4a) (w 0x25d476d8fe49fc7 0x383a7f2c97912ee 0x24f279ecf4b1e7a 0x16847354fe98c4a))) (q (q (w 0x2240438b629cd7 0x1fac4984feb810a 0x132a3f5c9a3135e 0x24bc4ae8fed9d4e) (w 0x3fbe4c189a1139a 0x3fc62868e27007d 0x15642ab825b1d09 0x333e0dc8cce84b7)) (q (w 0x24da50ec4f11439 0x24c4d449378c36 0x342c2694e85933a 0x28165028bae9fe7) (w 0x2ebe4948ed90995 0x24ec4cb8e6b1245 0x35d2735c9a11346 0x3fd63bc85df0562))))) (q (q (q (q (w 0x25847fbc8a515bd 0x383a7fcc9851306 0x25f44df89c11ca2 0x23c47fc89789ff7) (w 0x16847074ff990fa 0x26844d189971ffb 0x3cf630c8f3c9fff 0x23b44b388a51add)) (q (w 0xbe46914d6f90f2 0x168442889250e52 0xde46b78e0f0ef2 0x24bc15888629adf) (w 0x35bc4b889ad1ca6 0x25cc6778ff490c7 0x218c7ff4d6f939a 0x16843f348639ade))) (q (q (w 0x1ecc67a4d6f923e 0x3b3c49d8923039a 0x352a0e6c9a11346 0x248c4a88ee30332) (w 0x290267ac9a11346 0x28fc3398247198a 0x1bc419383291ad2 0x1ca425d8dcd071a)) (q (w 0x1e443b78a5d0f46 0xd14425884510a2 0x28fe1bc8dff1dc6 0x290649784cb12b9) (w 0x3dda51fc379147e 0x270476c89291702 0x247a5c0c97d137e 0x12d45a64ff58fce)))) (q (q (q (w 0x2d36771884b0ede 0x26b472987e7125d 0x177c801cb4d2003 0x2612802c2ab1ffe) (w 0x40144bc89771ade 0x29435d855f1adf 0x401e30c8920a00b 0x2dea804c2ab161a)) (q (w 0x4024805c9cd1d4e 0x2b24385500999ea 0x247c807cee3201b 0x404e4bb90119306) (w 0x401429b9009a012 0x405605286bb0abe 0x25f44cd8baf1381 0x25da5d7c0a5202a))) (q (q (w 0x33d44bb4fff9ffe 0x25cc6768bb4a02b 0xc642ef8a3f139a 0x28fe80a82ef0006) (w 0x404280bc70b123d 0x28fe29e9015147e 0x157c6b7850701c2 0x1b3c1778b810d9e)) (q (w 0x29435d855f175e 0x35be5868930975f 0x3ff64a98ffd12b9 0x3ff67fe82ab2005) (w 0x24c44af82ab1619 0x3ff67fe89cd2007 0x3ffc7fc8c5f10c5 0x343459c84f490c7)))))) (q (q (q (q (q (w 0xe0c3f487f31a56 0x1bbc561884b0ce6 0x14442d088a51dc6 0x25e44c289831cae) (w 0x3fe67ff887d11e2 0xb2236dd0090db5 0x203c3c885ff099e 0x3b8c1a28dc31096)) (q (w 0x1dfc32682470556 0x1994339876b0c8a 0xe345d38ad70236 0x1dbc52e87a30976) (w 0x34444258845042e 0xaac314853d1dc6 0xde45bd83790bbe 0x133c6b789cc899f))) (q (q (w 0x404c267c2ab19ea 0x11a42278593026e 0x141c65b83f71896 0x1b240528fe30a0a) (w 0x2ebc2af90050d76 0x1fa435d8cfc8eff 0x26fc4cd8f771096 0x3f923bfc77f0abe)) (q (w 0x353427d4b7b9e7a 0x3d445b883eb0d66 0x1ec14f4b719dd2 0x6442ed83b9095a) (w 0x103c735892303ea 0x1fcc1bc850f16e2 0x202442b87a510b2 0x232c42f872910ba)))) (q (q (q (w 0x1d944d18ee90b42 0x1f8439d878b0e66 0x196c44288f900b6 0x16842bd85791c22) (w 0x25dc4cb8fff068a 0x3ff47fc894c80f7 0x1ee03d85750bbe 0x2dc659385df1ae9)) (q (w 0x33bc4af82ab0aea 0x337a5d7c9851346 0xde456188570f4a 0x265c4a882ab068a) (w 0x191266fcbaf12ee 0x103410b84230d3e 0x43c22482ab1d76 0x155c7fc86651bc6))) (q (q (w 0x3a5c7f3855908e6 0x211452e87a3014a 0x337c2ba8ee316f6 0x14f45d7807b0d9e) (w 0x215a03dc6bb0efe 0x12d4206c8cb18da 0x26b4729895d0bbe 0x1ec4c189a1139a)) (q (w 0x3bac7fd407b8d76 0x232a03dc07b16f7 0x196c42b8851069e 0x39043d287a90cb2) (w 0xde42ac810f15ae 0x23e446089510556 0x1b6a1a7c977110a 0x405a36dc5750a6e))))) (q (q (q (q (w 0x1ac09b844f099e 0x155c19183cf092e 0x141c28280a50ab2 0x3b8c42587e90db6) (w 0x1aec3bf834f0aea 0xaac6b7407b80f6 0x261480189a2899f 0x1aec7f786bb00f6)) (q (w 0x2b5e6b7895e80f7 0x255c1558b0d1251 0x1ec4be89bf1336 0x1540a1407b8d76) (w 0x2ebe18180cd00ab 0x218c76d85750399 0x33d617783170636 0x28b2431c31910c5))) (q (q (w 0x15d443180031ff2 0x25c2431ccf519be 0x31b4158895d062e 0x232c42c88570ede) (w 0x26b472985df096a 0x218c4c189a1139a 0x28b63b7814290c7 0x1ec3bf886316f5)) (q (w 0x7360e6897690c7 0x34d448e8bd91231 0x212c428879d0e52 0x25225bdc5750ef2) (w 0x15d45bd89731dda 0xc5c18d81cd126e 0xd3c4d141cd85de 0x253469a891a869f)))) (q (q (q (w 0x1b6c28380e1147e 0x3b8c428872905de 0x1c2c49846db8aea 0x212c3f486db12be) (w 0x7341a785751dc6 0x736431807b0efe 0x3a9c520831b1721 0x7344c189a1139a)) (q (w 0x3bac5c041cd80f6 0x1ee03d81cd05de 0x15620e6c2ab1b95 0x3f5c03584690266) (w 0xd3e00980171b5a 0x26a236dca311339 0x207c36d84b51462 0x230c425884d0ede))) (q (q (w 0x11a47eb83cf14b6 0x15742ac8dff085e 0xd3c0bd817f0742 0x3d2438086bb0b1e) (w 0x19945708b870e12 0x1ee03d8a290d12 0x157236dc3a1003d 0x35fc0bd817f1e82)) (q (w 0x35644b1477f8a6e 0x3fa44c448639242 0xac417c8b4e926f 0x248c69187b31313) (w 0x248c17c899712ca 0x247251fcecf12ca 0x5540c24a4186e6 0x2d3e740870282ab))))))))) (q (q (q (q (q (q (q (q (w 0xde46a58c931585 0x265c4d189511246 0x33bc43789c696f7 0x212c4228a5d1fce) (w 0x212c2cf8a1c90df 0xaac771877b176a 0xbe448d4a1d85e2 0xbcc5054b8185e2)) (q (w 0x2b246af42f3819a 0x282e7758929166e 0x26125a9c4c116a5 0x268c4af89cd099e) (w 0x3d24344877e899f 0x1eea3bfc6fd0e02 0x66469a4b918322 0x1adc03d4c6d8ef2))) (q (q (w 0x1d4c3d9831280f7 0x141c7ad85048627 0x26244b24c938a6e 0x143266fc9971246) (w 0x1f8a366c5070d9a 0x35d47714cf5970e 0x34465458b0299fb 0x289269ac0a9044d)) (q (w 0x26ea69cc7071a72 0x1b2c5124d4d8c2e 0x16845ff46cb9446 0x35be30b89809abf) (w 0x30e40578d1b18d1 0x24c2f485eb1d06 0x1fcc3b787a51012 0x232c42c885710ba)))) (q (q (q (w 0x12d4155834106f2 0x26ac4ad89cb1a1e 0x226446a89bd133e 0x185c4e040af939e) (w 0xe0433986f498d3 0x39ae0c585d69c83 0x15dc6734ebb8b46 0x2641de4ce7819e)) (q (w 0x35d459b4eed812e 0xc26bac2ab0aea 0xf34233403184d2 0x119e37d8e28879b) (w 0x111a6d4c4551b51 0xc847954447811e 0x374e28c8dd29c53 0x2852745ce8b1bc5))) (q (q (w 0xe6c50b4e899d12 0x3cf63498fb29e57 0x3102289c5131e1d 0xc146964c4180d2) (w 0x219e15588669a5b 0x2d62640c5b91901 0x16f40a84b598a4a 0x33e62bb8cf882a3)) (q (w 0x27fa12ec08b04b9 0x146c43b49ff8d2e 0x339e2888ce690ef 0x2b42553c3ef154d) (w 0xc0c55a4ad18a32 0x35ce04c8d72956b 0x122a1c3c131070d 0x31ec255448b8a36))))) (q (q (q (q (w 0x2dae63d8b6a8957 0x28f2197c48d065d 0xc0c44d4a3d804a 0x9760c1825c9137) (w 0x39fa4ffc39f13fd 0xaa41794e7f8b76 0x1cd6337873485e7 0x28f25d7c355175d)) (q (w 0x33c26a4a3d896e 0x33c2bb84d49e1f 0xdde1bb8a689e83 0x1db43c68b251259) (w 0x267c1a082ab096a 0x177c03d89811356 0x13e27a8c07b137a 0x1bfa27cc8fb0c0a))) (q (q (w 0xc6461883711f92 0x3ee43848cdf1246 0x181615d834510c2 0x2d3625a8ee91699) (w 0x1e743b787290c0a 0x212c42288510f22 0xaac36882bb1186 0x230a302c5bd0b7e)) (q (w 0xaac368860510de 0x3ebc71b8fa68c0b 0x1bfc51f867b19d2 0x35d2437c7090cf6) (w 0xaac36882bb169a 0x18142de85bf10de 0x46c0af85c88c0b 0x1ccc2ad87650932)))) (q (q (q (w 0x130472e834d021e 0x215c3b78a890f4a 0x157c231857b10b2 0x383c4658e1106f2) (w 0x268c47c8997110a 0xd3615585950a7a 0x1b447748e0f135d 0x21bc25a8d7490df)) (q (w 0xd362ca8605069a 0x25dc76d85951fe9 0xd36368834d12f2 0x18161a686b71341) (w 0xaac59288611231 0xd342c7486f8682 0x1adc8054a3f9ea2 0x3d44302834d147e))) (q (q (w 0x181435b89828c0b 0x32121a6cf51069a 0xbc439182c50372 0x28fe00a88328c0b) (w 0x2d3617883031239 0x209a642c61b1269 0x209e0098017002a 0x1bfa708c4cd0589)) (q (w 0x28fa7adc7090d12 0x24a251fc013002e 0xdc41cf896b191e 0x16f4400899b1eb6) (w 0x2702647c9a70b7e 0x25f42ca8c8f081a 0xd344d3899b096a 0x2c345cb434d9ea2)))))) (q (q (q (q (q (w 0x11c4352440d9016 0x26fa647c6ab08e3 0x269c4cd897d1416 0xd361a686b70bbe) (w 0x285a505cb251261 0xdcc6a44fa79f8a 0x1c1c7e6896f1cee 0x243444c85950d12)) (q (w 0x27245e482ab11aa 0xaec05784b51aea 0x26047a889bd0a7a 0x177c1a6899f1356) (w 0x3d6a057c34d137a 0x2d6c76f434d873e 0x1d2c0684f518df2 0x30e42eb870f0322))) (q (q (w 0x341c58382b9056e 0x202454a88f716da 0x213c3f487f30ede 0x15d425a87791096) (w 0x2bc0524faf8a22 0x6440c780d09f67 0x1f743a884ad0bba 0xf641eb87130e32)) (q (w 0x31745b682b9056e 0x1fa4663880911ee 0x1de42cf884b109e 0x1afc4e48faf0aea) (w 0x12d44ad88d51132 0x2d2c0104fb99356 0x2d2e0c882f91312 0x267c4c089cf1f71)))) (q (q (q (w 0x7ca057cfb3015e 0x7ce10a82110506 0x3ecc4de85df015d 0x12d43278dc2815f) (w 0x7c34e88290a82 0x2e1c0098a3f002e 0x1c045708e67073a 0x10327d9c7091e0e)) (q (w 0x28fc00b80150d3a 0x3d247d985bf0026 0x2bc78387090b1e 0x103605286b70d8a) (w 0x3ece22582390109 0x3ecc227801d0479 0xcec0ac83871f67 0x11a46178da70b26))) (q (q (w 0x22c09785590aba 0xaa417887ea870f 0x27344b9857506aa 0x1adc20680a51346) (w 0x1ec43fa8ff688d3 0x5c00a801f1b0e 0x2e5c0098801147e 0xd5451d89228fd7)) (q (w 0x265c4b28adf06fe 0x193c7de8f289f73 0x2e1c3b6884513ce 0x9446178f8c9f8b) (w 0x3e367a1866113ea 0x21e44768ef512d9 0x12d47e282a912d6 0x3f841bf8a7a9deb))))) (q (q (q (q (w 0x3ba44d38967164e 0x352277acfb91dea 0x394c1bf82f10552 0x25c444e88d91222) (w 0x3bd44d689bf1342 0x1fac7c68b871a93 0xe1c20680a508d2 0x11a636280af0d6e)) (q (w 0xe540068ba51ac1 0x1fae1c389c11056 0x1ec43fa88a515b1 0x5c00a801f05da) (w 0x200451f890f1aaa 0x215a56ccb970026 0x3f7c4ce8b5f1c42 0x21147944d619336))) (q (q (w 0x3dba77ac76d1912 0x2a546838c7b0e2a 0x1fcc4048c5d11ee 0x2c9c425884f0fd2) (w 0x16842888575096a 0x3bd415682af0e2b 0x15d428885a1154e 0x2e1c30c8ef5896a)) (q (w 0xabc31287149f73 0x212c3368dcb1a56 0x250459388530c9e 0x3ee47288eeb1376) (w 0x36d45c38d61096a 0x3e340068ba51caa 0x1fac56c826d072a 0x1b14057838708d2)))) (q (q (q (w 0x11a635b840d014a 0x1ac0ab80bf1f65 0xcf46ad855b06de 0x5f40c08183185e) (w 0x11a42e488b71856 0x103435b86c5015e 0x15d41548dc288d3 0x33bc4e68973118e)) (q (w 0x3f0c5c38d491346 0x2bc1d5800d0252 0x1adc20680a50d8a 0x1fae234808f011a) (w 0x231c42180cd1261 0x210e4e683551346 0xd8622483611f85 0x3bd2421c843135d))) (q (q (w 0x211452e8ac30702 0x2946b08b87164e 0x10bc51748b7881e 0x157c77b85570cce) (w 0xe041ec8ef49283 0x32543f48a9709a6 0x2c9c45b884b108a 0x358425a8b871282)) (q (w 0x104c38a48b7814a 0x34ac40482af0ffa 0x212c4278dcb0106 0x1444593864f0cde) (w 0x3bac4dd808390a6 0x358425a88b71ca2 0x1adc5c38479014a 0x24bc1a8802e8827))))))) (q (q (q (q (q (q (w 0x1c5c6e7873705ce 0x3841f383ed084e 0x3acc48584f5095e 0x1fa43f9872918ba) (w 0x216442f82ad055e 0x12d45ff8c8919f2 0x244472989c50a22 0x26fc4d0889d11b2)) (q (w 0xd8442187eb0826 0x11a436280af08e6 0xbe35b80a5081a 0x212c3f4870b1249) (w 0x3ba44cb89ad164e 0x1adc052802f0827 0x27342ba8e92805f 0x1c562ca89a319de))) (q (q (w 0xd545af8ae31691 0x39023f5cfdf133a 0x21044228ef514ba 0x1fae3f58575164e) (w 0x3bac4dd84b50105 0x20e5c387eb1336 0x1cdc21b86530c69 0x13d41f687170fa2)) (q (w 0x1fa43f9881b18ba 0x216442b82ad055e 0x33e425a86ef1912 0x244473c89c50a22) (w 0x26fc4d0889d11b2 0x279a041cb870106 0x40044d047eb9a02 0x30bc19b83710fd6)))) (q (q (q (w 0x4a4326855b0abe 0x14f40418fc31b16 0x165423c86c5015e 0xbc23487150932) (w 0x104c35b80a5081a 0xb0a017c6b7014a 0xbc451640839f4a 0x280a206c2a906fe)) (q (w 0x1bcc37783710cca 0x2a7c0598c628827 0x103460e82d70de2 0x2ce154837f05e2) (w 0x10361738b8505d9 0x30ac6ad8a6b017d 0x1c561cd8fa888d3 0x8dc79e844b0c95))) (q (q (w 0x112c79848438d26 0x22c2df8fcb116f 0x25060978ef91217 0x210e42181310dc5) (w 0x226a516c39d1281 0x2a5e3f4875f0f22 0x2b660c88d3716d5 0x2b8e2df839d0e01)) (q (w 0x27325c2c8090ff9 0x356c11e4c95997a 0x35545de8d869a03 0x283c0374bbd921e) (w 0x5473389409a57 0x8dc72549419086 0xc46c54d498cfe 0xeac0098e89066e))))) (q (q (q (q (w 0x12d45514d618262 0x362e0c986a69547 0x4bc19d8dd71981 0x3524725867d002a) (w 0x1aec0174d498472 0xad415981f8805f 0x7e63f4876f09a6 0x242e4a0890b003d)) (q (w 0xba236fc6df17fd 0xdba6dac03f0082 0xe1c07d4dcf84d2 0x15726ebc507196e) (w 0x141428383cf159a 0x252c5ac891c9c97 0x2e461bf8b909d13 0x37a55ccab916b1))) (q (q (w 0xe5405f833702ae 0x2ffa0abc13101ee 0x2cfa55ec5db157a 0xbdc4994b3f85e2) (w 0xe545ad4e9385e2 0x16ec00a8e7e96b7 0x149444d4e7f8b6e 0x13fc4878b6e9137)) (q (w 0x2af227fc5b70b76 0x2ec46eb4eb38322 0x2a5a5d8c507196e 0x3bd642c8dd78a4a) (w 0x156256bc2a915ad 0x2b346f2c55d1bca 0x141428383fb07ee 0x3bde59f8950959b)))) (q (q (q (w 0x3cf649182f912c9 0x248c4a8875312ed 0x1c2c4a54eaf9d5e 0x3ea64b88965123a) (w 0x24ba586c2a91619 0x3ece0c8891b164e 0x3ee6290852d1245 0x3ee44c385251241)) (q (w 0x72c0d8820e9f73 0xaa467282a3171a 0x15d4497895d172e 0x28ea7e1c79d0f22) (w 0x248c4d0895106aa 0x3f0c7d985d69f8b 0x1fa47d4837f1f8a 0x202442b8a8910b2))) (q (q (w 0x32f44974fb390ba 0xdfc7e285251236 0x2a2442c87e91f52 0x3bf43794cbd90ae) (w 0x2b5c4af4fa99e42 0x253c54b8dbe95af 0x15d445e88f51102 0x319c80388818c32)) (q (w 0xc645ad84fe917b 0xd841c38d7e89ff 0x2d6c27f8e7e9aff 0x4c473e44ff8632) (w 0x7742ae83971226 0x2dbc28686cd05ce 0x22f2366c4ff0632 0x1adc35d81f51f72)))))) (q (q (q (q (q (w 0x403465848bd978e 0x266c49489bf1376 0x1aec27f8d7f117a 0xc645ad86b7014a) (w 0xa6c05948bd805e 0x2384454891d164e 0x2c9a059c91b10da 0x2204059486da01a)) (q (w 0x71c0f940b38bbe 0x2dbe7c68d7e9103 0x1bcc6c383711e7d 0x2c9c4228a5d15b6) (w 0x1faa6bfc575178f 0xdfc7a187eb8c9a 0x319e6bf8c669cfb 0x25944d08e7d147d))) (q (q (w 0x26fc7758bc69cfb 0x16dc2dd8e7d18ce 0xbc0528b6f0b2a 0x28143784b6f8d6e) (w 0x264c73c80cd06fe 0x2816497895d12e2 0x2a245e3ccb11e51 0x2ce50280b310ae)) (q (w 0x16ec37783031f65 0x24bc4ae85950b6e 0x3ef42ba825b0cce 0xbc27680b30abe) (w 0x2ce7dc804d03ea 0x254479e83551721 0x267449189651342 0x2c344df40b38166)))) (q (q (q (w 0x266c4b5892912ae 0x384436c40b38166 0x2a04544878f0fc6 0xaa41aa837f05e2) (w 0x1adc5b780b284b7 0x381c40540b3917a 0x175c32684a50322 0x20242ba80a10baa)) (q (w 0x193c7de48bd9512 0x3ea2502c6d90dae 0x1aec0594a8194ba 0x2b5e56b89728167) (w 0x377a059c0b31ce9 0x3d47b98d610516 0x2c362838e4b0a16 0x390437a867115b1))) (q (q (w 0xd441a98b0d0b2a 0x2ad44038859067e 0x1494154837f152e 0x25744b8891111b2) (w 0x26844df889d125e 0x252c436891c8deb 0x32f445e4a978aea 0x2a5c56d885710ba)) (q (w 0x32dc07c8d54917b 0xc6427f86cd16b6 0xe1c6aa44ff8a6e 0x1b367c68cb70a0e) (w 0x2ad44fa833f1821 0xdfc15482391ef6 0x22f449789710dea 0x16542db85bb1cfa))))) (q (q (q (q (w 0x1adc05284ff0d9a 0x14dc35d840f03ea 0x256237ac02f0166 0x96c4f288bd8c9e) (w 0x27965c38575152e 0x2594790837f1f89 0x2ec24f2c9e51336 0x2ad635b85370d76)) (q (w 0x244446c8ef51e41 0x26844df889d125e 0x13fc55a859513ca 0x7d437a86b7014a) (w 0x2cc29b86bb081e 0x2b5c4e646f5805e 0x1bd44d186b709fe 0x2ce01780b30d76))) (q (q (w 0x15d443644ff9612 0x21b61ca8f3e8deb 0x2f1a4f2cf8b0675 0x2a247328ab58aea) (w 0x1b3256bcfa910ae 0x722436c86d1cfe 0x3a84779883b1c32 0x14dc6498cb7070e)) (q (w 0x3b4a0e4c6bb0d6e 0x2b6623688db0a06 0x271449785251d65 0x24aa584c9a1137e) (w 0x351c5ff899d0e16 0x212c42287e914ba 0x2c341aa8a04961b 0x10ac2528d631612)))) (q (q (q (w 0xe540ab8ad907ee 0x21b40e485951cfe 0xbc29b80b30096 0x1adc35d80a509fe) (w 0x96c642896a82af 0x39546b18e65170e 0x13fc29b80b30d9a 0x1adc35d80a5005e)) (q (w 0x35fc72a41c982ae 0x16ec2db85951cfa 0x96c56b8e5484b7 0x55c0e485951ac6) (w 0x2cc35b80a50d76 0x1bd448f40b3805e 0x5360a6800302af 0x1ca477185751d5d))) (q (q (w 0x22fc42b885f1512 0x26fa0e4c4cf1fde 0x784109425b9f8e 0xea476f442b8546) (w 0x3fbc3f58e628753 0x13fe1b883a9099e 0x133c7f78b0d1185 0xea40f082e509fe)) (q (w 0x16ec2db85950632 0x29401780b300f6 0x397a1d4c6b70d76 0x29405983a9029a) (w 0x1aec0e486b70d76 0x2cc03d85950d6e 0x10c01f850c8167 0x234448489fc829b)))))))) (q (q (q (q (q (q (q (w 0x18947b341c9912a 0x2341c343a9904e 0x1dfc74e870089ff 0x1adc35d84ff0e12) (w 0xbc05985b900f6 0x22c04688b6805f 0x3d1477c808480f7 0xbb2059c07b025e)) (q (w 0xaa441244ff8056 0x1dfe7c389668d9b 0x64c12c82610669 0x209631288268fd7) (w 0xa52436c64f1e01 0xaa43e54895842e 0x22de2f386368f97 0xcd2468c25f1bbd))) (q (q (w 0x9847a649099b9e 0x9867a38335067a 0x2002502c4970845 0xf942114ad78c32) (w 0x183424f861087cb 0x2b6624d8bdc893f 0x2c2630882910c15 0x10c586ce311625)) (q (w 0xb4589c017002a 0x18325b7cf450166 0x532146c289051a 0x18425c8c017002a) (w 0xce2020c0410086 0x8f409786bb185e 0x184430586850522 0xa4635b8da7005e)))) (q (q (q (w 0x27d443f812914f1 0xce67a28b6f0cf2 0x4bc58483cf0085 0x1a9a43fc5570ab2) (w 0x164c141847508de 0x157434281290c1a 0x21fc14883cf1e62 0x3d1401783390082)) (q (w 0x6540c242918d6e 0xdbc6a780ff81fe 0xce40ad85588673 0x356c19b833d035a) (w 0xa4458d8015025e 0xce635b8f45005e 0x1fac5e286bb1b9d 0x6b4603833d0252))) (q (q (w 0x182c201808903be 0x23c341849f156e 0x3d140178339011a 0x4bc00643398d6e) (w 0xa4458d801508df 0xa460178339162e 0xce631a885b0de1 0x2c244898a2b0c19)) (q (w 0xe1e35d838688eb 0x2da242dcf051745 0x11d243fc49b092e 0x1adc148802f070e) (w 0x15742018fa0870f 0xe1c3418ad90c16 0x1ac6164b69805e 0x2e8e617855896df))))) (q (q (q (q (w 0x23424f81eb0755 0xa445b48b1b070e 0x216c50a41eb805e 0x198432242918262) (w 0x128430543878462 0xa0c306485b893a 0x112c0214283850e 0x1a3c11b864b1556)) (q (w 0x2da6680833c850f 0x11a60c0818308d1 0x6c2e48e2f1611 0xa345554bb190b6) (w 0x11d45d880410026 0xbc0f5825d10b6 0x11d41438a469763 0x2f161bf8970850f))) (q (q (w 0x112c09c8c2f1855 0x4a414384690082 0x19e45dd83871c9a 0x216c35b86bb1762) (w 0x2d82020c02f03d6 0x3be435d8c2f16de 0x5409781831856 0x216c020801d1636)) (q (w 0x1060f5802f0d6e 0x2da209cc72b0ddd 0x228c61741eb8116 0x2dbc6178f4e850f) (w 0x1a54201860a88d3 0x1cae1cd86e68807 0x1a5c04383f90c15 0x2d863408a469147)))) (q (q (q (w 0xbc3848f071e92 0xe740f54bb18082 0x11ba5e3c12f03d7 0x1045d885bf073a) (w 0x2ec6347864a88df 0xc645eecb7317d9 0x1a3c6c84c1183ca 0x30be1aa82c2985b)) (q (w 0x1ece16b87b31c55 0x1e443948d7d1ad1 0x319e6ff884b10a2 0x24bc4ae83131359) (w 0x35a2189c98312e2 0x21443c88729185e 0x2622617cdff1096 0xdcc3d9429b8536))) (q (q (w 0x1eca642c0e70322 0x13cc6044c9381ce 0x13ce4258a890fe6 0x3a041d1891316ed) (w 0x39c0c887b296ef 0x25e44b0891f129a 0x17442e78a1c996f 0x247449288a90b9a)) (q (w 0x348c1db8d691cb6 0x319c39480251dda 0x17461a28de710a2 0x2bea50ecdff196d) (w 0x6e45a94c679daa 0x4c00b803c996f 0x16f43488f9c997b 0x16f42df80169a03)))))) (q (q (q (q (q (w 0x16f42df8f509a9f 0x358e1cf87029ac3 0x36b479b887f1efd 0xe7409780fe9afb) (w 0x285427080be81ff 0x6c0988fcb0202 0x13863408a288203 0x182a5a7c695169d)) (q (w 0xf3c3054d7f8812 0x1c0c0bd8de50aba 0x2f465e88a469c0f 0xc8a708c18f076d) (w 0x312c2278de500d6 0x2906520891e8647 0x2e5c5f183551865 0x270c32789c89867))) (q (q (w 0x2dbc15386a69c33 0xcf419a81291b9e 0x1be4360828d0506 0x1a045e88a470e0e) (w 0x2ef2146c5bd0b7e 0x382c1cc86951ea6 0x23425e8c72b05a2 0x7bc15286a704d2)) (q (w 0x157424884970c26 0x3aa20f7c0890262 0x18340ef82699272 0x23465238d1703de) (w 0x100c4688ad90aad 0x1a04381839d148e 0x1ae4146872b17a2 0x23461cd8f3a851b)))) (q (q (q (w 0x279c5e8ca691305 0x3642715ca890f4a 0x379c6284d918d2e 0x2a245ed8e729c5f) (w 0x36441344e318f1e 0x16fc2de8a4704d3 0x25c2725c6810d72 0x11d2726c9ad1312)) (q (w 0x155c56c855902f6 0x39ce34087029cbf 0xe8a73ace4b1cbe 0x5ec5638e799b22) (w 0x392c381828d0aba 0x291c24b86129cfb 0x1c0c73c839f03ca 0x39fe0468e069cf3))) (q (q (w 0x39fc1468e791cf9 0x311c5384e799c96 0x39f67548e31188f 0x274c1468e790d82) (w 0x39d42c2855f0d72 0x36f436345858d02 0x39e671f896e93a7 0x391474581511afd)) (q (w 0x1614345828d1c96 0x35fe0968de48b0b 0x101419184df0a0d 0x2fdc48985b90c2a) (w 0x2d3c7138d7c9227 0x35f62dc808f080e 0x1a0473a85831226 0x1a0473f8585051a))))) (q (q (q (q (w 0x3912146c5850b72 0x1d4c4ae49139cbe 0x9643534e279306 0x27d415386451c97) (w 0x244c2c38d170b06 0xa340a885b90d16 0xd2c4df428d8b0a 0x399c19a458592ae)) (q (w 0x1a9a489c0150466 0x856152821504ce 0x113c19e82811a9d 0x1a9c351855b0df2) (w 0x16f403786630252 0x185c59e89ba9cbf 0x185c310898c967b 0x1ae4786828d131b))) (q (q (w 0x54619428d851a 0x2f446278b029867 0x260c1b98c4f935a 0x2572733c97112ba) (w 0x4bc5de4bd197a2 0x382c6ad86890d0e 0xc144a74e7585a2 0x2aa43638f9f0c3a)) (q (w 0x39fe7378ee31096 0x3a2e30b8afd12d5 0x264273ac3991ce9 0x30646184e9d8c32) (w 0x191a60cc95b1d06 0x38fc4b54e4b9c96 0x38fe30b89bf12fa 0x110c09189f51d69)))) (q (q (q (w 0x3a0e6f185570ab2 0x294a750c3871ed9 0x2a247174eaf945a 0x3ad61fc83d09d67) (w 0x257276fcb19010d 0x1752779c9831f12 0x3e2222cc45f08b2 0x34fa65bc5e1196e)) (q (w 0x1b1c41b8a890daa 0x28dc6d442fd85fa 0x16144be4a378496 0x31860c88c608b0b) (w 0x860c882f90041 0x4bc7988015112d 0x6408045538aa6 0x4ca080c28d0a66))) (q (q (w 0x10fe035843f010a 0x1bc7bf8123002d 0x37921fac3f5087e 0x257221fc497079e) (w 0x844a94c4f989e 0x24b2010c91b1296 0x26044b789ab1696 0x2fc69d88d69697)) (q (w 0x3eea271c4e31dbe 0x27440108fb51bba 0xe7c71c40219bfe 0x1c7e73b871e9bbb) (w 0x36b271cc31d0419 0x3c5277ac08d0892 0x24bc4ae89710616 0x28b40094ef9935a))))))) (q (q (q (q (q (w 0x39344c14d019a02 0x54349805c9c9b 0x3c4202ec5bf0b7a 0x7a40434f018546) (w 0x211a782ceb515e6 0x3c1e30b89bf1f36 0x185c4dd864f137d 0x36c4f24f079e0e)) (q (w 0xf3c78240db953a 0x3b7e3448edf0c16 0x107c63982151101 0x1a2400e83d10836) (w 0xa3435c831d0aaa 0x9840ed8c72842b 0x1af410a80870466 0x13ac76f839b0d12))) (q (q (w 0x85614685bd01b6 0x1ae410a8ba51e35 0x22cc1cd85bf0b7a 0x7cc63942158b72) (w 0x397c1768421063a 0x2dbc119883b0512 0x8544f28d5b067a 0x22cc1cd86890d7a)) (q (w 0x36c2758edf0b72 0x2ce20f9c6b9051a 0x1c8c0758c090372 0x33c44a28ddd12de) (w 0x1e443ce87f30c36 0x26f44968b491096 0x256c4e489ab1e5a 0x7cc44c890d1386)))) (q (q (q (w 0x13ac28788b31dbe 0x16e42ca828d01b6 0x36e13686b90d7a 0x3ae57981e91145) (w 0x1a9c2108af91101 0x7a615180691ad6 0x7ce106883b0529 0x27cc5448b3d1df1)) (q (w 0x8564e98837106a 0x7cc21086f9179d 0x31cc34482a30426 0x30427582150396) (w 0x20f43c78aad0042 0x222c18e89d3106e 0x1ae42dc86bd051a 0x22066ee8f1a883f))) (q (q (w 0x16e435c839f1166 0x2e964c4892c95f3 0x25bc374884b0f3a 0x26044e489ab1c32) (w 0x36c57c841f12b6 0xa3407585b90d7a 0x2be646880db8d72 0x274478386170b09)) (q (w 0x16144598ddc8b0b 0x24b22c2cf0518e6 0x26044e4888b18c2 0x165457c858512b6) (w 0x1ae42dc855f0d7a 0x36e14680db0a9e 0x193c405830b1ce1 0x54414889717c6))))) (w 0x36c5e48d4f172e 0x16f42dc86bd0d72 0xdb8b7e 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,139650057699387),(2,14647093112288856678418),(5,15089733908562725355524),(6,999919526551707802),(7,1153058408301519017),(8,968378385838825631),(9,113261375897747),(10,113261375938718),(11,113262785314974),(15,963883581633183830),(16,51180957536394747768704867777460764692),(21,14362566807),(22,1062978720179380399),(23,136904634491092),(24,15906611389),(25,106663500726279),(30,106663500726409),(31,106663500767378),(32,1144051209248342203),(33,109414427410578),(35,960664442732669702551944470537),(36,145140367032329),(37,1376393),(38,1638537),(42,172884212840928843907943289145971823394820),(45,15089778950057228369924),(46,77077691974571481013854371),(47,1369127825113989160),(48,96725281459813916304801824),(49,1441184869865873447),(50,11363464596172608692259),(51,209465085984823),(55,13691617436),(61,8670969634170376511647),(62,14942214005766452543494),(63,1585326998124339232),(64,1441211807900737568),(65,51177002013389432873733359235772841990),(66,106663500832914),(67,106664373272722),(68,113812473921682),(72,140204712640607),(73,1540300897388240918),(78,1396148323836420118),(79,1319070),(80,208915598770261),(81,1071986469458370723),(82,2039860),(87,8486488679886760657016),(89,76170997605355808047456415),(92,106663500767381),(93,102265185853589),(100,1139517369225461844),(104,10182836931263069331474),(105,10182981046451145187346),(106,10182981059645553156114),(109,631420150424225658309270995090),(110,116560313409685),(111,116560313417877),(117,1148544912062800018),(118,10256632915856673923090),(119,10256777031044749778962),(120,10256777044239291965458),(125,100066162565266),(126,117658348609682),(127,5172564160505203339586295840342162),(128,5172638437814439429679531894947987),(132,16643334161),(156,4686036005155095937084),(161,8518926508084899576100688876322820),(165,126033911165968225795260436),(166,999917327796682898),(168,140203504918735),(170,67103537305263849730162838),(171,837738255872376885),(179,210015244001311),(183,12819267636),(185,12080193588),(198,4612100382032457539620),(201,97318457409704),(202,1319068),(204,3121473),(207,176480005750844),(210,1342132618984276011),(211,124825206662251983023669283),(212,4686036005154961473596),(213,102266259726501),(221,12629004730224578821920678820347691012),(226,1058448728917385385),(227,98967590576290),(228,579387977797812130688010534940),(230,37782916801077680915570741),(235,10846928735012546469922),(236,10847144912193109418018),(244,2810217882712751617495079163126080621423960221),(245,9408893422719886155930),(247,323987199270348918979909898411461186003106),(248,1035923583082487970),(249,589316889465485269564592038054),(252,69958675637457903765516631982135623684),(260,12416589961),(261,1441184320042999840),(266,5111746645579737158862181696733222),(275,6369414459848786694579663816376346),(277,9408902456310238666908),(278,855786745148760218),(279,1071986469458256035),(282,1058459173606678686),(288,4787228079226556281432398798028962),(291,1342130966160039973),(292,11363613216609780801565),(293,1459212463790161989),(294,96725429042773705840017453),(296,8670969634721742938284),(301,14020660529583422390374),(302,1053964920901877919),(304,41875509622990522991342555760354967715),(305,1153052360450621608),(306,1135011022027137180),(308,1148554259925106863),(309,8080592741425252499626),(312,1148547112294277310),(313,2515206976177037316018260806860804),(317,12617969311019002544150),(321,15503597743),(323,8154447285458933547180),(326,140202431127752),(328,8634076146023695605907),(329,1153051260939133103),(333,1715919290743840793),(335,1369121227842879528),(339,114912791199944),(352,841825826218405933860268695589),(355,1387139475112747028),(361,126455917781044),(366,1338767789881998520019520950681604),(373,58639912743720936706351157),(377,26297272802366881110859801),(382,623976792566208661977146556504),(388,1121523315708190921),(393,76170222679954784024231998),(401,70730351788226114873671831),(406,52177918696914427649436388845980712978),(407,234990830374753901008364076009824521238251360695222278),(412,38387453542908282603651134),(419,544987237864374289),(420,12617996333166656921670),(422,140204444147887),(423,591806069130199997516118081694),(429,208915598319661),(430,1711436583582212125),(432,1058467972921286843),(434,139101912670395),(435,572025879535517755),(436,138551150198964),(437,14228742341),(438,1135028614817333420),(443,1414162722144378906),(450,118477608298068373619736582),(451,130857655820461),(453,1135043460975624316),(454,210015244214303),(456,115463853326510728799469599),(457,122106156644342787438133278),(466,139650796044470),(467,1040435979809480854),(468,927851486079418526),(470,572025880273674325),(484,1693445826988646440),(485,126034132625999394608021571),(486,119860593516741),(490,12544200349672429690947),(494,11953868503918762827842),(497,13624737989),(498,65289816615538114453618882),(504,12027664488512367419458),(505,12027736546106405347394),(506,318540687172209874555049326839365228519570),(513,140203236384963),(516,963883583378350274),(517,102266125508775),(518,616563659809352239834249511062),(521,14094370921041806483550),(527,23295291845246327602097072539821838697391820497017),(530,65289853509026811628535944),(533,828762948495548552),(543,8634076146023494377626),(547,932356736383549611),(550,119860459299015),(556,1585318751787130949),(557,968380583385489559),(563,131406606360702),(564,41875428493353922363717622420152418451),(566,7969948313477736579208),(567,136903896236219),(568,9445804937363395772592),(569,1135029166586626245),(570,127007418998942),(571,1058466323251175625),(575,871611340931051095933804150816),(576,210015244394575),(577,30830375736082308503060484),(580,4464539958933763620920),(581,63477574189989475275853961632814792770),(583,125732343947000001010942022),(585,7018411948854286449054533474811925),(591,15503843494),(597,3925101311745145292197827624733425745948360708),(598,1513254010252525640),(601,121510263562434),(611,1513276000686424140),(613,382840057146810393),(615,9372081013111265853566),(624,140204444541150),(625,4827785481372868700917446902931610),(633,943338722939239514189217447961),(636,465557787622013811411450178767868452577302),(639,963874786144207003),(645,8191327264457073377426),(649,12618036868861838139465),(660,11363577186163293044765),(672,7822293274650800529501),(681,302207466191554517659575160820082255274073),(697,11806479191216153337904),(710,138553297944788),(711,140204444532860),(712,66526762467353),(724,12618036867212637823055),(727,1720444883556851791),(744,313095338189129483745689448068072243421240),(758,1896074272699867186),(762,126035128795223068785655858),(770,3434429106416349445111423792840035259767635972),(771,13208440772759499882534),(775,1058452575932792953),(790,10256777031044749778965),(792,1585318751786737685),(793,14094429484876976554046),(797,7343049350197241128486661276581930),(827,14905469169396917846062),(846,9408713264989821378611),(854,1396185707164639270),(856,1032561981787847661557481783300),(858,237501088940082),(869,9408979010355669139508),(870,11363577188362450542617),(877,77076917134742696456732758),(878,1711436585126035509),(879,314469112544613947088292192278),(880,12986931216839938138173),(881,1148547110146531482),(883,1148544913472209071),(884,1711436585125765173),(890,68725181423641),(898,1148557009912447198),(901,1531292598487392281),(903,14351864145614343290884),(904,990912328102273171),(905,14499438098204019703812),(906,9408794353975390855252),(907,14647012050793696116740),(908,14794586003383372529668),(909,14942159955973048942596),(910,14794631044877875544068),(911,136351657132089),(912,229256563884124),(913,1387141674270367780),(914,3481897),(915,9150639029325103300719),(916,3547457),(917,1148544913472184495),(920,3350793),(921,14315015698961427202052),(922,63140905975321729185755990396451733508),(923,14610163604140780027908),(924,14794640053176776130566),(925,14942204997467551956996),(926,130869614444426742494085140),(927,14351918195407746891782),(928,116561655308372),(929,14610172612439680614406),(930,126941269766614630185648198),(931,233103042428978),(932,2892123),(934,3219733),(935,1711436583984914485),(937,1441185969578876953),(938,3350805),(939,3252503),(943,3449113),(944,819721658540924933),(945,2793753),(946,3186971),(947,3219739),(950,227055728476210),(951,231453774987314),(952,235302065684530),(953,3252519),(956,208915598639163),(957,37782400265222568704172085),(958,3219755),(959,963886880704323638),(964,3285297),(967,3416373),(968,3449141),(970,12617996333166656397331),(971,3547445),(972,71939609207815877536702489),(974,3449143),(976,3547447),(977,3383611),(978,3416379),(980,3547451),(982,210015244574799),(983,1148547113099649225),(984,106663500726277),(985,309503750237832158852378001430),(989,38387342839901100647579680),(990,3383643),(991,3514711),(993,3252549),(994,3187015),(996,3252551),(997,1724932538856038453),(998,3187019),(999,3219787),(1001,10441334570166161858626),(1003,3514715),(1004,3416411),(1009,229254751731762),(1011,3468402264857574285337),(1012,3449173),(1013,855786745417285800),(1015,128656686538949),(1017,3449175),(1018,106663500726289),(1019,210470662604424519479910858758),(1020,873800593164091450),(1022,12987079835627641561168),(1024,1035941175671111782),(1028,3514721),(1029,113261375897624),(1030,3416421),(1031,3449189),(1033,98964167401524),(1036,963880284776161431),(1037,3416427),(1039,3481963),(1040,12080324660),(1042,927851486079336489),(1043,927851486079336520),(1044,1053948976305422442),(1045,1144027566728003710),(1046,1116999371088609400),(1047,1135013769598091388),(1048,873798394140835894),(1049,954869784503271508),(1052,207266465562718),(1053,12080996517),(1056,3800452668132514504777),(1057,1148547112294113455),(1059,4612231013361833705528),(1060,1441184869328953369),(1065,4686036005155968368732),(1066,1071985918628978861),(1069,15503974607),(1072,169328750534697),(1073,11806817027163534458939),(1074,981884780365406231),(1075,4612172439626495467540),(1076,127006881923183),(1077,11363757331797856657449),(1078,8633895951455629451327),(1079,1387201049911582773),(1081,851282594758877330),(1083,544983387828879385),(1085,1878054926387961875),(1087,1040445327000658083),(1088,77078171441277716420485270),(1089,98964167139380),(1091,1067481768373346498),(1093,16644751449),(1095,8043654203535315148893),(1097,1720444884026613847),(1098,8781505959783715618859),(1099,7896080250945638703193),(1101,462835199969599190163062784123857193189380),(1103,14362288217),(1105,9408879919618457878674),(1106,948300458099523992072493334532),(1107,1071986469458288813),(1109,12215189561),(1110,10182981049200192692242),(1111,16644636761),(1113,122609909031058),(1115,13355938164705535516714),(1117,1720444882952609847),(1118,1053941277240696884),(1119,1720477324451766366),(1121,14020660531782445645949),(1123,1144042956669296749),(1124,122607896027295),(1125,210015244501051),(1126,569483248557709473859642834972),(1127,1035950524204638402),(1128,77077249243705412815380655),(1129,1585318752055590937),(1131,122609909285015),(1133,972895730032459922),(1135,130857655943324),(1137,563016481123246136),(1139,1148520721666203814),(1141,12987079853769784754256),(1143,193141617416390632146481496068),(1145,1387177408398270500),(1147,1531292598621872196),(1149,11437233557519181594646),(1151,11437553315291949621286),(1153,981897980142665818),(1155,12617969311018801291334),(1156,76171071248199321952534684),(1157,5172638441743448329912429539868758),(1159,113261375971486),(1161,9408767322481753350302),(1163,100063880609846),(1179,117661167321174),(1180,13423149177),(1184,77078319217912082282799267),(1220,1396163717200535577),(1222,15436677241),(1255,136353804877913),(1256,100067638714425),(1257,206720400826456),(1258,819747499278802998),(1259,1040449724912951465),(1260,1148547663123751107),(1261,3121461),(1262,14462598659850004201478),(1263,1582191371073917402547305542893572),(1264,2089281327771555914135819929124868),(1265,986402131136774339),(1266,103366643802266),(1267,208915598770229),(1268,206720266608692),(1269,1148538865957069002),(1270,1148547112361484495),(1271,12433456811741953523718),(1272,1148557009912447166),(1273,3383607),(1274,15906726044),(1275,1541626551262151142884897198227460),(1276,1062978719374139562),(1277,14499483139698522718212),(1278,1582216129875072045039775274549252),(1279,9408879931715770310831),(1280,1071985916682657967),(1281,1071985916682657955),(1282,7969930302378097582276),(1283,10330573027183562006550),(1284,140754603040958),(1285,93096659623816177224425522),(1286,1117014767607267417),(1287,1071985918763294925),(1288,1071985916481134748),(1289,93694961032856553415655449),(1290,999920078253678739),(1291,140204712640687),(1292,140204713033950),(1293,1148548761293119647),(1294,529894558580180397400290443320),(1295,12765570287955625025562),(1296,140754602934479),(1297,140204712902863),(1298,140204712902846),(1299,1630363545428901930),(1300,140204444598494),(1301,131404995747998),(1302,77078319217912082282799263),(1303,563010433742094389),(1304,1630371791967707210),(1305,129208120066218),(1306,1071985917487964323),(1307,3320792278522405650501),(1308,1342104578082299938),(1309,14130485216627453763609),(1310,4650225346454036132294450151205226163478855686),(1311,954876382378442836),(1312,102266795712536),(1313,127008023060646),(1314,1121496924677259414),(1315,1071983718733037726),(1316,968391031363518614),(1317,1531273906991308805),(1318,38387453335714659312222246),(1319,3137879),(1320,1040449725718405270),(1321,1117005968963780728),(1322,1387210943570026501),(1323,117270416679571600038821892),(1324,208915598630972),(1325,1148538315932745878),(1326,3383679),(1327,3137913),(1328,207266465562686),(1329,3416405),(1330,13909259411126936551492),(1331,1866199586675567109017255218135060),(1332,1414164371814653978),(1333,1135011022027194517),(1334,824258248953872534),(1335,210564597612600),(1336,228706539470904),(1337,187475256262750),(1338,36573400640615597048528916),(1339,15436029957),(1340,1058467972921188506),(1341,209465488818238),(1342,226507516215352),(1343,1387175209643450404),(1344,15238064573652946378846),(1345,210015244476478),(1346,170978017976361),(1347,1040432681274646678),(1348,3416445),(1349,3121529),(1350,140754603008190),(1351,3383639),(1352,1058466323385409690),(1353,3800398606792762212393),(1354,1531272257656758277),(1355,819754096617234486),(1356,15237582610421116452943),(1357,1693452427213086808),(1358,12080865429),(1359,210015244378174),(1360,1144036913717887150),(1361,28413151358217949832331284),(1362,229256563753013),(1363,4685936913868196036687),(1364,3449209),(1365,986392784549527699),(1366,3514649),(1367,113944505377854945593835528),(1368,235303609237560),(1369,14094897809207826440224),(1370,1711496513341857877),(1371,1071983718397493406),(1372,1391659017658638358),(1373,10182981046451346538517),(1374,38387342839918694712868896),(1375,130857387614409),(1376,1153061707843354831),(1377,210015244443710),(1378,1148521271623344282),(1379,130857387352233),(1380,3121493),(1381,169882935853116),(1382,70730351788231613841219766),(1383,1148547113099509926),(1384,4685936913318104604734),(1385,2892117),(1386,1558296054712688666),(1387,1035941175671111753),(1388,15503843531),(1389,210015244501047),(1390,208915598630965),(1391,210015244443703),(1392,140204444573918),(1393,1153061707037761695),(1394,4686036005156035461182),(1395,188421),(1396,15973802023),(1397,15503581353),(1398,130857387237539),(1399,11437733460926311882802),(1400,93700532710676800060448818),(1401,17114652838),(1402,130857387212871),(1403,1040432681274597526),(1405,927843789497942074),(1406,206716306915383),(1407,228706539470903),(1408,1531290399598616581),(1409,206716306907189),(1410,130857387548873),(1411,12617996333166656790595),(1412,127007419056286),(1413,693273021061321334668216442900),(1414,8523323612441722732690),(1415,11437553330685045260313),(1416,1153048512159940783),(1417,1040444775298482322),(1418,1040453574143271080),(1419,15503909071),(1420,130857387286691),(1421,15503581347),(1422,309512516130751096919064748057),(1423,136355481845859),(1424,38365611197765780921311502653806152128594427559940),(1425,7748194937405214223364851924860934),(1426,11363577188362316300313),(1427,208915598639157),(1428,208915598762076),(1429,103366958029716727928602697),(1430,1585318751787155481),(1431,12544200348022960726041),(1432,8191322751510791831698),(1433,1724930340504141856),(1434,1693419986250801177),(1435,1711436584052023349),(1436,2089303612203088261587729672962052),(1437,11363460092572981239833),(1438,14020579464787981738105),(1439,1396149973036736534),(1440,1441182670104338464),(1441,1076469725167837367),(1442,2556458485534353883641903864349976313585440539251493093380),(1443,242664660703714292890232872985),(1444,208915598762044),(1445,74961296860340150822699028),(1446,12214280245),(1447,9408879931165477650614),(1448,1711436585058926652),(1449,14351958748145626693636),(1450,206720602153048),(1451,999917878961954975),(1452,1261054628464893974),(1453,842274297670394025),(1454,572025879535648827),(1455,210015244632151),(1456,1148544912398336158),(1457,4746633558828223189341617905713308),(1458,206716306890777),(1459,127006882062499),(1460,8633932013241286017178),(1461,3925059115734442115544356410502945188119363588),(1462,12544200349672563974164),(1463,138552223965364),(1464,4612149939772045303858),(1465,1040436529632567462),(1466,12544200349672563974212),(1467,57733070904156361382412424),(1468,1531274456948449353),(1469,9371909876325022335035),(1470,3088727),(1471,1585318752055656473),(1472,12080062519),(1473,28413151358217949630881817),(1474,15827878422978912510032),(1475,15705358435),(1476,232759326963731764562383650841),(1477,14027415752),(1478,93090424309049696622772249),(1479,1585318752055631897),(1480,8191322755908301471890),(1481,3468402263757861330969),(1482,139649252049017),(1483,1135020367473262716),(1484,1715923141249335328),(1485,4612109407375801679904),(1486,37782326334113491792052265),(1487,1058450378587496602),(1488,563010433741979690),(1489,76170517976495244359139482),(1490,11438098284384046506039),(1491,210015244632123),(1492,1715905546915610656),(1493,140754603008222),(1494,140204712976606),(1495,21104029944754542925449669512970420228),(1496,1058472919582498986),(1497,122060220710935),(1498,4612100383681657872406),(1499,1040453574143418569),(1500,1153052362329907400),(1501,15772475590),(1502,9408767321931125080118),(1503,11363464597822077575204),(1504,1582161660512826952449269436645382),(1505,29622150964808873643917362),(1506,1135007170179334207),(1507,9408893440313749946527),(1508,9408956492909703970936),(1509,1153061706769293471),(1510,102266795630643),(1512,94909974836530034887868442),(1513,140754602647727),(1514,767598993546580010801077567526),(1515,1396148323836420134),(1516,1396172513293557801),(1517,1711496513744511068),(1518,1040432681274646694),(1519,106398090095398386175434784),(1520,572023679237136409),(1521,927840490963058740),(1522,1053942376752324662),(1523,1720444882482872351),(1524,1891580569281298461),(1525,11585127268431583174682),(1526,1040435979876753577),(1527,126458065264724),(1528,981901272838471763),(1529,954873080286339156),(1530,1058459725174702275),(1531,1148548761561784510),(1532,206716306628633),(1533,1058450378654703779),(1534,200569863221943473470368251910),(1535,1720444883825385566),(1536,1153058408234557624),(1537,208915598770267),(1538,70729171056983362311127202),(1539,855787295844130979),(1541,103366625961301251488899097),(1542,130857722060849),(1543,1058450378654703791),(1544,136904701305001),(1545,188574633525301),(1546,119860995530845),(1547,12617996334815991488582),(1548,614074481177529029186199699481),(1549,210015244238879),(1550,210015244181535),(1551,11437481256048577101871),(1552,8043735249083731468372),(1553,208915598319645),(1554,1067481766225600674),(1555,77077802614484832510853266),(1556,210022760964158),(1557,122608164495519),(1558,129208119845033),(1559,115157047326842945460961316),(1560,1441185969645985817),(1561,343045836670769240753435755082952580677720),(1562,126458199482454),(1563,777497073694332478412865028122),(1564,1585318751787196445),(1565,11806479191216354689072),(1566,11806479189566885912624),(1567,1117012562744901725),(1568,129206173687981),(1569,11437260581316170539046),(1570,139652608213087),(1571,1873596412307906648),(1572,12617996334815991488534),(1573,999919527357005975),(1574,14130485216627722174506),(1575,623986464194180552740726882330),(1576,102265856663610),(1577,139654621102206),(1578,981902378591313972),(1579,136353804517462),(1580,136354877866025),(1581,12544200349672429731917),(1582,1531272257522516045),(1583,14363033689),(1585,28317832031714857941190544562782150670487830790150),(1586,1144050659156279385),(1587,7600896327966262542399),(1588,139653412798585),(1589,136354072313897),(1590,4686035995257142181913),(1591,37782916629923850497703956),(1592,136353670299732),(1593,15436415097),(1594,102762052371028396944760900),(1595,136351522816052),(1596,1148549309102055482),(1597,193520355442705),(1598,1540281106246066198),(1599,15121510078609214046209153087049875460),(1600,9408825884121323061434),(1601,77077839544019371282784442),(1602,309511306134889719426317697049),(1603,25502392397),(1604,4685954936513512489010),(1605,11437553315291949621270),(1606,11806488197316097802265),(1607,1153052360316616880),(1608,11437260581316103315494),(1609,2535516620763710946251366455312409),(1610,14020669548871532847157),(1611,1932095923363184720),(1612,15121652085187000624538223610226065412),(1613,927837192025522297),(1614,1071974372346740822),(1615,9371986440819572383945),(1616,1585381974108504152),(1617,130857723322443),(1618,1878059874593038386),(1619,1747441190875791432),(1620,14647124667723489001476),(1621,116561655005225),(1622,14351949740946371952644),(1623,12175328514744127152194),(1624,208915598762069),(1625,14499546182396724600850),(1626,14499559723433250127876),(1627,8377598316000679584845759741214724),(1628,116559507824724),(1629,13355938164155175510058),(1630,927837191622869129),(1631,138555109474428),(1632,112162871140533),(1633,11437260579116945915942),(1634,11363577187812761837597),(1635,127248593063336578107744306),(1636,1825538196356770724629394328084501),(1637,1441184320110108703),(1638,93701049143017298549768254),(1639,29231214808625535312688619515614779011505802403858),(1640,206716306890808),(1641,14094897809208094949455),(1642,126039298403418813279723570),(1643,9445881496906518421662),(1644,36573400640615595303673875),(1645,84628054283738580041015304),(1646,7708093142835769205412838427287602),(1647,11437945212580626333755),(1648,16643727445),(1649,136355146301539),(1650,1396149973036736550),(1651,26297272793357482698620957),(1652,1153061708111470767),(1653,1153061708111732943),(1654,1144016572148334655),(1655,1144031967324389459),(1656,1387141674135920659),(1657,31057891141779388018424301542543539786455239933956),(1658,1878129702909657138),(1659,14499523693536048365572),(1660,423386199433322525),(1661,1071983719337238694),(1662,56221692002950627728179250),(1663,128654940856372),(1664,631425591033135781908982382739),(1665,1878059875398467634),(1666,1703910586891928834940339568640004),(1667,1540279456911474695),(1668,227056332455986),(1669,187473309876274),(1670,12544200349672429494291),(1671,1144050659156230239),(1672,209465085976629),(1673,14056842373115293614154),(1674,12618117933655130808342),(1675,121510733455532),(1676,1720444884026613839),(1677,12617996333166656446483),(1678,1711436583582261301),(1679,15772475558),(1680,1053963273782206618),(1681,11806479191216354689049),(1682,1148544912062931102),(1683,1148544912465666214),(1684,127007486189734),(1685,8781708646508911755420),(1686,544983387828822045),(1687,66498779238544706291056787),(1688,2089298664070889265111775794298884),(1689,206716306653209),(1690,52178243255081260601996605983754985491),(1691,1585318751787130912),(1692,77078356169948674997543032),(1693,130857387352239),(1694,1071983718196175017),(1695,138549740404857),(1696,130857387614403),(1697,130857386434599),(1698,56830135562433993278825028779537268754),(1699,12544821914597103476838),(1700,1058466321506148515),(1701,1441221703706779673),(1702,128658296479850),(1703,1148540515224412334),(1704,229253677752355),(1705,11363685296194319745077),(1706,113261375897751),(1707,1148521271623344298),(1708,1441220604195168281),(1709,104466155413658),(1710,1764780104064937907077560326832147),(1711,1720444883825385559),(1712,77682892754140642122588329),(1713,1148548761762848943),(1714,631424382107334184978596978808),(1715,1531273906789720089),(1716,11806753976772442693684),(1717,138554371817629),(1718,208915598639149),(1719,136351924936762),(1720,860289795624386715),(1721,118488824206697214043758598),(1722,4612127417925617803317),(1723,1724175665335251888982071854546948),(1724,4464553466435654320178),(1725,1720444882751512631),(1726,5172593874693108241112054520823966),(1727,70730351788226114873450643),(1728,4612231006213263294520),(1729,1751954682080706564),(1730,145655974592827369775372087065332959723524),(1731,927841590474686518),(1732,129208120172745),(1733,8781713142958693646504),(1734,1720444882751512638),(1735,4612231004565740650549),(1736,140203236122793),(1737,115463853326510728799469615),(1738,1387139475112869933),(1739,841895944026646574139248672797),(1740,12544330956260780974100),(1741,4464494904794943995929),(1742,6973432276343333781560),(1743,4612095880082298961945),(1744,72241988691608263229661343),(1745,15237262836703147900950),(1746,103366625961301253300871199),(1747,138553297895597),(1748,1486237360290619461),(1749,4612231012812077891640),(1750,8191340768108593004690),(1751,1693419986183954488),(1752,104466222637083),(1753,945890769034245210116815806546),(1754,873799495061880978),(1755,36573253062157757671997462),(1756,1148544913472151727),(1757,117572721930475793989894150),(1758,12214804537),(1759,230905831194677),(1760,37782326334113491792052244),(1761,4612172461069388365874),(1762,12544348970109601751060),(1763,1153061708312830135),(1764,1711436583985127484),(1765,4612172461069052846130),(1766,1720444883825385534),(1767,1135037410910306460),(1768,968378385771577503),(1769,1540287703517159497),(1770,1387139475112828948),(1771,8539104914706652051221394063671300),(1772,871611340894139587890317426720),(1773,1765455589385273416),(1774,1148518522038853782),(1775,986391685037899923),(1776,12986931216839937875993),(1777,1058467972988494019),(1778,8634076146023695663258),(1779,208915598770235),(1780,103367843446410118131081241),(1781,1720444880805027879),(1782,855786744746107034),(1783,11437526295343385591830),(1784,9335110969269954240684),(1785,208915598581789),(1786,945889557857503962288917987359),(1787,11363464596172743024660),(1788,1697925783156621341),(1789,188574767702071),(1790,572025879401291831),(1791,102266796671027),(1792,37782916801080429493313591),(1793,945892580172053001060945158205),(1794,210015244476471),(1795,631421359755927690704930324639),(1796,562167573798011413349219853654847337398278),(1797,1148548761762881719),(1798,229256563884091),(1799,572025878461775931),(1800,1441185969646010397),(1801,9408807860375689478291),(1802,14094150240809358442548),(1803,1148544910922014895),(1804,1135043461243666541),(1805,229256563884123),(1806,8523364145386782736542),(1807,130857387679935),(1808,15385584476995955048555),(1809,1040435979809628329),(1810,131407142961303),(1811,96723363565951978649927705),(1812,139650191056955),(1813,126039814691567149557129242),(1814,873803341943267476),(1815,14020363257917316472940),(1816,126039814907782820544184412),(1817,9408807852128412655775),(1818,193520221224977),(1819,1148531167764930743),(1820,74960116241694540401262756),(1821,999917329072120009),(1822,14351828114618972332050),(1823,76170812975765138770329626),(1824,1720444883556876335),(1825,9408879927317589729454),(1826,1148547113099706558),(1827,1540297599121809478),(1828,102766738411480520912969796),(1829,8781713157804382568621),(1830,93701049143019497707241497),(1831,510083890288446019207940186162),(1832,1035945570563047519),(1833,1144052858179518559),(1834,138553901514876),(1835,963886880972759098),(1836,1053968770869780564),(1837,11806952137355070062654),(1838,11585118262331840045082),(1840,1148531167496429731),(1841,129758144225455),(1842,126458065649748),(1843,623986464194189590726509010970),(1844,8523323606392395554974),(1845,1585318752055656479),(1846,139646433435737),(1847,1135033563357347961),(1848,4612231013361833672757),(1849,140203236507838),(1850,9408839397118221672621),(1851,136351656124469),(1852,74960115993965770475790362),(1853,138553901154425),(1854,5111781309109246478304845843103832),(1855,623991300413994897705383198808),(1856,113812272791734),(1857,8781708647058735063199),(1858,103371791617164167521058838),(1859,4612172441275964235802),(1860,10330996435371281530902),(1861,1693479915943305304),(1862,1053962722549948575),(1863,1135024762164027481),(1864,963872578731434007),(1865,98967321255991),(1866,114857103286218826661691484),(1867,1720492717882990702),(1868,1148538315999994054),(1869,37782326455713980400181273),(1870,136352864600167),(1871,1053968767917170794),(1872,8781708647058667905211),(1873,7600896323567142273179),(1874,14094366432287129591914),(1875,1135009369202589759),(1876,136352864993400),(1877,136353669906521),(1878,1040435979809579158),(1879,5172638445673047561988331200168056),(1880,1135009372893577279),(1881,15385422319371823292524),(1882,1040442578087477443),(1883,9150440845106532909222),(1884,347127563579462398456408937921504815071387),(1885,1585317652275585055),(1886,837769594772381754),(1887,131407344656581),(1888,77077655076579184211435710),(1889,1148544911861473449),(1890,986394981894971547),(1891,779216205366214819),(1892,1035941175671111801),(1893,129758144315567),(1894,1116992771199557683),(1895,954863182198333499),(1896,963886876879200342),(1897,855784546259722390),(1898,7600878309168632029243),(1899,963872583362273338),(1900,1035930177400258623),(1901,1135023666812919866),(1902,106663500800151),(1904,102266662002749),(1905,1711470125062791260),(1906,15384998937023834923076),(1907,1135033556780425301),(1908,1135024768069378134),(1909,1135033564162474077),(1910,175925887434769),(1911,103371644043164846922571798),(1912,136355146694762),(1913,124830888871992106962141266),(1914,8670969634171181809810),(1915,93699573250315130465869846),(1916,767598994579597709719702020134),(1917,15435874337),(1918,1035927978377003071),(1919,127008559980710),(1920,8781505963632006348969),(1921,38387342839918694645801010),(1924,14094366414690983952478),(1925,136354877866057),(1926,136354878521464),(1927,102762089264516544363667485),(1929,1144050657008746559),(1931,954862088324022309),(1932,116561655308377),(1934,1053944575775580218),(1935,138554169589859),(1937,128656283598954),(1938,954863184950042678),(1939,138551888248956),(1941,140204712616111),(1942,1116991672023973949),(1943,14020579464784290562140),(1945,4605416964377704398882368157083777097883959324),(1946,579423041849062757504434585747),(1947,986399931912011934),(1948,9408830389920308936850),(1950,116560447045689),(1952,12544182333624451244061),(1957,954873080554692680),(1962,8744815148463807750298),(1963,11585118262331840045098),(1964,11275280441),(1965,140204444205231),(1966,11806195461140892614685),(1967,8670956115124821655739),(1968,63140905975316892338747881808950509572),(1969,25502392365),(1970,1585383625187901457),(1971,927837192025522216),(1972,8670956115124821647541),(1973,8120901649),(1975,65139311434401898717812792194119106566),(1976,9150512907099087233144),(1978,8670965130571285889173),(1979,14020561426196525269084),(1980,1071985918628880557),(1982,960756323050346804231322861572),(1984,8633913994991197044797),(1985,963872586918969395),(1986,11806461176817845182512),(1988,1860040527677186101),(1991,6369374840931826283952350211309586),(1992,1711506409348890648),(1993,208915598770253),(1994,11437526295343385714710),(1995,126451958202457),(1996,138546787590233),(1999,1035926878462722105),(2001,11363577201006901370909),(2002,25692219556204164505796614),(2003,140204713009327),(2005,114855111037848971834794076),(2006,14020660520787329368150),(2007,37782547848181808215056436),(2008,940910599784421054128751624284),(2011,1153061708312797359),(2013,693322592222474862437012537364),(2015,93700901641122298884218921),(2016,140204713009374),(2023,1067475172176011466),(2024,1022614642672521157640169947234),(2025,102766516906484827102527542),(2026,1053942376483864633),(2027,1076488967493869762),(2028,84632629630279787722784790),(2029,8670969634721742733471),(2030,77078356169948671977439352),(2033,69521425968616984666505402),(2037,4746633558828149357329325988479122),(2038,623977999536475226615006535705),(2039,9372081013111265853564),(2040,8191322751511597342882),(2041,29622077177831479294066738),(2055,56221692002947328723296281)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457315 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31cc2c2cc591289 0x24b42798b4895f3 0x31cc4e189ab12de 0x79c0ed88ab1caa) (w 0x9941308e690396 0x244c0948233067e 0x16f42ca86bd0736 0x16e444586890b7e)) (q (w 0x2cf2130cd210d72 0x274c132c8371512 0xe7c76944f39cce 0x272470c8e789227) (w 0x13ce2798bcf9302 0x222c1308b191226 0x1ae435e85b91166 0xa341ef80870d12))) (q (q (w 0x98606d8d21021e 0x79e1cf81e70529 0x832116c39b0459 0x70615081db0382) (w 0x26044d58ba512dd 0x38c43cd883713a6 0x8b4445831d0382 0x1544150822903ce)) (q (w 0x21c130855f1a2e 0x1ae435e85b90d12 0x36e14680db07be 0x2f2430b8b611001) (w 0x16f435c80db0383 0x2f6c7dd40db8b7e 0x20dc41e8a89155a 0x76e5a589d31b7a)))) (q (q (q (w 0x20dc54485911f21 0xa6c5ed41e793a6 0x27244d5896f125a 0x20f20f3c1e71302) (w 0x1b0406d4229992e 0x8b6340861281b7 0xe6c19b8b6f089d 0x6c35e81310e22)) (q (w 0x193420d86a684c3 0x3be40608e2f09d6 0x27cc55681cb0042 0xa0c5758a890f1e) (w 0x20d441e8af30c16 0x1a244e9841f106e 0x984146888b0d7a 0x16f406d85bf0026))) (q (q (w 0x321214dc6b90b72 0x26ac4b7892d1cee 0x106e4ad89811392 0x1af435c8dff0536) (w 0x16fc00982610b72 0x220214dc5bd01b6 0x3c04025441f873e 0x12c4467823f084e)) (q (w 0x13ac22784e300da 0x107c01580b90ab6 0x16e435c829b073e 0xa34344801b0032) (w 0x36c2df801304c2 0x7b4579429b8b7a 0x26043bd89c889c7 0x8a417786c712b6))))) (q (q (q (q (w 0x12c25281e103e6 0x138c46784290846 0x2fc44588d7073e 0x165414684df09ce) (w 0x1ae435e86890b72 0x6c46885510abe 0x4c14d8d170542 0x1b042de85bf01b6)) (q (w 0xa6e75988368453 0x3a1a211c9d31a7e 0x26044e4896f06e6 0xa6c733442992b6) (w 0x1a9c326842913a6 0x1a243058aeb0832 0x222c20f84f31116 0x2f408786b90b72))) (q (q (w 0x1bc15086bd04c2 0x8a41f08d21024e 0x16fc06d8013051a 0x1b0411484e50b7a) (w 0x108c3278e9e817b 0x221c35340db8b0a 0x2ddc09984210036 0xc4c18e80db03d2)) (q (w 0x2ec275850f0a66 0xa141cf839b1a4a 0x155c2ac870306e2 0x23c35c828d0d7a) (w 0x36e05e86890116 0x2f4344839b0e05 0x3e445ed8e4c83d3 0x20dc41a8a8913e6)))) (q (q (q (w 0xdcc2e8422993a6 0x272470c896f1cee 0x8a40f3895b1302 0x1af407d8a5b1116) (w 0x10fc3058d630abe 0x7a46d685870266 0x1a2406d808b017a 0x14cc56642618d72)) (q (w 0x8a45e7429b851a 0x43c14d888b0543 0x358c130801b1bca 0x1a2406d855f03d2) (w 0x1ae435e80bd011e 0x7a62578a0481b7 0x10c65e84b10849 0x3cdc0f48015089e))) (q (q (w 0x155c2ac8a15025e 0x106600b8c3284c3 0x154a210c39d0e05 0x294c00a8de50a16) (w 0x7a42ae4423802e 0x3be20f4c2910262 0x20d454489f30dba 0x25ba212c9d3106e)) (q (w 0x27244d5892d1d36 0x324a212c4250853 0x25bc26fc1910552 0x8544e489ab125a) (w 0x109c0258ec70396 0x3ce424b8e7700de 0x5bc19984af0876 0x2adc381841906e2)))))) (q (q (q (q (q (w 0x28542ab86bd1c16 0x143c2ac8129025e 0x2f406d82610a66 0x355a10ac28d0d72) (w 0x2dbc00a8419047a 0x8547eb849b00da 0x984097850f1e6e 0x1af42ab8559142a)) (q (w 0x36c05e86b9051a 0x109c1fe8af8842b 0x72c21242618096 0xcd4106837102de) (w 0x19346e7826704be 0x12bc13082a50d4e 0x345c2c3855f0832 0x7a2130c88b063a))) (q (q (w 0x40635e828d0202 0x36c35e842104c1 0x345c73a81010536 0x1ae414680bd042a) (w 0x1a1c07f841883d3 0xa6c445810103d2 0x8542c38d171cea 0x36c05e86b90d7a)) (q (w 0x25b47c08c3681ff 0x274c41b87a51c42 0x19945e78dff1cce 0x36c35e8d710e06) (w 0x13ac299850f021e 0x156435c80ff153a 0xba2080c28d017a 0x109c1048193040a)))) (q (q (q (w 0x113c25784970d4e 0x7a603580691ad6 0x8267968c191259 0x1ed472d86171392) (w 0xa94353864d1c56 0x125c03784270096 0x7a475184af0876 0xe840b78d251e6e)) (q (w 0x1af406d870306e2 0x13ac299802b021e 0x1ae407f8557153a 0x40405e8559051a) (w 0x80412083f483d3 0x1a6434d831f03ba 0x5ec38082ed05ce 0x7a4343834f025a))) (q (q (w 0x13ac299802b0202 0xa342ab8559153a 0xda406d80bd0d72 0x1572015c0ff0d7a) (w 0x13c45da4101887e 0x17842cf838519fa 0x27244d5896f0ece 0x24344e1895b1302)) (q (w 0x4ec0b6811b11aa 0x76c0f382290152 0x37fc14d888b0542 0x1af435c80bd0a7a) (w 0x79e0f28d2683b7 0x1ca47c88bdb1c4d 0x7a641b883f1512 0x24b474a81990ea5))))) (q (q (q (q (w 0x6664ad89811392 0x79c100c6171f3d 0x7a40cc86c71536 0x8565b18e3b1116) (w 0x2f414683710742 0x161c06d86b90d7a 0xac2af81db0b06 0x804363422981fe)) (q (w 0x2a245ed8e7a8403 0x1e0a120c201106e 0x1ed40c68061196e 0x38841818191108a) (w 0x26ac796892d1d2a 0x270c4ad89811392 0x222c120889911aa 0x2d5a120caf903ea))) (q (q (w 0x1a1c5b182410a66 0x8a438186650d02 0x1af414686b903b6 0x157c07f80db017a) (w 0x345c12185830b0e 0x35fc5b1402b8056 0x27cc59e8ccc81b7 0x274c41b88351512)) (q (w 0x25bc73b84de81ff 0x256c4e489ab125a 0x222c760837101fe 0x155c3f78ad91c76) (w 0xa3401586b90d7a 0xa32114c0bd1c16 0x10a44ad4241956e 0xdc41cd824101fe)))) (q (q (q (w 0x108414d888b0e06 0x2f470582290abe 0x30ca07fc6b90d7a 0x13740978e750846) (w 0x155c2ae82911a2e 0x3fc75f86890d0e 0xf7c05e86bd0d72 0x272207fc28d0056)) (q (w 0x9941004229989e 0xdc41148209160a 0x43c71d888b1d82 0x2f42ab85590fde) (w 0x3fc35e828d0d72 0x3a3410a42298056 0x76c6b1870306e2 0x2f4114855f0b0e))) (q (q (w 0xac1f086b90d7a 0xbb210ac0ff051a 0x3a347f581db03ba 0x161c7518af901b6) (w 0x155c2ae8c4b0abe 0x1a0475f86890d0e 0x2f435c80ff042a 0xa3401583e107be)) (q (w 0x291c7648a528057 0xae360802a817b 0x202a06dc10b11c1 0x20f42528809165a) (w 0x10c17d86c7084e 0x353c5de8cbd112e 0x359442189411a02 0x1ae4146802b0d7a))))))) (q (q (q (q (q (q (w 0x16fc2de85b90b2a 0x1a84140864481ff 0x8560938d2e83b7 0x19340f98e2f0715) (w 0x15543258ecb0512 0x2ab401080c102ba 0x20dc41e8a890f1e 0xc7444583690402)) (q (w 0x3ac20f8dff0836 0x16e435c821501fa 0x1be435e80ff06d2 0x27c33d828d03b6) (w 0x8aa010c5bf0056 0x11dc01080eb93ea 0x319a010c28d0056 0x20dc66a81db85da))) (q (q (w 0x225c34e82eb0d8e 0x35545cb801515f6 0x353c5f1890f0026 0x19ec37c80211792) (w 0x16fc2de85b90056 0x8607f86b90d7a 0x57406088671439 0x5bc3258e770aaa)) (q (w 0xc4c352864d13ea 0x28241b882850516 0xac33d8ce9013e 0xda42df85b90d72) (w 0x5be01086bd01fe 0x20dc37f837119a9 0x7c57d869d1606 0x2f8c0098b97002a)))) (q (q (q (w 0x840b78bc91a9e 0x16f42dc802b0cf6 0x3fc35c86bd0b7e 0x9641078c9a8043) (w 0x2f244878cbd0356 0x153c4fa8c410c8e 0x842c38d1700ba 0x1ae4015867b01fe)) (q (w 0x3b22010c5bf0b7a 0x19ec6b28843148e 0x16fc2de86b90056 0x155411a864a80bb) (w 0x27c10a815d010e 0x11dc33d84e901d6 0xf7c2df85bd0056 0x1741b4828d0042))) (q (q (w 0x54307405d8d7a 0x16f40158bc90026 0x841ef86b90b7e 0x153c6204021851a) (w 0xac010805d1a2e 0x11d472240218d82 0x38fa02ec08b011e 0x23c23b8eb90c9a)) (q (w 0x358c02e88430116 0x43c0158de30cf6 0xa3435e80210ab2 0x25bc1b9820881ff) (w 0x1af435c89811392 0xac33d8d631086 0x3fc0108559021e 0x161c07540ff8d82))))) (q (q (q (q (w 0xa34015847701fe 0x27b435c80bc81d7 0x8433d8e8301d6 0x19ec75040bd8056) (w 0x3ec4688801e81ff 0x1124725416f97c6 0x5340b741ab895e 0x3de42af8a530026)) (q (w 0x161c4fa81ab045e 0x3fc35e867b1a2e 0xa3401080eb017a 0x3b8a075c02b0d72) (w 0xc4c4e988371512 0x1c0c1b883a11116 0x1c0c1b8819882df 0x14cc07a85068357))) (q (q (w 0x3ac04281ab02de 0x1ae414686bd01fe 0x8bc7bc855f0042 0xac33d858713ea) (w 0x8636080bd1a2e 0x3e22015c25f047d 0x3e2441a40bd8bc2 0x3d614b889481d7)) (q (w 0xf9c3d08aef0c25 0xdcc7498bc30d6a 0xb546a1834881ff 0x39c20b7c79d0fe6) (w 0x25444d083050c9e 0x3aa20d5c99f133a 0x3c9c327857505fa 0x6ae4e781ab1e46)))) (q (q (q (w 0x285c0d581ed1d6d 0x18844ba41ab8736 0x24b2104c98103e7 0x25bc25a8d79168e) (w 0x22ac2f089371af2 0x273c2ca8dff1e46 0x8463882090b72 0x230c78f8ef28413)) (q (w 0x20dc41a84b51512 0x3aa473e8a9b1dd2 0x31c4104839f142e 0x16e44e78d910356) (w 0x11a44f241ab8042 0x841cd8131142e 0x1be435242098036 0x20ec0e3829504ce))) (q (q (w 0xac35341c78d12 0xc7420e839f1e02 0x34f40e3820f041a 0x2c6c34482a303c6) (w 0x71e62889808057 0x3fc3f18c4712dd 0x315c77885e1096a 0x273c3448dff038e)) (q (w 0xe7c75b40ff98e2 0x82401580ff03da 0x840d58b1b1146 0xae2de85b90b2a) (w 0x267c4ce8dab1341 0x6ae1a28daa81ff 0x1c420e3ca8b1185 0x12c4353803108d6)))))) (q (q (q (q (q (w 0x2aac19b82811982 0x78e344839b0262 0xbbc17d8e1712c9 0x25dc4d0834501fe) (w 0xbec4b84209933e 0x2a2441e88c31b5e 0x8561a487f10f7e 0x259c4d682fb0355)) (q (w 0x6ae10a89a912f2 0x6ae0d583e70c15 0x2a2454783491f59 0x1b1c10ac837106a) (w 0x385c11682ef07ce 0x6ae34481ab03da 0x27244c085e11f5d 0xaec0d589c31356))) (q (q (w 0x228c0f189cf0412 0xac35f82691636 0xae01085b90b2a 0x267c0d5cbf31335) (w 0x7860f08c268413 0x8a60108f2b0d85 0x1c1c6478285142d 0x39fa115c6890b7a)) (q (w 0x6ac1158e6f0aea 0x844e78229015e 0x8220d5c5b90056 0x2632104c0210056) (w 0xd5c25542298056 0x2a2440386d91d76 0x15d428987f10fe6 0x26ac4de89911392)))) (q (q (q (w 0x824114889911aa 0x16e44e7826d0b2a 0x840d586bf0056 0x34c0c880608357) (w 0x2d4c16182c50366 0x1c3a104c6b30982 0xabc156822987da 0x1e2c104876d09ea)) (q (w 0x1c7439d87330ea2 0x1e3c547872917d2 0x20fc55486570caa 0x2c0c4238837106a) (w 0x25444d08355060a 0x23044ce8e591336 0x39ea104c88511f2 0x27ba115c02b1e56))) (q (q (w 0x116423e84ad02c6 0x15d447b85d50bae 0x34546838f650456 0x298c54788090692) (w 0x9b441b8835107a 0x82425a81ab081e 0x16e44e7802b1e56 0x335a115c0210b2a)) (q (w 0x36bc17789d11ac2 0x1654104822b1536 0xac4e785bf0b7a 0x8ae0108f2b0b72) (w 0x185c117cee71e5d 0x2fbc41b8a891cf6 0x31cc0f089d2846b 0x1a2411581e3046a))))) (q (q (q (q (w 0x6ac2dc802b139e 0x363a0f0c0211e56 0x78461a41e3860a 0x2ff20f0c02b0b72) (w 0xd242ea8ebb07de 0x1fa43f9880918ba 0x12d4658884b109e 0x26f44cf89c90aea)) (q (w 0x235448689c31356 0x9b42ca8f2b03c2 0x16e40158021139e 0x33d20d5c1ab081e) (w 0x20dc4ab897d0556 0x2fbc25a861703c3 0xac0d580af0d7e 0x274436380210b72))) (q (q (w 0x1a2438386bf1f6e 0x840d580af139e 0x3b8a115c02b0b72 0x8d62f38ef30aea) (w 0x25fc4ac8d1d1389 0x20d4544825b046a 0x35847db4235906e 0x2a6c6d782ef13a2)) (q (w 0x165410484b5046a 0x6ac05789cf0d12 0x84115802b0b72 0x2d4c1118f8e8413) (w 0x8d63b286b30982 0x13d415c82b70451 0x195439982350fc6 0x2a3c5f48de70cae)))) (q (q (q (w 0x20d45548a890f4a 0x248a114c345106e 0x268411486c70622 0x267472c899b12ee) (w 0x8a644288f91182 0xadc59c80e5125d 0x8fe058826d1306 0x3aec39f83570e65)) (q (w 0x2d4422c85751872 0x1f8c11f857511ee 0x2a2425a826d0bce 0xfbc5318a950076) (w 0x27142ef8fae847f 0x34547b2823f12fe 0x2a24547880904b6 0x20dc41a883d042a))) (q (q (w 0x2d94494423f8576 0x8a411f82418c2e 0x165429e822b0412 0x840d580af139e) (w 0x2492104c02b0b72 0x254c6ff83411b36 0x1a2438386bf1f6e 0x8a6010899712f2)) (q (w 0x8a477485911249 0xac0d580af0412 0xae2dc85950042 0xac0178e1f1eb5) (w 0x310a015c0210d12 0x32444a241ab85f6 0xf9c5678ec30396 0x26ac4b784f506e6)))))))) (q (q (q (q (q (q (q (w 0x2bca104ca8f13e6 0x211c32686450512 0x25dc49d8345061e 0x1a4c42180211342) (w 0x2752114cfa715d6 0x1b1c17d860d03da 0x16540108229042a 0x2bac34988430b72)) (q (w 0xac5dd83e71f4e 0x211469d8208842b 0x272425a85750ef2 0x8544d5899f1302) (w 0x1a4c42185951f4e 0x842dc89cf0056 0x8567d3802a8413 0x8a64b88f250ef1))) (q (q (w 0x96c115c06712d5 0x19c4b3423f8c2e 0x164449440679f5a 0x85430b8eeb04b3) (w 0xac4218209015e 0xae01085950b72 0xbc2df85bd08e9 0xdc5e042098042)) (q (w 0xac1048f5a842b 0x2f8c5368f668057 0x16f42df81c08413 0x2d8401741c18056) (w 0x16f42df802b0382 0xf3c6d6402b8042 0x2e920e0c01b0c2a 0xac5d6425b8f36)))) (q (q (q (w 0xac3448a1884bf 0x3fc66a883684c3 0xd1417d8afd0562 0x3fe4d0897712ca) (w 0x2a244618f1f1fa1 0x3802132c837106a 0x386425a85e10aea 0x26044e189c912de)) (q (w 0x17413289d3133e 0xac373872b073e 0x8413084ed139e 0x99e2d18da484cb) (w 0x994134c02117dd 0x8ac11789be8517 0x358c421822b8c2e 0x273c145802b0d12))) (q (q (w 0x13b4132802104c2 0x1a246b1823e845f 0x13b40108261139e 0x8be132802b045e) (w 0x99c3a18b39120d 0xad415987f303f2 0x38646588dcb1096 0x15d448688d51132)) (q (w 0x27244e185e7096a 0x1a246b1896f04cf 0x26f4057899f1086 0x273c1308265045e) (w 0x9b4015802109da 0x9961fb8b30845f 0x8bc4d3868917ed 0x185c1cd802b0e56))))) (q (q (q (q (w 0x141c1fb83228517 0x842878f191d32 0x1a246b18066851b 0xffc29d4295939e) (w 0xc8c52d829b8a0e 0xa3c047808b0382 0x98414a868917ee 0x84015822f0516)) (q (w 0xa36146823e8383 0xa3e010802b011e 0x3372150c021047d 0x70414742e9868a) (w 0xac14a86891ac6 0x84130828b045e 0x19e4e780668383 0x8be54487a505d1))) (q (q (w 0x1a4c6b1805d0541 0xa2c13081c10056 0xa2c2918bee8517 0xac01081c100ba) (w 0x70600d826480bb 0x24b2132c6890e05 0x2144394896f1ab2 0xe6c145c9810ef2)) (q (w 0x27242ba802b04ca 0x1740108261133e 0x1760158265073e 0xbc34b802b1451) (w 0x264202ec02100ba 0x77c24f426187b2 0xa3e2cf834884cb 0xec01b827b1189)))) (q (q (q (w 0x9ee1548d788077 0x1c52147c3ef051d 0xa560108a251446 0x75414f82350f05) (w 0xd04696824d1f0a 0xdcc6218bd91f12 0x27cc394829512ee 0x20d441f878f0f4a)) (q (w 0x254436382a9106e 0x39644b282fb0d7e 0x14f444288c11336 0x200211ac02b0042) (w 0xa563838ae31446 0xac02e825f0c2e 0xbec0f08dae8543 0x8d430b84b50d7e))) (q (q (w 0x27446ff8d7885d3 0xba44b585e70d7e 0x844e782350542 0x353412f8c3504be) (w 0x2b8c7ee423584be 0x8d405782a18e0e 0x97c02e802b0042 0x1b2c0f08b02846b)) (q (w 0x266c14a84b50d7e 0x78602e802b0042 0x289451183a1147d 0xba61cc8a24852b) (w 0xe8457d80eb1605 0xba435f86cb144a 0xac02e8295096a 0x288c0f085e70042)))))) (q (q (q (q (q (w 0x3ae11a802b04be 0x398471b80131051 0x7865128a230742 0x3ac5128a230db5) (w 0x8d402e802b03c2 0x3ae01582351a72 0x285479c81df1a4d 0x18842af893b130e)) (q (w 0x20dc5448b290c46 0x26744b2871515fa 0x1a0438180211342 0x3a406841e18056) (w 0x1d4435882d71426 0x35b41eb871d0e6e 0x2a2453184b518ba 0x24ba12fcd97046b))) (q (q (w 0x1c0c1b889710f32 0x32c214ac02b0d02 0xba657e88371512 0x99404481ef1e69) (w 0x78c311894b126a 0x100c01082e91e4a 0xac381839d148e 0x24aa0f7c05d0d02)) (q (w 0xa540f7896d0f32 0x1a04015870306e2 0x8407589cf03c2 0x259c17489a883c3) (w 0x273c0f08997135a 0xe8a0f0c02101d6 0x2d3c34087031c0e 0x78602e802b03c2)))) (q (q (q (w 0x9a20f7c5751549 0x844e780eb0456 0xe7419b41e183c2 0x30342ee4265825e) (w 0xa5618a8c7284d3 0xcf45d181ad11ce 0x2ef45e3812f04ca 0x382c1cc86810d0e)) (q (w 0x84075805d0056 0x248a174c1e105a2 0x1a04381837110ee 0x26844bb83450056) (w 0x844cb8bef0042 0x24e2175c0eb05d2 0x1c0c1d08ac71a4a 0x7860f086810056))) (q (q (w 0x71a17ec0eb1cf6 0xbf417480eb0042 0x71e0f082eb0482 0x15d45448e190da9) (w 0x7864e48021133e 0x194031859f19e5 0xaa4672816f049a 0x1c0c4b78e7706e2)) (q (w 0x235444c86811c16 0x3aec3da879b121a 0x3cb401581e1100a 0x26ac25a8f410f22) (w 0x2c9c42587e91a1a 0x3ac4e4857512b6 0x844e781c7133e 0x19405e898080cb))))) (q (q (q (q (w 0x12d44ad8b27108a 0x267c4e485751386 0x3ac01081c71356 0x1cdc10e863880cb) (w 0x2dd46cb8c5d1b52 0x1fa440f87d10e86 0x1784425884d03f2 0x235444c8e191962)) (q (w 0x270c25a8575121a 0xbe449640bd9392 0x294c23c80bd02df 0x14f41cc839d12de) (w 0x7844028ebb0f6a 0x267c4e4857500ba 0x844e781c71356 0xac0758e7306e2))) (q (q (w 0x2a411182dc817b 0xca419385ed0276 0x22644b789890562 0x98216ec9ab11aa) (w 0x2dd416e83a11a4a 0x21143f487a316da 0x26041a287791096 0xdc403282bb017a)) (q (w 0x270c4cf85751ce6 0x26ac0f0879b1392 0x844e780eb038e 0x386445b40658056) (w 0x2134381881f0cca 0xcf419f821716a2 0x294c097839d04ca 0x267c2ba805d0056)))) (q (q (q (w 0x2f64e489c30042 0x2dd43e88da91461 0x21343f481f9103e 0x99c658866b1096) (w 0x12d42ba88d51132 0x14f44e185e71392 0x7843f889bd051e 0x71c4cf80eb1356)) (q (w 0x78601089cf00ca 0x25bc70586870179 0x1944de80af03c2 0x3ac0158021038e) (w 0x2f617a827a80cb 0x37c437282310c8d 0x192075c44913d6 0x1bf20e3c02b1f82))) (q (q (w 0x1c0a075c69101d6 0xac03281e18cf6 0x1ec40f7823484cb 0x5400b87f50066) (w 0x27cc25a8a750026 0x20fc3948d97106a 0x298c47b82fb06e2 0x8438a8afd106e)) (q (w 0x542a0839d172e 0x2e5c6c38013002e 0x840e3805d139e 0x1940a88265073a) (w 0x9c40598bbc82a3 0x34aa0f7c2d10732 0x27ac2ae8da70252 0x242c11ac6910892))))))) (q (q (q (q (q (q (w 0x840e381ef02a2 0x546032805d0056 0x294c1ce8da10841 0x8d475740eb81d6) (w 0xac010815101d6 0x291a075c06500ba 0x546722868b0742 0x8d64a887531245)) (q (w 0x2582132c40b0c19 0x2f5416a85750ef2 0x20dc41a8a8913e6 0x99e6ff89d10d8e) (w 0x27cc394825f11ed 0x20d441f8a7514c6 0x258457e82fb106e 0x22e447889831db6))) (q (q (w 0x8a212fc4b510fa 0x20d454489f30356 0xaec12f89d3106e 0x19c30681cb04ce) (w 0x3914345837101fe 0x3ac03289cf0056 0x8fa033c021038e 0x71c0758067139e)) (q (w 0xe8476440678042 0x194033815103c2 0x992033c02b00ba 0x3fe2248a3310aa) (w 0x3bd42ae812711bd 0x19c0d5c4490d22 0x19e07580650056 0x298c3c7808309a5)))) (q (q (q (w 0xac43cd8af08107 0x77c57a83ca838f 0x1ccc7ed870f1b06 0x6fc0dc8fa50abe) (w 0x317443089450106 0x298c48688d51132 0xd043c782c3058a 0xd0467381c71aba)) (q (w 0xac44d584b51cee 0x10bc35f895b12de 0x2604010899f0aba 0x294c0bd83710d16) (w 0x96a0e3c1511c8a 0xac40e389c919aa 0x273c02e815112de 0xdc434589811356))) (q (q (w 0x8403380af1c8a 0x3fc03280eb0056 0x3ac03380af0d16 0x2892032c02100ca) (w 0x746f240678056 0xa445c8812f178e 0x76032805d0056 0x296a057c0131721)) (q (w 0x3ae0bf817b0202 0x19402e80af1ce6 0x7414640ff8056 0x2bc075806701fe) (w 0x84015806500ba 0x10c7198c7280cf 0x14ec1fb8de5025a 0x296c28380ff0042))))) (q (q (q (q (w 0x174057806701f2 0x3f04033c0650056 0x14ec283412d8056 0x3914345817f157e) (w 0x17403280af0042 0x8fa0e3c0670056 0x71c0bf85070a1e 0x2bc03381e1145a)) (q (w 0x4b4032802b00ba 0x14ec7f1412d8042 0x148c49141c78042 0x19ec5fb42298a5e) (w 0x19c096823f8742 0x19402e802b015e 0x4b677b896480cf 0x96e033802b1445))) (q (q (w 0x97e6418e8117ed 0x8f479a82871bbd 0x840448a151b4e 0x182a132c05d0056) (w 0x19c133c4070d2a 0x8ac5f7427b80ca 0x19c03283fb1e32 0x8ae13d802104b6)) (q (w 0x278c132801901f5 0x96c2398067011a 0xac1158a5b0042 0x27d44fc40fb80ca) (w 0x4c419980890457 0x2a441388a350252 0x19407d86910892 0x1a1c70540fb80ce)))) (q (q (q (w 0x19c01580fb04f7 0x194033825f01f7 0x10ec64042878056 0xa3604684071afa) (w 0x6ac14683fb038d 0x1e944618bd0851f 0xb3c10088371512 0x4cc6b586a7040e)) (q (w 0x12c08780bb10e6 0xb3c0f482008177 0x198c0ac86a7040e 0x157c6d3836d0b26) (w 0x109c02580bb0ab2 0x143c21d8491038e 0x14146408e1305c2 0x174239828f14b6))) (q (q (w 0xa341b88021011a 0x2fdc143825b0356 0xac03280671906 0x4bc6f2406781f6) (w 0x2ee203840514a6 0x19c02e802b0541 0x2ec1fd8f0c81f7 0x194133801c8177)) (q (w 0x2cc400c82648267 0x26f430c89910382 0x7404680bb0266 0x3ec032805d0056) (w 0x8ac416408d80ce 0x28d409481310666 0x1a442248a9104e2 0x19402e808d1d5e)))))) (q (q (q (q (q (w 0x72046c0fb00ce 0x23403382a103de 0x382c343802b00ba 0x289200ec02b011a) (w 0x1740158a5301d6 0xac511806700ca 0x2ff2046c02b1f82 0x1bc2ee845108f6)) (q (w 0x24b46d381230322 0x88421785570aba 0xac30c8ba11462 0xd140af890d11aa) (w 0x213c404884d103e 0x15d400e89810ef2 0x234033899f1392 0x338407f89bd0042))) (q (q (w 0x294c0758bf70cca 0x267c032805d0056 0x2ee03389c30042 0x19c1fd84071e19) (w 0x832075c0650176 0xc3414b89450386 0x1ca40c88d230772 0x2144416892d0332)) (q (w 0xd1470982e105c6 0x3204222825f0ef2 0x2fdc1b880eb14b6 0x17401580bb1906) (w 0x15d400e898100ca 0x844cf808d1392 0x7414540bb80ce 0x267c04689c90aea)))) (q (q (q (w 0x2ea075c0670042 0x1745298065047e 0x190a02ec06701d6 0x3bd409385931f9e) (w 0x1a442248a9113da 0x2ec00e805d0042 0x76032802b011a 0xf3c204405d8e12)) (q (w 0xac02e8baa80cb 0x7600e8021005e 0xc9a010c6891f6d 0x1a5c37e402b8446) (w 0x19e34486fc80bb 0x20a2046cae905a9 0x2ee00b8013002a 0x25aa075c3990e01))) (q (q (w 0xe7c0a840fb8c2e 0x1a4c6b140ff9c8a 0x355448782088247 0x198445386a48267) (w 0x566130899e82a3 0x1b1a0ccc2b30905 0x58c16b41ab85fe 0x1e740a1416582ca)) (q (w 0x71e00e897a8387 0x24c20f4c2bb1dc5 0x212c3c881ef8d9a 0x25cc4d18575166e) (w 0x1adc4e6834b1822 0xbc0528041130a 0x81e25b89b88403 0x26fc104c6171391))))) (q (q (q (q (w 0x12dc25a89a4841b 0x8fe5be8d148457 0x96e2e2801d0b91 0xd5402a425f8302) (w 0x9862f787e280ab 0x99638783530e65 0x30544db85611341 0x9c631089ca84cf)) (q (w 0xa1e073851d18f9 0x252c48e8d4b12c1 0x2e9c75e86f08517 0xa3e56d894a851b) (w 0xa466ad8a6b066d 0x2c42150c7630219 0x38a462142cf8506 0xb865bf892485bb))) (q (q (w 0x2692171c22b17e1 0x193c4d942e990ca 0x231c4e642eb936e 0x310c74882da85eb) (w 0xbe65f2897085b7 0xbf66768e291d79 0xb8e171822b132d 0xd22189ccef003a)) (q (w 0xc762d08ac3149e 0x3812199cadb12cd 0x644292859b1666 0x25c44d089cd136e) (w 0x302c587434f925e 0xda642c879d0fe6 0x13821b6ca5d1c09 0xda456f438b8b2a)))) (q (q (q (w 0xf2e4e68e5306d3 0xf3e4d685651349 0xf2e49783cb12e1 0xf864e6859b136d) (w 0x383a1fac221064d 0x14741b443f78b36 0x25cc00e896886d3 0x17d21fec5a10b2e)) (q (w 0x360c3f144038156 0x1d4420180d1057e 0x51423087330e3a 0x372436a84d304ae) (w 0xafe5448a63096e 0x100e480801d1229 0x102621986690c69 0x106606081af1c59))) (q (q (w 0x6c419382c5042e 0xdc453f83410556 0xb7e16f87a50f1e 0x135220dca3d0ddd) (w 0x604284441f8196 0x1086282885b1612 0x2c22211c53707fe 0x11c2212c5030302)) (q (w 0xa0e16782830d0a 0xb3e4d185751399 0x36ba214c2fb19a1 0x14741e5423f847e) (w 0xd3a1e5c9ad125e 0x185c529434f84ce 0x5c009860e8877 0x7a21fc0bb002a))))))))) (q (q (q (q (q (q (q (q (w 0x4cc418414d829a 0x1b1c57e830f060a 0xc3e00b80150026 0x111656b80131625) (w 0x292400f851d1015 0x3554222882708da 0x5c0098043007a 0x152227c50f002a)) (q (w 0x1561bf82f10552 0x5c00a80131b69 0x1fe458e858e88d3 0x2d843848cd71206) (w 0x5c00a8013003a 0x2f8c4058303089e 0x11c66aa890f148a 0x5c00985611065))) (q (q (w 0x1f9c0178903002a 0x20cc01789030b56 0x20ac00a80170026 0x29145f18043161a) (w 0x11c44058d55121e 0x5400b80131066 0x243c521882488e7 0x171c28244779ece)) (q (w 0x11dc01783a90a6e 0xc640218473003e 0x4c419847108d2 0x236a1d4c015002e) (w 0x1ae41d444698a6a 0x11b629b846c8753 0x24a1b4c5a106d1 0x11b2238c0e71bf6)))) (q (q (q (w 0x5c0098043007a 0xf62228827002a 0x1584222c5971705 0x11c4415801d1206) (w 0x113c41984b51016 0x7c00a80170026 0xea635c83a91b0e 0x4c1d484690079)) (q (w 0x2a4a01ec017002a 0x1efc27b43a98556 0x2b3c2f080ba88d3 0x5c0098043121e) (w 0x16840a640bb802a 0xf421d414d8b2a 0x54009814c8877 0x113c5aa414d802e))) (q (q (w 0x3b22236c03d14a6 0x4c418846d150e 0x294c6aa8017002a 0xbb2236cafd007a) (w 0x2b6c379883106e2 0x540098d55121e 0x20d452e814d002e 0xf4529844f08da)) (q (w 0x11b61828142829b 0x211c2b8856f14ad 0x2a243fa87b10db2 0x240c227830f106e) (w 0x294c0a6882b003a 0x4c00a8017007a 0x153422b86d488e3 0xcdc399810f0ade))))) (q (q (q (q (w 0x11c419f835706b2 0x2b3c40085a90e7e 0x1fd43d88033121e 0x5400b80130086) (w 0x2a2400e8903097a 0x20d454788370fb2 0x2ef417d844f061e 0xf4529814d1056)) (q (w 0x1a41b18c048087 0x4c5f18b69026a 0x223c5934363802a 0xdec1be804306c6) (w 0x5c00a8013177a 0x534415801d06e2 0x113c18788371512 0x2002021c03d14a6))) (q (q (w 0x1a743f180bb0bbe 0x20dc0218c670266 0x5c00a8013061e 0x7d401e8a53089e) (w 0x20ac00e8903097a 0xbb476a4043829a 0xd8e1b88d55121e 0x277438980e909f1)) (q (w 0x2a3c2f485eb0b52 0x20dc41a87e313e6 0x1fd43d880330d8e 0x7448184bd089e) (w 0x1a7401e8a53060a 0x2ef400b80150026 0x29c2074c14d1056 0x115e40080bb0fc6)))) (q (q (q (w 0x240c25e844f01d2 0xf45298305003a 0x5c00a80130d3a 0xdec1be814d1056) (w 0x4c1b187f9177a 0x5344158015002e 0xd8e35f8be281d3 0x4c021882f01d2)) (q (w 0x76a021c017002a 0x3a61b88d55121e 0x1a743fa80330105 0x135400b80150026) (w 0x1b1c41b8a630ac2 0x2ef417d844f06c6 0x12dc01e8a5301d2 0x534415801d1206))) (q (q (w 0xebc04885d683b7 0x2024481856103b6 0x113c00e86c7107a 0x3a45de82fb06e2) (w 0xf4529814d1056 0x5400b80130192 0x202c2ca85908123 0x5c009888f015e)) (q (w 0x10c00f801d002a 0x2445cb814d1056 0x1f8a00fc03d14a6 0x121435884390c5e) (w 0x1d943e684930786 0x95c23087330e6e 0x1de436a86d9177a 0x37142698df31f56)))))) (q (q (q (q (q (w 0x20dc5318a890fb2 0x1fd43d88033061e 0x113c00b80150026 0x240c25b803d14a6) (w 0x10e0a6882b003a 0x1f8c0d083c50e1d 0x1ccc34e8ce519b2 0x1fd43d8803304e6)) (q (w 0x298c269883513e6 0x29d40a286c7106e 0x73c16a409185f6 0x1d9c38b89dd0d62) (w 0x124c054816d0ed2 0x1f641ea84550a9a 0x2be25b8a6309a6 0xeec074c1911015))) (q (q (w 0x2ba0d0c01f049e 0x1ec401980910b32 0x5c00a80130fea 0x20d44f98043003e) (w 0x29d40a286c7106e 0x12dc01e8a5305f6 0x534415801d1206 0x20fc39481a1089e)) (q (w 0x294c22782fb0d8e 0xeda021c321007a 0x1ca400f804301d2 0x113c17d86c7107e) (w 0x2782021c03d14a6 0x2ec1e288010b32 0x310c0b880a70fc6 0x10c3fc809d0562)))) (q (q (q (w 0x20d453189f309a6 0xbec53a86c7106e 0x7c22787f50f62 0x240c25b803d14a6) (w 0x4c0a6882b003a 0x393a00fc015002e 0x1fe4099869d0682 0x4c00f8831177a)) (q (w 0x294c0fa8017002a 0x7e0a6882b007a 0x12dc227843b08ad 0x534415801d1206) (w 0x10e01e8a5305f6 0x1240c381690215 0x1d44396811901a2 0x1ac438c870f0ed2))) (q (q (w 0x151c09d83c307b2 0x1f6455684d30a92 0x1b1c41b883d14c6 0x1a7415a82b314ea) (w 0x1ec401983210086 0x113c00b80150026 0x7448184b703ea 0xbec00f814d1056)) (q (w 0x10a00fc03d14a6 0x5400f87f90562 0x20da00fc0170026 0xd0453a86c70106) (w 0x1fe409983050d3a 0xcc00f8831177a 0x5c00a80130fea 0xf452981f5089e))))) (q (q (q (q (w 0x20ac00e8903096e 0x744818561029a 0x4c064814d1056 0x10fa009c017002a) (w 0x294c0098b970c9e 0x20dc5448c03007a 0xf4529844f061e 0x744818013172e)) (q (w 0x294c64d814d1056 0x166c4654013807a 0x5e28e8b82802b 0x1c0200fcad309a9) (w 0xce74086ff0942 0xd04161886f1e2d 0xe84009403d8576 0x20e28f86c68087))) (q (q (w 0x1bca048c51b0bad 0x22d2057c6ef04fe 0xe601b803911f6 0x4a05dc7bd1089) (w 0x3261cf83a103ce 0xb1c16181451a09 0x232074c1b9000e 0x1a0455f408d8cca)) (q (w 0x53653788ba8267 0x170c1ff8d3d0025 0xc545b941698b82 0x18420b8c1e51c46) (w 0xeda0c3c1e51456 0x1ca416286c7020a 0x217c49787911552 0x1bc4155834110b2)))) (q (q (q (w 0xe5c4e68983060a 0x19941b881870742 0x5c44ae8c111392 0x27345308b34820b) (w 0x26da0c3c9c90a3e 0x3a9c41c800d0b56 0x1a044e68187166a 0x5e40c089ad0a3e)) (q (w 0x30444e4866501f2 0x794176817112ba 0xbb47128105125e 0x4a006c1e5020a) (w 0x347a082c6850d06 0x18844ca418783ca 0x73e1598d768343 0x197c353846511bd))) (q (q (w 0x368a0edc67900d6 0x20c6db88350d66 0x222c4d782ff01ce 0x25cc4e58abf1262) (w 0xf9c68f81cb030e 0x272c0d086790c16 0x9ce2268bba83cf 0x4a15ac63d0c15)) (q (w 0x2160428089010e 0xad2043c29b0a19 0x2642044c46b089a 0x3c64496899f0a4e) (w 0x2c2214dc9cf07fe 0x10844e742b590b6 0x3aaa14dc50f0536 0x109428242298452))))))) (q (q (q (q (q (q (w 0xd9c4c0430f8a12 0x300a1b1c9c91396 0xe862b283679a26 0x37121e2c2390675) (w 0x37414843d59592 0x378c50a808481bb 0x36606c80848843 0x4a21dc5c30025)) (q (w 0x2e4a21fc39d0736 0x11ec3e9444f896e 0x115e75d85d50232 0x2e7a235cb8f1235) (w 0x60c0094471872a 0x11ce37e86ff17a6 0xbb223bc7cb15b5 0x4a0bac17702ea))) (q (q (w 0x3520bbc67d0cfe 0x356085810d014e 0xfe44ca8c1104e1 0x2f72138c1e50c22) (w 0xbbc16f448383ca 0x85c0d8841885bf 0x1e341938a7f058a 0xdc43b7876d0f4e)) (q (w 0x18d220cc3410556 0x15142478c7f08ba 0x121664c84c30a86 0x1214080c1011371) (w 0xc9c111821f0442 0x1e3440f87a30652 0x245446e88a10f26 0x88e1f389c70bc2)))) (q (q (q (w 0x21445a486bd0019 0x6bc10b83270f52 0x6c406089a31c5a 0x88c53f82c51416) (w 0xaac1a082df0832 0x2d0c233817b130a 0x183424f84750cca 0x17840f283710c22)) (q (w 0xbbc4af8187138e 0x5c424183191396 0x12f4080400d84e2 0x6044d7851f1b6e) (w 0xf9c08280f902f2 0x3844e586110c1a 0xc64498800d05da 0x61c0f2848305de))) (q (q (w 0x12740c08012801b 0x5ee250825a8203 0x96a06bc0d70109 0x744af41af8306) (w 0x88e4a98c550b42 0x33a4138cbcb0025 0x99416542df99d6 0x1bfa132c2c71baa)) (q (w 0x193c4a1441982f6 0x81e10389a288cf 0x1bf201fc0f3007d 0x212079c6ff0306) (w 0xde44bd40bf817e 0x259c25e8968890b 0x124e2cd8998891f 0x2de224dc4331b09))))) (q (q (q (q (w 0x166c5ff449f8ac2 0x13762e08a208957 0x24c464a8ac9165d 0xf561ea8b2689bf) (w 0x174271c39d0025 0x133a02ec7011582 0x2492272c01d0082 0x248c48f891b039a)) (q (w 0x1c2c2d08e14839b 0x254a273ca5d0fd2 0x25da273c4e70dea 0x193c0e684e716f6) (w 0x211452e8ea50bc2 0x1047f788c31096 0x1adc35d84e5003a 0x3fbc53d88c2839b))) (q (q (w 0x7fc3068665099e 0x1aec60882fd0d6e 0x7fe00e8041005e 0x1ca41458cc31ad1) (w 0x230c42588510f3a 0xa2e0e584cf1fde 0x37fc35b81ff0422 0xbc35d8c1105fa)) (q (w 0xa2a0ffc01d0082 0x304417e8dff0d6e 0x74020802f0d76 0x3fbc61788c28423) (w 0x84c10782ef0362 0x1aec0178c110d6e 0x134108801d0082 0x1ca42b98d68841f)))) (q (q (q (w 0xbbc7f788c310a2 0x134107829703fe 0x1aec60882fd0d6e 0x10600e8041005e) (w 0xc2467d85bb0209 0xbc0e682110082 0x259a026c6b90083 0xdfc4af41cd87fa)) (q (w 0x2474181894a83ff 0x414309420f9702 0x84e0c785da8423 0xb0a145c18308e9) (w 0xaa45ce43099596 0xf0c4fb43fd86aa 0x11d62a485470276 0xff20e1c1c319c9))) (q (q (w 0x1e1c03042f785ee 0x5040a4809087fb 0x133e69b8dd88283 0x1396359852309a9) (w 0x139e009868d156d 0x145425a8a651b5d 0x12d428a8a9889d3 0x49e093808489e3)) (q (w 0x2cba279cbf91251 0x379c76d44f98aea 0x25dc6cf89228a17 0x1112289c9a11332) (w 0x64449744458a3a 0x7fe0ff894a8a4f 0x11a229ecbc51399 0x1e7c07385170b56)))))) (q (q (q (q (q (w 0x2684666892f135a 0x39e17189b712e2 0x11a64db85971359 0x23c045825b0245) (w 0x15062b08e6a8247 0x248c4938dc9125d 0x3f600c80fc8a87 0x4d200cc0190269)) (q (w 0x4c4042401b8036 0x3de07b80848263 0x212095c12b0109 0x494042411f823e) (w 0x4963458642810b 0x2ada09ac67911bd 0x7410045458d16 0x10262f384088403))) (q (q (w 0xc7216ec2d105b9 0x1b44461431d8a22 0x154615487b28a9f 0x70a285c6d10a15) (w 0x331419741c385e2 0x11d60128474865f 0x2fa150c2a109a9 0xfd201fc03f023e)) (q (w 0x1c5c3898743070a 0x226c48f43858562 0x7d443e88f11172 0x2ab441b878f14c6) (w 0x1afc4a68621107a 0x1adc4c086bd12ee 0x154e30b897c87eb 0x25dc29183f50d8d)))) (q (q (q (w 0x260c35b89810d7a 0x260435f894d060a 0x260462889830d6e 0x37121fac9830d6e) (w 0x261215fca63057e 0x5c43614555803a 0x154c26486c50da2 0x16161fa896118a2)) (q (w 0x7a22d1c5a71bc1 0x14bc59a88371512 0x25dc360894d07ea 0x59c2eb41e98b0a) (w 0x7a448f45b98b4e 0xe9c2028ec483d3 0x3fc22dec0f90a1a 0x3cdc57d840710fe))) (q (q (w 0x16f62ab85590b7a 0x16f42db85bb15f5 0x140c43486ee8b7b 0x38844bf45bf8b2a) (w 0x140430a86650d1e 0x15641f18a9d09d6 0x7b42df8bb70aae 0x26142a985bd1d5a)) (q (w 0x20d452e8837003a 0x1b044a6852f166a 0x22e41b8814287c7 0x744c2887d11e2) (w 0x27740c88ab28a03 0x186c1f945bd8a5e 0x13ec25f84150092 0x39466d8de90bb6))))) (q (q (q (q (w 0x2bc2de80790312 0xf8c4bc85a11586 0x27ec39787c70a02 0x2a3c556880906b6) (w 0x20f45548a8914ba 0xc2c59a8837106a 0x744c2891f0a5e 0x15942bc857b12f6)) (q (w 0x1b044a681e90abe 0x23c445c858512ee 0x1e61fa896110fa 0x1ae44bb81570149) (w 0x1e61fa80791302 0x1bc20abc7e91b7d 0xe0c5f341898702 0x13a423086d483d3))) (q (q (w 0x36bc41b8a890afa 0x15fc0658a7487c7 0x20dc5448f6287e7 0xfcc1f189fb1b5e) (w 0x23c425a851505fe 0xf8e4c0891f10fa 0x27741c78deb05b5 0x16cc52e89f307c6)) (q (w 0x36bc11f88350b6a 0x13b474888f11172 0x260c4c0891f05fe 0x123413a873e85b7) (w 0x16640e3898487c7 0x79417641c78b4a 0x1056310898087e7 0x70a230c6b912ed)))) (q (q (q (w 0x21f447888b905fa 0x13f20e1c98512c2 0x1adc76d448d81c2 0x1112230c4610992) (w 0x16545db4445897a 0x1aec807894c89d3 0x260c35c897708c2 0x6ba230c91f0d6e)) (q (w 0x2b6c2aa44998932 0x1dbc25e84ef12f6 0x29743918afd0be6 0x212c42287911552) (w 0x1132277c4611302 0x102c0e1806d003a 0x19e432186450396 0x25fc3268d1f1776))) (q (q (w 0x3b842778b4913ce 0x1b044c1894d1bfe 0x73a0e1c2d10d7a 0x39246b682bf018a) (w 0x25ec2b58dc50bea 0x298c43e88f11172 0x1b1c41b8a891be6 0x260417d89790a2a)) (q (w 0xb6c4c241cf88c2 0x25e436881cf003a 0x23414641cf88c2 0xbec168898505fa) (w 0x391a046c4611302 0x31e44bd860b07ce 0x253405e808d003a 0x297416886bf1bfe)))))))) (q (q (q (q (q (w 0x36bc41a8a8f13e6 0x260417d81c312ee 0x25dc0e7898308c2 0x1e44bc81c31cae) (w 0xb641df86b0811b 0x21c4bd80e10646 0x16540e3859b0e86 0x27cc37886ef071e)) (q (w 0x25dc41b883514ba 0x14bc17f85330d8e 0x247c4c2830f02be 0x36240998b17020a) (w 0x260443e88f11172 0x72c55f866508c2 0x23403c83ff0c22 0x25f42308d6e80f3))) (q (q (w 0xe0c379407980f2 0xdfc236408d8b62 0x25d42308414817b 0x2b4456407980f2) (w 0x175c22e88ee8387 0x5e400d41c78baa 0x5e400c401b9dba 0x1b1c31940198036)) (q (w 0x212c4228aa914ba 0x73e25786a28037 0x24ba16cc64f1255 0xb6216dc947061a) (w 0xb6e16d8467061a 0x267217fc64f131d 0x193c4d4430f8c9e 0xefe2da8df48647)))) (q (q (q (w 0x1056327865b0391 0x3da130c2b304c1 0x1182159c1051a82 0x1aec23780410006) (w 0x15ac15f44ef803a 0xc3c06682d88a03 0xd2c1558dc10d72 0x1ae418745558aca)) (q (w 0x161602682ea8aff 0x16142aa830305b1 0x193c4dd45558da2 0xaec00e80028b0b) (w 0x15945ce45b18aaa 0xd2c15585b105d6 0x1b442aa82db08ce 0x16ec2db801285b7))) (q (q (w 0x34f420e86a68aab 0x4c08282850856 0x34a45f68a8702fe 0x96c6dc441d83ca) (w 0xa8c3528cfb0e1a 0x7946948013020a 0x281a215c41d0632 0x16cc1f9841501c2)) (q (w 0x1bc437783710702 0x20f42318a5d155a 0x147c04181e3106a 0xc5445e82d905de) (w 0x57c20e83191c32 0xbd4332864d0856 0x20e56386810da2 0x20e04189d70645))))) (q (q (q (q (w 0x14dc70c85750b21 0x1434284830f0b2a 0x1b441ff82d914a2 0x107407c82b2883b) (w 0x182a159c3ff16ce 0x55c27c441d820a 0x10ae18784b50aea 0x12f42b28c1309e9)) (q (w 0x22f435c842a8a6f 0xace15983230d76 0xb6415986231c31 0xbfc368808308ce) (w 0xace1cb82108107 0x386217fc62508cd 0x1b44215c0830c42 0xec15f82ea88cf))) (q (q (w 0x12d42ba84f9152a 0x13b4368830f09de 0x1fcc4048c7b0d72 0x216442b885d0fd2) (w 0x20c2d08b5f0a32 0x1b4434082f50cca 0xee23386bb117a 0x142437a8535061d)) (q (w 0x11841cb82ed0c12 0x1aec16c88bd05b6 0x41401d832301f2 0x184a01dc6d10856) (w 0xb6c45e42bf83ca 0x2b1a16dc6bb08c2 0x146429b403b8076 0x119e2b58aa28857)))) (q (q (w 0xee01d82ff0105 0x36c2041c52f05b1 0x1b642a4839d067e 0x15942cb84bd17b6) (w 0x2b7c17a801d05d6 0x20dc3ec8a890da2 0xbfe57e883514ba 0x105227cc6811435)) (q (w 0x37e41dd86f104ea 0x13e417a886d1566 0x19646ac81911e3a 0x202441a8a5d05f6) (w 0x2bf441f8729107a 0x20c17f832302be 0xb64368803b05f2 0x5ff)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,139650057699387),(2,14647093112288856678418),(5,15089733908562725355524),(6,1144041311227420798),(7,1153058408301519017),(8,968378385838825631),(9,13825851550),(10,210015244476475),(11,3468402264857372975129),(12,119857237680279),(13,115159334885208532489584696),(14,2089179),(15,13023815695588878073876),(16,140754602614959),(21,94904624722236330264117283),(22,1062978720179380399),(23,136904634491092),(24,15906611389),(25,1153061706232447158),(28,1396215943801511943),(29,1053969318679650413),(30,93095110286450876052054066),(31,7158160948402228273300),(32,1121524964774281385),(33,1148531167496429742),(35,960664442732669702551944470537),(36,145140367032329),(37,1376393),(38,136904902926505),(42,314474550939730096870578503684),(45,15089778950057228369924),(46,1153061707843354811),(47,1369127825113989160),(48,96725281459813916304801824),(49,1441184869865873447),(50,963883583579685063),(51,140754602934447),(55,13691617436),(60,1523770),(61,8670969634170376511647),(62,14942214005766452543494),(63,1585326998124339232),(64,1441211807900737568),(65,1053911040402497625),(66,873801142919995547),(67,9150625514134081011862),(68,1067482319807004875),(70,210015244476447),(72,12987052815129657401376),(73,1540300897388240918),(78,1396148323836420118),(79,1319070),(80,208915598770261),(81,1071986469458370723),(82,2039860),(87,210015244501039),(89,76170997605355808047456415),(92,106663500767381),(93,3121499),(94,8518926508087076287397786976043012),(95,873787398487720084),(100,9408879919619531792553),(104,10182836931263069331474),(105,10182981046451145187346),(106,46528578015425499835378633176240037896),(107,873797844385112213),(108,959373384130732181),(109,84628054252200187905843208),(110,9298113880736772030613),(111,116560313417877),(115,5111707026662702961258573790675006),(116,419241834482153723785581903619685368332292),(117,1153061707239088311),(118,10256632915856673923090),(119,10256777031044749778962),(120,10256777044239291965458),(121,140754603065503),(122,8781505959233354866731),(123,968380584794800279),(125,126456051998774),(126,117658684211351),(127,9408897950512796254391),(128,122608902586519),(130,16040911006),(132,16643334161),(143,873787398823321755),(145,1148547111958536367),(146,1148547663124029642),(147,986394981894955163),(149,873801142920011931),(150,93699573259375107755196438),(152,986394983572717723),(153,140203236450505),(154,129208120066204),(156,4686036005155095937084),(160,12987052815129321644061),(161,8518926508084899576100688876322820),(165,126033911165968225795260436),(166,38387859308217061452742711),(168,140753462190253),(170,67103537305263849730162838),(171,187475121897525),(172,1117009269243183173),(178,11437233557518980227103),(179,210015244001311),(180,77077802691065819533222057),(183,136347495374903),(184,127005875413161),(185,12080193588),(186,100616455331999),(187,16040943774),(189,131406606549150),(195,129208119910569),(196,210015244632111),(198,4612100382032457539620),(201,97318457409704),(202,1319068),(204,252562438029986282804158283780),(207,176480005750844),(208,139651399532665),(210,1342132618984276011),(211,124825206662251983023669283),(212,4686036005154961473596),(213,1693419986250817561),(215,122609909481663),(221,12629004730224578821920678820347691012),(224,8191322753160931885214),(225,10182981076688318988309),(226,1058448728917385385),(227,479135685262898236344931222243862743400452),(228,579387977797812130688010534940),(230,117659958763574),(231,1153052362329940169),(235,10846928735012546469922),(236,10847144912193109418018),(237,129208120090800),(240,140203504943294),(241,563016480049528885),(243,9372063011360159899774),(244,210015244443679),(245,9408893422719886155930),(247,93096659623816177224441909),(248,1035923583082487970),(249,109963646017594),(252,69958675637457903765516631982135623684),(255,1144014372990345268),(256,1121516717966958718),(259,1144034166347645011),(260,138555109113959),(261,1441184320042999840),(262,138555109982332),(263,12215287865),(264,127006881923230),(265,1585318751787155485),(266,193134968324319696343904960528),(273,117659824545844),(275,6369414459848786694579663816376346),(276,16644735065),(277,119861129420883),(278,140203236311206),(279,126038708035550860536143922),(282,11806871069256799731771),(287,4464535452037144838166),(288,206723622051925),(291,1342130966160039973),(292,11363613216609780801565),(293,1459212463790161989),(294,96725429042773705840017453),(296,8670969634721742938284),(300,1035894441594568796),(301,122609909481630),(302,1053964920901877919),(303,122609909481623),(304,1878059873988960291),(305,1153052360450621608),(306,419240505051333842832675678643351265001476),(307,138553096568925),(308,106394253839166548621008928),(309,8080592741425252499626),(312,9445881501855595815086),(313,1058472920656478411),(317,1148539964663226551),(321,1153048512025919663),(323,1540281106178695193),(325,127008559972543),(326,1720477324451766382),(327,14094132226410848960564),(328,9298014799895232462997),(329,1153051260939133103),(330,1035929631403188345),(333,136354945728601),(335,1369121227842879528),(336,1866199586675567090989660689825800),(339,114912791199944),(345,8523287579795943514278),(346,127008559906974),(351,1071983718196240553),(352,841825826218405933860268695589),(355,1387139475112747028),(359,1144052858045317213),(361,126455917781044),(364,128651249950744),(365,1121524962558976109),(366,11438125272444625674278),(367,1153061708111732919),(368,12987471649895002865750),(369,119861130461267),(372,981902378725490711),(373,1135035763588440154),(377,26297272802366881110859801),(378,1144052859521712237),(379,563000534647611433),(380,1135035761172521014),(382,139650460467263),(383,8634116645429556748397),(388,37782326334113491792052260),(391,1053958869426741332),(393,117661972283475),(398,572004987136688190),(401,1053959968938369110),(406,52177918696914427649436388845980712978),(407,28685404098480700806685067872293032377716230455302),(409,14094276342698436444246),(412,38387453542908282603651134),(419,544987237864374289),(420,12617996333166656921670),(422,140204444147887),(423,9372081016411545583740),(429,208915598319661),(430,1711436583582212125),(432,1058467972921286843),(433,76776087821537072431087708),(434,139101912670395),(435,37782916783066031587999818),(436,69824827285529),(437,14228742341),(438,227057674706999),(443,1414162722144378906),(450,28683162828666156985474082927229408600369316020228),(451,130857655820461),(453,140204444541023),(454,210015244214303),(456,115463853326510728799469599),(457,122106156644342787438133278),(464,4612172458870298001482),(466,139650796044470),(467,1040435979809480854),(468,463915845555757097),(470,572025880273674325),(479,115465033918149040544563231),(482,1058449279075770522),(484,1693445826988646440),(485,1144052858179993724),(486,119860593516741),(487,1135026967226851414),(490,37782326473742674574090260),(494,11953868503918762827842),(496,1144052858447954015),(497,117572131562575955409108998),(498,65289816615538114453618882),(504,12027664488512367419458),(505,1040435979809530006),(506,12483264570),(507,572025878327550011),(510,119695462328302229329870880),(513,8456454161),(516,13355929156956256428111),(517,102266125508775),(518,616563659809352239834249511062),(521,14094370921041806483550),(522,579393721339162456438645964828),(524,9445881506254179254430),(525,567654461237022866989639338716439488102406),(526,15503769758),(527,102762089264516544363470873),(528,8670969634721742938274),(529,136904701567177),(530,1040454123899175063),(532,206716306890807),(533,37782400260718418851315765),(541,1148540514956066990),(543,140201558532283),(546,414381199336071193),(547,932356736383549611),(550,119860459299015),(551,3468402267056597540889),(555,32154218088736844192799426168134458004792840249362),(556,1585318751787130949),(557,968380583385489559),(560,16711630906),(563,309513422935809798527194284052),(564,1135026967227105375),(565,12987318527507672244276),(566,8518926508087076318922984367636484),(567,136903896236219),(568,1058448729051619482),(569,1153061708312985787),(570,31606021167544139204145519899826778643484100395014),(571,4685914399168258302005),(575,871611340931051095933804150816),(576,210015244394575),(577,127005942538409),(578,981886981871714367),(580,4464539958933763620920),(581,63477574189989475275853961632814792770),(582,12618253041643951898694),(583,981902378725433398),(585,981901275522916436),(588,122609909457087),(589,17780270328602092265278209970992627716),(591,186923084324937),(597,1720444883825385563),(598,1513254010252525640),(601,121510263562434),(611,1513276000686424140),(613,382840057146810393),(615,106397868761491648912359456),(622,140754602877135),(623,76776087272046238496342069),(624,140204444541150),(625,1148531167496462510),(626,12544330956260646477844),(627,1058472919515381918),(628,1040449725718405215),(631,136904902926548),(632,15237582628563058335823),(633,1693479911849508917),(639,963874786144207003),(640,8458074317238877317863678712791044),(645,14020480361403232649309),(649,76170370371003156592574520),(659,16912449569),(660,11363577186163293044765),(667,37782400260718969546653749),(670,1144052856032034879),(672,12986931216290182504479),(673,14020660522986351591448),(674,9408897950511386706078),(679,1711496515489841277),(680,37781219511454120953511958),(681,126456320434234),(682,122610245099694),(697,11806479191216153337904),(703,1121524958465204308),(706,1053968765031391334),(710,138553297944788),(711,140204444532860),(712,66526762467353),(721,12987079835627641102361),(724,12618036867212637823055),(727,1720444883556851791),(732,14094897809208094949407),(735,115460939173380065542201471),(770,3434429106416349445111423792840035259767635972),(771,13208440772759499882534),(790,10256777031044749778965),(792,1585318751786737685),(797,7343049350197241128486661276581930),(827,14905469169396917846062),(854,1396185707164639270),(858,237501088940082),(879,314469112544613947088292192278),(880,12986931216839938138173),(881,1148547110146531482),(884,1711436585125765173),(890,68725181423641),(898,1148557009912447198),(901,1531292598487392281),(903,14351864145614343290884),(905,14499438098204019703812),(907,14647012050793696116740),(909,14942159955973048942596),(910,14794631044877875544068),(911,136351657132089),(912,229256563884124),(913,1387141674270367780),(914,3481897),(915,9150639029325103300719),(916,3547457),(917,1148544913472184495),(920,3350793),(921,14315015698961427202052),(922,63140905975321729185755990396451733508),(923,14610163604140780027908),(924,14794640053176776130566),(925,14942204997467551956996),(926,130869614444426742494085140),(927,14351918195407746891782),(928,116561655308372),(929,14610172612439680614406),(930,126941269766614630185648198),(931,233103042428978),(932,2892123),(934,3219733),(935,1711436583984914485),(937,1441185969578876953),(938,3350805),(939,3252503),(943,3449113),(944,819721658540924933),(946,3186971),(947,3219739),(950,227055728476210),(951,231453774987314),(952,235302065684530),(953,3252519),(956,208915598639163),(958,3219755),(959,963886880704323638),(964,3285297),(967,3416373),(968,3449141),(970,12617996333166656397331),(971,3547445),(974,3449143),(977,3383611),(978,3416379),(982,210015244574799),(983,1148547113099649225),(989,38387342839901100647579680),(990,3383643),(991,3514711),(993,3252549),(994,3187015),(996,3252551),(997,1724932538856038453),(998,3187019),(999,3219787),(1003,3514715),(1004,3416411),(1009,229254751731762),(1011,3468402264857574285337),(1012,3449173),(1013,855786745417285800),(1017,3449175),(1019,210470662604424519479910858758),(1022,12987079835627641561168),(1028,3514721),(1030,3416421),(1031,3449189),(1033,98964167401524),(1036,963880284776161431),(1037,3416427),(1039,3481963),(1040,12080324660),(1056,3800452668132514504777),(1059,4612231013361833705528),(1060,1441184869328953369),(1065,4686036005155968368732),(1069,15503974607),(1073,11806817027163534458939),(1077,11363757331797856657449),(1078,8633895951455629451327),(1085,1878054926387961875),(1089,98964167139380),(1093,16644751449),(1097,1720444884026613847),(1101,462835199969599190163062784123857193189380),(1103,14362288217),(1106,948300458099523992072493334532),(1110,10182981049200192692242),(1111,16644636761),(1115,13355938164705535516714),(1117,1720444882952609847),(1118,1053941277240696884),(1119,1720477324451766366),(1124,122607896027295),(1125,210015244501051),(1126,569483248557709473859642834972),(1129,1585318752055590937),(1135,130857655943324),(1137,563016481123246136),(1139,1148520721666203814),(1141,12987079853769784754256),(1145,1387177408398270500),(1147,1531292598621872196),(1151,11437553315291949621286),(1153,981897980142665818),(1156,76171071248199321952534684),(1163,100063880609846),(1180,13423149177),(1222,15436677241),(1255,136353804877913),(1257,206720400826456),(1260,1148547663123751107),(1261,3121461),(1262,14462598659850004201478),(1263,1582191371073917402547305542893572),(1266,103366643802266),(1267,208915598770229),(1268,206720266608692),(1272,1148557009912447166),(1273,3383607),(1274,15906726044),(1277,14499483139698522718212),(1278,1582216129875072045039775274549252),(1279,9408879931715770310831),(1280,1071985916682657967),(1281,1071985916682657955),(1286,1117014767607267417),(1287,1071985918763294925),(1288,1071985916481134748),(1292,140204713033950),(1293,1148548761293119647),(1295,12765570287955625025562),(1296,140754602934479),(1297,140204712902863),(1298,140204712902846),(1299,1630363545428901930),(1303,563010433742094389),(1305,129208120066218),(1306,1071985917487964323),(1307,3320792278522405650501),(1308,1342104578082299938),(1309,14130485216627453763609),(1312,102266795712536),(1315,1071983718733037726),(1317,1531273906991308805),(1318,38387453335714659312222246),(1320,1040449725718405270),(1322,1387210943570026501),(1324,208915598630972),(1326,3383679),(1327,3137913),(1329,3416405),(1331,1866199586675567109017255218135060),(1332,1414164371814653978),(1333,1135011022027194517),(1337,187475256262750),(1338,36573400640615597048528916),(1339,15436029957),(1340,1058467972921188506),(1342,226507516215352),(1343,1387175209643450404),(1344,15238064573652946378846),(1345,210015244476478),(1346,170978017976361),(1348,3416445),(1349,3121529),(1350,140754603008190),(1351,3383639),(1352,1058466323385409690),(1355,819754096617234486),(1356,15237582610421116452943),(1358,12080865429),(1359,210015244378174),(1360,1144036913717887150),(1361,28413151358217949832331284),(1363,4685936913868196036687),(1364,3449209),(1366,3514649),(1367,113944505377854945593835528),(1368,235303609237560),(1369,14094897809207826440224),(1370,1711496513341857877),(1372,1391659017658638358),(1373,10182981046451346538517),(1374,38387342839918694712868896),(1375,130857387614409),(1377,210015244443710),(1378,1148521271623344282),(1379,130857387352233),(1380,3121493),(1383,1148547113099509926),(1384,4685936913318104604734),(1385,2892117),(1386,1558296054712688666),(1388,15503843531),(1389,210015244501047),(1390,208915598630965),(1391,210015244443703),(1392,140204444573918),(1394,4686036005156035461182),(1395,188421),(1397,15503581353),(1398,130857387237539),(1401,17114652838),(1403,1040432681274597526),(1404,16644882600),(1406,206716306915383),(1407,228706539470903),(1408,1531290399598616581),(1409,206716306907189),(1410,130857387548873),(1411,12617996333166656790595),(1413,693273021061321334668216442900),(1416,1153048512159940783),(1418,1040453574143271080),(1419,15503909071),(1422,309512516130751096919064748057),(1423,136355481845859),(1424,38365611197765780921311502653806152128594427559940),(1425,7748194937405214223364851924860934),(1426,11363577188362316300313),(1427,208915598639157),(1429,103366958029716727928602697),(1431,12544200348022960726041),(1435,1711436584052023349),(1437,11363460092572981239833),(1439,1396149973036736534),(1440,1441182670104338464),(1442,2556458485534353883641903864349976313585440539251493093380),(1444,208915598762044),(1446,12214280245),(1449,14351958748145626693636),(1452,1261054628464893974),(1453,842274297670394025),(1454,572025879535648827),(1458,206716306890777),(1459,127006882062499),(1460,8633932013241286017178),(1461,3925059115734442115544356410502945188119363588),(1462,12544200349672563974164),(1463,138552223965364),(1464,4612149939772045303858),(1466,12544200349672563974212),(1468,1531274456948449353),(1471,1585318752055656473),(1474,15827878422978912510032),(1475,15705358435),(1476,232759326963731764562383650841),(1477,14027415752),(1478,93090424309049696622772249),(1479,1585318752055631897),(1481,3468402263757861330969),(1482,139649252049017),(1484,1715923141249335328),(1485,4612109407375801679904),(1488,563010433741979690),(1491,210015244632123),(1492,1715905546915610656),(1494,140204712976606),(1495,21104029944754542925449669512970420228),(1496,1058472919582498986),(1497,122060220710935),(1499,1040453574143418569),(1500,1153052362329907400),(1501,15772475590),(1503,11363464597822077575204),(1510,102266795630643),(1513,140754602647727),(1515,1396148323836420134),(1519,106398090095398386175434784),(1520,572023679237136409),(1524,1891580569281298461),(1525,11585127268431583174682),(1527,126458065264724),(1530,1058459725174702275),(1532,206716306628633),(1533,1058450378654703779),(1535,1720444883825385566),(1536,1153058408234557624),(1537,208915598770267),(1539,855787295844130979),(1542,130857722060849),(1543,1058450378654703791),(1544,136904701305001),(1546,119860995530845),(1547,12617996334815991488582),(1549,210015244238879),(1550,210015244181535),(1551,11437481256048577101871),(1552,8043735249083731468372),(1553,208915598319645),(1554,1067481766225600674),(1556,210022760964158),(1557,122608164495519),(1558,129208119845033),(1560,1441185969645985817),(1562,126458199482454),(1564,1585318751787196445),(1565,11806479191216354689072),(1566,11806479189566885912624),(1567,1117012562744901725),(1570,139652608213087),(1572,12617996334815991488534),(1574,14130485216627722174506),(1577,139654621102206),(1581,12544200349672429731917),(1582,1531272257522516045),(1583,14363033689),(1585,28317832031714857941190544562782150670487830790150),(1586,1144050659156279385),(1588,139653412798585),(1589,136354072313897),(1590,4686035995257142181913),(1591,37782916629923850497703956),(1593,15436415097),(1594,102762052371028396944760900),(1595,136351522816052),(1598,1540281106246066198),(1599,15121510078609214046209153087049875460),(1603,25502392397),(1604,4685954936513512489010),(1605,11437553315291949621270),(1606,11806488197316097802265),(1607,1153052360316616880),(1614,1071974372346740822),(1615,9371986440819572383945),(1616,1585381974108504152),(1617,130857723322443),(1618,1878059874593038386),(1619,1747441190875791432),(1620,14647124667723489001476),(1621,116561655005225),(1622,14351949740946371952644),(1623,12175328514744127152194),(1625,14499546182396724600850),(1626,14499559723433250127876),(1628,116559507824724),(1629,13355938164155175510058),(1631,138555109474428),(1632,112162871140533),(1635,127248593063336578107744306),(1636,1825538196356770724629394328084501),(1637,1441184320110108703),(1639,29231214808625535312688619515614779011505802403858),(1640,206716306890808),(1641,14094897809208094949455),(1643,9445881496906518421662),(1644,36573400640615595303673875),(1647,11437945212580626333755),(1649,136355146301539),(1656,1387141674135920659),(1659,14499523693536048365572),(1660,423386199433322525),(1663,128654940856372),(1665,1878059875398467634),(1668,227056332455986),(1669,187473309876274),(1671,1144050659156230239),(1676,1720444884026613839),(1677,12617996333166656446483),(1678,1711436583582261301),(1679,15772475558),(1684,127007486189734),(1685,8781708646508911755420),(1688,2089298664070889265111775794298884),(1689,206716306653209),(1690,52178243255081260601996605983754985491),(1691,1585318751787130912),(1693,130857387352239),(1694,1071983718196175017),(1695,138549740404857),(1696,130857387614403),(1698,56830135562433993278825028779537268754),(1699,12544821914597103476838),(1700,1058466321506148515),(1702,128658296479850),(1704,229253677752355),(1705,11363685296194319745077),(1707,1148521271623344298),(1708,1441220604195168281),(1709,104466155413658),(1711,1720444883825385559),(1715,1531273906789720089),(1717,138554371817629),(1718,208915598639149),(1721,118488824206697214043758598),(1722,4612127417925617803317),(1723,1724175665335251888982071854546948),(1724,4464553466435654320178),(1725,1720444882751512631),(1728,4612231006213263294520),(1729,1751954682080706564),(1732,129208120172745),(1733,8781713142958693646504),(1734,1720444882751512638),(1735,4612231004565740650549),(1737,115463853326510728799469615),(1738,1387139475112869933),(1740,12544330956260780974100),(1742,6973432276343333781560),(1743,4612095880082298961945),(1747,138553297895597),(1753,945890769034245210116815806546),(1757,117572721930475793989894150),(1758,12214804537),(1759,230905831194677),(1760,37782326334113491792052244),(1761,4612172461069388365874),(1762,12544348970109601751060),(1763,1153061708312830135),(1766,1720444883825385534),(1768,968378385771577503),(1769,1540287703517159497),(1770,1387139475112828948),(1771,8539104914706652051221394063671300),(1773,1765455589385273416),(1774,1148518522038853782),(1779,208915598770235),(1782,855786744746107034),(1783,11437526295343385591830),(1785,208915598581789),(1787,11363464596172743024660),(1788,1697925783156621341),(1790,572025879401291831),(1791,102266796671027),(1793,945892580172053001060945158205),(1794,210015244476471),(1796,562167573798011413349219853654847337398278),(1797,1148548761762881719),(1798,229256563884091),(1799,572025878461775931),(1800,1441185969646010397),(1804,1135043461243666541),(1805,229256563884123),(1806,8523364145386782736542),(1807,130857387679935),(1809,1040435979809628329),(1818,193520221224977),(1820,74960116241694540401262756),(1821,999917329072120009),(1822,14351828114618972332050),(1824,1720444883556876335),(1825,9408879927317589729454),(1826,1148547113099706558),(1827,1540297599121809478),(1828,102766738411480520912969796),(1832,1035945570563047519),(1833,1144052858179518559),(1838,11585118262331840045082),(1841,129758144225455),(1842,126458065649748),(1846,139646433435737),(1848,4612231013361833672757),(1853,138553901154425),(1857,8781708647058735063199),(1858,103371791617164167521058838),(1860,10330996435371281530902),(1861,1693479915943305304),(1863,1135024762164027481),(1867,1720492717882990702),(1870,136352864600167),(1874,14094366432287129591914),(1880,1135009372893577279),(1882,1040442578087477443),(1885,1585317652275585055),(1890,986394981894971547),(1894,1116992771199557683),(1895,954863182198333499),(1896,963886876879200342),(1899,963872583362273338),(1900,1035930177400258623),(1902,106663500800151),(1904,102266662002749),(1906,15384998937023834923076),(1907,1135033556780425301),(1910,175925887434769),(1911,103371644043164846922571798),(1912,136355146694762),(1917,15435874337),(1918,1035927978377003071),(1919,127008559980710),(1920,8781505963632006348969),(1921,38387342839918694645801010),(1924,14094366414690983952478),(1925,136354877866057),(1927,102762089264516544363667485),(1929,1144050657008746559),(1932,116561655308377),(1935,138554169589859),(1938,954863184950042678),(1942,1116991672023973949),(1945,4605416964377704398882368157083777097883959324),(1950,116560447045689),(1952,12544182333624451244061),(1957,954873080554692680),(1962,8744815148463807750298),(1963,11585118262331840045098),(1964,11275280441),(1966,11806195461140892614685),(1967,8670956115124821655739),(1968,63140905975316892338747881808950509572),(1969,25502392365),(1972,8670956115124821647541),(1973,8120901649),(1975,65139311434401898717812792194119106566),(1976,9150512907099087233144),(1978,8670965130571285889173),(1979,14020561426196525269084),(1980,1071985918628880557),(1982,960756323050346804231322861572),(1985,963872586918969395),(1986,11806461176817845182512),(1988,1860040527677186101),(1993,208915598770253),(1994,11437526295343385714710),(1995,126451958202457),(1996,138546787590233),(2001,11363577201006901370909),(2015,93700901641122298884218921),(2025,102766516906484827102527542),(2026,1053942376483864633),(2028,84632629630279787722784790),(2038,623977999536475226615006535705),(2041,29622077177831479294066738)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457315 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbac2b2859105b1 0xeea27cc6d1003a 0xdc416c819104d2 0x193427c85950e06) (w 0x1ca441e880905f6 0x159417f8105107e 0xbe40418afd05d6 0x9a6368801d0076)) (q (w 0x4c6f784071765 0x165420a826d04fa 0x37e43788a9f0646 0x21b456f8c1d15b6) (w 0x27cc17f826905ea 0x20c57e883514ba 0xec17c82fb0cb2 0x188c14f40838da2))) (q (q (w 0x17424a847284d3 0x1c2435182db0e12 0x1b440418e190c9a 0x9f61b6884480bb) (w 0x1aec2778ab505d6 0xbe402e82f5061e 0x1b440418e190076 0x1b440418e190d72)) (q (w 0x20c35d8e1880bb 0x28ec16c40838da2 0x1bc404188bd06aa 0x1a0417a866506fe) (w 0x1b4401d82f900ba 0x17630b85850077 0x2c439983251c79 0x38d43f1854902c6)))) (q (q (q (w 0x12f427b81410122 0x10ea041c7d90a36 0x95c04140918b82 0x2a2454788090db2) (w 0x159441b8835107a 0x2ea436c40838b2e 0x58e1c18c1a8283 0xb6e1de82970d51)) (q (w 0x12f42d680e509ed 0x1740528e1881cb 0x3341ea42f58da2 0xbc175856b05ea) (w 0x17470c803b0992 0x17470c857f0da2 0x1ae470c403b8da2 0xc3a02ec6d100ba))) (q (q (w 0xb6401d805d0a4a 0x17627187008077 0x24fc49d8b1d1231 0x2c7449442d99266) (w 0xbd64ab89b11336 0x1bf2179c34105e5 0x118217cc6ff1c3e 0x31da17fc00308de)) (q (w 0x15942c8430f814a 0x1bfc1cd80908647 0x129c2ea43258dfa 0x11ba1b6c5990ac6) (w 0x1c69a439b8d72 0x2a7414843d581a6 0x1cfc6dd8d18882b 0x79c4e0443b811a))))) (q (q (q (q (w 0x11ce3628b950c2e 0x1912253c0d7017d 0x3a0c00944e38cf2 0x30b433c8b170aaa) (w 0x13e60b48bb689df 0x27c2284c49d0e09 0x1fc228cc7050516 0x388a29ac3491dca)) (q (w 0x96c395457f8192 0x4a2c2c08f0116 0x16b619a8397072a 0x16c60c8830d0215) (w 0x16ce230834b1b81 0xb3c18486b309bd 0x27341aa86b91346 0x257c0de83010d6e))) (q (q (w 0x265a2dec9490d76 0xadc3b645c39842 0x16742a045c58bca 0x13ae2af84ea8a83) (w 0x34722e3c6b9005d 0x14fc3f145c99512 0x1ba42fd8a7e8ba3 0x17a63c78a890bcb)) (q (w 0x23e42f486b91219 0x1b442a145c98b92 0xba2a1ca890696 0x1324592854309c6) (w 0x150e3c7834b0556 0xbc2ef85d11331 0x150c27186b91336 0x3d5c72e82170076)))) (q (q (q (w 0x279c1bc8b270c9a 0x150e3d28a890556 0x46a2e8c267166d 0x216c14545e980ee) (w 0x340f789728517 0x1ae44d1801d0b7a 0x1e3c1a5801d0b8e 0x1b442e841ef8a86)) (q (w 0x1ae40f7c1ef1512 0x1746544874e8a87 0x2a242e885e51369 0x174600e85430f1e) (w 0x179646a889913bd 0x692123c2471ead 0x5ac7ab8e5d0bd2 0x133406387e30236))) (q (q (w 0x1b6437487a50556 0x15ac544835d0696 0x1d443c083d5044e 0x354438e873b0ed6) (w 0x17243d282ab06b6 0x51c3748463004a 0xb24544834b0db2 0xec314878f0696)) (q (w 0x6961558a890dd2 0x30c46a8d831ef9 0x17243f181a50616 0x118c0128bbf0a86) (w 0x2a2436c81470dd2 0x1e3c155834b0592 0x1d441ad871c8187 0x1b6437484630b92)))))) (q (q (q (q (q (w 0x34a0d2ca890696 0x133405681a50606 0x51c0128bbf0186 0xd2c1648a890db2) (w 0x2fa012c78f0556 0x5ac12340ad81ee 0x89c05b811b00ee 0x1dac3d282ab1692)) (q (w 0x9c39d87810e3a 0xd2c36c84630b92 0x9454486e904aa 0x1f8c05bc53f00ef) (w 0x39740cd813d0bee 0x1e9415583791eae 0x1ba41a586d9004a 0x66c05b40c39512))) (q (q (w 0x943d28f571cba 0x2de544834b0db2 0x1b64124830b1261 0x272c3c78a890696) (w 0x30e2e880c30a86 0x1dc003819b0659 0x17dc3b587e3016e 0x1b6412a84630e3a)) (q (w 0xd2c1558a590dd2 0x9c2e487a51512 0x292012c0c3004a 0x804167820709be) (w 0x16f435b86b91346 0x9c23989ca804f 0x2de23f85d680ef 0x64a061c02718a5)))) (q (q (q (w 0x191435281510502 0x64e35b8108827b 0x2540fe830711c1 0x3bb204cc1bd0132) (w 0xd5439287b90602 0x244468f81cb0132 0x42435d88e90326 0xc040cf8eec8133)) (q (w 0x244435d88e906aa 0x1adc488864f0d6e 0x1cc03a804f0392 0x264028805300e2) (w 0x186c46640998212 0x1d402780530132 0x266038807300a2 0x1b62084c3551dd9))) (q (q (w 0x26c2cd85651732 0xc444704193812e 0x165c2d084028337 0x36e07080da833f) (w 0x67c0d2c19b068d 0x216042806e8393 0x6920e4c51b0391 0x23f45db85951ed6)) (q (w 0x23d430b89050392 0x36c28642018c42 0x69441e8595155a 0x80447c85230d8e) (w 0x25c0e488fd07fe 0x188447a819b012a 0xbe204ac617120a 0x243406dc7090d02))))) (q (q (q (q (w 0x24420cdc915012a 0x1adc48641a58d6e 0x1ae447c41c9812a 0xd540a085750403) (w 0x23b4474837f05e2 0x243404b8c110d76 0x244404c88e5012a 0x15420cdc19b0392)) (q (w 0x1864466420785e2 0x1d402780530336 0x23d4038807300a2 0x13e04a890d1802) (w 0xd540c987091229 0x13c35b80a51222 0x24340cd802f1202 0x25448686b9012a))) (q (q (w 0x1e445928200809f 0xbbc1aa81090f6e 0xc6447682a911c2 0x2434027831b11d2) (w 0x69404c88e5012a 0x292027c095121a 0x1fa435c88f91ace 0x67c2b285d9100e)) (q (w 0x25448680970136 0x724488804f11fa 0x171c480404f91c2 0x254486819b009e) (w 0x8c01a89fc809f 0x15f462d4023809e 0x14e04884e080a3 0x1462038c51d1711)))) (q (q (q (w 0x1c2039c60b0a12 0x1ae462f40758b2e 0x1aec48d8537012b 0x2494493892f0b2e) (w 0x30b40298073003a 0x25e345860b07ce 0x2a2459386bb12a5 0x2662b28445100a)) (q (w 0x25404c838b05c1 0x30b40298565088a 0x19340924095812e 0x1f642a3842f1806) (w 0x14742eb88051512 0x7344b385650322 0x14c00e8095091e 0x25c3458ac7185a))) (q (q (w 0x16541b88e44812b 0x1c60c88071040e 0x1c404cc6bb12a9 0x2544d282e912d2) (w 0x72c6168053003a 0x2b1c30583e70c1a 0x2572038c0970d16 0x26dc4b880750d76)) (q (w 0x7404b8071135a 0x14c0e5860b07ce 0x1cc6168ac70c1a 0x2f342d940538d16) (w 0x5f405f80c101ba 0x1aec05286b71c3e 0x1ca42b940718d72 0xdc432689e710a2))))))) (q (q (q (q (q (q (w 0x54c15381850d46 0xa5c05f80df00d6 0x27d45dc4073991e 0x1b24039811f11be) (w 0x99c1a780710a0e 0x1aec10786b9014a 0x1adc22d86790846 0x283c0aa859280e3)) (q (w 0x16ec2778ec5074a 0x77c22d807108de 0x1adc02986791a3e 0x30b40098c110d72) (w 0x2472038c405080e 0x23fc01c8879175e 0x13c2a1879b19be 0x268417989ac8073))) (q (q (w 0x2f3401c8971125e 0x119a01cc46105fa 0x25a406685170b56 0x1ce4b3891d12ca) (w 0x1e3c3f18d530dad 0xd54356879b1512 0xb8c03982a9041e 0x1cc29e80e680e7)) (q (w 0x347c0e580390736 0x9c1f3820f00e2 0x1ae460886bb014a 0xe65dd86b700a6) (w 0x26d2029c7d50871 0x110403740718d6e 0x8e4118812b0242 0x1d609380be80e7)))) (q (q (q (w 0x2a3204ac2970d55 0x22c204bcb11050a 0x1bd4454409b8d76 0x1adc46c86b91182) (w 0x2abc363409b8136 0xd401b852f0322 0xde0108090806b 0x1bfc37e8e630121)) (q (w 0x2354188803481bb 0x29d201ac8a90136 0x26e25b85610a46 0x264a06fcecd1301) (w 0x142c36a40e78c42 0x1fc41eb841a8213 0x180c55183490a6a 0xd42d5856b1126))) (q (q (w 0xd439a411f809e 0xd45a24121809e 0x5560278732824f 0x1cda0c9c04f13f5) (w 0x13c02d419b809e 0x67e027873a80b7 0x1f20d2c04f0e39 0x1ce203ec035009e)) (q (w 0x1cfa0e4c035009e 0x1d0a0efc04f006a 0x2772100c035009e 0x1c3a103c035009e) (w 0xd438b4227806a 0x13c01a8b20848f 0xa0601a87128493 0x1c6a005c0350015))))) (q (q (q (q (w 0x13c6314285806a 0xd419742a7806a 0x13c65a42c9809e 0xba601a8cac85c3) (w 0x1fda179c03519ed 0x35ca17cc035009e 0xd46544307806a 0xd40278e088617)) (q (w 0xcb60278d308637 0x36ea197c04f1149 0x50a1a3c035009e 0x31fa0a1c04f006a) (w 0x2c8a1a5c035009e 0x3d821a7c04f006a 0x2daa1aec04f006a 0x13c7b7438b806a))) (q (q (w 0x13c44d43d5806a 0xd40fc4403806a 0xd40278dd683f3 0x110601a86048837) (w 0x852222c03516a5 0x13c02a4215809e 0x13c6bb4055806a 0xd42364463806a)) (q (w 0xd40dd4467809e 0xd413241bb809e 0x13c0744265809e 0xd4027847481d3) (w 0x13c01a83e288db 0x13c01a849a87c7 0xd4027838488e7 0xd4027843a870b)))) (q (q (q (w 0xd402781c68877 0xd40278500838f 0xd402780bc88eb 0x13e02785e4806b) (w 0x55205ec1df02a9 0xd4c708447f844e 0x14e02d8052891f 0x343c2cb801d1369)) (q (w 0x19540aa449b9356 0x2d244e444df8cae 0x140601d86d489df 0x27343798a5f1605) (w 0x141e4ae853d135a 0x2c5c0828d3b0025 0x10e1cf80428a13 0xe7e03e878b053d))) (q (q (w 0x11ec296819307a9 0x64446985d708a6 0x96c033801288f7 0xe6427f8ac480cf) (w 0x23c3438d8a8a17 0x14662e08e3a8a2f 0x87e110821f08e5 0x11ce49688af16fd)) (q (w 0x2edc52886830849 0x1dcc0eb4425957e 0x22c12d41d78402 0x185c4d8408b811e) (w 0x1bfc24c86428a7f 0x6040be840c8933 0x1bfc250834d19ae 0x6445cd440d8732)))))) (q (q (q (q (q (w 0x135435982c48943 0xd546df87e90f22 0x1adc4db80cd0606 0x2e3a04cc0990a4a) (w 0x2644934525900a 0x26435c89988133 0x1b1403886b904ce 0x2660a7847080e3)) (q (w 0x154649f807118d5 0x25e340809704c5 0x2061ab8081108d 0x10b2131c7570401) (w 0x16ec15a442d8962 0x2fd215acbb707fe 0x1a1c03344018802 0x19e38086fd073a))) (q (q (w 0x165c013801d00e1 0x15f64d485738b42 0x164e51080430e01 0x305401d8b871b85) (w 0x18a435c84e105c6 0x164c35d83211bfe 0x1182270c595188a 0x19e62284e100ce)) (q (w 0x18a402644e18b2a 0x7417f44e189c2 0x29427082bb0d72 0x3832033c59500ce) (w 0x23fc271879b0c9a 0x347c0a881cb0816 0x356431641518642 0x80402a87570ae6)))) (q (q (q (w 0xe4454f8ae703aa 0x215c7288c8b17ae 0x150c0a8879b0f6a 0xac435d822305e2) (w 0x2b840138379039a 0x1562ca80670afa 0x1aec00181870b8d 0x5462ca8ae1188a)) (q (w 0x199474b822f10ad 0x5440e680550562 0x3114013832106f2 0x19c2be859515c2) (w 0x1541cd846080ab 0x19c2be8ae1188a 0x61c02640558b2a 0x54635c8067805e))) (q (q (w 0x8be00e86bb0005 0x5461cd846102a2 0x8be1cd822f08c1 0x1ab40e58d1f0099) (w 0x1aec11185430f36 0x5440e6822f0b8e 0x74013839b08c2 0x1343848c44809b)) (q (w 0x53c00c404d80aa 0x53e3848a8c80ab 0x16c20a8c0db0b1d 0xe645014045808a) (w 0x11bc7f68460839b 0x8be0a889cd1342 0xbc624081df194d 0x81a17fc34702a9))))) (q (q (q (q (w 0x15221c8c08d015e 0x1fa42b684d50276 0xe6e42b87d910b2 0x113a240c12b066d) (w 0x8bc038826707c2 0x1ae435d895d1342 0x6520a8c92f02a2 0x9f454b415382a6)) (q (w 0x65615d8575164e 0x13445d877f1fa5 0x7bc42b82bb0aea 0x347442587e90992) (w 0x9a117c0a5004e 0x108c017427d917e 0x8bc13e859b00e2 0x132423081ef10ae))) (q (q (w 0x9a117c0a5004e 0x11bc03880a5032a 0x11d20cac4c9045e 0x202452585d70322) (w 0x216442b885d0fd2 0x2e3c490422f8aea 0x202442c87e916f2 0x15d4013859b10ba)) (q (w 0x11bc35d8ee084fb 0x1c21f0c4c90db2 0x215c54483e104fa 0x38144b1427d8aea) (w 0x1b641d786f2889f 0x1fa4402884b0bae 0x113c2908b7914c6 0x9f401385750b36)))) (q (q (q (w 0x113e3b38206875f 0x4ec13c84e18236 0x12ec1a28329064e 0xe3426984db0d66) (w 0x14841ec8cd3051a 0x11bc17e846104fa 0x1e8c42587e90992 0xf844278809108a)) (q (w 0x9c0ca83af00e2 0x218c230427d8aea 0x2144394827d08de 0x15d41d7807107c2) (w 0x4620cac1950992 0x1c213ec0a90276 0x132425b800300ce 0x177c18d43af8d76))) (q (q (w 0x2e1c03886290b36 0xe343b68c1100ce 0xaac35d80270006 0x215c42283af014a) (w 0x15d426481ef1a3a 0x10e2033c0a5032a 0xf0c22a82af1a12 0x9f409b84d90232)) (q (w 0x356c3b387cf00de 0x121c0878b6f040e 0x151c2a48db306e2 0x1ef437980af011a) (w 0x211409c87e914ba 0x1b4459383551096 0x1c42cd84b70aea 0x294033846108de)))))))) (q (q (q (q (q (q (q (w 0x19e01384c90d76 0x656427880908d5 0x2e3c61c80a901a1 0x1ef440484d50a92) (w 0x212c422884f0fd2 0x103407541ef896e 0x137413840eb8e12 0x19c3848067069a)) (q (w 0xb641d482f484e3 0x1b3c177831918be 0x1c425b84c9014a 0x1c2435d8271003a) (w 0xb6603380eb08c2 0x9c438088c90831 0x177c6a3434d80ce 0xe3626487e90ede))) (q (q (w 0xaac1c6884b0db1 0x118435d80a51dc2 0x12dc2ba834d0732 0xd36033801d00e2) (w 0x1de42ef8d750329 0x15d4075846105ea 0x13400e8071096e 0x19c13884c90a1e)) (q (w 0xd3418b82d905de 0x19a0cac0670e12 0x6560ca827181b6 0x2dc216cc9ff0121) (w 0x2474494891b0552 0x7403884b70aea 0x6560ca827100ce 0x1c42ba81571acd)))) (q (q (q (w 0x19e0ca8067003a 0x2f4c26e809100b9 0x2920abc70900bb 0x102033c6bb00ce) (w 0xb5a01cc02f0072 0x2b640324041814e 0x65612387d080cb 0x1e2c1788059053d)) (q (w 0x1ca403e88d3077a 0xe0c2968a5d1012 0x213c42886730ce2 0x4e40a08b9b108a) (w 0x124c0c88303164e 0xe44cd8923182a 0x7d41aa80670d72 0x370415781188073))) (q (q (w 0x1d9c185854904fa 0x2bc1aa83910402 0x21143de86f30706 0x6d423d4271964e) (w 0xb14161854b01a6 0x9c400382ad0232 0x1bcc1c180af06aa 0x21143de884b0f22)) (q (w 0x1d9c593884f1012 0x16e2003c3910e9a 0x20f4404883514ba 0x10c42b4854681a7) (w 0xb5e6a48420836b 0x300c4258aa917f1 0x174c1db42f5937e 0x217c55487290d8e))))) (q (q (q (q (w 0x122456d431790b2 0xd3617d837f062e 0x30c40cd80a70009 0x20d44f9824d1f2a) (w 0x1e3c162883f0e52 0x1617d82a9106e 0x27cc1be8165076d 0x59641f8729106a)) (q (w 0x7560ea837b05a9 0xb564cf84b71a05 0x10a116c3ff0459 0x1a0454682bf093a) (w 0x126437e437d975a 0x26421c6c65d0cf6 0x37b417643a996f2 0x1741c643af84ba))) (q (q (w 0xf865428fbe871b 0x24ba124c76f0491 0x9c20d5c9710356 0x151c09c813b090e) (w 0xb2c35982ad0a92 0x276c1aa8309031a 0x19c4b2418d964e 0x9c636286b9122e)) (q (w 0x258c138862112dd 0x10663108962881b 0x14321c9c07d0725 0xc44493443987fe) (w 0x1c430b89b488ab 0x26c2243c9b108d7 0x188c30b893f030e 0x13664b48071136a)))) (q (q (q (w 0xb0c5a482a91366 0x138e01d89e689bb 0x5ec12f817d075d 0x20da0bdc3990d0e) (w 0x1c1c4db8b030ba2 0x14fa1d7c071136a 0x148603889b50d02 0xc9c23c82210429)) (q (w 0x1bfc1b880431862 0x146c3ca84fb0a42 0x2a3c3d289a5075e 0x20fc3948ccb106a) (w 0xc141558341058a 0x20dc3c78071136a 0x288c021422185a2 0x2541da43af944a))) (q (q (w 0xd04581883f0e52 0x2444d2897b060a 0x1c44da87070042 0x10c24a86fb06e2) (w 0x1afc4aa4095875e 0xdd41c54095812a 0x6443a98b411a6e 0x29fc1628631124e)) (q (w 0x202439483eb07de 0x20f441f82210f1e 0xc141a08b03106e 0x26cc35f89550556) (w 0x2a3437f89b10cf6 0x24444f89a5012a 0x26d44468021075e 0x864bd870700e2)))))) (q (q (q (q (q (w 0x7dc14b8e39127d 0x2f5c1da81b10396 0x1e3c4f9872914fe 0x2c0c41b8835107e) (w 0x25a41b982fb134a 0x1c44da83410576 0xa7c3c48758812b 0x18c05380ef81de)) (q (w 0x9341da875303ee 0x25a41b98bd7013a 0x232c66589b90042 0x1ca453f82c5136e) (w 0x1e3c0128a5d13e6 0xaac41b8835107e 0x26d44bd8341060a 0x2fe449341b180e2))) (q (q (w 0x26d427681b10443 0x844dc41b180e2 0x9452e89b71196 0x2545818837106a) (w 0x1c44da81b1134a 0x2a4659409592f6 0xedc534813f060e 0x26e424285b5076a)) (q (w 0x1ca441a8a5d0f4a 0x20dc3c782c5107e 0xc144bd82ab0682 0xa7a0d8c071136a) (w 0xe7c1da43078f06 0x75430f859f049a 0x25a44d8837302ca 0x16540d883af175a)))) (q (q (q (w 0x26d418282ab012a 0x27cc3c7834100e2 0x26dc41f8729106a 0x6c64bd8837004a) (w 0x25a21cfcd791331 0x1ca44db820b075e 0x88441b883f004a 0x1c44da80950b2a)) (q (w 0x173c04a420b8642 0x20dc1f7c6c707d7 0xc141d789b7004a 0x82c1908071136a) (w 0x146e310898a89f7 0x1c44da830507dd 0x29c08180ee87df 0x9341da806303ee))) (q (q (w 0x29fc1628bd7013a 0x5943c789f30e52 0x20dc41a883f0362 0x13ec4b4837307de) (w 0x1c44da83050416 0x18e1a082ab0642 0xc8403185950129 0x9bc0b08cc880c7)) (q (w 0x9341da81fb027e 0xb141938a69076e 0x1e443d2872914fe 0xc1442c885710be) (w 0xfaa04ac3410556 0x4ec270409d8642 0x29a413c816d0152 0x1e443d282c5064e))))) (q (q (q (q (w 0xd0415587b70f6a 0xedc04e86c681df 0xc144658a9f01de 0x121404a8ba70682) (w 0x26d403189b90642 0x64455d409d80e2 0xb141648a69031e 0x27441b878f0f4a)) (q (w 0xed40b383e30e96 0x232c54f80ef076e 0x26e42428095174e 0x1c44da830500c6) (w 0x18e1a082ab0642 0x26d404ac52f124d 0x15419a409d80e2 0x40e1e984ea81df))) (q (q (w 0x4fe03884551369 0x4c21e84470109 0x1ce11b823100e6 0x16b402ac0550679) (w 0xc9c0e580f4810b 0xac41a28bd7187a 0x58601d8de681eb 0x75a0b3c5311615)) (q (w 0xabc294416d8c36 0x117c1eb8155048e 0x14546cc8dd509ae 0x75e3408e0a8363) (w 0x26d40fbc09d0d8d 0x125c09241fb80e2 0x26cc32680ff159e 0x20dc5448b491bce)))) (q (q (q (w 0x26dc09f834503f6 0x3fe0eb897b175a 0x26dc3bc86c104cd 0x3fc0f2855083af) (w 0x16541cc802081ff 0x1c1c546402181fe 0x75a010c02103f7 0x20dc2e889551512)) (q (w 0xb6444f813f0d8e 0x26dc03889b501fe 0x388c2a841d78042 0x82e0eb897b0732) (w 0x79449f81bd09b9 0x20dc3c78a8905da 0x25ec1cc813f0d8e 0x25544db835503ae))) (q (q (w 0x26d444f80210416 0x75e07f82d900e2 0x6ec1758187127d 0x130425f89e70586) (w 0x75c07084f70d66 0x2a24446857b0af2 0x20d454788370f1e 0x26dc1aa813f0d8e)) (q (w 0x227c010820b12aa 0xb644d28071136a 0x25546c780ff0b2a 0x3fc16c889f0416) (w 0x844db813f136a 0x364c1a7402180e2 0x169c41a8a5d13e6 0x227c5db898a81ff))))))) (q (q (q (q (q (q (w 0x4fe03889b50a56 0x355c70582370121 0x75e20382108377 0xcd409582371205) (w 0x2662105cbfb066e 0x1c44da8523027e 0x297409086ee827f 0x48641b88351512)) (q (w 0x48609085a5040d 0x2664133852303c5 0x8463688071136a 0x227c09f81691315) (w 0x188c423893f0a56 0x26d4182868105d6 0x18a41aa86d100e2 0x14fa09fc9b9090e))) (q (q (w 0x26d458189a50f5e 0xabc12342eb80e2 0x11345b7820a867b 0x139c305839d07f2) (w 0x26c45828125005a 0x279c326867b08d6 0x262c17588371512 0x1b44031897b0576)) (q (w 0x19d43a2420b9366 0x24425489a507d2 0x78410388230b2a 0xdc41bd819f0326) (w 0x23cc002816504aa 0xb44b4842f0552 0x22344d88021024a 0xd54031897b1372)))) (q (q (q (w 0x1e3c3268aa91366 0xc1429586c7106e 0x82a0f0c071136a 0x78403889b50c3a) (w 0x78c423857b0af2 0x132409f820b0a56 0xc144dc83550422 0xe3209fc071136a)) (q (w 0x26e44d981e18e0e 0x4fc4db806312f6 0x269435e839e8417 0x1c44da870700ba) (w 0x18c4bd83050423 0x9562f38071136a 0x289402e817b0dfd 0xaa44b483990e0e))) (q (q (w 0x18a4031897b04aa 0x6560ca843684ab 0x26dc4dc82550415 0x17844d9420b827e) (w 0x25a415481e10422 0x26dc10589b10042 0x18c182897b027e 0x864dc8071136a)) (q (w 0x2552031c45907b9 0x17fa09fc0210d82 0x1d440d2825304ae 0x136c35784bb01a2) (w 0x786531880d09a6 0x82e32c86bf136d 0x16c3f08621016d 0x37cc04086d50416))))) (q (q (q (q (w 0x255444689b704ce 0x64418885230042 0x20f440488371512 0x249c5b2883f0e52) (w 0x4fc4cc8071136a 0x8601089550d7e 0xde418b84891195 0x4fe5db851a80b7)) (q (w 0xb844cc86171362 0x2e9c1dd8275040e 0x20d441f8a5d0e52 0x16942e585cd0d8e) (w 0x22342ca8c450b4e 0x16c1a183790dd6 0x7da105c071136a 0x82c37988591552))) (q (q (w 0x1c44da802106f2 0xf8c3c1826883ef 0x32341dd834304ea 0x34c1bc89270322) (w 0x2e9c41f872903ee 0x1b1c41a8a5d1196 0x25403889b50042 0x26d422a8071136a)) (q (w 0x12ec153409580e2 0x7de2918a7509ca 0xa7a020c0ab0081 0x5242ee84ad02ce) (w 0x1f6c1af8057028a 0xf8c12787830f56 0x1ca41dd83b704ea 0x20f441f8aad1012)))) (q (q (q (w 0x14bc15d86d10d8e 0x64403889b50622 0xd7403f8f9280af 0x1ca41dd827500ff) (w 0x20f441f83571012 0x22343638d810036 0x26d4188852f0042 0x26da00dc19100e2)) (q (w 0x1bc454f801b00ae 0x58c49380950de6 0x34dc0aa401b8042 0x2040ef807f17d2) (w 0x2a2440487291566 0x20dc41e883f1552 0xe0435f89b70d8e 0x223452e81630036))) (q (q (w 0x26d4188852f0042 0x29f4493819100e2 0x26d4493852f0622 0x8844da401b80e2) (w 0x4fc4da405780e2 0x384043407f80e2 0x1c44cc808196b2 0x26942ca892700fe)) (q (w 0x20f45568ac30de6 0x255402b883514ba 0x33c203fc0210036 0x2d6417080f106a2) (w 0x4fe35e8998812b 0x2d6404a8cd901e1 0x81c1008757027e 0xc1444681911566)))))) (q (q (q (q (q (w 0x202455688370f1e 0x20d452e8163107a 0x26d400d895500ae 0xdfc1c0809d00e2) (w 0x249c276802100fe 0x17541098580828b 0x3340764167895a 0x8040d88757018e)) (q (w 0x8ac2788d5103be 0xc14446813f047e 0x58c41b878f14c6 0x255402b883514ba) (w 0xe0403889b50036 0x31144d2807f06fe 0x14fc01086eb028a 0x48202bc071136a))) (q (q (w 0x50c0c981630702 0x20d4554865714ba 0x1b1c423857b0af2 0x1fe1aa830503c6) (w 0x26d4010888d013a 0x255402b89b700e2 0xd3426c40c78036 0x31c4d983550042)) (q (w 0x6c4aa8057136e 0x78a010c071136a 0x15c4db8021013a 0x1c44da801b12aa) (w 0x860c98dda8037 0x5540a383530589 0x365202bcd370bae 0x39b43634071860a)))) (q (q (q (w 0x10d4218847e813b 0x3b601389ca818f 0x292090c4611301 0x54407580270072) (w 0x1c1d886f28073 0x2114338818f14ba 0xd5459381391736 0x50e0c88922827f)) (q (w 0xe20a2c5af0721 0xe635b83190906 0xa020a3ceef1335 0xe4408884350366) (w 0x1c2a48547031a 0x4e452e87bd0cda 0x2c9c1aa8301108a 0xe640a780ea800f))) (q (q (w 0x5440338e6481d7 0xc6a088c0390d6e 0x1c4228a5d011a 0x221400d8267164e) (w 0x180419082e30b86 0x9c033846f1276 0x108c655400782a2 0x24ec05280eb000e)) (q (w 0xe435b815100ce 0x14b402240078222 0x6b402a8c068073 0x1560ad836e808b) (w 0x2542003c6b9000d 0x215c5448b270d76 0x9c4013849315b6 0x1ae42378267000e))))) (q (q (q (q (w 0x29635b815100ce 0x9c44cb80171245 0xb8c133804d000e 0x1adc0a8806708de) (w 0x1e05281570d72 0x8dc01680891761 0x19342178366802f 0x11847678512809b)) (q (w 0x2960a88067000e 0x3ae31b821f0c69 0x54405280671e79 0x44600e801a814b) (w 0x143c5cd85950b25 0x64405287091dc2 0x6c1fb80ed1246 0x99c00384610d8a))) (q (q (w 0x54403386bb005e 0x3c01e414f8d6e 0x2944918303029e 0x1e441fb80ed0e12) (w 0x1de4155801b1096 0x1b144a8802f04ce 0x19c35d800708c2 0x3e35c86b702a2)) (q (w 0x941bc87b50469 0x118435d86b912a2 0x1adc0a88067000e 0x1e00780db004e) (w 0x256c4e483031b3d 0x220a007c007125a 0x44c0634027860a 0x22644c089c3022e)))) (q (q (q (w 0x1c104402f800e 0x1a0415f403d937e 0x12415680d480cf 0x17ac0e88219034e) (w 0x77c113874d0e62 0x2d043ed87dd0fc2 0x2cac1f68021095a 0x38c1f38067137e)) (q (w 0x13dc5ef8e470bb6 0x2ab4404872901ca 0x159c2b18561151e 0x164441a883d107e) (w 0x12f429384690d8e 0x147c44e801d0036 0x7d44978311135a 0x133a024c0071392))) (q (q (w 0xe5478040678a4e 0x15541b040a5846e 0x15747ba80be81ab 0x34aa06dc18302fe) (w 0x1c65f40e39ef2 0x1914039864281cb 0x26841338a1e80e7 0x31a089c01d0036)) (q (w 0x18bc3f18be9016a 0x386c2a485470cae 0x31243f887f30fb2 0x26ac61f849b097a) (w 0x7400d88991386 0x5e40094117800e 0x1b6419f8ac50d0e 0x7463e801a829f))))))))) (q (q (q (q (q (q (q (q (w 0xf3c0a7415181c2 0x20d45448a8f02a2 0x38408b86c7106e 0x11447382ef032e) (w 0x6208bc01d0732 0x665b4823d00d2 0x1a9a034c4950d4d 0x10241c9414f8fd6)) (q (w 0x21340a0881f04ee 0x24b436b8ba10322 0x270c70c89bd187e 0x7400d86eb1392) (w 0x185c7cb4141800e 0x5020abc6c702a3 0x212c55481571e5a 0x57c01e803b1806))) (q (q (w 0x382c33286870026 0xc84168801d0036 0xc5417681e505de 0xf6003839905ce) (w 0x5066b58c251211 0x2440bd806904b5 0x504101803d04ba 0xb9c18a82ed03ba)) (q (w 0x64077403d8732 0xb3418f401996d2 0xbb46ee8289066a 0x1a6003839905ce) (w 0xe64176803d03e1 0x77457c403d80d2 0x1c1cc82ed007a 0x1a601d8c02807b)))) (q (q (q (w 0x382c12e885b0025 0xf41d381ed0d02 0x3bfa01ec39905da 0x22c12d8019008a) (w 0x1a04705818105b2 0x834077c399003a 0xf420a0c007007a 0x1864217899107be)) (q (w 0x55c4e189bd0c72 0x140c1778aa9103e 0x239c425884d01ee 0xa2411980690116) (w 0x1a240428e0b042e 0xe6400e801b011e 0x1c01d80ef170e 0x60404880fc82af))) (q (q (w 0x5040ab80191c16 0x741cc803d0d86 0x222c08b40fd800e 0x3f4343801301f2) (w 0x1b0c0a081570032 0x1c01e8399003a 0x24413d801281fb 0xb34562850b02f2)) (q (w 0x7400c804511ce 0x386c29240198732 0x272470c892d133e 0xa242ca88e7052a) (w 0x23c34480851c16 0x3f436082670032 0xe6400e801b01de 0xc7a00cc007007a))))) (q (q (q (q (w 0x3c4c0403d800e 0x6c3818e0b06e2 0x1b62022c007003a 0x1c00e8a89187e) (w 0xa7c1238786810b 0x151c261886b0372 0xc241de8b4108f6 0x33c459d859506ea)) (q (w 0x11400783030322 0x1ed444c801b125a 0x212c3c88085100a 0x30fc36c88450f7a) (w 0x19ec4e48f2d003a 0x1c4ad82ab0e0e 0x272461f8546801f 0x6c4d584bd0936))) (q (q (w 0x3a72022c007003a 0x5bc4b740ef800e 0x1bf207ec0071b7a 0x165c61a41178b2a) (w 0x28d402680a28283 0x120453580be809b 0xfe4381812b0302 0x182c2c2843f148e)) (q (w 0x1262095c425160a 0x1c1c33d8a1901ba 0xa1c49640dd8cba 0x26ac42587f312de) (w 0x193400e801b1806 0x55e00380dd1392 0x14dc4c8812b139d 0x6c30583e70856)))) (q (q (q (w 0x126c4d589c9003a 0x222a095c00712b6 0xfb422b415f800e 0x57c2ea84f508a6) (w 0x2b14660812b137a 0x152408780b502ae 0x26ac24d8045009a 0x198432f867b0c52)) (q (w 0x1fcc19089f5026e 0x202442287bd1096 0x370c00d8c03109e 0x2724326801d187e) (w 0x2420abc00701ba 0x26670581bb0132 0x5be04886f9181d 0x43c2a6842f0c95))) (q (q (w 0xfec1d441798676 0x18fc36084a3133e 0x5bc381843f02f2 0x25bc154895b1982) (w 0x55c02e869f0132 0x197c4fa867b1b86 0x1ef442587e9187e 0x6c3268c03108a)) (q (w 0x1c06e89c9003a 0x64418583fc82af 0x23cc22081b9037e 0x3cb44ad871f05ee) (w 0x131425b86b31132 0x5e6003896f0986 0x267c4d580990d82 0x7400d84b7097a)))))) (q (q (q (q (q (w 0x4a0c1c007026e 0x286c00bc017162e 0x55c2ef89bd031b 0x1e4442887290306) (w 0x6c3268c031096 0x27d44e4801d187e 0x6b6003867b01ba 0xf9c36089cf09e9)) (q (w 0x1344d5860b0256 0x3744e48c3f0936 0x1c00e801b0cf6 0x55c2ef89bd035a) (w 0x1e443f987290306 0x300c61f884b10a2 0x19ec00e801b1392 0x27d4330864d01ba))) (q (q (w 0x2bf4206404d800e 0x227c36a884b1552 0x2c1470580e70aca 0x193406e801b093a) (w 0x19ec00e860b009a 0x1efc38f8ab08257 0xf3c25e84f50d82 0x55e003889f04ce)) (q (w 0x2a2441e86d50355 0x2bfa0c1c7f10f7e 0x305c4d689671c36 0x55e44f81570306) (w 0xcfc17788471a7d 0x55c562818705ce 0x1c0c0be81810b2a 0xf9c095843f148e)))) (q (q (q (w 0x7400d85850c16 0x227c32680dd0cf6 0x3674024412b809a 0x4c0f882ef1856) (w 0x40424e82ed05ce 0x185c64e40498732 0x37473d804c8203 0x384624810082af)) (q (w 0x2aa436382ef05ce 0x55c601884b0fe6 0x73409185950092 0x7400d8e0b0732) (w 0x227c32680dd0cf6 0x20da024c12b009a 0x48e74581019c36 0x4ac02481579cf6))) (q (q (w 0x193406e801d0036 0x26fa024c04d113e 0x37400e8617002e 0x12433d8a1b009a) (w 0x10fc50080128257 0xf920bec67b1436 0x143c78c83fb0382 0x60471d88ae8303)) (q (w 0x5f40038a1b0b82 0x1a7c09580170246 0x12450d805d0132 0x19ec00e801b009a) (w 0x5e32f89f50c9a 0x24b2024c0070451 0x1c4e489811b3e 0x26630b8258809b))))) (q (q (q (q (w 0x54407e81570099 0x25ba091c0fd009a 0x16443da89811ab2 0x290475885651c36) (w 0x48c1b887030b2a 0x48e003801d0036 0x2e3c095c6c1133d 0x55e003892d001e)) (q (w 0x55a0bec6171251 0x159470d88050132 0x1c0c2ca801d0036 0x48c16f820d0cf6) (w 0xdc406e864d002e 0x247a04cc0070cf6 0x2644c181210646 0x5c06e801d0036))) (q (q (w 0x19ec1b887030b2a 0x55e1888d328133 0xa640ef418182fa 0x166405b80210fb6) (w 0x12dc30c854100a2 0x8a44cf85d70bba 0xd140c883b90d82 0x26044de892d001e)) (q (w 0x202439481811132 0x213c42887e91552 0x4dc60185651096 0x19ec09182df13ea) (w 0x37432680170132 0x834003801d0036 0x370a04cc00701ba 0xd142504123897a)))) (q (q (q (w 0x260461f892d0936 0x60e003888b1392 0x212c0d5caa90301 0x60c73d81831806) (w 0x37400e801b0132 0x28ca04cc0170c9a 0x2640448d1f0816 0x5e00e8661002e)) (q (w 0x347c205806d04e5 0x49433d8645003a 0x194305406d802e 0x1b0429c842c80cb) (w 0x2dbc232814f040a 0xf34226848103b6 0x182c2a283f9087e 0x37400e8b0515e6))) (q (q (w 0xb433d80a3024a 0x194003801700da 0x63400b867b024a 0x19633d801d00da) (w 0x2514496830d0099 0x1361b88c73000e 0x6a036c4910a2d 0x19406e801d009a)) (q (w 0x136048867b0e06 0x19ec321838700d9 0x1c0c026843f002e 0x398a026c67b0122) (w 0x32fa036c04d002e 0x7400d80dd0aca 0x30344244089800e 0x2144404872911a6))))))) (q (q (q (q (q (q (w 0x24b43bc8345109e 0x31cc4e48981128a 0x1c0c2ca8089002e 0x1b433d80dd00ca) (w 0x1340368a01000e 0x2ec2a5404d8cf6 0x191c08786d9085e 0x5bc11b86e3067e)) (q (w 0x1b600e801b0122 0x11ca044c1911259 0x24b204cc0070a32 0x2644cf80bb971e) (w 0x7461f884f1012 0x7e44034099800e 0x841fd8a0d0baa 0x267c25b86191322))) (q (q (w 0x22640cd84790bbe 0xd6432c86c1000e 0x26436c86d51ada 0x1c0c21f89bd0036) (w 0x1b4705896f00ca 0x272400e8c3f00ba 0x1c33d80dd002e 0x1c0328f0a8133)) (q (w 0x1bc660815c824b 0x27c05c8edd087a 0x704286858d0946 0x26441fd8e3b095e) (w 0x1c0c705843f024a 0x286c0e280990b2a 0x37433d801d0146 0x266003804d002e)))) (q (q (q (w 0xadc0db81d1034d 0x840ef82270436 0x2dc2ee85990fb6 0x2e3c1eb80cb018a) (w 0x1442698dc50322 0x12dc114892d0a82 0x26f42ef8899133e 0x202442587e9108a)) (q (w 0x103c4c08779109e 0x272461f86c1000e 0x2de409540b9800e 0x212c3f480b91322) (w 0x6c04c89810ef2 0x3744e48c3f00ca 0x24204cc007003a 0x13433d8e0b014a))) (q (q (w 0xc2c0c783fc8123 0x1dbc0dc81bf02f2 0x25bc38f82a90e46 0x256c4de85df1132) (w 0x3cb436c884b0f22 0x3c4c040b9800e 0x1ed405c82df0122 0x30fc04c8f2d010a)) (q (w 0x37400e801b1392 0x1c02681f500ca 0x26fc2b28f76801f 0x60441b8a890c2e) (w 0x194007801d0036 0x13cc4ab408581ba 0x185c56e89568123 0x26600e801b1512))))) (q (q (q (q (w 0x39ec04c88370121 0x185c06e8065001e 0x35c0ae4091801e 0xcc421e806f013e) (w 0x28c322864300e6 0x16342e087031436 0x1340e2801d01ba 0x19ec00b80850122)) (q (w 0x44c0d587fa809b 0x1b8c2ca810f00da 0x286c21f80130e06 0x1002036c01d04ce) (w 0x374036804d13b2 0x21402e800f00ca 0x244360867b002e 0x15942cb8258801f))) (q (q (w 0x1c4de89bf134e 0x1dc43eb8548802f 0x312425e80b11a36 0x201422985d4809b) (w 0x1b632c8e1b0742 0x2161ac818f1735 0x3cb44968c3f0941 0x1c44589c90936)) (q (w 0x19400780170c2e 0x1b0400e801b01ba 0x17546b68020802f 0x2a3c402884b0b52) (w 0x2463f28a630fd2 0x11204cc0070175 0x1f642d48d6d00a6 0x201c40287f31512)))) (q (q (q (w 0x24472483d70132 0x267c03680851082 0x27244de89ab0936 0x74133801b1132) (w 0x1c4e786eb0626 0x11641e18cae80a7 0x1d2c72485470f9a 0x21140f787e90f7a)) (q (w 0x1b1c1d986d91096 0x201441b85d70baa 0x5040f1859108ea 0x39ec00389cf17de) (w 0x74133801b14ee 0x5c02986eb0626 0x18a406e8065001e 0x3b4117811e801f))) (q (q (w 0x1b8436c4017801e 0x5c18d88451006 0x18a411781630de6 0x12d42ba800f01da) (w 0x104423e8020802f 0x202447b84590baa 0xc7442c885d0fd2 0xd5c7b483710de6)) (q (w 0x1c2ba88991e5a 0x14e0578214803b 0x135427b879515b6 0x1fa43f98a5d1532) (w 0x212c42281910316 0x12d42ba86d91736 0x58c05781de80cb 0x26f4553832f0123)))))) (q (q (q (q (q (w 0x11442218155026a 0x1941ab801d00d6 0x383c09080170036 0x26ac24d84b5010a) (w 0x3c0768899139e 0x1c4e4899f0aea 0x11742fc81e0802f 0x1b5436c8b8f0baa)) (q (w 0x21745448809164e 0x15d4042889910ae 0xcda00ec007133e 0x1b64326833f00e6) (w 0x334c4028a890daa 0x2260448b9a80d7 0x21444c815506ae 0x15d40444099800e))) (q (q (w 0x12dc0364089800e 0x22419f8f5f0036 0x1ac048809908a2 0x1bcc209866506e2) (w 0x383c090801d0dde 0x267c2ba800f01da 0x1ec06d401d800e 0x35400980b3025e)) (q (w 0x369c643835d04da 0x4841ab82d71a92 0x2c9c3bc86d912b6 0x27244cf85751132) (w 0x166c00d8595002e 0x1ae003800f01da 0x279453c80db0025 0x38c098407b9522)))) (q (q (q (w 0x330403d40898252 0x2242ae84431ed2 0x26616b8d491b4e 0x2246d3805500f5) (w 0xc4128407b8842 0x8e41c381290676 0xcda018c0a31422 0x22403d8da700aa)) (q (w 0xc604c80310842 0x27244ad870b1259 0xe9407a4055800e 0x3dc009896f01fa) (w 0x1bc06b807508b6 0x29e42ac84431b4e 0xde44e48a910aba 0x1d600380ed1302))) (q (q (w 0x9e426983d7009d 0xcac35982b9056e 0x1ee00389810652 0xbcc08d80a909a9) (w 0x3e457b40898ece 0xed419382ef01be 0x9d413c8013137a 0x224103826d0ce6)) (q (w 0x369c0cb806f026e 0x15742ac80750886 0x15403d810f1522 0x26041b18379068a) (w 0x1e743d187290062 0x212c42288510fd2 0x16542ba889900d6 0x166c00d85a70b4a))))) (q (q (q (q (w 0x267c00b801d01da 0x5e003800f1392 0x19046d3826b1e59 0x15742ac81a90886) (w 0xd8c059812f06e2 0x6c00b866502ee 0x3b400e85950b36 0x27244cf8575001e)) (q (w 0x5e0038229000e 0x24b200ec0071379 0x1c4ad4031800e 0x1ae003899e80ab) (w 0x26aa03ac0070a75 0x1c4c8407b800e 0x26600389c88113 0x1c3204fc0070d85))) (q (q (w 0x1c4b740b3800e 0x2ee00389c28173 0x2512065c0071131 0x1c58f40d5800e) (w 0x36e00388ae81af 0x3bc206ec00718c9 0x1c79640e3800e 0x44e0038f1281eb)) (q (w 0x3dc208dc007198d 0x1c70c411f800e 0x4ae0038158824b 0x79a09ac0070535) (w 0x1c6714137800e 0x13e003804e8283 0x37a043c007010d 0x1c27740df800e)))) (q (q (q (w 0x566003849a829f 0xf820aec00705a9 0x1c393416f800e 0x1e003808082f3) (w 0x204a040c3411899 0x606363861709e6 0x32a0c1c55d0035 0x3f5405d418d9602)) (q (w 0x6ae7478098834f 0x32a09bc00f026d 0x3e6404c41ad8ec2 0x6ce34181ce8363) (w 0x6d2014c02908c5 0x2fbc03541b5896e 0x6ee15a8c9e836f 0x3f620e0c4b70735))) (q (q (w 0x23c14141c58092 0x600080e8811f 0x6a036c57900d9 0x112c00d40e98886) (w 0x7462db801a839b 0x6a0edc4490035 0x162400d41dd8b76 0x4be097801a83c3)) (q (w 0x6a094c1290035 0x161c00d41e38b16 0x7be2c1801a83cf 0x6a098c1310035) (w 0x156400d41f19d8a 0x8162ab801a8407 0xdf200dc55b0035 0x28c03942098e0e)))))))) (q (q (q (q (q (q (w 0x2162bd808480e7 0x75a000c2ad0001 0x208436341d783ca 0x1c1c01b83ae8417) (w 0x8361698054806f 0x2572105c20b00a9 0x44435e821180d2 0x82c41b8a89001e)) (q (w 0x842109c055004e 0x82c41b8a89001e 0x8460888055004e 0x1d9411385c50231) (w 0x30e406884350e96 0x16542c885470a92 0x2ac2a08211175a 0x254404d85230ac2))) (q (q (w 0x20f43ec88090426 0x25641058837106a 0x83443a8111001e 0x26e3598055004e) (w 0x390c34b8d3d061d 0x20dc3f184b712a2 0x1ebc1ff8cff0416 0x26c02a80270222)) (q (w 0x5ce1068173129e 0x20dc0078cff0fc5 0x254c44f84bd0d8e 0x154013811102e6) (w 0x2b4c5c7409b8136 0x316062802882e7 0x1f8c50f82b70695 0xf5c29a420b8fb2)))) (q (q (q (w 0x10d42a3420d87da 0xba105c7d90416 0x31a017c121056e 0xbc0f581971872) (w 0x1ef42a38a1f021e 0x17e45ba8ff30fca 0x32c3f88805009a 0x194c2f084ed02b2)) (q (w 0x158428884bd0176 0x1a2434380130222 0x43c0cb81ea805f 0x287c09080ab08da) (w 0x1f8c1058b6d09a6 0x2ec0658a630fb2 0x352063c111097a 0x31c01741978c36))) (q (q (w 0x56434486870026 0x194c32885e109da 0x4442b085110176 0x4c24a86a2805f) (w 0x13b437e80f30116 0x3282045c7070c9a 0xe8c1058293100a 0xc9437f80f30242)) (q (w 0x1934045807b006e 0x194c32885e10196 0x4442b084b70e0e 0x3fca045c707022e) (w 0xdc02e80df0bf2 0x1784045802f00f6 0x12dc05d81250e0e 0x132402481110ac2))))) (q (q (q (q (w 0x22e35e806a805f 0x352017c125005e 0x1545a68301158e 0x63c0c580bc818f) (w 0x2e41078df6817b 0x22c09240df80aa 0x3ce35f80548117 0xc208bc577083d)) (q (w 0x7ae1bc818b8996 0x1afc105c05501da 0x846092802f0116 0xe241908081117d) (w 0x189404440818172 0x158400f8b8e8427 0x744009401f896e 0x1c01841d183ba))) (q (q (w 0x132402442198992 0x133416382e88437 0x87e3c88b4d0ede 0x5542fe82e909ad) (w 0xc0c2948b8d058e 0x1e440188221819a 0x194c32880cb0fd2 0xd1c37842298436)) (q (w 0x31c7ae422b82c6 0x199433780bd02aa 0x32c3788a9f0456 0xf417240c780aa) (w 0x8be575839503da 0x8ce531878f0441 0x8bc0e882190eba 0x1edc42c80c6846b)))) (q (q (q (w 0x194c32880550452 0x22c01780ed0176 0xc411a81128453 0x1afc02a821b0196) (w 0x194c32886bf0452 0x484045802f0176 0x1bba114c1250422 0x21640f48c3905fe)) (q (w 0x317c25a876f100e 0x32c114807b02b2 0x3b432986510bc2 0x22c26480bb005e) (w 0x4640b586f68453 0x151c50f862b0152 0x12dc3b787fb10b2 0xc406680f28153))) (q (q (w 0x6943b580a88233 0x1dbc3fd8a1f0276 0x19442f080cb09aa 0x12dc076859b0ca6) (w 0x12dc2f08d0b0ac2 0x2ec01782290092 0x2a6108808b0992 0x4ee2cd84b71911)) (q (w 0x241e3816d0c0d 0x1f3c2f08a270c76 0x18641f8416d840e 0x8940ce80090c0e) (w 0x8043be87c902da 0x4ec1bf8381040e 0x1f8c408876f103a 0x16942d385a10bc2)))))) (q (w 0x2ec00e81791912 0x1dbc42c8dcd01da 0x22c05d86530bc2 0x3b4054801d0422) (w 0x9805e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,762596454446163486473525157912),(1,139650057699387),(2,62642323680923100840896280828242526212),(3,693316245657218457979211653145),(4,1053908290817900594),(5,1842008533760098308),(6,1144041311227420798),(7,2089195),(8,968378385838825631),(9,13825851550),(10,210015244476475),(11,138554237419640),(12,1148556459149582519),(13,120959836307546),(14,15436021862),(15,3468397761807702499348),(16,24483625881584896529629188),(17,23576857594774246886965257),(18,229256563482677),(19,12080586809),(20,3136257265096450080786),(21,94904624722236330264117283),(22,1062978720179380399),(23,140203436998765),(24,983064),(25,1153061706232447158),(26,126941897095547263136473092),(27,140204712845495),(28,1261048030589820950),(29,15704498285),(30,12416614568),(31,7158160948402228273300),(32,11437260579666835709971),(33,140201558532279),(34,12766295455464816574538),(35,960664442732669702551944470537),(36,1736793),(37,1376393),(38,846780609022182933502580416531),(39,36270652577777240387076114),(40,12544348968460132958285),(41,7748194933777551284767832827682834),(42,12080578612),(43,528176725740325948844099605888559338487812),(45,4686017981408455647288),(46,140754602877115),(47,1369127825113989160),(48,96725281459813916304801824),(49,871607714116680747301059731522),(50,38388006882169653008441404),(51,871611346723472853566019453000),(52,208922913775707),(53,14228062292),(54,4612109406826046046285),(55,13691617436),(56,1387175209240772653),(57,1071986469458370715),(58,14564360392),(59,17047576702),(60,1523770),(61,14362280022),(62,222656339492894),(63,38388007003777288374755332),(64,450648562122293133033993551914),(65,7646777942160528969850236833464324),(66,68725785690141),(67,1040453574143410326),(68,13422755912),(69,128650914406484),(70,210015244476447),(71,140752992141487),(72,1752110270291624014),(73,1540300897388240918),(74,4382515705915932636123468582495025128097914884),(75,1153061707843240104),(76,16912449656),(77,17114234932),(78,1693493106324742200),(79,16913170612),(80,208915598770261),(81,1071986469458370723),(82,8781708627814798188713),(84,1053969314451660850),(86,7932973750639003910292),(87,210015244501039),(89,17249059068),(91,106397868752484449523400736),(92,12214796342),(93,15704457322),(94,2878034374362090708996),(95,873787398487720084),(97,17047027838),(98,25692219515670119061856277),(99,63477127741785605963434281071538585644),(100,9408879919619531792553),(101,983045),(104,10182836931263069331474),(105,1697926884681777183),(106,11275272232),(107,16040001635),(108,959373384130732181),(109,1638489),(110,139652339056729),(111,11364014103501365280788),(113,15704850538),(114,16912810108),(115,138551887888505),(116,129206375243866),(117,60149798141751235799932432834730622980),(118,17046683768),(119,13422755943),(120,10256777044239291965458),(121,16979525684),(122,98964436090941),(123,968380584794800279),(125,126456051998774),(126,1491001),(127,7646782889386956019872701209829426),(128,207266331328603),(129,972894627433259077),(130,16040911006),(132,1711484419116605548),(136,2089050),(137,139650191523903),(139,12544182333624451047449),(140,139096274673685),(141,15533122346360974778418),(143,927846539149631608),(144,12483231802),(145,37782916801080430097522738),(146,138554169557101),(147,312067686222455308061755842816159217966972722076598276),(148,102814874558554),(149,116561655300165),(150,93699573259375107755196438),(151,102815008776282),(152,873801142919979098),(153,140203236450505),(154,15503884377),(155,129208119795838),(156,4686036005155095937084),(158,1153052362330169512),(159,172884213672591828462067682639739795972100),(160,15704457315),(161,14227767329),(162,14463967798671845343323),(163,103371644043211577844613142),(165,126033911165968225795260436),(166,38387859308217061452742711),(167,1711506404919828540),(168,15436030041),(169,1319061),(170,1747438439814627332),(171,25233924121),(172,14362280031),(174,126038338654803130382508082),(175,1753177),(176,208922913775675),(177,25636626463),(178,13909115278344661123103),(179,479175400857694664766684370865508508598344),(180,77077802691065819533222057),(183,8486321995013232697385),(184,127005875413161),(185,1535779156154556441),(186,100616455331999),(187,16040943774),(188,1053968765165699183),(189,77077839598064765767213239),(190,15436029976),(192,1693479915809087544),(193,122059347935322),(195,129208119910569),(196,210015244632111),(197,540478688689872949),(198,186922815889413),(201,1769956437951479812),(202,222852783929093840212819329028),(203,11275272295),(204,252562438029986282804158283780),(205,1783467236833591300),(207,1823999633479925764),(208,139651399532665),(210,1805985234970443780),(211,128655075131449),(212,4686036005154961473596),(213,138552827412569),(214,100061464141829),(215,122609909481663),(216,16912449625),(217,1153051262482768073),(218,12765628835850292469837),(219,15436775508),(221,1144041313375264969),(224,14130629348860174704669),(225,10182981076688318988309),(226,10331131546665012903958),(227,7139678079827103560342359874306052),(228,220457316237342),(230,129206240960602),(231,1153052362329940169),(232,122609976328282),(234,11437445227251558137903),(235,8523364149785433284766),(236,10847144912193109418018),(237,129206509461594),(238,122609976205402),(239,213860246470686),(240,139103053652058),(241,139103053258842),(243,121510330343514),(244,210015244443679),(245,572023129078456373),(247,121510330736730),(248,873787398823305306),(249,109963646017594),(251,254446522970133051414819698039402721562005763264806932),(252,8539877397150623018251541990006788),(253,140204712976574),(255,1144014372990345268),(256,217708537167902),(257,122060555894874),(258,122060556288090),(259,215509513912350),(260,1148557008704037033),(261,1144013269452365883),(262,31133308257342108713263171),(263,12215287865),(264,128650914406459),(265,13422755881),(266,23576045938027306682605586),(268,84633330768703418872274997),(269,729173),(271,8539857615497658047521236978122756),(272,462835196501314579508720376446003005562884),(273,117659824545844),(275,1751936541212688388),(277,1752110270291730494),(278,1148544913002537126),(279,1040434330542178479),(281,69288220280838677299224709994557677572),(288,206723622051925),(292,145657137991884338798340874955976585134084),(293,1459212463790161989),(294,96725429042773705840017453),(301,122609909481630),(303,122609909481623),(304,1878059873988960291),(305,153387106943006),(306,6247170344760028166065747717668868),(318,1270046982769172501),(320,1769950939722170372),(322,1823994135250616324),(323,1540281106178695193),(325,15503974591),(326,1720477324451766382),(327,14094132226410848960564),(328,9298014799895232462997),(336,1866199586675567090989660689825800),(339,421968579764885573702909716409178833223698),(345,8523287579795943514278),(351,1071983718196240553),(352,841825826218405933860268695589),(355,1387139475112747028),(356,427445830382119131187872109894350653554741),(359,1144052858045317213),(365,792359005176811855153662984224),(366,11438125272444625674278),(368,1769965786551910404),(376,115457101611025164501631006),(377,1769961388371099652),(378,623991297499058010405372076057),(380,3136257270044453732370),(382,139650460467263),(387,1747423596542001192),(388,37782326334113491792052260),(389,1787979085415464964),(393,117661972283475),(397,8376949635118416150647697652203550),(406,255041340828965974745089818628),(409,14094276342698436444246),(412,38387453542908282603651134),(414,14647012061241271402500),(419,1751970081485447198),(420,12617996333166656921670),(422,572023679371149367),(423,115457101723629448165965854),(429,208915598319661),(434,139101912670395),(436,69824827285529),(437,14228742341),(438,1585317102519705677),(443,1414162722144378906),(450,427412432859333708665878816354712972050436),(451,130857655820461),(453,479133192838677016057660694641472801284100),(456,14463967798671241338958),(466,139650796044470),(470,572025880273674325),(471,140204712902839),(479,115465033918149040544563231),(482,1058449279075770522),(484,1693445826988646440),(485,1144052858179993724),(490,970651379740266482797455671342),(494,11953868503918762827842),(497,1751961284318208030),(505,1040435979809530006),(506,12483264570),(513,6896781920933711382196289064345604),(516,13355929156956256428111),(521,14094370921041806483550),(522,1135011572252835989),(524,109963377582134),(525,127242578785220564174970884),(526,15503769758),(530,127008023158985),(532,206716306890807),(540,1040453574143320214),(541,14353287334229856444462),(546,1751948089373245444),(551,155586130198558),(557,968380583385489559),(563,126941897095547263606235140),(568,1058448729051619482),(571,4685914399168258302005),(577,127005942538409),(581,63477574189989475275853961632814792770),(582,12618253041643951898694),(583,1441185969377550365),(591,186923084324937),(595,7158151941202839290006),(597,1720444883825385563),(598,1513254010252525640),(601,121510263562434),(611,1513276000686424140),(623,14315236411082597957636),(625,208922913775669),(628,1040449725718405215),(636,77077802691061421352493225),(639,963874786144207003),(640,208922913775708),(643,628949710179635118931000107102),(644,127008022913182),(659,16912449569),(660,11363577186163293044765),(670,1144052856032034879),(672,1585317102519754783),(679,1711496515489841277),(681,126456320434234),(703,9408879919618994905257),(721,12987079835627641102361),(724,12618036867212637823055),(726,927844889882189994),(735,115460939173380065542201471),(827,14905469169396917846062),(858,237501088940082),(879,314469112544613947088292192278),(912,229256563884124),(913,1387141674270367780),(916,3547457),(926,130869614444426742494085140),(928,116561655308372),(931,233103042428978),(932,2892123),(937,1441185969578876953),(938,3350805),(939,3252503),(943,3449113),(947,3219739),(950,227055728476210),(951,231453774987314),(958,3219755),(959,963886880704323638),(967,3416373),(968,3449141),(971,3547445),(974,3449143),(978,3416379),(982,210015244574799),(989,38387342839901100647579680),(990,3383643),(993,3252549),(994,3187015),(997,1724932538856038453),(1004,3416411),(1009,229254751731762),(1011,3468402264857574285337),(1012,3449173),(1017,3449175),(1022,12987079835627641561168),(1028,3514721),(1030,3416421),(1031,3449189),(1036,963880284776161431),(1037,3416427),(1039,3481963),(1059,4612231013361833705528),(1060,1441184869328953369),(1065,4686036005155968368732),(1085,1878054926387961875),(1097,1720444884026613847),(1103,14362288217),(1110,10182981049200192692242),(1115,13355938164705535516714),(1119,1720477324451766366),(1125,210015244501051),(1126,569483248557709473859642834972),(1137,563016481123246136),(1141,12987079853769784754256),(1180,13423149177),(1222,15436677241),(1257,206720400826456),(1266,103366643802266),(1267,208915598770229),(1268,206720266608692),(1273,3383607),(1274,15906726044),(1281,1071985916682657955),(1288,1071985916481134748),(1295,12765570287955625025562),(1303,563010433742094389),(1307,3320792278522405650501),(1308,1342104578082299938),(1317,1531273906991308805),(1318,38387453335714659312222246),(1322,1387210943570026501),(1326,3383679),(1329,3416405),(1331,1866199586675567109017255218135060),(1337,187475256262750),(1344,15238064573652946378846),(1345,210015244476478),(1348,3416445),(1349,3121529),(1350,140754603008190),(1351,3383639),(1356,15237582610421116452943),(1359,210015244378174),(1360,1144036913717887150),(1363,4685936913868196036687),(1364,3449209),(1366,3514649),(1372,1391659017658638358),(1374,38387342839918694712868896),(1375,130857387614409),(1377,210015244443710),(1379,130857387352233),(1380,3121493),(1384,4685936913318104604734),(1386,1558296054712688666),(1389,210015244501047),(1394,4686036005156035461182),(1397,15503581353),(1398,130857387237539),(1409,206716306907189),(1411,12617996333166656790595),(1418,1040453574143271080),(1427,208915598639157),(1431,12544200348022960726041),(1439,1396149973036736534),(1444,208915598762044),(1452,1261054628464893974),(1453,842274297670394025),(1454,572025879535648827),(1458,206716306890777),(1459,127006882062499),(1460,8633932013241286017178),(1466,12544200349672563974212),(1471,1585318752055656473),(1474,15827878422978912510032),(1475,15705358435),(1477,14027415752),(1479,1585318752055631897),(1481,3468402263757861330969),(1482,139649252049017),(1484,1715923141249335328),(1488,563010433741979690),(1491,210015244632123),(1494,140204712976606),(1499,1040453574143418569),(1520,572023679237136409),(1524,1891580569281298461),(1525,11585127268431583174682),(1527,126458065264724),(1535,1720444883825385566),(1537,208915598770267),(1551,11437481256048577101871),(1553,208915598319645),(1556,210022760964158),(1560,1441185969645985817),(1562,126458199482454),(1565,11806479191216354689072),(1582,1531272257522516045),(1583,14363033689),(1588,139653412798585),(1590,4686035995257142181913),(1591,37782916629923850497703956),(1593,15436415097),(1594,102762052371028396944760900),(1598,1540281106246066198),(1603,25502392397),(1607,1153052360316616880),(1617,130857723322443),(1618,1878059874593038386),(1628,116559507824724),(1629,13355938164155175510058),(1632,112162871140533),(1639,29231214808625535312688619515614779011505802403858),(1640,206716306890808),(1641,14094897809208094949455),(1660,423386199433322525),(1663,128654940856372),(1684,127007486189734),(1691,1585318751787130912),(1693,130857387352239),(1696,130857387614403),(1698,56830135562433993278825028779537268754),(1702,128658296479850),(1704,229253677752355),(1709,104466155413658),(1711,1720444883825385559),(1725,1720444882751512631),(1732,129208120172745),(1734,1720444882751512638),(1761,4612172461069388365874),(1763,1153061708312830135),(1766,1720444883825385534),(1768,968378385771577503),(1769,1540287703517159497),(1770,1387139475112828948),(1783,11437526295343385591830),(1790,572025879401291831),(1791,102266796671027),(1793,945892580172053001060945158205),(1794,210015244476471),(1805,229256563884123),(1806,8523364145386782736542),(1809,1040435979809628329),(1821,999917329072120009),(1824,1720444883556876335),(1832,1035945570563047519),(1833,1144052858179518559),(1841,129758144225455),(1848,4612231013361833672757),(1853,138553901154425),(1858,103371791617164167521058838),(1860,10330996435371281530902),(1861,1693479915943305304),(1874,14094366432287129591914),(1882,1040442578087477443),(1885,1585317652275585055),(1896,963886876879200342),(1899,963872583362273338),(1900,1035930177400258623),(1904,102266662002749),(1907,1135033556780425301),(1917,15435874337),(1918,1035927978377003071),(1921,38387342839918694645801010),(1924,14094366414690983952478),(1927,102762089264516544363667485),(1932,116561655308377),(1935,138554169589859),(1938,954863184950042678),(1945,4605416964377704398882368157083777097883959324),(1952,12544182333624451244061),(1957,954873080554692680),(1962,8744815148463807750298),(1964,11275280441),(1969,25502392365),(1985,963872586918969395),(1986,11806461176817845182512),(1988,1860040527677186101),(1995,126451958202457),(2001,11363577201006901370909),(2041,29622077177831479294066738)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2457315 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc4024822101e5 0x2ec32986510196 0x1e4404581250992 0x746e688590fd2) (w 0x2ec01780ed0152 0x1eb413180f08277 0x3343ae8857020e 0x3cc0c882330606)) (q (w 0xe041c180310092 0x12ec25a813b06fe 0x32c054801d0012 0xbc07686530ca2) (w 0x49404584c90176 0x8c1a9873c8013 0x2cbc15085a50fda 0x6441c183811726))) (q (q (w 0x472011c0cd0606 0x8c2cd85a5089e 0x8e1c183811726 0x19b42d28a7309ad) (w 0xb842bb82070052 0x33415682af0046 0xc402486bf00aa 0xe0426486b30196)) (q (w 0x186c00e40238706 0x3b401180ba8153 0x58c54f82068047 0x492083c6f10cde) (w 0x52c3da40f381e6 0x31c0678353023a 0x166c0aa876705c2 0x41c00e866f017a)))) (q (q (q (w 0x58c54f86f30456 0xaec0658dcd0de2 0x4765978030820f 0x135a09dc1970039) (w 0x4742bb80290092 0x334018411d8992 0x41c42c87e9023a 0x8c07982ad055e)) (q (w 0x3b409286530ca2 0x84404580bb005e 0x812004c0090d66 0x14c27b4023885e) (w 0xbe359807b02b2 0x242029c4ad0ba9 0x371a045ca5d1532 0x3ce38383af02f6))) (q (q (w 0x297454c83bf005d 0x1acc40388030fe6 0x6405c402f80f6 0xcd2083c2a90242) (w 0x134a08ec21706ca 0x47465d412582e6 0x564781411d88a2 0x1d242eb414b80f6)) (q (w 0x10141e8416d8a8e 0x5ee098820282e7 0x65e4b880191305 0x8120cec1290035) (w 0x48c03d421181d2 0xe1c074806e8247 0x15ec5cc42218c86 0x73432142299846))))) (q (q (q (q (w 0x8cc50881308467 0x3a432441318252 0x18dc3368436846b 0x35c32242378c72) (w 0x8fe0ed8204847b 0x482123c3df1d69 0x13fc19b424f8556 0x1ca4247800484a3)) (q (w 0x81a002c305107e 0xbec20c42538b3a 0x5f6188817c84ab 0x35410984250151) (w 0x4c409781768153 0x84e074801b0263 0xc207dc2a901f5 0x1f433b42578606))) (q (q (w 0xafc01e82e680fb 0x91a01ec3e701c2 0x64c1294247839a 0x2f42ee85db0ace) (w 0x2eb401981ae84a7 0xe12019c707151a 0xdb41628b3f014e 0x98465289f31012)) (q (w 0x594002878f0f4a 0x1b1c41b8835107a 0x63c0e140a78682 0x70e1518c8e835f) (w 0xcf208ac11506ed 0xac1c24259855a 0x130c3d2880906da 0x20f40b28005098a)))) (q (q (q (w 0xd0436380a7106e 0x12bc04b400586e6 0x7ec01980c90086 0x12dc1ed8c748057) (w 0x10e1648ba68067 0x17e1dd805f076d 0x142204bc6171df9 0x3c3a053c1e51ba2)) (q (w 0x32e2064c4b70ada 0xb042ff4165830e 0x9764068a630fc6 0x2222130c1130de1) (w 0x6b443a418d831a 0x98e7d18f40835b 0x12dc133cb930061 0x7ac09042698ac2))) (q (q (w 0x8460f0821083d7 0x298c43d80d103ed 0x9ae177848283ef 0x188431184031249) (w 0x298c11185a11112 0x20f455688370f1e 0x972136c02719a2 0x194c359825907ae)) (q (w 0x1afc136407180e2 0x9b62d086bd132e 0x248a138c0e1010d 0x9c4096415782ae) (w 0x24ea096c83513e6 0x2b1c07089870072 0x4b44918087157e 0x19940ab883d155a)))))) (q (q (q (q (q (w 0x7dc15482a68073 0x6442e6891d10f6 0x20dc311805f031e 0x20fc394883513e6) (w 0x1e0c3a585e119a2 0x21c07c8508825b 0x16543378347025a 0x1bb42d385a50b42)) (q (w 0x2564003892a825b 0x334441e8aad025a 0x1bb435f80270072 0x1e13685950d7a) (w 0xdfc4b280a71971 0x20d452e86f106e2 0x3a2201cc6bd02ae 0x334441e8aad04e2))) (q (q (w 0x1d428240a7804e 0x4140098abf080e 0x1d6043822f01f2 0x1d404380e10389) (w 0x1bc41bf80a6825b 0x9c668883514ba 0x29745568ba7025a 0xe46688835107a)) (q (w 0x1af400386bf004e 0x17a003c26d0b2a 0x20fc39486231df6 0x25aa01cc78319a2) (w 0xe2053c6170852 0x3534333866f068e 0xe601385a70dda 0x98c08e80711199)))) (q (q (q (w 0x148c4488ed912ae 0x20dc40d878f14c6 0xe04100837119a2 0x20d452e86f10c2e) (w 0x2e1c01c8d4d19a2 0x9c2d285a717de 0x1e35e80070d7e 0x55a01cc22f03a1)) (q (w 0x2b6c038c8591552 0x7941b28250823b 0x188c0b3893b08a2 0x1f6c3ff86d10c42) (w 0x25dc336834706e2 0x232c37781e91586 0x20d441e8a5d1012 0x265c44f811d12ca))) (q (q (w 0x9ac49d41678d7a 0x227c0b386230d8e 0x59e35e811d12ca 0x1afc01cc03900e9) (w 0x1c435e88cb12ee 0x267408e896502ce 0x176a038c0070d7a 0x854310819105e2)) (q (w 0x4763f18c5d0162 0xccc336877f0126 0x1bbc0578adb02c6 0x20d45478a5d0bc2) (w 0x20f4404883714c6 0x20d452e8f090a46 0x59e29186bd13a6 0x20dc3c78095171d))))) (q (q (q (q (w 0x25641e8809155a 0x81c0ff8759123a 0x21e433686bf0392 0x2b6c37780af02c6) (w 0x29740b384ed0de6 0x20d452e8f09106a 0xd220b3c52313a6 0x249201ec093007a)) (q (w 0xb4401e8953012a 0x298c0c68835151e 0x81c3ac86bf106e 0xdc4332866d0392) (w 0x1bcc37780af02c6 0x24e291883514ba 0x250c0f282b307e5 0xd2407083e70c46))) (q (q (w 0x24c4d48ea51d0a 0x20d45478a5d0d7a 0xbb2049c523000e 0x4b40e881ed0b7e) (w 0x1af437983710d7e 0x2ab44658093000e 0x59c41a883d14ba 0x3d62049c00700e2)) (q (w 0x3344096c2ef0906 0x1c400381670126 0x29c540883480e3 0x12d408e409397de) (w 0x2a3c53189a7028e 0x2ffc0b180af0a46 0x47652e86ef0cda 0x1afc4ab80951251)))) (q (q (q (w 0x81c3ac811d09da 0x58c448866d0392 0xb445ff86ef015e 0x202441a8a5d106e) (w 0x24c5c38d4d107a 0x1af4003807117de 0x1c435e8bef0482 0x176c69b84c680e3)) (q (w 0x1bbc336883d1012 0x2974057843b0fb6 0x1240a18093906a 0x127c02940958d7a) (w 0x20dc53185610a46 0x2540da883d1012 0x1f6421d866d0fb6 0x297405786ef106e))) (q (q (w 0x185c18d4053906a 0x14c4ce84b70ac2 0x1c404680070d7a 0x287a029c83514ba) (w 0x2563ec84d504fa 0x1d9c40388050fd2 0x19b41d883910bae 0x1bbc379808d1196)) (q (w 0x1f8208ec561096e 0x10cc25680d10eaa 0xcc2a385d50156 0x1dbc3ec880909aa) (w 0x215c42e81c10fd2 0x1884182811d10b2 0x17842b0852319a2 0x1c40ab8b65096e))))))) (q (q (q (q (q (q (w 0x1e02986bd000e 0x26ec1778483034d 0x1c071861719a2 0x1e02986bd02ae) (w 0x228431084031261 0x2ab441b878f14c6 0x31a2019c623107a 0x268a006c973001a)) (q (w 0x1afc4af86bd0066 0x1f7c05b4033800e 0x30c214800c80a7 0x1af400389a30066) (w 0x93462e80c6800f 0x1ed442b87e50f1a 0x83c15487e30eda 0x15407681130172))) (q (q (w 0x3403a81ea801b 0x1ac07686bf00aa 0x16540a080bb0d7a 0x1dda019c00702b2) (w 0xbc0fe83d51532 0x76426880cd008e 0xc0414e821d04ca 0x205c3ba8627046e)) (q (w 0xa1411382810fa2 0xbe401482590016 0x317415783d707b2 0x206c3f18d5104ba) (w 0x11dc0658a630f1e 0xf2005c07b19f2 0x1bbc379866506e2 0x3400587f110ae)))) (q (q (q (w 0x1ac03d86bf00aa 0x2e30080ed0d7a 0xc408c83031ba9 0x9747a082af0052) (w 0x298c3c787e31aa2 0xe4090402980d6 0xa442b88cb005f 0x2c35f8055001a)) (q (w 0x1af4004806b01da 0xcc00381410176 0x3844f98b3e8017 0x1ac10c80870eb6) (w 0x1ac25a807b0b2a 0x15a006c0b90226 0x32c0c88b8f043e 0x1ca412680310f22))) (q (q (w 0x217442f87911012 0x83c00686f310b2 0x1ac35980ed0226 0x82c017400d80aa) (w 0x12d403d86bf001a 0x50435e806b0016 0x1c035821b000e 0x68c0ca400b8d7a)) (q (w 0xd2445b863507da 0x1fa43f9881b18ba 0x2a9c058885910ae 0x5640a586df1abe) (w 0x312006c0cb00f6 0x134c26a806f0486 0xa62af81e303c2 0x3b405c87cb04c1))))) (q (q (q (q (w 0x9743ae8b58805f 0x13c3ab83d701e2 0xce15682af0402 0xd4c3f480290409) (w 0xce43dd8859085e 0xab401983811b9a 0x16942ca83030322 0xf6420140298b4e)) (q (w 0x1e3430d84d70067 0x1f8c3b6875d0fca 0x186c0194039819a 0x1fa43af879104ba) (w 0xa45ff885910ae 0xb4401880cb0072 0x13b435f8055005e 0x1af4004806b001a))) (q (q (w 0x5e400e81410176 0xa600380ed0016 0x17c0e982f30f09 0x3f40c88a4d03aa) (w 0x2e435980cb0062 0x216442f879d0e52 0x3b408982610c36 0x2ae2017c6bd00d6)) (q (w 0x13c3ac82c701e2 0xce06683030392 0x373442c86190835 0xca01cc3810c36) (w 0x100a019c5a50b4e 0x1e4430d810d082e 0x2af442c87e90ebe 0x33401c803317fe)))) (q (q (q (w 0xc406581910606 0xbc16886bf00aa 0xa425c84b50976 0x7405d86bd00d6) (w 0x1c076800b02f2 0x152005c6bd0092 0x3b42cd86bf04ce 0x1af40358561096e)) (q (w 0x2d9c08780ac8053 0x1f640b983ff143e 0x20141e9812b085e 0x2e3c092816d0182) (w 0x158425b8191003e 0xa4005401f80d6 0x88c1474007800e 0xa63c1805e8017))) (q (q (w 0x252017ce0512c9 0x1b1a019c4b714c6 0x201441b85d70762 0x51404687670066) (w 0xce2b0859b1506 0xbec15880ff0299 0x185c4b5897d014e 0x2a840f1817a8073)) (q (w 0x28c1108365066e 0x3a41198131005a 0x1c32e86790c86 0x25847c2894a805b) (w 0x58c1a78c1f04ea 0xbf46ff8027051a 0x1c3148601005a 0x1ca441a89f314ba)))))) (q (q (q (q (q (w 0x1afc01386c7107e 0x5ec0f18220807b 0x19942ca82330146 0x25c32e86f10de6) (w 0x9c363883514ba 0x11e003803d0d7e 0x11c17e8039036d 0x1c31486bd007a)) (q (w 0x6da01cc00700ee 0xe478c8c5f1b12 0xe429180070d7a 0xf629189648073) (w 0x84410181e300dd 0x76c0f1819c808f 0xe5c118801300de 0x11c41b283370676))) (q (q (w 0x15e0f08212809f 0x13e32e8131009e 0x1c60c386bf0005 0x13c35e897717de) (w 0x1e203ac0070072 0x232a038c04f00e2 0x255c4be83410086 0x1e3c3d28a5d00e2)) (q (w 0x9c3638837106a 0x1c01c804f0d7e 0x10e30b80750a46 0x10c1bc80710aa5) (w 0x1dc0038039009e 0xcb416e4039800e 0x842021c79d0ede 0xa9411d40718b2a)))) (q (q (q (w 0xc5758aed0d4e 0x191432181211716 0x197433c802d1b12 0x8c419d4003800e) (w 0x19740988365008e 0x9141f18306805b 0xc9c1da8ba704f2 0x10c3d387b710b2)) (q (w 0xb4090816f0682 0x1c4001801d0bbe 0x16540ac85a50b4e 0x1ac07680cb000e) (w 0xaa410781130d7a 0xe405c86bf00aa 0x10e1b283368007 0xb40218e631541))) (q (q (w 0x15c003865d0262 0x333a016c0070cba 0x14a41268beb10f6 0x1e94394823d0e46) (w 0x215c42f82170f22 0xd04379808110b2 0xaa4001802d0242 0x2e435f8055041e)) (q (w 0x1c32e86290226 0xe435e806b01da 0x1afc0c580548007 0xc027812106f2) (w 0x1af401c80ed00d6 0xfc12d4003800e 0x1584069831a805b 0x297401784b70c2e))))) (q (q (q (q (w 0x6da017c6c7106a 0x216455480398852 0x317c01e8d8915b6 0x18a42cd802f1e32) (w 0x151a01fc077041e 0x11dc3ec80d71946 0x166c2b084b710ae 0x1ac05c80551c0a)) (q (w 0xba01fc03f01da 0x1afc01f40438b36 0xc003865d0d7a 0x2974019831a807f) (w 0x166c25b883501a6 0x5945f740338ac2 0x297400a86290066 0x1c01386c7106a))) (q (q (w 0x1af435f803f0006 0x1af4024800700ee 0x1542cd8268800f 0x1afc00380ed00d6) (w 0x172001c6bd0006 0xd4439140078e0e 0x3240754015837e 0x1e9c40e87e5022a)) (q (w 0x12dc065811b0eda 0xa2c5d640338556 0x25da01fc00303f6 0x25941548005000e) (w 0x44435e8885133a 0x1afc01380030136 0x2e1c07d87e2800b 0xc4c01386c7106e)))) (q (q (q (w 0x1f8c0038dfe808f 0x9c3638837170e 0xfc0238005096e 0x1af437586bf0136) (w 0xe2002c0030222 0xfc5c387e3106e 0x1af4002803d0552 0x1600186bf0136)) (q (w 0xfc00284b7036d 0x3c00181110d7a 0xac49c40058006 0xdc34082091b8e) (w 0x1e00180050e0e 0x49a015c6bd17de 0x25f42b0849f041a 0x1f8c15582af1f06))) (q (q (w 0xebc5c380f30b2a 0x292c25b800f006e 0x26c53181110192 0x20dc00280030d7e) (w 0x1c3638835151e 0x12401586bf004e 0xd4c53340058d7a 0xaa40ae4007819e)) (q (w 0x572015c01d0172 0xac01b80f3049e 0x1afc04d81110d7a 0x3c05d803f003a) (w 0x94a015c0050006 0xf6c20480150042 0x1c7f9881f0f2e 0xaa40ea87470d6a)))))))) (q (q (q (q (q (q (q (w 0x18642ef80cb0172 0x1e00e8561096e 0xd04019827f0491 0x31f409082150556) (w 0x3cc3f385a9009a 0xb4401b807b02b2 0x12dc06586bf0136 0xfc00e85df0ac2)) (q (w 0x1fc400780bb0012 0x44401588050a82 0x1435e806b0006 0x541078006802b) (w 0x2ec015879b100a 0x44401f800f0012 0x1ac00186bf0136 0x1af402480050d7a))) (q (q (w 0x80c09780128007 0x1e0e88005847e 0x248200ac00301cd 0xc072402b8c42) (w 0xde0018e7a8067 0xe609489f50261 0xf600182ab020d 0x27a01fc25700a9)) (q (w 0x19403d40478006 0xc076809902b2 0x58c1a3404f98be 0x20d440d8a5d0c6e) (w 0x85c2d64057906e 0x52419f815500ae 0x14045a48c87129a 0x20dc5448f6302c2)))) (q (q (q (w 0x256467f803b13d2 0x253c0c381e51a52 0x257431186211266 0x15e001895f10ea) (w 0x252c56d84e90015 0x216455489e88017 0x11c310894f0016 0x24f2005c05712be)) (q (w 0x15e4388d890106 0x362402b889f0d8d 0x196431189390be2 0xf2202bc0330076) (w 0x300c02ec84b1552 0x10ec1a3818880cb 0x188c0324071811a 0x15e00580570066))) (q (q (w 0x1232032c1b10d8d 0x79415f82ed07ce 0x363433283710a7a 0x297425e85ab1126) (w 0x24a03ac003151e 0x149c0d889c50b2a 0x18844c98d89176e 0xc41a8075135a)) (q (w 0xc02b804700ca 0xefc057807c80cb 0x12f42d588931532 0x258a03aca8f14ba) (w 0x227c4754035806a 0x1e65c5864280ef 0x1a8c2528077084a 0x300c034864d0cf2))))) (q (q (q (q (w 0x20f454488090166 0xc0328047106e 0x36c0dd889e80cb 0x19602380650d8e) (w 0xc4e681010139 0x1944e681370076 0x18a02bc00300ae 0x66c2d087c3160e)) (q (w 0x1f8a031c14908be 0x6e42f982bd088a 0x1abc2f1848a80cb 0x5543e280650bfe) (w 0x21c449e8063190e 0x2a3c52e880d0c46 0xd6c41e8809106a 0x2a2436b86d50292))) (q (q (w 0x188444f86c7106e 0xec33c813c80c7 0x109449c40658c9a 0x2cc019806500c6) (w 0x11c00586010992 0x1f6c03340638006 0x58c377866d068e 0x61c52e8809138a)) (q (w 0x2c0c2838835107a 0x10944d68e530356 0x2da2032c003081e 0x5d40c240679032) (w 0x4bc07c81dd072e 0x11c03280e680ef 0x19600180630016 0x6b455486210069)))) (q (q (q (w 0x61c75240358d8e 0x295476b807f117e 0x2a24271407d913e 0x1fe44f86c7106e) (w 0x80c06c825f017d 0x88403980a303ce 0x1ce12386790366 0x674094833f1ea9)) (q (w 0x19344fa884703ce 0x297403e807f00e6 0x20dc41a878f004a 0x1f6212889f0d8e) (w 0xec040c0db108d 0x6b455484668107 0x61c17e80db0d8e 0x2cc03e8ee10106))) (q (q (w 0x20e00180470016 0x4140eb81c30025 0xd203bc1e500ee 0x1f403f807701b6) (w 0x1e4351407f808e 0xd644f803480f3 0x79c01a808f000d 0x61c33c807913ea)) (q (w 0x2cc03e808300fe 0x15c005804700ca 0x2e5401ac00300c6 0xec06e8e7080af) (w 0x11c02b8137084a 0xc01a89cd0016 0x65a005c0350342 0x20d43f18f890552)))))) (q (q (q (q (q (w 0x6ac25e86c7106e 0x18844c984f9135a 0x1a040078f1f0066 0x2c04d8111008e) (w 0x3c03440358006 0x188c02e80578222 0x17601a800b0136 0x1b1c44f84f901b5)) (q (w 0x1a0402b884b1552 0xd402e800b008e 0x29741df8f328017 0x1b4c2ff4035951e) (w 0x18841c583dd19a6 0x11140dc80010586 0xd435786b3097e 0x2bc0cd81550f86))) (q (q (w 0x20245f48c8706b6 0x2034544878f14ba 0x20dc41a883d1552 0x394444f89a70d8e) (w 0x20dc0c040019122 0x1c01c8470806b 0x7bc32f821280af 0xec02b896a80bb)) (q (w 0x25f42af8565069a 0x2a240128b2713ce 0xd400189bf06aa 0x26fc4ab89c10002) (w 0x2c02384c90c2e 0xbd449440018006 0x185c4df800f0076 0x2c00081110136)))) (q (q (q (w 0xc4a340018006 0xd600189ac8017 0x273202bc0031325 0xc49740638006) (w 0x1a6001809880cb 0x2ca03ec00312e1 0xc4e2407f8006 0x2360018ee68107)) (q (w 0x3c7a047c0031ca5 0xc0d540938006 0x25e0018290812b 0xf2a04cc0030a79) (w 0xc293409b8006 0x27e00182ce813b 0x1052051c003029d 0xc00c40a78006))) (q (q (w 0x11600180448033 0x5a055c0030361 0x5ac2a440038006 0x1bc200bc7bd0636) (w 0x2b61a381df071e 0x5e2b284bd002d 0xd6c6438c230325 0x129439482da8163)) (q (w 0x554058822910a2 0x24405e82070cca 0x58c3d68e410dde 0x2ce32c865b0c9a) (w 0xde43da87530061 0x1e205ec069004a 0x199456340798cf2 0x30656d86ef0172))))) (q (q (q (q (w 0x24062c1870279 0x1cc03c40c78c9a 0x356c08f80b880e7 0x76c184806f0552) (w 0x80c0c1855f03ce 0x16542cd805d0072 0x32c00485fb0166 0x32605e812100d2)) (q (w 0xbc42ff81030bb1 0x6440308059037e 0xdc43c18031014e 0x3d437980af0122) (w 0x484044853302c6 0x2024425880f017a 0x279c4288729109e 0x1a9202cc05500d2))) (q (q (w 0x356c15283711852 0x80c0f389f500de 0x16542cd805d0072 0x2f409080d500b2) (w 0x6e4112405980aa 0x81c2ff877d037e 0x28bc5d08381146e 0x2ec0bc84ab1b9a)) (q (w 0x279c425880f00b2 0x15426480bd0192 0x18642ef806901ea 0x58c00e87ad0c36) (w 0x7340ed802c80b3 0x1bc0ad80050036 0xe404b8d5b066e 0x147410a400580ba)))) (q (q (q (w 0x4fc3b784fd016a 0x142b284bd15aa 0x212c42287f30f7a 0x180c4f38a03014a) (w 0x4841b8866502f2 0x2bc37780b30172 0x1ec56d88cb0de6 0x1eb40b1805902b2)) (q (w 0x3d402a80cb0992 0x186c06a85df00d2 0xabc456401b803a 0x1d4416182cb00c2) (w 0x2c40d285fb0f0a 0xd6c6438c230dae 0x217c3c88a890e52 0x186c00d885910ae))) (q (q (w 0x15406584c9003a 0x1e200dc06901ea 0xb632680091b12 0xa9a02cc0c10151) (w 0x98415480411862 0x1dc05c811301be 0x2edc044862501aa 0x1642ca859b0b4a)) (q (w 0x21443c8879d0e52 0x48401689e71096 0x3d402a84ed017a 0x3b40b1807f00d2) (w 0x34ec00b80048083 0xdc430086290826 0x1637786650de6 0x13fc176840f00cd))))))) (q (q (q (q (q (q (w 0x79415f8aed0c4e 0x351200bc60103ea 0x18e451c83c11092 0x1acc15682af04b2) (w 0x18942ff82c30496 0x1d5c00b80d5037a 0x8043e088150efa 0x5043368347040e)) (q (w 0x207c39480050176 0x214440787910fe6 0x279c425884d108a 0x4841b88665018e) (w 0x1bcc05786ef0172 0x56403d8adb1196 0x32c26481630082 0x6c03480f500aa))) (q (q (w 0x11c00080ed00fe 0x15940168072800b 0x2c9c09080bb0c9a 0x2a2401280a30dae) (w 0x11c00d800510ae 0x1a407a80ed00aa 0x182002c07f0002 0x89c3c3874b035e)) (q (w 0x6f40df81b90616 0x1ca407a8c6f0612 0x370c42884c50986 0x240a0803d0a02) (w 0x32c02384c9001e 0x14088856500aa 0x1ba000c00100d2 0x15bc36a400583ce)))) (q (q (q (w 0x1aa00bc4df02aa 0x157c011401b809e 0x2a2440d86d50c6a 0x461cb80108047) (w 0x60008027007d 0x16c63640258d82 0x185c4e083451252 0x211a013c0370aa6)) (q (w 0x185c4be83451f2e 0xdc013800f0076 0xb60508922804f 0x1b1c41b8a890a9d) (w 0x940138d89026a 0x153c33c80c4807b 0x20dc54481090c9a 0x9401e889f0d8e))) (q (q (w 0x22fa01fc07f004e 0x30ea020c9851dae 0x153c33c86a5052e 0x1ca417e807f004e) (w 0x20d452e8041107e 0x20dc54481090c9a 0xf4020c89f0d8e 0x1b1a01ec03f004a)) (q (w 0x4cc44f403f8202 0x300c4258aa90d8e 0x3c08880270076 0x5c4000403d807a) (w 0x6140a980be808f 0x38740e8845b03e2 0x182c6a08aeb15da 0xe9401280410cf2))))) (q (q (q (q (w 0x24e40138111030e 0x3c640214041807a 0x4dc0208629007a 0x24e40128027030e) (w 0x18847a54041807a 0x2041a281f28087 0xf6020803b007a 0xca020c66f0de1)) (q (w 0x23c0a6404f808e 0x13c03e8425012a 0xf41fa802700c6 0x199455f808e809f) (w 0x20d452e8ba71196 0xfd401380490d8e 0x54027803d00c6 0x15fc019404f807a))) (q (q (w 0xd202ac0150002 0x1a0408884bd157e 0xffc0b4850480b3 0xd428f806480b7) (w 0x1b1c005850f00b6 0x1643f188370c46 0x5400780930d02 0x13c02a807d0562)) (q (w 0x2e01e83f5004e 0x2a00ac3ad1275 0x9e005812d02fa 0x2a01ec4a70001) (w 0x4e2005c02701fa 0x60c2af86650b2a 0x197c07482130d46 0x3304258800b0072)))) (q (q (q (w 0x9e000800b067e 0x8d2027c6170119 0x8e41e28cc10cbe 0x18fc01e822080ab) (w 0x60c0bf8641039a 0x279419b8aa10756 0x2c01c80270676 0x4005803900aa)) (q (w 0x212c5548e8a804f 0x1c8201ec04f0a02 0x1b1c03c88370c9a 0x1fc12a8043131a) (w 0x2a2c28040559e32 0x10e02180598d8e 0x15678c805504aa 0x166c17d8629005d))) (q (q (w 0x185c291896b007a 0x5e0388016805f 0x265a00ac0151279 0x201ec9651af6) (w 0x3304000405b862a 0x6711800080c3 0xcec00382310009 0x17401c806113ca)) (q (w 0xdc40008098800b 0x1e1c080408003 0x2d6c0bb81cf0025 0xe6005805b0022) (w 0x193401c802f004d 0x1b1c41b8a890daa 0x2634027807f0092 0xdc0128bef18e6)))))) (q (q (q (q (q (w 0x2dd2017cc6902fa 0x1b540178c350bf2 0x945f7804f0a02 0x1b1c41b8a8914c6) (w 0xbe0a8817d006e 0x444007856b00b1 0x2fbc0be8151005e 0x80a017c037004a)) (q (w 0xde4f283371542 0x9a01cc425113d 0x4dc0c3805500fe 0x1072013c025005e) (w 0x2c1ff8037025e 0x3b4201bc02f008e 0x27c792802d06d2 0x4d44e988371512))) (q (q (w 0x157c19f8037005e 0x11c07e8059108e 0xec0178025026a 0xc44021402d804e) (w 0x4d4013802d0056 0x2492013c02f004a 0x1d452e803d17c2 0x180409a89d3106a)) (q (w 0xaa016c629005e 0xb46c4874117c2 0xbc0128137030e 0x5c4ce402b804e) (w 0x2a2452e88851346 0x20d42b5857106ae 0x274c02c8847106e 0xec017813501fa)))) (q (q (q (w 0x94013802b008e 0x4d401f4017805e 0x3f40128027805e 0x444007803b0032) (w 0x5200bc00b002e 0xbc6c480250c46 0x5600b80c31272 0x9465c8f5911c5)) (q (w 0x5600b80150076 0x1594013803900b1 0x4440078f590076 0x5c0178939002a) (w 0x8ac0038028802b 0x20d441f8a5d0e52 0x2ac6c486c70106 0x194188809d0136))) (q (q (w 0x11c00081f500c6 0x54019862100ae 0xdc46f74001805e 0x10e40e5870301c2) (w 0xa1c01a822d02d2 0x20d402b89f3151e 0xc4401986c70c42 0x2ac340811100ca)) (q (w 0x3c00c807d005e 0x600a800b0002 0x4065400780d2 0x2ec0bc88528017) (w 0x56000800701da 0x3b4004817916b9 0xa00bc001000e 0x48400b8027804a))))) (q (q (q (q (w 0x12cc10240178002 0x38ec077402b86d6 0xbc2016c001003a 0x207c2ee863508a6) (w 0x169c1c0880510ae 0x18645728023109a 0x240bc8501002a 0xc02485750176)) (q (w 0x4c0e8802d00d6 0x3b402d801116b6 0xc40c8801d0bbe 0x460008007002e) (w 0x18dc1dd826f00bd 0x67c40d87290f16 0xd5c42b885f0af2 0x1eec6e68ae50292))) (q (q (w 0x7405d800902f2 0x4003800b01da 0x4c00280028027 0x177c00880fd0226) (w 0xc40c88017003a 0x52002c00103ea 0x142b2859b004e 0x4ec000800701da)) (q (w 0x400140058002 0x177c62f800c8023 0x403d806b096a 0x4405d800902f2) (w 0x740768005004a 0x22c401400d8002 0x2c32d81c702aa 0xbc43fe4011800e)))) (q (q (q (w 0x201442b8dd31d76 0x1b40088e1b0fe2 0x12f455385650b56 0x845c24011800e) (w 0x6a4568885d06ae 0x441c086731c82 0x1b42b28aa7010a 0x1ec2d584bd02be)) (q (w 0x3b400080070016 0x14006801d0002 0x19ac0ef40058002 0x150405b80eb0fb6) (w 0x1240c8811700a2 0x212c3f485e70062 0x207c204884f1012 0x2ec2b286d5109a))) (q (q (w 0x1ac30c8111096e 0x3c004801d004a 0x4003800b000a 0x1400780190242) (w 0x7e4029400d8002 0xc4024819100a2 0x212c3f480bb0bce 0x159436a884f1012)) (q (w 0x1ac30c8111096e 0x3c004801d004a 0x2c00680b9000a 0x2dfa002c001000e) (w 0x40ac803102be 0x6c62f8e02801b 0x15d4076807b02b2 0x3e003800100d6))))))))) (q (q (q (q (w 0x3f4056866f0051 0x11c05c811304c2 0x4076800503ea 0x2c5401584268023) (w 0x2ec1ff80110096 0x16542d188510e52 0x12940768b8f0b4a 0x86c01881910bba)) (q (w 0x29744278809001e 0x1ac2ba8501108a 0x1401281110006 0x3f2008c0070002) (w 0x105c06a810b008e 0x38400880890c4a 0x2e3c2ee8595010e 0x3c10d80310322))) (q (q (w 0x213c3af8a5d1012 0x15d4280884b108a 0x9403580050006 0x3e00380010222) (w 0x401280030011 0x21c58a80f68023 0x4d45b3801f0b2a 0x3c01283ff0062)) (q (w 0x4e0008005008e 0x3200ac0250091 0x15ac36a884f1012 0x1c000802500d6) (w 0x36008800f0026 0x1ac6018ac9093d 0x224009c001000e 0x940078011001a)))) (q (q (w 0x4cc002400d8002 0x37f407680130112 0xc004800d0172 0x1c000800f004a) (w 0x1340cc83488023 0x1ec0ac8123008a 0x1fcc3de80150022 0x37f4425884501da)) (q (w 0x240a086d50026 0x15ac00286010006 0x2e4012806b001e 0x1c000800b001a) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h48 h50 h52 h58 h59 h61 h64 h76 h114 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457315 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,(R u1 Z6 1),(R u1 Z6 1)⟩,Z979,Z1783,Z2594⟩,⟨⟨(R u71 Z302 71),Z3915,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1139 71),(R u7 Z1968 7),(R u120 Z2837 120)⟩,⟨⟨(R Z525 u76 76),Z3997,(R Z525 u76 76),(R Z525 u76 76)⟩,(R u32 Z1386 32),Z2205,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u71 Z730 71),Z4087,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1543 32),Z2354,Z3524⟩⟩,⟨⟨⟨Z35,Z3823,Z35,Z35⟩,Z1019,Z1843,(R u52 (R u50 Z2661 50) 52)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3937,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u120 Z1193 120),(R u71 Z2004 71),(R u120 Z2900 120)⟩,⟨⟨Z609,(R Z4020 u76 76),Z609,Z609⟩,Z1428,(R u48 Z2234 48),Z3331⟩,⟨⟨(R u1 Z808 1),Z4121,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1579,(R u48 Z2388 48),Z3579⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3866,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1056 u69 69),Z1884,Z2742⟩,⟨⟨Z421,Z3957,Z421,Z421⟩,Z1277,(R u57 Z2080 57),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R u6 Z647 6),Z4042,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1482 32),Z2285,Z3384⟩,⟨⟨Z872,Z4157,Z872,Z872⟩,(R u1 Z1644 1),Z2425,Z3632⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3896,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1097 70),(R u6 Z1924 6),(R u120 Z2783 120)⟩,⟨⟨Z474,(R Z3979 u76 76),Z474,Z474⟩,Z1354,Z2156,(R u122 Z3196 122)⟩,⟨⟨(R u7 Z688 7),Z4063,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1512,(R u48 Z2330 48),Z3437⟩,⟨Z929,Z1730,(R u57 (R u50 Z2493 50) 57),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3762,(R u1 Z17 1),(R u1 Z17 1)⟩,Z994,Z1794,Z2639⟩,⟨⟨(R u71 Z310 71),Z3919,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1148 71),(R u7 Z1976 7),(R u120 Z2841 120)⟩,⟨⟨Z551,Z4005,Z551,Z551⟩,Z1390,(R (R Z2220 u105 105) u123 123),(R u120 Z3295 120)⟩,⟨⟨(R u48 Z746 48),Z4103,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1547,Z2363,Z3548⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3835,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1031,(R Z1849 u116 116),Z2700⟩,⟨⟨(R u1 Z373 1),(R Z3943 u76 76),(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1220 57),(R u48 Z2016 48),(R u120 Z2909 120)⟩,⟨⟨Z616,(R Z4026 u76 76),Z616,Z616⟩,(R Z1451 u61 61),Z2239,Z3339⟩,⟨⟨(R u65 Z821 65),Z4127,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1584 u96 96),Z2393,Z3596⟩⟩,⟨⟨⟨Z164,Z3875,Z164,Z164⟩,(R u6 Z1065 6),Z1892,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z433,Z3961,Z433,Z433⟩,(R Z1294 u58 58),Z2117,(R u122 Z3090 122)⟩,⟨⟨(R u6 Z653 6),Z4047,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1487,(R Z2299 u61 61),Z3390⟩,⟨⟨(R Z897 u114 114),Z4165,(R Z897 u114 114),(R Z897 u114 114)⟩,(R u1 Z1659 1),(R Z2433 u112 112),Z3645⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3901,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1103 70),(R u70 Z1940 70),Z2818⟩,⟨⟨Z490,Z3983,Z490,Z490⟩,(R (R Z1372 u89 89) u123 123),(R u122 Z2163 122),(R u122 Z3202 122)⟩,⟨⟨(R u7 Z697 7),Z4068,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1529 u96 96),Z2334,Z3445⟩,⟨Z937,Z1751,(R u57 Z2502 57),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3786,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1001 u116 116),Z1800,(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3927,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1155 71),(R u71 Z1988 71),Z2846⟩,⟨⟨Z587,Z4011,Z587,Z587⟩,(R u32 Z1394 32),(R u48 Z2224 48),Z3318⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4110,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1553,(R Z2379 u112 112),Z3566⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3841,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1039,Z1860,Z2707⟩,⟨⟨(R u1 Z382 1),Z3947,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 Z1229 57),(R u120 Z2049 120),(R u57 Z2927 57)⟩,⟨⟨Z625,(R Z4031 u76 76),Z625,Z625⟩,Z1456,Z2243,Z3359⟩,⟨⟨Z845,Z4134,Z845,Z845⟩,(R u32 Z1593 32),Z2398,Z3613⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3879,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1073 6),Z1905,(R u50 Z2759 50)⟩,⟨⟨Z442,Z3969,Z442,Z442⟩,Z1322,Z2135,Z3158⟩,⟨⟨(R u70 Z668 70),Z4052,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1492 32),Z2306,Z3417⟩,⟨Z911,(R (R Z1687 u105 105) u113 113),(R u48 Z2444 48),Z3665⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3905,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1116 7),(R u70 Z1947 70),Z2823⟩,⟨⟨Z500,Z3987,Z500,Z500⟩,(R u32 Z1376 32),Z2183,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z704 7),Z4075,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1534,Z2339,Z3477⟩,⟨Z947,Z1768,(R u52 (R u50 Z2542 50) 52),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3801,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1005,Z1826,(R u52 (R u50 Z2650 50) 52)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3933,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u32 Z1165 32),(R u71 Z1999 71),(R u120 Z2887 120)⟩,⟨⟨(R Z601 u5 5),(R Z4015 u76 76),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1410,(R u48 Z2228 48),Z3323⟩,⟨⟨(R u1 Z795 1),Z4114,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1573,(R u48 Z2384 48),Z3572⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3860,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1048,(R Z1875 u5 5),(R Z2725 u61 61)⟩,⟨⟨(R u65 Z396 65),Z3951,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1235 57),(R u57 Z2072 57),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R u6 Z635 6),Z4036,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1478 u125 125),(R (R Z2272 u76 76) u112 112),Z3376⟩,⟨⟨(R u50 Z854 50),Z4139,(R u50 Z854 50),(R u50 Z854 50)⟩,(R (R u32 Z1611 32) u64 64),Z2420,Z3617⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3883,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1086 70),(R u6 Z1918 6),(R u50 Z2770 50)⟩,⟨⟨Z454,Z3975,Z454,Z454⟩,(R Z1346 u59 59),(R Z2142 u58 58),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z677 70),Z4058,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1497 32),(R (R Z2325 u105 105) u125 125),Z3427⟩,⟨Z924,(R u50 Z1707 50),(R (R u48 Z2459 48) u64 64),Z3683⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3909,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1126 7),Z1958,(R u120 Z2833 120)⟩,⟨⟨Z519,Z3993,Z519,Z519⟩,(R u32 Z1381 32),(R Z2194 u59 59),Z3247⟩,⟨⟨(R u71 Z723 71),Z4080,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1538 32),(R u48 Z2343 48),Z3512⟩,⟨Z957,Z1775,(R u52 (R u50 Z2553 50) 52),Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3758,(R u1 Z10 1),(R u1 Z10 1)⟩,Z982,Z1784,(R u52 Z2600 52)⟩,⟨⟨(R u71 Z303 71),Z3916,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1142 71),(R u7 Z1971 7),(R u120 Z2838 120)⟩,⟨⟨Z528,Z3998,Z528,Z528⟩,(R u32 Z1387 32),Z2214,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 Z732 71),Z4088,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1544 32),Z2360,Z3545⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3824,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1022,(R Z1846 u116 116),(R u52 (R u50 Z2662 50) 52)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3938,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u120 Z1196 120),Z2005,(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z610,(R Z4021 u76 76),Z610,Z610⟩,Z1429,(R u48 Z2235 48),Z3333⟩,⟨⟨(R u1 Z809 1),Z4122,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1581 u96 96),(R u48 Z2389 48),Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3868,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1057,Z1886,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z424,Z3958,Z424,Z424⟩,(R Z1291 u58 58),(R u57 Z2081 57),(R u122 (R Z2998 u114 114) 122)⟩,⟨⟨(R u6 Z648 6),Z4043,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1483 32),Z2289,Z3385⟩,⟨⟨Z873,Z4159,Z873,Z873⟩,(R u1 Z1647 1),Z2427,Z3635⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3897,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1099 70),(R u6 Z1925 6),(R Z2804 u114 114)⟩,⟨⟨Z478,(R Z3980 u76 76),Z478,Z478⟩,Z1365,(R u122 Z2159 122),(R u122 Z3197 122)⟩,⟨⟨(R u7 Z691 7),Z4065,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1513,(R u48 Z2331 48),Z3439⟩,⟨Z931,(R Z1742 u114 114),(R u57 (R u50 Z2496 50) 57),Z3701⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3763,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z998,Z1795,(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨(R u71 Z311 71),Z3920,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1150 71),(R u7 Z1977 7),Z2843⟩,⟨⟨Z552,Z4006,Z552,Z552⟩,Z1391,(R Z2221 u123 123),(R u120 Z3301 120)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4104,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1549,Z2365,Z3550⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3837,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1034,(R Z1850 u116 116),Z2703⟩,⟨⟨(R u1 Z376 1),(R Z3944 u76 76),(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1223 57),(R u48 Z2022 48),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z618,(R Z4027 u76 76),Z618,Z618⟩,(R Z1452 u61 61),(R u48 Z2240 48),Z3341⟩,⟨⟨(R u65 Z824 65),Z4129,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1585 u96 96),Z2394,Z3598⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3876,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u6 Z1067 6),Z1895,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z434,Z3962,Z434,Z434⟩,(R Z1295 u58 58),Z2121,(R u122 Z3091 122)⟩,⟨⟨Z656,Z4048,Z656,Z656⟩,Z1488,(R Z2300 u61 61),Z3412⟩,⟨⟨Z898,Z4166,Z898,Z898⟩,Z1661,(R u48 Z2436 48),Z3651⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3902,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1105,(R u70 Z1941 70),Z2819⟩,⟨⟨Z493,Z3984,Z493,Z493⟩,(R Z1373 u123 123),(R Z2165 u105 105),Z3211⟩,⟨⟨(R u7 Z700 7),Z4071,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1530 u96 96),Z2335,Z3446⟩,⟨Z939,Z1754,(R u57 Z2503 57),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3787,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1002 u116 116),(R u52 Z1805 52),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z315,Z3928,Z315,Z315⟩,(R u71 Z1156 71),(R u71 Z1991 71),Z2847⟩,⟨⟨Z590,Z4012,Z590,Z590⟩,Z1395,Z2225,Z3319⟩,⟨⟨(R (R (R Z790 u76 76) u96 96) u112 112),Z4111,(R (R (R Z790 u76 76) u96 96) u112 112),(R (R (R Z790 u76 76) u96 96) u112 112)⟩,Z1560,(R Z2381 u112 112),Z3568⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,Z1041,Z1866,Z2713⟩,⟨⟨(R u1 Z383 1),Z3948,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 Z1231 57),(R Z2059 u112 112),(R u57 Z2928 57)⟩,⟨⟨(R Z627 u69 69),Z4032,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1468,Z2251,Z3372⟩,⟨⟨Z847,Z4135,Z847,Z847⟩,(R u32 Z1599 32),Z2399,Z3614⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3880,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1074 6),(R u6 Z1909 6),(R u50 Z2760 50)⟩,⟨⟨Z443,Z3970,Z443,Z443⟩,Z1333,(R Z2138 u58 58),Z3178⟩,⟨⟨(R u70 Z670 70),Z4053,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1493 32),Z2311,Z3418⟩,⟨Z913,Z1693,(R u48 Z2448 48),Z3666⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3906,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1118 7),(R u70 Z1949 70),Z2824⟩,⟨⟨Z512,Z3988,Z512,Z512⟩,Z1378,Z2185,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z706 7),Z4076,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1535 32),(R u48 Z2340 48),Z3501⟩,⟨Z950,Z1769,(R u52 (R u50 Z2545 50) 52),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3803,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1006,Z1830,(R u52 (R u50 Z2651 50) 52)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3934,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u32 Z1168 32),(R u71 Z2000 71),(R u120 Z2894 120)⟩,⟨⟨(R Z602 u5 5),(R Z4016 u76 76),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1416,(R u48 Z2229 48),Z3325⟩,⟨⟨(R u1 Z798 1),Z4117,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1575,(R u48 Z2385 48),Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3861,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1051 u69 69),Z1880,(R Z2726 u61 61)⟩,⟨⟨(R u65 Z399 65),Z3952,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1269,(R u57 Z2074 57),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u6 Z638 6),Z4037,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2275 u76 76) u112 112),Z3378⟩,⟨⟨Z856,Z4153,Z856,Z856⟩,(R (R u32 Z1612 32) u64 64),Z2421,Z3619⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3884,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1089 70),(R u6 Z1920 6),(R u50 Z2771 50)⟩,⟨⟨(R Z468 u76 76),Z3976,(R Z468 u76 76),(R Z468 u76 76)⟩,(R Z1347 u59 59),(R Z2143 u58 58),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u70 Z679 70),Z4060,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1499,(R (R Z2327 u105 105) u125 125),Z3432⟩,⟨Z925,(R u50 Z1710 50),(R (R u48 Z2460 48) u64 64),Z3689⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3910,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1127 7),(R u7 Z1962 7),(R u120 Z2834 120)⟩,⟨⟨(R Z521 u76 76),Z3994,(R Z521 u76 76),(R Z521 u76 76)⟩,(R u32 Z1382 32),(R Z2195 u59 59),Z3257⟩,⟨⟨(R u71 Z726 71),Z4081,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1539 32),(R u48 Z2345 48),Z3517⟩,⟨(R u52 Z964 52),Z1777,(R u52 (R u50 Z2554 50) 52),Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3759,(R u1 Z11 1),(R u1 Z11 1)⟩,Z983,Z1786,Z2610⟩,⟨⟨(R u71 Z308 71),Z3917,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1144 71),(R u7 Z1973 7),(R u120 Z2839 120)⟩,⟨⟨Z540,Z4003,Z540,Z540⟩,(R u32 Z1388 32),(R (R Z2217 u105 105) u123 123),Z3291⟩,⟨⟨Z735,Z4089,Z735,Z735⟩,Z1545,Z2361,Z3546⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3830,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1025 u5 5),Z1847,(R u52 (R u50 Z2663 50) 52)⟩,⟨⟨Z368,Z3940,Z368,Z368⟩,(R u120 Z1202 120),Z2011,(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z612,(R Z4022 u76 76),Z612,Z612⟩,Z1434,(R u48 Z2236 48),Z3335⟩,⟨⟨(R u1 Z811 1),Z4123,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1582 u96 96),(R u48 Z2390 48),Z3591⟩⟩,⟨⟨⟨Z161,Z3873,Z161,Z161⟩,(R u6 Z1060 6),Z1889,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z425,Z3959,Z425,Z425⟩,(R Z1292 u58 58),(R u57 Z2083 57),Z3052⟩,⟨⟨(R u6 Z650 6),Z4045,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1485 32),Z2294,Z3386⟩,⟨⟨Z882,Z4160,Z882,Z882⟩,(R u1 Z1650 1),(R Z2430 u112 112),Z3642⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3898,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1100 70),(R u70 Z1935 70),Z2806⟩,⟨⟨Z481,Z3981,Z481,Z481⟩,(R (R Z1370 u89 89) u123 123),(R u122 Z2160 122),Z3198⟩,⟨⟨(R u7 Z694 7),Z4066,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1516,(R u48 Z2332 48),Z3441⟩,⟨Z933,(R Z1744 u114 114),(R u57 (R u50 Z2497 50) 57),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z999 u116 116),Z1798,(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨(R u71 Z312 71),Z3921,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1152 71),(R u7 Z1978 7),Z2844⟩,⟨⟨Z553,Z4009,Z553,Z553⟩,(R u32 Z1392 32),(R (R Z2222 u105 105) u123 123),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u32 Z751 32),Z4107,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1550,(R Z2376 u112 112),Z3563⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3839,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1035,(R Z1851 u116 116),Z2704⟩,⟨⟨(R u1 Z377 1),Z3945,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1225 57),(R Z2034 u56 56),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z619,(R Z4029 u76 76),Z619,Z619⟩,(R Z1453 u61 61),(R u48 Z2241 48),Z3351⟩,⟨⟨(R u65 Z830 65),Z4130,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1588 32),Z2395,Z3602⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3877,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u6 Z1069 6),(R Z1900 u69 69),Z2753⟩,⟨⟨Z437,Z3967,Z437,Z437⟩,(R u122 Z1308 122),Z2124,(R u122 Z3094 122)⟩,⟨⟨(R u70 Z664 70),Z4049,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1490,(R Z2301 u61 61),Z3413⟩,⟨⟨Z907,Z4167,Z907,Z907⟩,(R u65 Z1673 65),(R u48 Z2439 48),Z3661⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3903 u76 76),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1110,(R u70 Z1944 70),Z2820⟩,⟨⟨Z495,Z3985,Z495,Z495⟩,(R (R Z1374 u89 89) u123 123),Z2170,Z3231⟩,⟨⟨(R u7 Z701 7),Z4072,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1531 u96 96),Z2336,Z3452⟩,⟨Z942,Z1760,(R u57 Z2505 57),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3793,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1003 u116 116),Z1806,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3929,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1158,(R u71 Z1993 71),Z2849⟩,⟨⟨Z596,Z4013,Z596,Z596⟩,Z1403,Z2226,Z3320⟩,⟨⟨(R (R (R Z791 u76 76) u96 96) u112 112),Z4112,(R (R (R Z791 u76 76) u96 96) u112 112),(R (R (R Z791 u76 76) u96 96) u112 112)⟩,Z1571,Z2382,Z3569⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3858,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1043,Z1869,(R Z2721 u61 61)⟩,⟨⟨(R u1 Z385 1),Z3949,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 Z1232 57),(R u57 Z2067 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z628 u69 69),Z4033,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1476 u89 89) u125 125),Z2252,Z3373⟩,⟨⟨Z850,Z4137,Z850,Z850⟩,(R (R u32 Z1609 32) u64 64),Z2401,Z3615⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3881,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1076 6),(R u6 Z1912 6),Z2761⟩,⟨⟨Z446,Z3973,Z446,Z446⟩,(R Z1344 u59 59),(R Z2140 u58 58),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z674 70),Z4054,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1494 32),Z2317,Z3420⟩,⟨Z916,Z1698,(R (R u48 Z2456 48) u64 64),Z3670⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3907,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1120 7),(R u70 Z1951 70),(R Z2828 u56 56)⟩,⟨⟨Z513,Z3991,Z513,Z513⟩,Z1379,(R Z2191 u59 59),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 Z717 71),Z4078,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1536 32),(R u48 Z2341 48),Z3505⟩,⟨Z951,Z1773,(R u50 Z2547 50),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3805,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1008,Z1832,(R u52 Z2655 52)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3935,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u32 Z1174 32),(R u71 Z2002 71),(R u120 Z2895 120)⟩,⟨⟨(R Z606 u5 5),(R Z4017 u76 76),(R Z606 u5 5),(R Z606 u5 5)⟩,(R (R Z1424 u76 76) u96 96),(R u48 Z2230 48),Z3327⟩,⟨⟨(R u1 Z804 1),Z4118,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1576,(R u48 Z2386 48),Z3575⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3863,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1053 u69 69),Z1881,Z2729⟩,⟨⟨(R u65 Z405 65),Z3955,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1274,(R u57 Z2076 57),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u6 Z642 6),Z4038,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1480 u89 89) u125 125),Z2276,Z3380⟩,⟨⟨(R u50 Z860 50),Z4155,(R u50 Z860 50),(R u50 Z860 50)⟩,(R (R u32 Z1613 32) u64 64),Z2422,Z3620⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3885,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1091 70),(R u6 Z1921 6),(R u120 Z2781 120)⟩,⟨⟨Z472,Z3977,Z472,Z472⟩,(R Z1348 u59 59),Z2154,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z682,Z4061,Z682,Z682⟩,Z1500,(R (R Z2328 u105 105) u125 125),Z3433⟩,⟨Z926,Z1715,(R (R u48 Z2461 48) u64 64),Z3690⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3911,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1129 7),(R u7 Z1965 7),(R u120 Z2835 120)⟩,⟨⟨(R Z522 u76 76),Z3995,(R Z522 u76 76),(R Z522 u76 76)⟩,Z1384,(R Z2196 u59 59),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u71 Z727 71),Z4084,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1540 32),Z2346,Z3519⟩,⟨Z972,Z1778,(R u50 Z2560 50),Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3760,(R u1 Z15 1),(R u1 Z15 1)⟩,Z989,Z1789,(R Z2620 u59 59)⟩,⟨⟨(R u71 Z309 71),Z3918,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1146 71),(R u7 Z1974 7),(R u120 Z2840 120)⟩,⟨⟨Z550,Z4004,Z550,Z550⟩,Z1389,(R (R Z2219 u105 105) u123 123),(R u120 Z3292 120)⟩,⟨⟨(R u32 Z745 32),Z4102,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1546,Z2362,Z3547⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3833,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1027 u5 5),(R Z1848 u116 116),(R (R u52 Z2672 52) u56 56)⟩,⟨⟨(R u1 Z370 1),Z3941,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1210 u96 96),(R u48 Z2013 48),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z613,(R Z4023 u76 76),Z613,Z613⟩,(R Z1450 u61 61),Z2238,Z3337⟩,⟨⟨Z814,Z4126,Z814,Z814⟩,(R Z1583 u96 96),(R u48 Z2392 48),Z3593⟩⟩,⟨⟨⟨Z163,Z3874,Z163,Z163⟩,(R u6 Z1063 6),Z1890,(R Z2750 u125 125)⟩,⟨⟨Z431,Z3960,Z431,Z431⟩,(R Z1293 u58 58),Z2086,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z651 6),Z4046,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1486,(R Z2297 u61 61),Z3388⟩,⟨⟨(R Z896 u114 114),Z4161,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u1 Z1653 1),(R Z2432 u112 112),Z3644⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3900,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1102 70),(R u70 Z1938 70),Z2817⟩,⟨⟨Z484,Z3982,Z484,Z484⟩,(R (R Z1371 u89 89) u123 123),(R u122 Z2162 122),(R u122 Z3201 122)⟩,⟨⟨(R u7 Z695 7),Z4067,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1517,(R u48 Z2333 48),Z3443⟩,⟨Z935,Z1746,(R u57 Z2499 57),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3778,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1000 u116 116),Z1799,(R (R Z2643 u113 113) u116 116)⟩,⟨⟨(R u71 Z313 71),Z3922,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1153 71),Z1979,Z2845⟩,⟨⟨Z580,Z4010,Z580,Z580⟩,(R u32 Z1393 32),Z2223,Z3317⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4108,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1552,(R Z2378 u112 112),Z3564⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3840,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1037,Z1852,Z2706⟩,⟨⟨(R u1 Z379 1),Z3946,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1226 57),(R u120 Z2043 120),(R u57 Z2926 57)⟩,⟨⟨Z622,(R Z4030 u76 76),Z622,Z622⟩,(R Z1454 u61 61),(R u48 Z2242 48),Z3352⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4131,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u32 Z1590 32),Z2396,Z3611⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3878,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1071 6),(R Z1901 u69 69),(R u50 Z2758 50)⟩,⟨⟨Z440,Z3968,Z440,Z440⟩,(R Z1316 u89 89),Z2126,(R (R Z3103 u116 116) u123 123)⟩,⟨⟨(R u70 Z667 70),Z4051,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1491,Z2304,Z3415⟩,⟨Z909,(R u65 Z1679 65),(R u48 Z2442 48),Z3663⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3904 u76 76),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1113 7),(R u70 Z1946 70),Z2821⟩,⟨⟨Z496,Z3986,Z496,Z496⟩,Z1375,Z2171,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z703 7),Z4074,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1533 u96 96),Z2337,Z3458⟩,⟨Z945,Z1763,(R u57 Z2506 57),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3800,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1004,(R u52 Z1818 52),(R u52 (R u50 Z2649 50) 52)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3930,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1163,(R u71 Z1997 71),Z2850⟩,⟨⟨Z599,Z4014,Z599,Z599⟩,Z1405,Z2227,Z3321⟩,⟨⟨Z792,Z4113,Z792,Z792⟩,Z1572,(R u48 Z2383 48),Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3859,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1045,(R Z1874 u5 5),(R Z2722 u61 61)⟩,⟨⟨(R u1 Z386 1),Z3950,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 Z1234 57),(R u57 Z2070 57),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z633,Z4034,Z633,Z633⟩,(R (R Z1477 u89 89) u125 125),Z2257,Z3375⟩,⟨⟨(R u50 Z852 50),Z4138,(R u50 Z852 50),(R u50 Z852 50)⟩,(R (R u32 Z1610 32) u64 64),Z2419,Z3616⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3882,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1077 6),(R u6 Z1915 6),Z2762⟩,⟨⟨Z453,Z3974,Z453,Z453⟩,(R Z1345 u59 59),(R Z2141 u58 58),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z676 70),Z4057,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1496 32),(R (R Z2323 u105 105) u125 125),Z3425⟩,⟨Z919,(R u50 Z1701 50),(R (R u48 Z2458 48) u64 64),Z3682⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3908,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1124 7),Z1952,(R Z2829 u56 56)⟩,⟨⟨Z516,Z3992,Z516,Z516⟩,(R u32 Z1380 32),(R Z2193 u59 59),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u71 Z720 71),Z4079,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1537 32),(R u48 Z2342 48),Z3508⟩,⟨Z952,Z1774,(R u50 Z2548 50),Z3733⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3806,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1013,Z1834,(R u52 Z2656 52)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3936,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1186 u56 56),(R u71 Z2003 71),(R u120 Z2899 120)⟩,⟨⟨Z607,(R Z4018 u76 76),Z607,Z607⟩,(R (R Z1427 u76 76) u96 96),Z2233,Z3328⟩,⟨⟨(R u1 Z806 1),Z4120,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1578,(R u48 Z2387 48),Z3578⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3864,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1055 u69 69),Z1883,Z2736⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3956,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1275,(R u57 Z2078 57),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u6 Z644 6),Z4039,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1481,Z2283,Z3382⟩,⟨⟨(R u50 Z863 50),Z4156,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1640,Z2424,Z3623⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3886,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1093 70),(R u6 Z1923 6),(R u120 Z2782 120)⟩,⟨⟨(R Z473 u76 76),Z3978,(R Z473 u76 76),(R Z473 u76 76)⟩,Z1353,(R u122 Z2155 122),(R u122 Z3195 122)⟩,⟨⟨Z686,Z4062,Z686,Z686⟩,Z1506,Z2329,Z3434⟩,⟨Z928,Z1721,(R u57 (R u50 Z2490 50) 57),Z3691⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3912,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1130 7),(R u7 Z1967 7),(R u120 Z2836 120)⟩,⟨⟨(R Z524 u76 76),Z3996,(R Z524 u76 76),(R Z524 u76 76)⟩,Z1385,Z2203,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u71 Z729 71),Z4085,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1541 32),Z2348,Z3522⟩,⟨Z978,Z1780,(R (R u50 Z2566 50) u58 58),Z3742⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
