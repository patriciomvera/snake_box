import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 855787295844221098) (lf 1013431976714764448) (lf 98967321215016)) (node (lf 12013707411) (lf 5704884293) (lf 140203773452495) (lf 138553498501216)) (node (lf 15235113123) (lf 14698586323) (lf 3514795) (lf 15235113123)) (node (lf 11879702697) (lf 999920078253801626) (lf 16912449541) (lf 11879702697))) (node (node (lf 1220741) (lf 139100906021021) (lf 127008761233574) (lf 126455917625396)) (node (lf 819742003734659206) (lf 7896134315035445444742) (lf 1728691) (lf 819742003734659206)) (node (lf 100617059377319) (lf 9003002017000365523092) (lf 3522871) (lf 100617059377319)) (node (lf 1387139475112755220) (lf 121510733455517) (lf 15436144742) (lf 1387139475112755220))) (node (node (lf 1417361) (lf 17114325167) (lf 131407411962027) (lf 128655343566906)) (node (lf 981871590655615122) (lf 129207314800843) (lf 1024107) (lf 981871590655615122)) (node (lf 129204361732267) (lf 66526426882133) (lf 3375481) (lf 129204361732267)) (node (lf 855785096552530070) (lf 69825364451415) (lf 13422362641) (lf 855785096552530070))) (node (node (lf 1433735) (lf 12416589985) (lf 1957999) (lf 138552693194836)) (node (lf 12819095707) (lf 14027448519) (lf 139104060407996) (lf 12819095707)) (node (lf 15906218149) (lf 136904298930391) (lf 12214902838) (lf 15906218149)) (node (lf 12416639145) (lf 140202699579599) (lf 16912449553) (lf 12416639145)))) (node (node (node (lf 1204359) (lf 855786745484361882) (lf 15772475619) (lf 117659019165736)) (node (lf 7748434236364146507923) (lf 954875284410613892) (lf 16040960177) (lf 139653412798566)) (node (lf 3557105701) (lf 14430134467) (lf 3178765) (lf 3557105701)) (node (lf 1450153) (lf 53332555817045) (lf 1187975) (lf 1450153))) (node (node (lf 1122439) (lf 16980091037) (lf 843849) (lf 139650057355316)) (node (lf 84628054252200188107210772) (lf 7969930299079227113608) (lf 16712114357) (lf 84628054252200188107210772)) (node (lf 127005338427555) (lf 1540282755513507862) (lf 3391829) (lf 127005338427555)) (node (lf 9002857885867424759972) (lf 139103322218701) (lf 16912539772) (lf 9002857885867424759972))) (node (node (lf 1417373) (lf 140200551866551) (lf 1071986469458493610) (lf 116561655005256)) (node (lf 12684861595) (lf 14027432139) (lf 1040475) (lf 12684861595)) (node (lf 102816082649251) (lf 66526426882121) (lf 3187075) (lf 102816082649251)) (node (lf 1515577) (lf 140202833862875) (lf 14362001425) (lf 1515577))) (node (node (lf 1695919) (lf 104465954111648) (lf 16040943823) (lf 126458199326806)) (node (lf 14966841503) (lf 14966972619) (lf 1720444884026638398) (lf 14966841503)) (node (lf 11879702699) (lf 136903762026697) (lf 14227767301) (lf 11879702699)) (node (lf 16711622837) (lf 9371954918371161194654) (lf 11274616856) (lf 16711622837)))) (node (node (node (lf 1597587) (lf 12685107381) (lf 15772442787) (lf 128654135607336)) (node (lf 810733704834072708) (lf 127007083520195) (lf 130857723101360) (lf 138555109113976)) (node (lf 810740302977712260) (lf 1744981) (lf 3326223) (lf 810740302977712260)) (node (lf 12282388643) (lf 68725987057749) (lf 12214919222) (lf 12282388643))) (node (node (lf 79791760605864921497911300) (lf 69823216705591) (lf 991305) (lf 136351656640566)) (node (lf 120407194837147) (lf 972891882211803272) (lf 2039929) (lf 120407194837147)) (node (lf 8486322024707362447494) (lf 122609976533143) (lf 3408215) (lf 8486322024707362447494)) (node (lf 9002857885867424645268) (lf 8265136760400524181660) (lf 11274616849) (lf 9002857885867424645268))) (node (node (lf 253969) (lf 140200551833759) (lf 16980484331) (lf 138551887888456)) (node (lf 14832345237) (lf 14027432133) (lf 745531) (lf 14832345237)) (node (lf 837765199746654370) (lf 48933972287513) (lf 3383707) (lf 837765199746654370)) (node (lf 66524279136281) (lf 123710025162911) (lf 15033171985) (lf 66524279136281))) (node (node (lf 270353) (lf 15235326147) (lf 16040911023) (lf 123159932829786)) (node (lf 15100813469) (lf 16040845519) (lf 17114579134) (lf 15100813469)) (node (lf 11745452199) (lf 1117012018962530504) (lf 14630821978) (lf 11745452199)) (node (lf 105016045559987) (lf 12986944728738332016672) (lf 14227767320) (lf 105016045559987)))) (node (node (node (lf 172037) (lf 103916399665325) (lf 131407143526567) (lf 100067638165556)) (node (lf 47830433718291) (lf 118211393151171) (lf 2007251) (lf 47830433718291)) (node (lf 56628540153895) (lf 134705007206597) (lf 3506485) (lf 56628540153895)) (node (lf 6863008549520194945170) (lf 139103322218715) (lf 14362402902) (lf 6863008549520194945170))) (node (node (lf 368657) (lf 17114325179) (lf 131407546245323) (lf 117660227125306)) (node (lf 120407194820755) (lf 129206375243971) (lf 136905573990584) (lf 120407194820755)) (node (lf 828755251310133384) (lf 999917878962077846) (lf 3490145) (lf 828755251310133384)) (node (lf 105015777091763) (lf 1826911) (lf 12214255633) (lf 105015777091763))) (node (node (lf 1302673) (lf 12819308721) (lf 139104127639725) (lf 123159530176596)) (node (lf 10805829783) (lf 15906480325) (lf 139104127525053) (lf 10805829783)) (node (lf 12684992683) (lf 66526426767385) (lf 1089560) (lf 12684992683)) (node (lf 66524279021593) (lf 140202699612375) (lf 15704342545) (lf 66524279021593))) (node (node (lf 1450129) (lf 8338874188302428700867) (lf 131407411994831) (lf 138553095848026)) (node (lf 11476983971) (lf 15101206733) (lf 3195139) (lf 11476983971)) (node (lf 16040452263) (lf 122610379350171) (lf 15704342533) (lf 16040452263)) (node (lf 103916399583387) (lf 123709890896033) (lf 15704342552) (lf 103916399583387))))) (node (node (node (node (lf 1204357) (lf 855787295844221082) (lf 1013431976714698912) (lf 102265856147496)) (node (lf 10403111059) (lf 117111747289283) (lf 140203773452463) (lf 139653010145376)) (node (lf 8338730055520019054755) (lf 14295916739) (lf 3547567) (lf 8338730055520019054755)) (node (lf 1450159) (lf 990912328639266970) (lf 16912523388) (lf 1450159))) (node (node (lf 1351813) (lf 12685058205) (lf 130857387475110) (lf 128654940913716)) (node (lf 963857191810515078) (lf 8486430125394151096454) (lf 134155586912434) (lf 963857191810515078)) (node (lf 127005338443943) (lf 9003002018649834291348) (lf 3277117) (lf 127005338443943)) (node (lf 11363464596172608667668) (lf 139103053766861) (lf 15704342535) (lf 11363464596172608667668))) (node (node (lf 1679505) (lf 17114325151) (lf 131407411765419) (lf 136351925076026)) (node (lf 6241394717) (lf 129207314768067) (lf 1024091) (lf 6241394717)) (node (lf 102815948431523) (lf 48934106603545) (lf 3408249) (lf 102815948431523)) (node (lf 828762948696850582) (lf 105785658228184424664121374) (lf 13422960712) (lf 828762948696850582))) (node (node (lf 1695879) (lf 104466222612656) (lf 69826438324327) (lf 139652204838996)) (node (lf 14966579355) (lf 14966989007) (lf 1139544861982818492) (lf 14966579355)) (node (lf 15906349229) (lf 136903762043081) (lf 12482723845) (lf 15906349229)) (node (lf 16711622839) (lf 140202699579551) (lf 16912621692) (lf 16711622839)))) (node (node (node (lf 1335431) (lf 1548349) (lf 15504007363) (lf 119858042454056)) (node (lf 1220629) (lf 1630279) (lf 16040730801) (lf 136355146301546)) (node (lf 3557138469) (lf 14430134419) (lf 3195149) (lf 3557138469)) (node (lf 12282405043) (lf 68725987057755) (lf 1105944) (lf 12282405043))) (node (node (lf 1237127) (lf 139100905971885) (lf 843817) (lf 102266795671606)) (node (lf 84628054252200188107210760) (lf 936859236700815496) (lf 16980549845) (lf 84628054252200188107210760)) (node (lf 127005875298467) (lf 1540279456911376406) (lf 3490133) (lf 127005875298467)) (node (lf 9002857885867424759956) (lf 139103322218653) (lf 17046757502) (lf 9002857885867424759956))) (node (node (lf 1679517) (lf 140200551866543) (lf 1062978719843958954) (lf 119860189937736)) (node (lf 14832345243) (lf 13758980293) (lf 1040443) (lf 14832345243)) (node (lf 129204361715875) (lf 66526426882073) (lf 3219847) (lf 129204361715875)) (node (lf 31339772813337) (lf 123710025195679) (lf 14362484822) (lf 31339772813337))) (node (node (lf 927837191354318982) (lf 103366442483872) (lf 16040943791) (lf 136353804124246)) (node (lf 8191210140627843104918) (lf 16040714443) (lf 140203773386943) (lf 8191210140627843104918)) (node (lf 11879702695) (lf 136904298930377) (lf 14228168788) (lf 11879702695)) (node (lf 136901614280873) (lf 9371954918371161129118) (lf 12080021528) (lf 136901614280873)))) (node (node (node (lf 1597603) (lf 12685107373) (lf 565285) (lf 136350717116456)) (node (lf 954848892909928580) (lf 118211393167559) (lf 15973613744) (lf 139654620758136)) (node (lf 810742502000967812) (lf 1531274456747122756) (lf 3490073) (lf 810742502000967812)) (node (lf 12282388627) (lf 53332555767837) (lf 12483354682) (lf 12282388627))) (node (node (lf 756683911430455428) (lf 12819325111) (lf 991273) (lf 138550679928886)) (node (lf 102814874558611) (lf 120410416455883) (lf 206716306915384) (lf 102814874558611)) (node (lf 8486322024707295297670) (lf 999917878962176198) (lf 3490135) (lf 8486322024707295297670)) (node (lf 1396149973103861798) (lf 9298167940976811278492) (lf 11275477032) (lf 1396149973103861798))) (node (node (lf 385041) (lf 9371806279240076607646) (lf 15906726093) (lf 139651399532616)) (node (lf 14832607389) (lf 14832771277) (lf 2072701) (lf 14832607389)) (node (lf 1053937981860438178) (lf 66526426865689) (lf 1106053) (lf 1053937981860438178)) (node (lf 31339638497305) (lf 140202833862863) (lf 15033573472) (lf 31339638497305))) (node (node (lf 663569) (lf 13624729795) (lf 17114718415) (lf 126458467762266)) (node (lf 1008894837821505680) (lf 14027448521) (lf 140203706269886) (lf 1008894837821505680)) (node (lf 12819226795) (lf 1117015867454554312) (lf 15033475168) (lf 12819226795)) (node (lf 105016045559979) (lf 123710025212121) (lf 14362001432) (lf 105016045559979)))) (node (node (node (lf 303109) (lf 103916399665309) (lf 130857387704518) (lf 102266661453876)) (node (lf 47832447000599) (lf 127007486173379) (lf 2007219) (lf 47832447000599)) (node (lf 96218610196643) (lf 8117540287063797563540) (lf 3522869) (lf 96218610196643)) (node (lf 1482805) (lf 123709890977949) (lf 14630838362) (lf 1482805))) (node (node (lf 630801) (lf 12819292335) (lf 131407546245291) (lf 119859250413626)) (node (lf 120409073901723) (lf 129207314784459) (lf 136905573990584) (lf 120409073901723)) (node (lf 828759099802173576) (lf 999917328870719638) (lf 3514795) (lf 828759099802173576)) (node (lf 105015777091751) (lf 53332690034775) (lf 12215001142) (lf 105015777091751))) (node (node (lf 1433745) (lf 12819243169) (lf 16980484301) (lf 126458065109076)) (node (lf 12819112095) (lf 15906611405) (lf 139104597410012) (lf 12819112095)) (node (lf 15906218155) (lf 119311441764553) (lf 11275378728) (lf 15906218155)) (node (lf 12416639157) (lf 122610245099679) (lf 15704662122) (lf 12416639157))) (node (node (lf 1712273) (lf 1613893) (lf 131407411994799) (lf 139652607492186)) (node (lf 12013854883) (lf 15101206729) (lf 3219847) (lf 12013854883)) (node (lf 16040583343) (lf 121510733373595) (lf 15704563818) (lf 16040583343)) (node (lf 105015911276699) (lf 123709622460577) (lf 16643981336) (lf 105015911276699))))) (node (node (node (node (lf 1335429) (lf 855787295844155546) (lf 1013431976446263456) (lf 109962437656616)) (node (lf 12013723795) (lf 117111747322053) (lf 9372022478413690945710) (lf 136354877866086)) (node (lf 1351717) (lf 14295916691) (lf 3383707) (lf 1351717)) (node (lf 11879686313) (lf 999919527894007962) (lf 17046741118) (lf 11879686313))) (node (node (lf 1613957) (lf 16980091061) (lf 1071983720075411622) (lf 136351522422836)) (node (lf 963870385950048390) (lf 8486466157489704943750) (lf 16980582645) (lf 963870385950048390)) (node (lf 127005875314855) (lf 1761367) (lf 3547567) (lf 127005875314855)) (node (lf 103916265447603) (lf 139103053766813) (lf 15704580202) (lf 103916265447603))) (node (node (lf 1286277) (lf 105015911309487) (lf 1071986469458690250) (lf 138550948364346)) (node (lf 10805813403) (lf 981897982156300482) (lf 1024059) (lf 10805813403)) (node (lf 129204227498147) (lf 66526963769431) (lf 3506553) (lf 129204227498147)) (node (lf 855785096552431766) (lf 123710025195735) (lf 14227767313) (lf 855785096552431766))) (node (node (lf 1433759) (lf 104466222612640) (lf 16040943847) (lf 119861129461846)) (node (lf 12819095703) (lf 16040730831) (lf 2089087) (lf 12819095703)) (node (lf 8707709976289488486564) (lf 123709622493385) (lf 12483338298) (lf 8707709976289488486564)) (node (lf 136901614297257) (lf 9371954918371161194702) (lf 17046683665) (lf 136901614297257)))) (node (node (node (lf 1597575) (lf 68723570860085) (lf 15504007331) (lf 123156577386536)) (node (lf 46732801155093) (lf 56630687899719) (lf 15973843152) (lf 138554169589866)) (node (lf 95119098552483) (lf 14698569923) (lf 3260685) (lf 95119098552483)) (node (lf 12550840499) (lf 68725718605909) (lf 11275395112) (lf 12550840499))) (node (node (lf 1368199) (lf 139100905971869) (lf 8121016361) (lf 119858981978166)) (node (lf 84628054252200188107194376) (lf 972888033719779464) (lf 16980549813) (lf 84628054252200188107194376)) (node (lf 6715398561535624495238) (lf 122610110881991) (lf 3539285) (lf 6715398561535624495238)) (node (lf 9002839869819446395028) (lf 139103053717709) (lf 196625) (lf 9002839869819446395028))) (node (node (lf 1679533) (lf 140200551866527) (lf 1071985919098699946) (lf 126457259802696)) (node (lf 14832378013) (lf 14832738507) (lf 876635) (lf 14832378013)) (node (lf 129205167055019) (lf 66526963769429) (lf 3416479) (lf 129205167055019)) (node (lf 66524279136309) (lf 123710025162959) (lf 14630469649) (lf 66524279136309))) (node (node (lf 1187857) (lf 13356277955) (lf 17114718439) (lf 138552827412566)) (node (lf 1318945) (lf 14966972615) (lf 17114710238) (lf 1318945)) (node (lf 12819243183) (lf 1008925627905638600) (lf 14362386518) (lf 12819243183)) (node (lf 16711622825) (lf 9371954918370892693662) (lf 12214255640) (lf 16711622825)))) (node (node (node (lf 873787397950718084) (lf 12685107357) (lf 195720318058532) (lf 138549740404776)) (node (lf 954862087519248516) (lf 127007486189767) (lf 15839396016) (lf 139654889193596)) (node (lf 810742502202318980) (lf 1531274456747122708) (lf 3375413) (lf 810742502202318980)) (node (lf 12550824099) (lf 123709890978005) (lf 13422878792) (lf 12550824099))) (node (node (lf 900799099506311300) (lf 12819325103) (lf 598057) (lf 139650191573046)) (node (lf 120409073885339) (lf 129206509478091) (lf 16712106200) (lf 120409073885339)) (node (lf 1384489) (lf 999917878962176150) (lf 3539287) (lf 1384489)) (node (lf 1396149973103861782) (lf 9298154428528259072156) (lf 12080021521) (lf 1396149973103861782))) (node (node (lf 647185) (lf 12819341497) (lf 15906726061) (lf 117661971955796)) (node (lf 6375858207) (lf 15906513101) (lf 139104664527069) (lf 6375858207)) (node (lf 11879686315) (lf 66526963769417) (lf 1187845) (lf 11879686315)) (node (lf 66524279119913) (lf 140202833862815) (lf 15435874321) (lf 66524279119913))) (node (node (lf 1187977) (lf 15235342531) (lf 17114718383) (lf 128657491050586)) (node (lf 11208532131) (lf 15101206735) (lf 140203706269886) (lf 11208532131)) (node (lf 16040452267) (lf 1794139) (lf 15435874309) (lf 16040452267)) (node (lf 105016045559963) (lf 123710025113761) (lf 14630469656) (lf 105016045559963)))) (node (node (node (lf 565253) (lf 139100906021045) (lf 130857387704486) (lf 109963242962996)) (node (lf 118209782145171) (lf 127008023044291) (lf 1859795) (lf 118209782145171)) (node (lf 100616656707747) (lf 9003002018649834406036) (lf 3359031) (lf 100616656707747)) (node (lf 1387141674337476644) (lf 121510733455565) (lf 15033491552) (lf 1387141674337476644))) (node (node (lf 9887797121271134814212) (lf 12819292319) (lf 130307900334251) (lf 123157785346106)) (node (lf 120409073868947) (lf 120410416439491) (lf 16711876792) (lf 120409073868947)) (node (lf 828759099802157192) (lf 1777753) (lf 3391845) (lf 828759099802157192)) (node (lf 100617327796375) (lf 69825498701915) (lf 12482723857) (lf 100617327796375))) (node (node (lf 1695889) (lf 12685090993) (lf 16980484269) (lf 128657088397396)) (node (lf 14966595743) (lf 6375989319) (lf 139104597409980) (lf 14966595743)) (node (lf 15906250925) (lf 136903762043093) (lf 12080021509) (lf 15906250925)) (node (lf 101717107974313) (lf 140202699612367) (lf 16643981329) (lf 101717107974313))) (node (node (lf 10134659219) (lf 5704818755) (lf 140203773485263) (lf 128657893703776)) (node (lf 15235080355) (lf 8265082710607389065360) (lf 3350935) (lf 15235080355)) (node (lf 11879702701) (lf 999920078253867210) (lf 16643981317) (lf 11879702701)) (node (lf 105015911211163) (lf 1013431976714764496) (lf 16912449560) (lf 105015911211163))))) (node (node (node (node (lf 1597573) (lf 846779546229620890) (lf 1013430876934635680) (lf 116559507521576)) (node (lf 12013756563) (lf 918844288368394372) (lf 16040960209) (lf 138553901154406)) (node (lf 3557072931) (lf 14698602707) (lf 3211529) (lf 3557072931)) (node (lf 1450157) (lf 1810525) (lf 1187847) (lf 1450157))) (node (node (lf 73735) (lf 16980091053) (lf 991335) (lf 138550545711156)) (node (lf 963870386419851398) (lf 119311039013063) (lf 16712114389) (lf 963870386419851398)) (node (lf 100617059360931) (lf 1540282755513507910) (lf 3375445) (lf 100617059360931)) (node (lf 6936804533563976614036) (lf 139103322218709) (lf 16644104312) (lf 6936804533563976614036))) (node (node (lf 1679493) (lf 105015911309471) (lf 1071986469458690218) (lf 139650460008506)) (node (lf 10537361557) (lf 1053955576194228418) (lf 1040491) (lf 10537361557)) (node (lf 129205167038635) (lf 53332287348761) (lf 3539321) (lf 129205167038635)) (node (lf 855784546461073558) (lf 123710025195727) (lf 14228267092) (lf 855784546461073558))) (node (node (lf 1695903) (lf 104466222547104) (lf 17114718443) (lf 123159664394326)) (node (lf 14966579351) (lf 13893198023) (lf 8523604031) (lf 14966579351)) (node (lf 4228243495) (lf 136904298930389) (lf 13422862408) (lf 4228243495)) (node (lf 12416622761) (lf 8265145767599913156766) (lf 17046839422) (lf 12416622761)))) (node (node (node (lf 1335443) (lf 11658900734477227884572) (lf 15772442819) (lf 126455112319016)) (node (lf 117110136348821) (lf 118210990497987) (lf 15973843120) (lf 139653681234026)) (node (lf 774711505958748292) (lf 14698569875) (lf 3211535) (lf 774711505958748292)) (node (lf 12550856883) (lf 53332555767885) (lf 12080701492) (lf 12550856883))) (node (node (lf 1630343) (lf 1564735) (lf 6912811049) (lf 128655075131446)) (node (lf 102815008792731) (lf 972891882211819656) (lf 16443416757) (lf 102815008792731)) (node (lf 8486285992611741450374) (lf 122610110881943) (lf 3359063) (lf 8486285992611741450374)) (node (lf 9002857884217955877012) (lf 139103053717661) (lf 1187864) (lf 9002857884217955877012))) (node (node (lf 918828892453732484) (lf 140200551833775) (lf 1941613) (lf 136352864600136)) (node (lf 12684861589) (lf 15906480331) (lf 876603) (lf 12684861589)) (node (lf 129205167022243) (lf 53332287332377) (lf 3359103) (lf 129205167022243)) (node (lf 31339772715033) (lf 140202833862871) (lf 14630920282) (lf 31339772715033))) (node (node (lf 139273) (lf 13624713411) (lf 16040911055) (lf 139652339056726)) (node (lf 15100813471) (lf 16040714439) (lf 17114710206) (lf 15100813471)) (node (lf 16040468655) (lf 1117015867454570708) (lf 14630469637) (lf 16040468655)) (node (lf 1531963) (lf 1843297) (lf 12482723864) (lf 1531963)))) (node (node (node (lf 73733) (lf 16980091067) (lf 131407143526599) (lf 139649252048936)) (node (lf 1237015) (lf 127008023060679) (lf 2007267) (lf 1237015)) (node (lf 1368103) (lf 1531272257522401300) (lf 3391797) (lf 1368103)) (node (lf 12550824083) (lf 123709890977997) (lf 14228185172) (lf 12550824083))) (node (node (lf 237585) (lf 12819325087) (lf 1925227) (lf 109963645616186)) (node (lf 102815008776339) (lf 120410282221763) (lf 16712106168) (lf 102815008776339)) (node (lf 792726454291169416) (lf 972895731106496662) (lf 3342687) (lf 792726454291169416)) (node (lf 1396146674501730326) (lf 9298167940976408625308) (lf 12080783412) (lf 1396146674501730326))) (node (node (lf 9961593105864873607174) (lf 12819341473) (lf 139104127639757) (lf 119860995244116)) (node (lf 10805829787) (lf 14832738501) (lf 139104664527037) (lf 10805829787)) (node (lf 11611234469) (lf 66526963769369) (lf 1187973) (lf 11611234469)) (node (lf 66524279119897) (lf 122610245099727) (lf 15436226662) (lf 66524279119897))) (node (node (lf 1319057) (lf 14161633475) (lf 140203773485287) (lf 136354072559706)) (node (lf 11476967587) (lf 14027432137) (lf 3162371) (lf 11476967587)) (node (lf 12819226791) (lf 122610379350219) (lf 15436128358) (lf 12819226791)) (node (lf 103916399648923) (lf 123709890961617) (lf 15033171992) (lf 103916399648923)))) (node (node (node (lf 1122437) (lf 139100906021037) (lf 1071983720075411622) (lf 119858847760436)) (node (lf 118209782210711) (lf 127008023109831) (lf 1859763) (lf 118209782210711)) (node (lf 127004935774371) (lf 9002984002601856041108) (lf 3506487) (lf 127004935774371)) (node (lf 1387141674337476628) (lf 139103053766869) (lf 15435874311) (lf 1387141674337476628))) (node (node (lf 1286289) (lf 17114325175) (lf 131407411962059) (lf 126456320278586)) (node (lf 837756402579759250) (lf 129206509461699) (lf 1040509) (lf 837756402579759250)) (node (lf 102816082665643) (lf 53332287348821) (lf 3285391) (lf 102816082665643)) (node (lf 855785096552530086) (lf 69825498701911) (lf 12483436602) (lf 855785096552530086))) (node (node (lf 1302663) (lf 12685090977) (lf 1135037413930401964) (lf 136353669906516)) (node (lf 10671579287) (lf 14027448523) (lf 139104597278908) (lf 10671579287)) (node (lf 12684992677) (lf 123709622509769) (lf 12080685108) (lf 12684992677)) (node (lf 136901614297269) (lf 140202699612319) (lf 16644186232) (lf 136901614297269))) (node (node (lf 10403094675) (lf 5704851525) (lf 140203773485231) (lf 136354475212896)) (node (lf 12013887651) (lf 14430150867) (lf 3416479) (lf 12013887651)) (node (lf 11879702697) (lf 999920078253867162) (lf 16644087928) (lf 11879702697)) (node (lf 102816351084699) (lf 8302034753247350751392) (lf 17046683672) (lf 102816351084699))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x197c335833f0cfd 0xd341a086668d2f 0x19541a286588d33 0x108234bc6970d32) (w 0x1a6e14b8699824a 0xbac1c281fd09e1 0x1a0c33883dd09da 0x1a7624c84c7099a)) (q (w 0x1a6234fc2970665 0x8441014699893e 0xf741be46a1831a 0x115c02746a38582) (w 0x117402746a588b2 0x1aa62a8851c8d4f 0xf427b85490a11 0x103c208801489ef))) (q (q (w 0x103c161844a8a13 0x1aae35286808a93 0x143c01e84fb0a15 0x11fc23e806a89f7) (w 0x1324287c6830a17 0x5405e80b70ce2 0x112c224840f0822 0x1ab62e9859d0ae6)) (q (w 0x19c410f82bb009d 0x15cc25f84c90d02 0x125c26d46af8ba6 0x1674035847f088e) (w 0x1a0426486830ba6 0x111a358c6710986 0x5420886b388ce 0xb3415a86b1016e)))) (q (q (q (w 0x32410f804f0572 0x1ab42e9859d0ae6 0x130c34084c90d06 0x2d435246b18ce2) (w 0x12fc26486810ce2 0x11f417586830d5a 0x16742b9817b00d6 0x1a0a35ac0e10ba6)) (q (w 0x1ac26486b78496 0x167416182bf0ce2 0x12fc28746b98ba6 0xb0c352844d0d02) (w 0x15cc05d80b50a92 0x1aca287c5d30b3a 0x14242e980af0d4a 0x132434185730b3a))) (q (q (w 0x1ace33884c30d02 0x1aee24d845109c5 0x80435a86b90899 0x15cc2ce85090d76) (w 0x32c33884c30d02 0x111a359c6b30182 0x65410086b508a2 0x130c34086b3002a)) (q (w 0x15cc2ce85090ce2 0x1ac25f86b68d67 0x113435282c10d02 0x65410086b5088e) (w 0x2ec05a850f002a 0x16742b985090d66 0x125c26e450f8ba6 0x1ad434086a5088e))))) (q (q (q (q (w 0x2cc33882010986 0x15cc28780bd032e 0x130c355450f8ba6 0x174c2b986710d62) (w 0x13a355c50f0192 0x111c2268163059e 0x1a0435286ac8d63 0x142c34184bf0d5e)) (q (w 0x2ec05e85090d62 0x15cc28780c90d56 0xe0a287c5d30b3a 0x8841d282070942) (w 0x1aba355c44b0d4a 0x1ab625f86810442 0x1abe0ca81970029 0x1aac16186ad040e))) (q (q (w 0x12fc26486810ce2 0x143c2e9859d0ae6 0x88410f804e8d57 0x1ace33884c30d02) (w 0x174c2b982c30572 0x1ade11086a48d6b 0x130c33883df0709 0x1ad422586b70d02)) (q (w 0x12840ca8197002a 0x15cc12682050412 0x1a0c28785d30b3a 0x1abc10446bb8d56) (w 0x19c4160806b0496 0x1adc35a86810986 0x1134223850f0ae6 0x1aac34186bb0a16)))) (q (q (q (w 0x5235ac59d0ba6 0x8140ca81970d72 0x142c22686b5040e 0x15cc35586830d76) (w 0x1aae28785d30b3a 0x1ac15a82c10d65 0x1ab4341824d0496 0x8242e9859d0ae6)) (q (w 0x143c355849f040e 0x19c41ee83848d67 0x112435b86810986 0x934125850b00d6) (w 0x12742e9859d0ae6 0x1aac24f82070412 0x13a285c6b30a1e 0x87c1c186b58746))) (q (q (w 0x132434086710442 0x1acc2858683097e 0x1aac24e849f040e 0x142e2e985730a1e) (w 0x143e187830d0029 0x13c355c3a30706 0x132434086710442 0x174c2ce8573097e)) (q (w 0x142c0fc814f028e 0x408584f68d67 0x1ae6282852689ef 0x128a35dc46709dd) (w 0x7cc35d46bd8812 0x1ace35986830a16 0x1afe1ef83dd00d5 0x1a0435583a5009d)))))) (q (q (q (q (q (w 0xe0c35f8683097e 0x1aae2e9859d0ae6 0x10f624b843d09b9 0x13ac101849b09b9) (w 0x114422244eb8876 0x1a0421e84eb0d83 0x19c426484c30d06 0x5340a781470d56)) (q (w 0x1a0a21ec6b30a16 0x13ae33884c908ce 0x1a0a355c43d070a 0xe1433884c909da) (w 0x1aea21ec6ab087a 0x1aae21e850b03fa 0x11141d182f106f9 0x1ac28486a5009e))) (q (q (w 0x19c405d80bd016a 0x1a0c25f84c90d02 0x16742b9843d0d56 0x142c0a681470ba6) (w 0x10f428784ea887b 0x15cc2ce850b029e 0x142635c852e89d7 0x1aae0468329062a)) (q (w 0x1b02359c09b0369 0x19c4261868109d6 0x15cc21e849d0a1e 0x10f6285814f0b3a) (w 0xdfa275c2370405 0x1afc00a86b9817a 0x130c34186710586 0x174c2ce8573097e)))) (q (q (q (w 0x10f4285814d029e 0x80c074837e8d77 0x93406982028d87 0x13c35d80bd032e) (w 0xaec287801500d6 0x1a0c33882c30582 0x16742b984bf0986 0x5340a781470ba6)) (q (w 0x13ba35dc43d0a16 0x1b16285843d0886 0x93403582e909d9 0x5342e9859d0d8a) (w 0x1b16285843d0886 0x2f40cb83a50d85 0x143c00a806b009e 0x19c416182c10576))) (q (q (w 0x16742b984c90d5a 0x5340a781470ba6 0x1aec340843d0a16 0x10f43628682887b) (w 0x142e2a68542887b 0x1a0c287c47309d9 0x92c03586bf098e 0x131c341859d049a)) (q (w 0x19f426686710ba6 0x1a7426e46ad887a 0x56c09f80bb00d6 0x167435682010406) (w 0x15cc1d2804f043e 0x133433883a30ba6 0x10f433e84c10d02 0xe140fd84f08d3b))))) (q (q (q (q (w 0x131c34183dd057a 0x10f433e84cd0ce2 0x15cc0ca80150942 0x1a7634e81970b3a) (w 0x1ab6126824b00d5 0x1afc1bc813f0409 0x87c34e86ad09e2 0x15cc1d183a5009e)) (q (w 0x133433885d30b3a 0x131c34184c10d02 0x1a0a34ec43d0cfa 0x10f433e84c709e2) (w 0x1b1616784da8d77 0xe0424c81f509bd 0x1aec35682eb06fa 0x133433885d30b3a))) (q (q (w 0x131c34184c10d02 0x1a7634e843d0cfa 0x19c434e84750d7d 0x1a0c2ce85d3099a) (w 0x1a7621e867d098e 0x1afc356c24b09dd 0x1334338869d0b3a 0x19f426386830ba6)) (q (w 0x1a7427646bb887a 0x19f426386830d76 0x103400a443d887a 0x1a760bd806a8cfb) (w 0x1aa35dc4650899 0x53c22646bf88de 0x1a76177869c8d8f 0x1b2617f835d0669)))) (q (q (q (w 0xcda362c2cd0d89 0xa5c1b18421093a 0x1b361b084b48d97 0x145a367c22504d5) (w 0x11b4249450b8a16 0xbfc1ad83368da3 0x1b560ed86ce8da7 0x12da36bc2970841)) (q (w 0xa5c36946d983d2 0x1b760f184b68db7 0x1b7e0c981910029 0x12da370c3670969) (w 0xf6419d46e38936 0x153e2a8854e8dcb 0x1462373c54d0a51 0x684374c52b0a76))) (q (q (w 0x1406280852a8dd7 0x12ca295c227009d 0x14a4376c4ff0a86 0x1bc60f684b68ddf) (w 0x7b4379c1890275 0x140e281851a8deb 0x145a28dc2c30709 0x15762ae81a10dda)) (q (w 0x9aa376c49b0db9 0x150425946f78312 0x147628e85050df3 0x70237dc18904d1) (w 0x145237ec18b03b6 0xd8c25a46ff8d52 0x1c0e25486d88e03 0xc5a382c35d0969))))))) (q (q (q (q (q (q (w 0x12ea383c01d0032 0x12d20efc4a903be 0xeb426d4709894e 0x1c3623684ee8e17) (w 0x1c3e1eb82c10709 0x12ea388c3d30a1d 0x129c370471386ce 0x1c560c781c08dc3)) (q (w 0x1c5e0c782170405 0x12d238cc18d0405 0x12a425a471b894a 0x144e29d85128e3b) (w 0x1aa28bc54d0a2d 0xa5c20d471f82ee 0x1c5611987148e43 0x1a9a37ec23f0df9))) (q (q (w 0x116c24a472388b6 0x1c9e11284de8e4b 0x1052394c0bd0411 0x13f42884415889e) (w 0x6a2227c53700ae 0x1bda27ec18d0422 0x79c37d451183ce 0xe7c20a84e28a6f)) (q (w 0x14a429e87070ad2 0x874259854309fe 0x157400e801b095a 0x13242b185810ade) (w 0x6c00c84cb097e 0x6e2a8852e8033 0x7617d84650919 0xc9a20ac46709d9)))) (q (q (q (w 0x150a29ec5050a5e 0x45c212455d8dce 0x15a6237841a8ac7 0x1a9a2b7c18904c5) (w 0x1afa353c0cd05b6 0xa5420d46bf88e2 0x1bee11f84f08def 0x1c1e23982f30925)) (q (w 0x1cae17582df0925 0x99a35ac3a50d69 0xcea06cc0d901ca 0x1812396c335054e) (w 0x183a397c4290856 0x1cc6397864d086a 0x136c26e82270d69 0x1cd611484de8e67))) (q (q (w 0x117422d86b5009e 0x10d42b347378e66 0x1ec22f84948e73 0x101239dc0410086) (w 0x1ec2e585d306c2 0x11c4249473d80ee 0x1d0616b82888e7f 0xb6c02783ab08bd)) (q (w 0x15a614f85688e87 0x1d1623881290839 0x4ea295c2290a55 0x1d260f08747824a) (w 0x1c8a042c0850141 0x12ac26f84dd075e 0x14ac22d870a8e97 0xdfa385c4ab0e96))))) (q (q (q (q (w 0xc1c387474d8602 0x1d3e15585c28e1f 0x9a23a8c2390b7d 0x1e439d4753847e) (w 0x1d4e3a985ba8eab 0x170a146c28d064d 0x1d661af87578862 0x23418a475b8b96)) (q (w 0x1d7e19e85af0ebb 0x1d8609d81250b75 0x99a3b1c1d70965 0x124a3b2c07900ee) (w 0x179a3b3c07b00f2 0x1d9426384cf0ea2 0x1e424a47518bb6 0x1d4426b876980f6))) (q (q (w 0x1e436844d78eaa 0x109c2eb46d180f6 0x16bc04683168ea3 0x7ac1b485b70b8e) (w 0x104c09e85df0b86 0x1e403a84270852 0x1dae2948105067a 0x13e202bc4fb00ad)) (q (w 0x7240db44f98a96 0x1b4426385e689f7 0x152e3b585d70bb6 0x1dae0c684cf0b7d) (w 0x16fc10e84c10bc5 0x1dac04581af099e 0x176c26b833d062e 0x1db636885d68ed7)))) (q (q (q (w 0x170c1b4876b0b8d 0x14a40828413086a 0x152c2d981090b6e 0x104c21985de8827) (w 0x12ca209c54b0b66 0x10cc2d9813d0392 0x150c082807900ea 0x104e19e841309fe)) (q (w 0x104c2ef84d7096d 0x16cc08485b68a97 0x177c2a581ed03d2 0x4f42d944138826) (w 0x152e03c80750866 0x137a3b5c2c70709 0x1d5c2ef476f8732 0x1d421a874e8ee3))) (q (q (w 0x4ac210474f80f6 0x1dd609584248ee7 0x1d823b6c4270ed9 0x1e403a81c903a2) (w 0x1dde0f584b68ec3 0x16ca3bcc1e50385 0x16ea3bdc4350de2 0x131c2ed477d83c6)) (q (w 0x14523c0c5e70eff 0x68419485158036 0x7ac2dd85b70136 0x72421585b303ca) (w 0xcf436884b70bae 0x1e042d7841309ae 0x68437f81b48f07 0x7ac2dd85b70136)))))) (q (q (q (q (q (w 0x8bc21585b303ca 0x12dc27885d70392 0x1e043c183b90da2 0x1bfe2d7841309ae) (w 0x12423c1c27f0625 0x1ec03c846708a2 0x145628a819e8f0b 0x26c282852f0651)) (q (w 0x26c19447878a4e 0x1e2e00d85408f13 0x1e3603d80750561 0x9ec3c6827f0b85) (w 0x14bc28285270626 0x25c2e583410652 0x177c0ef80a68f1b 0x77e02c85890f1a))) (q (q (w 0x172c2d783430d55 0xee40ef85b7012e 0x1df20efc5c7070e 0x141429783290136) (w 0x23418a85278a4e 0x1df608481a08d57 0x1aaa3c6c1e90b6d 0x16bc38e85b70686)) (q (w 0x172c2e383b9070e 0x1c7625f85e68d57 0x178c1db83b50792 0x10c01f84b9094a) (w 0x7443a944b98d56 0x1aae03c80770392 0x23437ec6fd0b6d 0x14a43c483150b76)))) (q (q (q (w 0x150c28284ff0a5e 0x16bc35584b30a82 0xe1c02e805907da 0x177c1a081df0772) (w 0x77e2e385cb0972 0x8942df84c50bc5 0x76c134826b0466 0xc542dd808d0b6e)) (q (w 0x13fc29785290f12 0x1dc2a085430a0a 0x1d42282c34100f2 0x12cc0ec85b30ec2) (w 0x16bc28285cb0682 0x12e42ef83b9070e 0xfce1f985c70b96 0x16242ab840b0cf9))) (q (q (w 0x16bc04685b68973 0x16cc3c281eb0dfe 0xaaa282c42b096e 0x10c2ab82a50512) (w 0x1ec03a805d0b12 0x14cc29d851e8cfb 0x1e34293875e8a3f 0x172c2e9833f0b5e)) (q (w 0xe1c25b85278b8e 0xfcc0ef83b906de 0xdbe26a876883bf 0xf241da41df83be) (w 0x10c01f81df076e 0x77c1f983ec83bf 0xed20efc05d00b2 0x10c01f83b7078a))))) (q (q (q (q (w 0x1dc36a43f383be 0x13242f346d580f2 0x1bbe37783148ea7 0xaba3afc08d0341) (w 0x1ec03a829706c6 0x13fc29487828f0b 0x1e0e21385de89ff 0x8223c6c4510ed1)) (q (w 0x1e343c044418882 0xec21f9c3f30f03 0x77c1f983cf07b2 0x1c120efc043007e) (w 0xf641d981df0956 0xfce01f8043079e 0xfce1f9876d0bbd 0x1641cf83a707d5))) (q (q (w 0x282382c1df00ba 0x1e3602c858900fa 0x1c16382871d0bc5 0xe9c1f343f387e6) (w 0x77c02e8059073e 0x119c3aa41df87e6 0xfce03d80790926 0x1cea0efc70503be)) (q (w 0x1d242eb470588ce 0x78c134473b8b66 0x1d2603c8077047e 0x1e3e00880bd0ed5) (w 0x14e234fc2ff0d3d 0x14740da45398a76 0x7643b085b28a3b 0x1d863b685e683b3)))) (q (q (q (w 0x10a42eb47918992 0x170c276846d0f27 0x1e442ef875306d2 0xfc02183b103be) (w 0x130c2f147918b9e 0xaac1b847958b9e 0x12c4192807b00ea 0x154429783270516)) (q (w 0xc4c13d833d0a82 0x14a43ca83a70b8e 0xe1c25985430a9a 0x16ba294c791067a) (w 0x16da294c5290d56 0x7440eb85bb0daa 0x14a43a9452f8b5e 0xf043b045298b9e))) (q (q (w 0x1b3a294c5cf0a52 0x153603c807703d2 0x13b423685050bad 0x171c1da8753094a) (w 0x10c29485df06ce 0x1e442e781df007e 0x1cf41af8770876b 0x1e441f783b50b96)) (q (w 0x157418943b583be 0x10c20283b28627 0x1ec1da8077007e 0x12143b3452983be) (w 0x125402d805d08a2 0x12d22a8c07b00f2 0x14a61da85290956 0x14a629487510bbd)))))))) (q (q (q (q (q (q (q (w 0x173c29486d10ea5 0x157623684ec8a53 0xed429484050761 0x1ec03b803f0086) (w 0x20c10143b583be 0x1642c480a1010a 0x155c2c486de8a53 0xfc04380be8dab)) (q (w 0x85c294408780b2 0x8bc2dd82310b7e 0x44041876a8a53 0x6f426b84a28dbf) (w 0x12e43b3842108ca 0x2741da83070ea2 0x135424a47538b96 0x12e414e86d50946))) (q (q (w 0xed4183807b00f2 0x1db404e87530aa2 0x119424847538b96 0x1ec03c84d509ae) (w 0x1e5620b87668f23 0x1b543ca87910945 0x1d4c19d8751053a 0xed42e5830703be)) (q (w 0x111c07f81508ea7 0xe14163845108ca 0xdbc25186af010e 0x174021829d0f2a) (w 0x16c02085570b12 0xdbe1da830703be 0x149429047918ea2 0x73436785b68a43)))) (q (q (q (w 0x25c294851d0392 0x1d4c2dd87910676 0xc1c0ef807900ee 0xd342e5876d0bce) (w 0xe642e9839f0b8e 0x1db438e4525876a 0xd6c34f45298bc6 0x1496292852886b7)) (q (w 0xa7425c86d50945 0x10ac2d94529860e 0x12ec2eb81e50d3f 0x2741ae84a70a52) (w 0xedc1ae86c90666 0xc1c0ef803f0086 0x172c29285df076a 0x12ec1f7873c8977))) (q (q (w 0x12ee29285df03be 0xfc0218405076d 0x14a60ef807b00ee 0x1b7c1c2843f09d9) (w 0xc1c19a80830946 0x17402180a10e3a 0xc1c19a80590b12 0x77c2e58529094e)) (q (w 0x14942ef85e30976 0x1e3418f443f876a 0x155c2c486af04da 0xc1c19a84a70666) (w 0x14942ef81df0b96 0x13142df46c9876a 0x178c294843f0d92 0xd841db443f8976))))) (q (q (q (q (w 0x172c01f804306ba 0xd7621f85250bbe 0x10fe29285df0e36 0x9cc1b7c36f0545) (w 0x10fc1b1858900ba 0x172c1ae85250bbe 0x7ec0fb87648977 0x128c25d8385010e)) (q (w 0xed42e5830703be 0x14942ef835d094a 0x21c13a836e810f 0xd8c1ae858900ba) (w 0x172c29285df087e 0x12e420486de810f 0x170a0fbc05d0086 0x10fc1b1836f8852))) (q (q (w 0xcec0fb85d7087f 0xc1c29285df010e 0x7de0ef83b50b96 0x172c292843f0bbd) (w 0x10fc21085d6887f 0x7dc2518085037a 0xd7425280870676 0x172c18385250bbe)) (q (w 0xed40ef80590b12 0x179c1df8526810b 0xe7c2e986d1096e 0xc941da83870732) (w 0x21e3aa84d7010a 0x101425a84a7076d 0x1ec03b803f0086 0x63c25141bd83be)))) (q (q (q (w 0x6f638d81bc83ef 0x11dc2764087810e 0x1e4232849286bb 0x106a043c08700f6) (w 0xdac1b7443f88ca 0xedc03d8077080a 0xfc02184a5094e 0xfe04385d703be)) (q (w 0x1c7403c870509d9 0x154225cc1df0bc6 0x6f225dc4b9010e 0x175c04284bb0a0a) (w 0xe7c2e3803f010e 0x2fa01fc3b50972 0x9240e3408783f6 0x92601f8782837b))) (q (q (w 0x1d9c2f384650efd 0x77c12485d70aba 0x12e625f85e28493 0xc8225dc6d10bcd) (w 0x1c8a292c021004a 0xb1a293c021019e 0x3241c1452984de 0xe0413b82c68aa3)) (q (w 0x39419d427786fe 0x1b3e2d3806a8d93 0x94612883e309e1 0x1b560108025063d) (w 0xb40bb81bb0259 0x12dc20d8423081a 0x11b42ae84ef065a 0x1c6c25287010e62)))))) (q (q (q (q (q (w 0x60423a84928377 0x129437881ba8303 0xcb623a86ac8377 0xbf2356c02d0e3d) (w 0xeac02746df85aa 0xeb402743a98752 0x10343b94705875e 0x324362804e8e3b)) (q (w 0x137c3a6837d02c6 0x6fa38fc301073e 0x324358473d824a 0x196a3a9c2090402) (w 0xbec2494755884e 0x19541a585f08ecb 0x3bc05d80ea8be3 0x35c06280f28cab))) (q (q (w 0x1dce3aa865e8edb 0x12f23bfc14f0401 0x1db4101478d86c6 0x1abc148841a8f23) (w 0x13f625484fc8d5f 0x1e5607d80f90401 0x13723cbc0f70225 0x5341004799842e)) (q (w 0x1e463c882668f37 0x4f2000c4f90001 0x13e601a82090f2e 0x124a3cec0dd04d1) (w 0x12523cfc48f05aa 0xe2c32b47a187f6 0xf3e1e784f08f47 0x8023d2c4ad09b9)))) (q (q (q (w 0x115402747a7828e 0x1a9c26f47a988a6 0xbe420146a789ba 0x1eb607182028f57) (w 0x197a3d7c0d70405 0x127c35747b1884e 0x1e463b287908d5f 0x9923d9c79f009d)) (q (w 0x1abc3c840c5818a 0x98c0f6865f0eaa 0x6242cb85c70ad6 0x15ac10a87b28d5f) (w 0x62435782130b8e 0xfec17086de8d5f 0x624247849304d2 0x1bc425e84970836))) (q (q (w 0x197a3aac5c703da 0x196c3aa87918862 0x1abe35786490852 0x196c3d881ed0add) (w 0x114c260865c8eab 0x13c0c482f7092a 0x85c10a82130cc2 0x1d562e3856b0eaa)) (q (w 0x119433184c70cb9 0x19763aa86af08da 0x13e23aac4bf0cc5 0x12a410986bf01ae) (w 0x1bc413182690936 0x165c2e3856b03da 0x1924214865b0d5e 0x197432487910cba))))) (q (q (q (q (w 0x102421244f98312 0x1abe25287988cbb 0xb9624782e50929 0x1ece17882e30925) (w 0x1d5627c82390ea9 0x9ac35384a50f61 0x15ac3aa8661042e 0x196e0c4865b0b8e)) (q (w 0x1dca3aac45109b9 0x109232dc65b03da 0x1bc43c84773853e 0xb84324841b092e) (w 0x62435f849305e6 0x8d411b806b0cb6 0x13e627c85970b8e 0x192610b86a704d5))) (q (q (w 0x14a232dc18f0e79 0x1dc3b645298596 0x44601181108d7f 0x44a087c023021d) (w 0x9414341138046 0xa260128288850f 0x4ca097c02d025d 0x8c08a4133805a)) (q (w 0x2560108094822b 0x4c2096c02d0259 0xac0524131805a 0x29e01580a6814b) (w 0x282051c02b0145 0xbc34e40a18056 0x3ce03b80f28d3b 0xca01ac0290069)))) (q (q (q (w 0x8404940338052 0x24601080908127 0xa8a17ec07b05f9 0xbc15042a3805e) (w 0xa9601782a48543 0x1b7a3a0c0250e81 0x7a427e46df80f6 0x1db60ab879689fb)) (q (w 0x1aea00bc0170061 0x10343a240318812 0x1d1625487768d77 0x1e3a393c4ad0e4d) (w 0x1dc3534777861e 0x141625285048d4f 0xf2363c4110d8d 0x14ec299403d8a1a))) (q (q (w 0xf629f803c8a1b 0x52015c02b0029 0xa400a406380c6 0xb601680148053) (w 0x52017c02f0029 0x18400a405f80be 0x14ce2c4801480c3 0x5229dc59b0029)) (q (w 0x163400a453f8b26 0x16362d080148b13 0x522c5c58b0029 0x165400a458f8b1e) (w 0x16562d280148b27 0x522cdc5ab0029 0x167400a45a18b4e 0x16962d480148b3b))))))) (q (q (q (q (q (q (w 0x522c8c5910029 0x166400a45978b2e 0x26004806a802b 0x1aa005c00b00d5) (w 0x154c035400d801a 0x1bc013801680d7 0x9e00f8034802f 0x1db2019c01f0065)) (q (w 0x7c01440358046 0x14ce2ab85328053 0x1c5a035c55700d5 0x15c429d45538466) (w 0x14fe2b2853e8a77 0x16322abc55b0b11 0x15642c545718aee 0x162e2af858e8b13))) (q (q (w 0x16522c6c5670b25 0x16142cd458f8af6 0x16562bf85a08b27 0x16922ccc5730b39) (w 0x15842c845838b06 0x165e2b585968b23 0x113200ac56d0029 0x9e22cdc44502b6)) (q (w 0xb4212459d8586 0x840d845a1805e 0xd1c2fd45a58046 0x16622d3c67f0cd6) (w 0x521c5c53b0716 0x17ca2d4c599068a 0x111a2d5c34506ae 0x131431d471782aa)))) (q (q (q (w 0x2740e0476d8986 0x3fc162844c8f1f 0xd2c2fb47918026 0x18b22d5c5ab0cce) (w 0x6622fbc5f50136 0x169a3cbc003000a 0x147c0db45a78b56 0x1ec607380a28a3f)) (q (w 0x1ed6181840f0945 0x1ede26284bf0c8d 0x1ee6031805f07d9 0xf961f4806707c9) (w 0x2fa1f4c06507d9 0x130433a47bb81c6 0xac19b47bd8986 0x130432047bf805e))) (q (q (w 0x166c0a847c1898a 0x1f0e03482e9089a 0x111a3e2c7a90889 0x10923e3c14f0f52) (w 0x10cc30b41298252 0x23c11181aa8f93 0x53c3a9408f895e 0x1efc13a83368447)) (q (w 0x19bc1dd867a895f 0xefc33247cb8d06 0xf0433347cd877a 0x199e3e587cd0ce2) (w 0x1f2e26584c90c75 0x1a4a3e7c4330c05 0x10cc30547d18f92 0x182621986088fa7))))) (q (q (q (q (w 0x1a923eac4330c01 0x1f5e26d84df0452 0x1f6626584d10cf5 0x19da33fc4330cfd) (w 0x10cc30747db8866 0x24005853a8c1f 0x190a2e7c5cf001a 0x14ac26e47dd8866)) (q (w 0x1f5c1d783ad0d4a 0x1cc03883f0875b 0xfc636e863280e7 0x15023efc45109b5) (w 0x754259453d8a7a 0x17542cf80568fc3 0xeb625583ac8b3f 0x192a3f1c34f0eb9))) (q (q (w 0x1bac3f147e5886a 0x9bc2a846eb811a 0xda416c8287009e 0xe7c292831d0642) (w 0x15460b18301094a 0x1b141c1807f0f75 0x1c7c2a880cf009e 0x136c0b183010a4a)) (q (w 0x1546252839f09be 0x137238fc2e90a51 0x10cc34947bb8d4a 0x34004802c8fcf) (w 0x1fae06e82668fd3 0x1a5433185510fcd 0x7bc26585e70c2e 0x129439b45518fb2)))) (q (q (q (w 0x10440a284468fcf 0x1fbe1d287348fdb 0x18123f8c4a5096d 0x75c2f446058862) (w 0x1a4c25287de8bd3 0x151c3f18763070e 0x1df428c85030a02 0x17fc1a781d3011a)) (q (w 0x132c26786170d1e 0x3e40a845018aa2 0x151e26586948a33 0x1f9c33f45018a02) (w 0x1a0430685d30ae6 0x1cda280c7d90a02 0x189425285b70abe 0x1f6428086270faa))) (q (q (w 0x154621985dc8a03 0x1d8a33fc1870929 0x2c2ca477d86ae 0x1f6600585568fab) (w 0x162a3d1c3910f45 0x16dc004800d0016 0x7bc3db85008fcf 0x151429c80728a03)) (q (w 0x14e6063832080e7 0x242039c0730965 0x6fa3f9c0c700fe 0x38c1c14127824e) (w 0x1fde20884a28feb 0x199a3fac7f506f9 0xa1a3fcc2ff0602 0x49a165c26f0596)))))) (q (q (q (q (q (w 0x126419941278322 0x1dc03d84048ff7 0x1eec11383a8880b 0xbfc18e47fd8fae) (w 0x101a3ffc4ab074e 0x77e03b807b03be 0x942b583a70645 0x77c20248018042)) (q (w 0x1f5c1d587fc83bf 0x1f5e1b584b4880b 0x2343b1850b033d 0x94191450b86a6) (w 0x119420e43238042 0x2c006802a8ec7 0x4940f281388ffb 0x6d40b381b69007))) (q (q (w 0x102c206858e82cf 0x201e06f80a0900b 0x67e0cf86e90629 0x13da21fc409087d) (w 0xb3402744f7820e 0x12641bf838501a6 0x2c00485988dd3 0x126c3cc45998ba6)) (q (w 0x80c0ac82088f33 0x202e1a1875c9013 0x185a406c0cb040d 0x2046344880f8856) (w 0xa92409c2fb080d 0xbec15742a584da 0x89410b8198902b 0x1b8a40bc0050006)))) (q (q (q (w 0x155a0d2c797034a 0x205c26f48198e72 0x206e1748382902f 0x205e24d86ed102d) (w 0xcfc3c485090fc5 0xe4440ec5590fc7 0x207e2b683bf0ac2 0x20722d2c1e90b49)) (q (w 0x8e4410c4f10772 0x162c0cc881f0b0a 0x1c00280030b4a 0x15841c8856d0936) (w 0x15cc410856c903f 0x126c25085250ad6 0xefc40e48218ac2 0x20842c248238722))) (q (q (w 0x66c0cc81f11046 0x207c2b083910ada 0x1400388170b06 0x1284292856b0006) (w 0x157a0f8c5730936 0x1bb424d81f10db2 0x1ac070838483e3 0x13c423a8473058e)) (q (w 0x1c02384ed082a 0x21c1c245258942 0x19c1ee82e709ea 0xc236841b0542) (w 0x128424f8045000e 0x1b6625f8584810f 0x10a42b84087810e 0x142b38087102f))))) (q (q (q (q (w 0x1b541b480070006 0xecc24d84a1076e 0x7c4022804709a6 0x207e11c84f0810f) (w 0x8fc3cb81a50b49 0x14ea0d2c49b0472 0xefc1dd85850a4a 0x1c00280030772)) (q (w 0x1696239806a8a4b 0x1aa410c1a509e1 0x69427782f108ea 0x79440c48239042) (w 0x12dc00380050006 0x4642ab48258936 0x26c0e481eb036e 0x20942b087970dc6))) (q (q (w 0x162414685350a42 0x1b541b4833d0ace 0x15c441183df0762 0x128424d8045008e) (w 0x7c441085730a4a 0xc00280070ada 0x6960d284ef08da 0xbc41508421102d)) (q (w 0x6d408b822f09de 0x1e2429a8521036e 0xcf42b385890136 0x126c24f86d506d2) (w 0x20842b985250942 0x15840018005000e 0x7242b681a5031e 0x20742b541eb8dc6)))) (q (q (q (w 0x63c2c5856103d6 0x7c41c381a5031a 0xc00280070a4a 0x15820d2c56d0ae6) (w 0x6340c7858b0fc6 0x7ae00380050006 0x794146c1090aad 0x7a42c581990dd6)) (q (w 0x14001858903d6 0x7242928387000e 0x14ea0ccc5730ad6 0x6641cf81eb8992) (w 0x1c043858303e2 0x6942c28003000a 0x1592043c6e30ada 0x14543c441998996))) (q (q (w 0x16420d2c343011a 0x1c24d81cb0dba 0x7c62ac8003000a 0x16240e787450ab5) (w 0x7c42af818b0ac2 0x7c60018005000e 0x1b5228ac1e90dc5 0x1496250849b06ce)) (q (w 0x140c0f6828d0341 0x159c13f83170a5a 0x23425a84b706d6 0x14542c585890686) (w 0x21c0f885250ad6 0x1c00280030ada 0x62409e40878936 0x1ce40f6855a83e3))))))))) (q (q (q (q (q (q (q (q (w 0x126c25a84b706c6 0xd2c28e4087810e 0x21c2ca809b03a2 0x9fe00380050006) (w 0x15c2146c4750b49 0x156a1a5c46d084e 0x38c102450383e2 0xbec15840e381d2)) (q (w 0x8c21985028a2b 0x21c2ca8503803e 0x147600380050006 0x7c600f802303e1) (w 0x159a292c23f0e19 0x1194390452d8862 0x14fc22887988b4b 0x12fc265858f0b06))) (q (q (w 0x1c0028003098e 0x1e5e21985568dc7 0x16241f0827f0ad9 0x6e4120856100d6) (w 0x13b427780e9045e 0xd2c00380050006 0x21c2ca86e30b0a 0x147400380050006)) (q (w 0x6e60a68446810f 0xc5213fc3410629 0x75c285434b870e 0x14760f481ac8a17) (w 0x840118225035d 0x90c27846e3810e 0x84011851c903b 0x11b42bb451d810e)))) (q (q (q (w 0x7b409c48218232 0x6dc08b88210ab6 0x8c28e858b0396 0x7c00380050006) (w 0xe2c3f141398136 0x129c2c1858b0ad6 0x148409c84a50952 0x16241a387890a6a)) (q (w 0xf7c1f185730ada 0xc27883b907aa 0x4e61218007000a 0x8221c5c3d509e1) (w 0x62409b451d8886 0x15c4099842d0ab6 0x19400f802308da 0x158414681390b2a))) (q (q (w 0x4e600380050006 0xa3605d851d0709 0x14ea216c13909d9 0x159403583dd09a2) (w 0x13bc11c82410486 0x4e40028003000e 0x6642c24139885a 0x126418d442d8272)) (q (w 0x79c3cb431b8646 0x165c1b388008a3b 0x129400380050006 0x14d617f86d48a43) (w 0x12ca2b2c4ad0dc5 0x145439c46d58682 0x148a371c025003e 0xc8201ec20f007a))))) (q (q (q (q (w 0x841cf820f8602 0x7ae0f584ab004a 0x148e00380050006 0x138422884c70af5) (w 0x15ec1c386ee8af7 0x148c2b58353011a 0xc2c182170b12 0x4e42c28007000a)) (q (w 0x148e2b081cd085a 0x1b622bdc3570ab1 0x148e29186d98272 0x7c17d835f0561) (w 0x1e2c1954739804a 0x4b420e478b8966 0x84428e81a69003 0xc01185230abe))) (q (q (w 0x21c0108007000a 0xefc3f1451d885a 0x157e1a885588a47 0x16241a787390ae5) (w 0xc002855f0b1a 0xd0c2ac455f800e 0xeca2afc55f0ada 0x11c18f83230602)) (q (w 0x11602280250042 0xc29181eb0b2d 0x162c2ac8007000a 0xc003802309fa) (w 0x129426f8387000a 0x7b440c4047842e 0x11c00a8363096e 0x12940028003000e)))) (q (q (q (w 0x16142b084b50ae6 0x14742bf84a50272 0x1400386d90b06 0x1e1a023c42d0006) (w 0x7ae1a1875d0782 0x7ac00a83610e35 0x14843b7853b0b12 0x129426f8387008e)) (q (w 0x162c36c8583042e 0x10b428e857f09fa 0xc01181390b0a 0x11e2b08007000a) (w 0x2a605480ed0801 0x3b601280210635 0x4e6012801f0a29 0x111a18dc14d0899))) (q (q (w 0x534104432382e2 0x100621a85568783 0x1e22216c1230845 0x1b8c2ab45158686) (w 0x1486117870c8a3b 0x1112291c7970b29 0x140a2b0c37d05e2 0x8c40145038392)) (q (w 0x6b236cc047003e 0x21c01080230952 0xb0423484448047 0x1b8e178806a835b) (w 0x16240e981f10ab5 0x140c2bf80230b16 0x72400380050006 0x15dc39e855a8047)))))) (q (q (q (q (q (w 0x11c04384270866 0x140e253871283e3 0x156e1b187b109e1 0x205a0f8c1f10b29) (w 0x1c00280030db2 0xc296857f0802 0x10062b38007000a 0x1b8a191c1790645)) (q (w 0x1bec0df84ef02f2 0x14b60238087047e 0x1ac1fa816b04d1 0x28c19883cd0552) (w 0x7c00181c1037e 0x7e0238087004a 0x7c012c2330331 0x94023401f808e))) (q (q (w 0x2341a580a8804b 0x25c05187ff0ad6 0x8400f80250382 0x10040118047010e) (w 0x142c485650b16 0x66200fc0070006 0x7c1af80a30e2a 0xc3738401008e)) (q (w 0x14b407381c0803f 0x11c043823f0df6 0x7c35f82648043 0x1c542a9821701be) (w 0x144c2a180470466 0x842c284b30a8a 0xc3f885950046 0x16140cc8007000a)))) (q (q (q (w 0x1400185830042 0x4ba00fc4bf000e 0x156c25e40218646 0x11c11f81c10006) (w 0x161411f81f1010e 0x140018401003e 0xcea00fc047000e 0x78429140238546)) (q (w 0x1c002800303c6 0x28a00fc01f008e 0x1194222402581be 0x11ec0dc406b88a2) (w 0xd1c2ac40878812 0xe9c29a856d0ae6 0x28e19e80ed0956 0x114253857b0b29))) (q (q (w 0x1c00280030ae6 0x1562022c0a3067a 0xcf409c856706b2 0x1c00f8597008a) (w 0x1472051c003000a 0x28c2bf850303ca 0x140018597008a 0x7c19e8047000e)) (q (w 0xc2af801e8007 0x160f081c48007 0x196a003c1070341 0xca200fc1e10466) (w 0x107a022c32b05ba 0x109c2b8840908ca 0x11e001802d005e 0x28e140827d09ed))))) (q (q (q (q (w 0x3ca054c0030809 0x33426f40ed819a 0x1c2a083c4ad044a 0xa1a09cc0030a66) (w 0x32c102419985b2 0xc35b41a181a6 0xa0600186a483e3 0x13a154c0030d61)) (q (w 0xc35a404f8006 0xb76001873685b3 0x1c2a191c0030a55 0xc391432b8006) (w 0xd2e00187428663 0x1ea21acc0030e95 0xc3a9435f8006 0xea600183a8874f))) (q (q (w 0x1922200c0030e09 0xc35344058006 0x12be00184ae883f 0xba27bc0030b41) (w 0xc3df402f8006 0xb6001802c8a07 0xaa031c00300c5 0xc02f402b8006)) (q (w 0x147600187c480bf 0x182291c0030f71 0xc11140618006 0x14ae00187c68447) (w 0x1cca296c0030fd1 0xc1d645338006 0x14d600187ba875b 0x1ba22acc0030ff9)))) (q (q (q (w 0x1d409b40038006 0x242c4455b80f2 0x157e2d7800b001a 0x1596180881b0e99) (w 0x158e0d984610ac5 0x69e0d8849b034d 0x16420d8c1890929 0x16ec0058009001a)) (q (w 0x120c12084ee8acf 0x15b6091841c8ad7 0x15ce17d836507f9 0x137c26d82210661) (w 0xcc410f84dc8aef 0x15de2bb83ab0752 0x15ee16d80d3009d 0x15fe1b680330555))) (q (q (w 0x16160ca81970b21 0x86610c821b009d 0xf0a10dc14f0895 0x62424743c389ce) (w 0xabc15282b089cf 0x162608b8420854b 0x156a2c5c36103bd 0x156e02087450226)) (q (w 0x172a0ccc2710331 0x1b442eb81bb0a0a 0xa1e13882868a0b 0xa222d0c4970969) (w 0x9d4155427184e2 0x156c2d942758cfa 0x1d9c20c84170e9e 0xd8c13a42ab881a))))))) (q (q (q (q (q (q (w 0xaac2eb84290b86 0x1ec03a804304e2 0xaac2eb42718b42 0xda42e182870852) (w 0x10e2d0804304e2 0xe342e983c90b9d 0x16c02c805d0722 0x177c204875084e3)) (q (w 0x2f410342758086 0x176c2638760850f 0x10e02185df04ea 0x1e4a13ac3990769) (w 0xdac2e187810da2 0x114426b42ab83be 0x5c05644178ed2 0x42400080c30a0e))) (q (q (w 0x68c003827d0146 0x264046875d062e 0x161c03685550b5e 0x150c28b86e7067a) (w 0x82c21885450a26 0x6c194841709be 0x100c1dc81df067a 0x177c03d807704ea)) (q (w 0x77c19e84b30556 0x1be2000c2ab0bbe 0xd943ab4007867a 0x77c00380010b8e) (w 0x16da000c2ab0bbe 0x105c26f8001044a 0x177c0ef875b04ea 0xaac2ef852f0556)))) (q (q (q (w 0x1e161837c8003 0x173c1e2875907fd 0x16c02c805d0986 0x42f1807b00ee) (w 0x177a00bc0850b96 0x5e2e580170b16 0x11406a844f0785 0x26c3c481670d66)) (q (w 0x1ae2022c58700da 0x78439e406d861e 0x26618684a2810b 0x1bf2051c0010971) (w 0x178c13880ad8eba 0x16bc00b83430002 0x30e37380a30bce 0x30c20183870159))) (q (q (w 0x1e2419485bb012e 0x16bc1a1807b00ee 0x1b9c05185e7002e 0x2b62a0801b0a86) (w 0xfbc2ef81d10089 0x150400d83750d52 0x16ec00b85af0686 0x1dc20183b50df6)) (q (w 0x179c05683b900f6 0xee4201803f0146 0x11603d8077015a 0x16ea056c34309fd) (w 0x2b429887890e92 0x100c2e183b904e2 0x1ec03b803f06d6 0x16bc1a180010bc6))))) (q (q (q (q (w 0x28c2f381df002e 0x177c35584b28003 0x5c1a180450002 0x605185e70b5e) (w 0x77c1b383650ee1 0xa8a000c0010b8e 0x1e142e5401784e6 0x12dc0f6869e807f)) (q (w 0x11625f85e3094a 0x2342e186ff007d 0x12d423285af086a 0x1bc43f385b30ece) (w 0x16402e84a50a9a 0x12e402285d700b6 0x1161b48708807f 0x24203bc03f0b8e))) (q (q (w 0x129c3bd40918022 0xfc2e380770b86 0x12e41248726807f 0x10cc213873a80ef) (w 0xfc2ef807900ea 0x174c3be85ae8147 0x1f9c01f85df0002 0x17402d805900ee)) (q (w 0x119420982ae8003 0x26c2e58721052e 0x152c09b811709f6 0x1ec03c8075020a) (w 0x42a086a90086 0x109c2eb84330b66 0xfc2ef84310b86 0x10e2d780a30b76)))) (q (q (q (w 0x25c04d86db0b95 0xd40ca820080f7 0x45c2df81370226 0x6d40db822f0462) (w 0x1d7c10585c700f6 0x16bc0ec8043033a 0x16cc2eb85c30b76 0x10cc21384310146)) (q (w 0x150c2a085170d52 0x177c03b87e70002 0x164020805d007e 0x603c807500b6) (w 0xfcc2f3403f8976 0x141425a40418002 0x1e0c00085e7094a 0x171c020803f0bae))) (q (q (w 0x175c25a87828003 0xda43c140438956 0x175c1b785d70086 0x60208001007e) (w 0x119c01fc23909dd 0x10e08e81be8083 0x138a02cc3070dc9 0x43a02dc4ad043a)) (q (w 0x85c26f405d81ee 0x1de005852c80eb 0x13da03cc0010d59 0x4004800d0016) (w 0x96041802480f7 0x15c2051c6f700f5 0x40058009001a 0x30e2048804815b)))))) (q (q (q (q (q (w 0x5a06ac083100d 0x5c428c401785ce 0x47623b865c821f 0x4a20b3c4110435) (w 0x11c42b64129881a 0x68e24e84ae833b 0x167a0ecc2f10f85 0x127c3c841df8aea)) (q (w 0x6960e581a48437 0x1e3a118c4e50a01 0x66c11842498326 0x1de00080768463) (w 0x39434e427182f2 0xabc168828884eb 0x242c1427d855a 0xaae000800b001a))) (q (q (w 0x13ba149c2930ff5 0x11f427642ad88fe 0xab218bc3e105a3 0x134433c424f849e) (w 0x11cc27683dd0653 0x8e412086450556 0x19e21b2c4a50486 0xaac1ef836f899a)) (q (w 0xbc423384750d1a 0x12941b284ef09e2 0x125c0a683a686cb 0x6fa1dac0010936) (w 0xe3433841218242 0x15621c6c7a30cb2 0x2fa1e1c0010012 0x1241db43f38106)))) (q (q (q (w 0xdf406580be87ff 0xb1a209c499070a 0x10a430e4417859a 0xabc13687408833) (w 0xff40f680330562 0x417d836b097a 0x129425f862684db 0x7b425e444f8952)) (q (w 0x180423fc36b08fb 0x1884214842b0c3a 0x120c3f344af8952 0x18a225cc2f107aa) (w 0x12bc25c84bb897e 0x12be25484a50c4e 0xf5427782410fcd 0x12bc227862907a6))) (q (q (w 0xbb403c444f8952 0x3a424b841d0836 0x12942608626895f 0xd8419944b98952) (w 0x13ee1b1801689af 0x189c1ec84c30c3d 0x1f9a27fc4a9094a 0x111422382e902e6)) (q (w 0x12a425c8623092e 0xa242bf450581d2 0x9640c48013097a 0xbb417187b303b2) (w 0x125c11c82410fce 0x12a425c8623094e 0x13fc00080e9089e 0x188c277850508a6))))) (q (q (q (q (w 0x189c25d84a90972 0x7020ecc4a9094a 0xa2624d80e701d2 0x12e431184670975) (w 0x12a40ec84a50c4e 0x126c24c828c83b3 0x76420a84ba851b 0x129431384b90c46)) (q (w 0x39404441d98952 0xea419184e085c7 0x123c246818705f2 0x6243d9444f8002) (w 0x3a4070837e8973 0x13fe0e886188977 0x106a282c0b5040d 0x37c1f9450785ce))) (q (q (w 0x4c15f815287e7 0xb9c13982c4857f 0x10440b981508a33 0x14fa0a8c4450892) (w 0x40058009001a 0x29605280ea8a5b 0x3ae33b84c90d25 0x14be25f84c90cf1)) (q (w 0x14bc34a84c30cf5 0x152e1ce83828a5f 0xfca2a6c0e90f59 0x9d420e43f38196) (w 0x9d600081c30842 0x1556000800d0fb1 0x15660008281088d 0x69e0b18161034d)))) (q (q (q (w 0x1b3a10cc0010431 0x156e00083dd07be 0x15b6000800d0fa9 0x13a0afc15f0225) (w 0x15c600083a1073a 0x34005802f0845 0x15d600080770012 0xa5623782950845)) (q (w 0xa020f8c00103e1 0x415442818002 0x13e000804e8553 0x9a2bfc0010d39) (w 0x401940278002 0xb6600082d88067 0xc8a16ec00105b9 0x419543238002))) (q (q (w 0xcc600083308657 0xd621a5c0010695 0x429343598002 0xd7e000835e8a4f) (w 0xea21d3c001074d 0x420043a98002 0x101600084048803 0x22006c0010019)) (q (w 0x400540098002 0x1476000851c8017 0x14aa111c0010445 0x4299452b8002) (w 0xeb600083ac8a67 0xa29ac0010a69 0x405440038002 0x15de00085768153)))))))) (q (q (q (q (q (q (q (w 0x183a000c0010af5 0x47c304457b884e 0x19a41828303002a 0x19ba2c3c2ff084e) (w 0x161c20e846d0992 0x199424e84270cd2 0x100217fc2ff0602 0x87c0274587843e)) (q (w 0x84c027458b8442 0x52c005459f842a 0xe2e121838a8297 0x16be26784cd0c75) (w 0x43a2d9c21f0f4d 0x127422685b78b36 0x2d415d804e8b77 0xc043a685bf86fa))) (q (q (w 0x16fe2df837e8b87 0x13ba2e3c1250385 0x11440a945cb8486 0x6841018169032a) (w 0xb6c0ae804f0196 0x65c1cc80c08ba7 0x81410086bf01ae 0x99c066804f02b6)) (q (w 0xf206bc2db0ba6 0xe441c9838f0216 0xf63f1875f034a 0xaa085c2e10541) (w 0x521c7c40d0816 0x5600680090016 0xa7414f8009005d 0x62c0ee873c8727)))) (q (q (q (w 0x11ec23c83c283bb 0x8ec1e181c288f7 0x8f403c818b03b6 0x3a40bd800a8ba7) (w 0x342c945d785e2 0x5b424845938012 0x124613a808482db 0x12422edc32309c1)) (q (w 0x80a248c12503c2 0xa7421245df8466 0x27c11e81c68bc7 0x182613884208bcf) (w 0x1812307c47509dd 0x64409c46058866 0x5dc09641398326 0x187614b84228c33))) (q (q (w 0xf0a324c47709e9 0xe0a32cc46908d6 0x196e18085650a52 0x8ae115845d0f49) (w 0x1a2c9c00b0b25 0x8642824007861a 0x634223845306be 0x13c15d851c8a0b)) (q (w 0x886110804e8cfb 0x1a7625f84c10d1d 0x1a0234fc40d0945 0x1a9634a866d077e) (w 0x1a9e25f84c70d19 0x3ee21280fb0945 0xe02355c0c7017d 0x1a52356c0e901c2))))) (q (q (q (q (w 0x5cc22346b18d4e 0x132c32246b582f6 0x1a7435846b78f6e 0x181e21586068d3b) (w 0x1ac6125824d0015 0x1820a4c1490205 0x1a3235cc30d061e 0x1b3e3e08645099e)) (q (w 0x1a3a355c07f0d55 0x1902368c647099e 0x1b4636884cb098e 0x1b66186830f00c5) (w 0x140a088c11102c9 0x1b6e1eb800d0012 0x1b8e294826f00c5 0xdf2372c0d50675))) (q (q (w 0x1b6a371c06d0dc6 0x14a41c246db860e 0x94a374c06701c2 0x5ec0b646f980d2) (w 0xd4c1a085f282db 0x17ce03386f886a7 0x6be06880d3035d 0x1ba21cdc39b009d)) (q (w 0x51c22546e981d2 0x1bf60f481aa8df3 0x2fa37fc6bf04cd 0x10d430947058012) (w 0x1fb402f47098c9e 0x2e605880b9009e 0x14a2385c0ef1025 0xc643a0471385d6)))) (q (q (q (w 0x1c6e21386868633 0x17b2391c4270159 0x112a2f6c1cd03ae 0xaa399c44502ea) (w 0x4a427b407d80fa 0xf74279412980f6 0x31239bc5290e26 0xd4c2f840c58192)) (q (w 0x197c1a185fa86a7 0x121a1c3530cd6 0x15821a9c02b005a 0x20c01545618582) (w 0x1dc1e181c48107 0x4e609c84a2838b 0x2a1f4c06907d1 0x53c10441498292))) (q (q (w 0xbb417884248be3 0x17c60ca85f0884b 0x7e61c181f90895 0x3232fc1950efd) (w 0xc343fa85610e66 0x193c21486848ac3 0x1ce60c182668cd7 0x1cee1e383cb0019)) (q (w 0x1cf61eb83db0019 0x812299c4a50a65 0x56422547418b3e 0xbc01583388e87) (w 0x3405d83848673 0xbc14c8749861a 0xe1405e8143027e 0x5cc0a94143860e)))))) (q (q (q (q (q (w 0xffa14cc719040e 0x20242b843ff809a 0x1ce611a87388e33 0x8e00683c30045) (w 0xe6a1dac46b0769 0x1ad43cd439b872e 0x6e623581b88e97 0x16322c2c18f0b09)) (q (w 0x3400480150692 0x242b643498016 0x126c00182028adb 0xeda3a7c49b1012) (w 0x15c41cd80d3059a 0x1b44048203070a 0xadc0274751817a 0xc341bf837d016a))) (q (q (w 0xa1e0cb82868ea7 0x1d323abc3dd0a1d 0x63c2ef47598ae2 0x19c1e582768bbf) (w 0x274147802e84ef 0xe561ca8572851f 0x1722b9c21709c1 0xb642df405d82ae)) (q (w 0x1d760a3804e8eb7 0x1d722cec40f0b39 0x1d861018201016a 0x8863b085b30441) (w 0x16b23b3c0090aa9 0x15c42e1435786ae 0x1da60cb87508b87 0x88e20881950445)))) (q (q (q (w 0x8241ed814d0011 0x2f40cb87510e1e 0x2d41c24771860e 0x6b40dc87488ef7) (w 0x220dcc40f0586 0xb8e0cb875105c6 0x1d4615d80d1009d 0x166a3bec2bb02cd)) (q (w 0x5923bfc40f0586 0x1d82086c10d028a 0x64402141458b3e 0x167c11a82668087) (w 0x1666006859882cb 0x1d8622e822709c1 0x1e0622882bb0bb5 0x7e439982290e09))) (q (q (w 0x1e0427083830fea 0x126424b8451035a 0x196c10741f985ba 0x136c19885270192) (w 0xe7c25583590fbe 0x5ce0b982028453 0x81a1acc0e90fd5 0x114c3be4527832a)) (q (w 0x8d437f82028cb7 0x7340da4781842e 0x1e0e05e8062836b 0x1e1616c818504c5) (w 0x1ac400680090b2d 0xc342ce4787849a 0x1e3e1ec84ec8b3b 0x158620782c30ac1))))) (q (q (q (q (w 0x155600484330aa9 0x1daa3c8c0f10805 0x1c623b5c705001a 0xd04336437986f2) (w 0xd7c0d647198cc2 0x1d34355820e835b 0x1aae1668384841f 0x13ca3b4c30f0ed1)) (q (w 0xaaa279c4750482 0x14b23c9c2410486 0x1e5e0bd8243098a 0x13a2cdc2c10b35) (w 0xbac16340c98192 0x904121856c8f37 0xdf41f983848f47 0x1944217861487e7))) (q (q (w 0xdf400b86e48f4f 0x18da3d4c30706fe 0x20404947ad8852 0x1836215860c8103) (w 0x5840d380810351 0x1fbc112872705b2 0x206252853303d2 0x3ca0d3c5010c7d)) (q (w 0x6143c2826b047a 0xe941d181e50646 0x10d430b41a985b2 0x10ac0d347b18ca6) (w 0x1a523dcc5010c06 0xb4c24a47bb8d6e 0x34c066826a8f7f 0x1efe16d87be8f87)))) (q (q (q (w 0x1f0e3df87c3076d 0x1cbc0d347c58312 0x1fc0638092834f 0x31e3db87ba8127) (w 0x12c16680bf06fd 0x2400684130f36 0x13c412180bf8932 0x1e5c3c944138eae)) (q (w 0x31c27684f10eae 0x1e5e3d6863e8e5f 0x5dc24983fb04d1 0x4f407a813302f2) (w 0x1e82099c1890276 0x57c089826b02c2 0x62409d813d01ea 0x44e138813a81eb))) (q (q (w 0x1cbc0b0c4a505b9 0xcd4147833282ef 0x13ec19d417986c6 0x109c321428f866a) (w 0x13ee213868887f7 0x132c34584150d25 0x1e8c278472f899e 0x58c000479b8eae)) (q (w 0x1ade27286b68003 0x14aa15fc069057d 0xc042a5452b8822 0x1dd620687748a97) (w 0x35a0a4c1950291 0x103407d40d789b2 0x4e6255813881f7 0x1e1214cc18d0531))))))) (q (q (q (q (q (q (w 0x5fc3c044d98002 0xb8e05e82e282ff 0x1aba01ec1cb0079 0xf6c36d40d781ae) (w 0x6a61cc81a88d5f 0x190a36dc2f70e49 0x165a392c1770e5e 0x2c2c6472f8016)) (q (w 0x1cba3c0c009001a 0x183a397c009001a 0x7e415547858482 0x133c10683870b1e) (w 0x3400481a50fc6 0x8fc0e247a18016 0x1cbc3d0856703c6 0x1e142cc80150abe))) (q (q (w 0x1e861dc83dd07be 0x1e262ff87890c69 0x17fa2a3c4c50a8d 0x1e842a347ad9016) (w 0x1e1429647a182c2 0x19143db83dd07be 0xab2296c1610f42 0x14b439242ad8482)) (q (w 0x1e8626586888a5b 0x1b7e24986df091d 0x1ecc1f680e90f39 0x11f23ddc1ed0312) (w 0xa9207ac1ed01ea 0xdac17d847d0066 0x151e1e48546854b 0x12f23e3c7250a5a)))) (q (q (q (w 0x101e1b5840704be 0x18da3e3c1610f8d 0xc8c21482d5080e 0x12941cc85330ede) (w 0xf243e386470d6e 0x18fa16ac7250a5a 0x14b41e482d50f42 0x1e8c30742d58e4a)) (q (w 0x1a4a203c3dd0ab6 0x190c39284070996 0x1e143f3452d85aa 0x1402307c3dd07be) (w 0x5dc30d860f0f76 0x26c28f460f8e06 0x17fc3c48119039e 0x183a08cc6350c2e))) (q (q (w 0x101c3cd41cf8a5a 0x147e2158612880f 0x190a203c1cf080d 0x73c20386930996) (w 0x18841528418839f 0x5da203c177078e 0x6b2040c0810a8e 0x26220cc2c10ef6)) (q (w 0xcc426e4099881e 0x1d41d183a50b16 0x183e12587868a8f 0x1d2230dc2c30899) (w 0x63c3bc46218586 0x1cbc1ef84f08d6f 0x183e19687570c1e 0x1c961ef824d09e1))))) (q (q (q (q (w 0x1cbe19687570fce 0xcb43ab87250abd 0x6fe0c781be8edf 0x6f23bcc80902a5) (w 0x341e185670b0a 0x53428241bd80ee 0x196c10c458588d6 0x11a400580bb040e)) (q (w 0x10440a785850a0a 0x1c9400a4219831a 0xe0a282c32d0eae 0xf22c2c2c10db2) (w 0xf628a85310a2e 0x14562f086330bfa 0x8432c87bb0519 0x1df436e84970cfa))) (q (q (w 0x514025804d08a6 0x63c0f181bf0382 0x8625881cf0466 0x189c2c086a50a29) (w 0xcfc25f81188097 0xefc40741198de2 0x7bc02586f10232 0x840b084b1039e)) (q (w 0x464378860c8233 0x46427c86068233 0x1a1a08cc4b1039e 0x9aa0e0c689097e) (w 0x12410980bb01e6 0x1eec3e185bf06fe 0x3ce0b0818903da 0x7bc02584bf101d)))) (q (q (q (w 0x70408c849901e6 0x12c40e781610042 0x46424c80f30c1a 0x12c40e781610382) (w 0x46424c80f30c0e 0x58425881cf0382 0x1dba010c1610d3a 0x6f42cc83910fc6)) (q (w 0x1cbc39282ab0772 0x183c3c2875709e2 0x12c40e780210472 0x3b2010c70302c2) (w 0x12da025c26b046e 0x12fc33640f38932 0x1414010866f02c2 0x8625881cf0042))) (q (q (w 0x466015802d0385 0xc1c199801706f9 0x70606a8384837b 0xc1c199833504e6) (w 0x25606780948387 0x4860c782450241 0xf5c1ed800b0d5d 0xcbc03b86b6851b)) (q (w 0xdfa19fc3d707b6 0x70220bc385082e 0xc1c1998335002e 0x794090833e8383) (w 0x7960f28121051a 0xe12146c1950fed 0x1a1a19fc3070dca 0x11ac18d45058f4e)))))) (q (q (q (q (q (w 0xc6e20782c30e7a 0x1a1a0b9c173040d 0xb6c0d845158852 0x2d40d483b705a6) (w 0xd4c15e838506fa 0x794090804300ee 0x8cc12481bf060e 0x840f18715013e)) (q (w 0x129406b80748087 0x82435f826881af 0x4bc090c16b02e2 0x6fc18381f701fa) (w 0x10c0c781e30042 0x49c005412f8466 0x1cc41b181790526 0x841838715013e))) (q (q (w 0x10c119812f03c6 0xf5c09081c48087 0x27c0df818f0086 0x8cc01081e30e2a) (w 0x13640c2804a8087 0x14cc10b807505b2 0xaa025c1ed094a 0x2d41c2828f0586)) (q (w 0x1c3c0114121876e 0x1dc405e8237046a 0x54c16687408047 0x19405d805f0e92) (w 0x1f143d4412780ce 0x840f6878c825f 0x12c0f68043025e 0x57c100404b8042)))) (q (q (q (w 0x1e403b81710236 0x624013813b027a 0xf5c1ed878d03da 0x7b4378849b0096) (w 0x1ea2025c7450042 0x46e01083070242 0x114c19f81b9005d 0x46e010811b0576)) (q (w 0x5ca011c3070045 0x40c37281310006 0xa3420c81150546 0x654208814f0432) (w 0xffc011811b0026 0xe01083070f52 0x8e2ab84350b19 0xf5c3b882350011))) (q (q (w 0xa34011410387b6 0x2c11a83b4822b 0x40c08a80230237 0xc1eb83db0636) (w 0x12c0218021060e 0x8d4171400382c2 0xc1c19c807d0ee2 0x3c11b80a08097)) (q (w 0x70c06a804b0e9e 0x12e18383350526 0xc6c081811b0a05 0x1c0402583d707b6) (w 0x84183800306c6 0xcea001c1610086 0x15a015c02f0056 0x10e2bc85a30bb2))))) (q (q (q (w 0x24044809502e5 0x1a72025c197017a 0x1d9a001c1610006 0x1f63c08057886a) (w 0xc3788703034d 0x44a04ac0210e02 0x7b40c486df004e 0xf6c1eb81a70143)) (q (w 0x12a4010800302ee 0x11f43dc4103812a 0x254254810306c6 0x5da001c0210006) (w 0x8400183d9103e 0x861cc80748007 0x25603280670c41 0x2ec3b485f100bd))) (q (q (w 0xe6c2df4095812a 0x18a40d285fe8207 0x44e331866f0c6a 0x11f208ac39b0ea5) (w 0x3d208dc1ed0266 0xf2c03e40f5804e 0x98425b4121878e 0x4be0c3839b0806)) (w 0xc098c0f50e61 0x96c1cd84028267 0xbd41e38493030e 0x57e04986a0827b))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15906611389),(1,1121522766086627540),(2,855784545857093782),(3,1058467972988494019),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,963883581633183830),(11,126457461932231),(12,572023679035572229),(13,3383639),(14,1062978720179691721),(15,127006143865001),(16,1139544861244612795),(17,900826589377609874),(18,14362566807),(19,1638537),(20,106663500726409),(21,8191322758108666937490),(22,106663836401810),(23,109414427410578),(24,129208120066218),(25,1376393),(26,12080996517),(30,16118796210822106865371530018479538180),(31,17114710203),(32,17114685627),(33,579387977797812130688010534940),(34,16711852233),(35,1058452575932792953),(37,4442372653252579254679502236860563),(39,13691617436),(43,927837192025522249),(44,1148538315932745878),(45,1139540462862295221),(46,11476992165),(47,106663500832914),(48,106664373272722),(49,113812473921682),(53,1139539913844998346),(54,999920078253678739),(57,4464548966684518973457),(58,139104597278907),(59,113261375971486),(60,113262516822174),(61,8781690634858308944030),(62,927851486079418526),(64,75263934292248714534101051),(65,106663500800151),(66,1040435979809603753),(67,1062978720179380399),(71,959367887847833757),(72,107214464581781),(73,14228349077),(74,76170997605355808047456415),(76,1099007516393103538),(80,9187487468287008514206),(81,8781690634857973399710),(82,549710061984640715829470773394),(83,117659959279767),(84,139104597401825),(86,1035941175671111782),(92,589330793994154389098380648603),(95,4969782158963789453864592683155614),(97,127008827916394),(98,104465953955995),(99,17047716026),(100,112162871017627),(106,12215083159),(107,139104932577467),(108,103365905473687),(113,1004406083547381919),(117,139654621511800),(118,123160134688926),(121,16711835832),(122,1121520015696625833),(125,9003083091689262858403),(129,71032693937112161206100140),(131,139100368937117),(133,963885232645791938),(134,71335294173751263377039523),(135,102266125508775),(136,584364524697841972512619298978),(137,628938225310561803659136188476),(138,8302034752696185479340),(140,7158165463548002844818),(141,9187514500328925241480),(142,1148547113099509926),(144,8302039256296148287656),(147,38884422118876493016637470964534468754),(148,589329282504779927391449628818),(150,819750800968704162),(151,75264635295550613034238129),(152,1121522766153580724),(153,9187514497032403878068),(156,9335070431924901658807),(158,1071980421070839999),(161,549711574064342531236320092331),(162,8670956115124821647538),(164,68311909709049317496742046),(165,1058459173606678686),(168,71939794188730202729169068),(175,954867587158024341),(178,918837140133372064),(179,1062978718233223331),(182,129756332286127),(185,846779546229661850),(187,136904097620154),(191,9335061410429848117417),(192,140201692618921),(204,130307363242181),(206,127008761045161),(207,27808540860932401333182484),(208,995399983804268701),(209,8375794705192021311634),(210,28412966877251568434323481),(214,1058470171944542364),(215,9003006503005659103389),(216,15839396009),(218,11437526295343385714710),(221,140204713124055),(222,69521425973122233628549320),(224,69521425968616984666505398),(231,69521499755592179791642744),(236,16712114228),(238,1040435979809628329),(239,569483248557709473859642834972),(245,314464578630037007611051024409),(248,1139541013624758459),(251,1099002567986733239),(252,139103993299163),(263,604181842671807983931708883102),(269,71939757218683061540380835),(272,76473229046740420121813170),(273,1071985916682657955),(276,16980336853),(277,16980025517),(280,1008898684031033397),(295,140203504623791),(296,140202162446495),(310,1121520017173283017),(312,131405465313438),(314,69823804871354847736512678),(315,70730462473201304254800026),(318,7969948313477736579208),(319,12544330956260780974100),(320,139104127639708),(323,986391685037899923),(324,1103504516601798815),(326,1099007515789058211),(330,127007486189734),(332,70729097265500169176367258),(336,963883583378350274),(338,9187514500331073028297),(340,8781708649255677542556),(341,1135020367473262716),(342,17114685615),(351,932356736383549611),(357,13624737989),(360,140203504943311),(362,616563660879385009243066138677),(364,139103053766828),(366,16980541659),(370,15839387824),(382,1008921229322191048),(383,117112149319766),(393,1697907642959831108),(395,140203504885967),(396,134705007075522),(401,16980213949),(404,138553095847995),(405,2072789),(406,17114292399),(408,16980484252),(412,8191327264457073377426),(417,136353804877913),(420,64685132308756622771953753),(421,1067481769648562348),(425,7158192485145163088018),(427,66526963769361),(428,122608164405407),(429,1040453574143418569),(430,140203505017054),(431,15906726044),(434,140204444655740),(439,138553095848043),(444,67405768890801585246396594),(453,17114603679),(454,1008926177526521949),(455,127008827957394),(457,8523364145386782736542),(458,1013431976647631049),(461,123709890977964),(467,71939757254703061325463722),(468,139103322218668),(470,16980467925),(480,8670825501388973662362),(481,113261375897751),(487,140202833797310),(498,1144037465621479638),(500,1144037465621446831),(504,1135044011670601782),(505,8191340772507713486999),(509,136351924936762),(511,1135030266232471725),(512,139103053717676),(514,1139544858694189232),(515,616563661100768457225229729844),(521,631423475560592967841963524270),(522,17114685662),(523,70730351788228314702299290),(527,139104597016737),(530,1040455773703495846),(534,1071983718196175017),(542,15033917536),(543,15772475590),(544,72241988714110318246510746),(551,139104194756833),(573,1076489519061254295),(574,16711876777),(575,136904298799273),(584,1040455771018903721),(599,1103512766093451455),(604,14966972585),(605,990912328639176863),(619,9187491980683735875782),(627,15973843113),(629,846779546229530778),(633,17114579119),(635,8781690634857503539346),(636,116560783286356),(637,139653412798585),(638,136901748498596),(639,6715425557287482589209),(640,1144037462735388731),(642,1135033563357708412),(643,1071983720075485387),(644,2810197),(645,544982288182976537),(646,3514711),(647,17114579151),(648,103366241099936),(649,3514649),(650,138553901154377),(651,3416373),(652,119860459299015),(653,8670969634171383210138),(654,1071985919098699932),(655,136350717116519),(656,17114652735),(657,76775054691294352141205650),(658,17114652855),(659,846779545692692634),(660,128656686538949),(661,1071985916481134748),(662,69521315265632343302275125),(663,17047716058),(666,1139544861915447452),(667,104465752727712),(668,73752592523266994365243547),(669,981891382267494490),(670,1697908742471475270),(671,873800593164091450),(675,139104597270715),(676,1062978719374139562),(677,986405430141468826),(678,1004406083547447455),(679,3383679),(680,16643334161),(681,139100771770522),(682,927837192025522297),(684,9335124487216131555484),(685,9408956492909703970936),(686,17114652894),(687,113261375897624),(688,1062978719441445059),(689,767592648161838610342289539127),(690,990912328840634522),(691,927841590474686518),(692,127008761372879),(693,17114652847),(694,1117005968963780728),(695,104466222612649),(696,121510733455532),(697,139104060407995),(698,1071983718733037726),(699,139104597319867),(701,15436415097),(703,131404995747998),(705,1135013769598091388),(706,8670960626971926872218),(707,1139532216055341243),(708,127008761233447),(709,139101912670395),(711,1053948976305422442),(712,873798394140835894),(713,1144027566728003710),(714,1116999371088609400),(715,954869784503271508),(716,1008919577906888800),(717,8781708649257691111597),(718,1058466322244468931),(719,13691756731),(720,16711966936),(722,1058472921193439433),(723,136354475982937),(724,67707741978670179422249049),(725,123159664599129),(727,14631256171),(729,9335110951675620638893),(731,71939757254709658328064167),(733,8781708641010212880551),(737,8670969634171584471212),(739,8523224525002509721750),(741,17114710175),(743,981897980142665818),(745,113262516953269),(747,131406606360739),(749,139104060408012),(751,103366643867802),(753,8781690634858913095846),(755,968374537145335967),(756,756671261677363240),(758,100063678767157),(760,1058450378587398298),(761,1144028117624897718),(763,981884780365406231),(770,13423149177),(772,8818584123005728243870),(780,860287595661549730),(781,8781708649257691013290),(782,1071983719337238694),(804,1148547113099706558),(810,68010268694084402667577494),(814,1071985919434211494),(815,1058450378654703779),(819,1144037465285902431),(821,136354878521464),(830,8781708649257690824860),(831,15839396013),(843,1117015867253227609),(844,1040440377856123049),(845,8523413693780588945577),(846,17047716074),(847,1099005316765728931),(848,104466155479194),(849,9408897944465281007823),(850,9372081019710214209631),(851,16913350783),(852,3383607),(853,8191349784655307579546),(854,990912328102305951),(856,1148531167496462499),(857,11437373172956122243097),(858,1062978719843868847),(860,120410684645538),(861,15503581347),(862,1099007517198532786),(863,15033704603),(864,1139541563380875466),(865,544759813722670512407171031194),(866,139104597156043),(867,1071985917487964323),(868,8191322758108935610527),(869,9187518998432269516950),(870,136905574064343),(871,16913350842),(872,17047568570),(873,968391031363518614),(874,1693419986183954488),(875,1040455773166575782),(877,139101979877552),(878,16712106167),(879,1071979870442553520),(880,16711950549),(881,579423041886100376784526074018),(883,3416405),(884,8634062630276407222431),(885,29319845709401078253256729),(886,16711606451),(887,4464526445387645911060),(888,16712106153),(889,101166412513416),(890,136900540416136),(891,1071983720075485385),(892,8707921672961711890605),(893,17114579127),(894,9187577530382676279444),(895,1008910782753538203),(896,136905573982409),(897,2039989),(898,7600896323567142273179),(899,140201625723056),(900,136352864993400),(901,1013430876934578335),(902,17114652862),(903,1058466323385409690),(904,17114603727),(905,131407344656581),(906,102816686727318),(907,8781713157805590323373),(908,9298122900026426335321),(909,138553901154425),(910,127006882062499),(911,128657827389637),(912,1071983720075550921),(913,1035941175671111801),(914,140202430914719),(915,16980345013),(916,8080529691030267969683),(917,13893198000),(918,8191322758109673889942),(920,15436677288),(921,1062978719843958959),(922,139104597278877),(923,9408893440314823975102),(924,103366643802272),(925,1013432526403297454),(927,127007553093807),(928,918838790138970266),(929,8707921672961711906989),(931,8523224525002375504008),(933,71335294344894647226482863),(934,999920078253891738),(935,9039904515644231999642),(936,8670965130571285889173),(938,139104597401788),(939,17114554575),(940,999919528095088794),(941,76473229060259466683310252),(942,1058458075168858268),(943,11363577186163292930073),(944,16980345005),(945,129208120262822),(946,130856984846512),(947,927837192025522216),(948,9298158932676165722259),(949,38884422113922013366774196199052525724),(950,14631256189),(953,8781690634858913194150),(954,1071983718196240547),(955,70730351788226115544768659),(956,579413369261873683508621492378),(959,1071985918628880557),(960,927851486079336520),(961,8080606256072827879579),(962,2089135),(964,103372529342764646612533335),(965,4464508430438373982230),(967,140203706245335),(968,1013431976714698909),(969,1148556457270567036),(970,855787295844130979),(971,126457260490810),(972,139104060137651),(974,1004407182857732255),(975,15973589168),(977,1148554258247311480),(978,139104060145845),(981,1013431976714674336),(982,102768066180737060724973621),(983,7010609527555859161247),(984,139651399876734),(985,14966972592),(986,1099007515990450354),(987,17047175293),(989,9372067508911936815273),(990,15705260157),(991,14832738480),(992,15704998013),(996,139649252049017),(997,14631256191),(998,981902375034560607),(999,102265856663610),(1000,139654621102206),(1001,119858042708058),(1003,136905574064329),(1005,136354072313897),(1006,136351924568105),(1007,139104597401820),(1008,1693419986250801193),(1009,240188780772717486579110027289),(1010,119860189937705),(1011,927840490963058740),(1017,12080865429),(1018,990912328639266975),(1020,1144037464950333535),(1021,1103503968993730758),(1024,71939609680746072730042530),(1028,855786745484386458),(1030,8154307660125851435165),(1032,139653413142654),(1034,1013428676904665224),(1038,17114579103),(1039,17114579131)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2176902 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24c103811b00b9 0x6ac0af8233004e 0x63427e821103d2 0x1e5a02ec0030266) (w 0x17416a84070102 0x1ca202ec0030962 0x6540304081832e 0x172049c173050e)) (q (w 0xc36680030fae 0x12a407a800280bb 0xc136873100ba 0xa9425481308237) (w 0x174001811b078e 0x2ec072874e8237 0x80411981c08263 0xe5c1cd859f0286))) (q (q (w 0xf1424d81bd002e 0xf141b084d704da 0x17424c80030236 0xb541e28176802f) (w 0x12c402e81d9002e 0x10a405640038006 0x10741778420802f 0x46e175850680bb)) (q (w 0x4ce21082710835 0xbc094c6090251 0x254043800d0016 0x5d420e40878ed2) (w 0x1034015414382e2 0x2c015415f8816 0xbc210402b801a 0x12fc3464161805a)))) (q (q (q (w 0x17f40d2862682eb 0x5de352866d0c66 0x146a0bcc4a50a8d 0x1ec27b80b50d72) (w 0x254043846506be 0x9cc01740878ed2 0xdf41bf80bb0266 0x60c23886de812b)) (q (w 0x49c099800d0522 0x584186809507fe 0x5e43b48003010e 0x12dc12f80a4810f) (w 0x2ec3a782030dba 0x21c0ca86bb0016 0x2960bc87690006 0x103406184c10b05))) (q (q (w 0x3cc1be40c38816 0x123424982db04ba 0xb8403187950b3e 0x17408d841b0536) (w 0xc06180a508de 0x1d3a02ec1790ed2 0x1aec34f800b0176 0x57c2b48087032a)) (q (w 0x5e43b4805d060e 0x15fc20e405d8006 0x58203cc13300f2 0x1dda043c30d061e) (w 0x34c14340a58d56 0x1e2079c3b702a6 0x49e02e8003046e 0x106c1c2829b0f05))))) (q (q (q (q (w 0x21c093846f0236 0xdb425e415f8006 0x106c085849304b2 0x19c23785690146) (w 0x57c00986bb024e 0x1b202ec00300ba 0x3ca052c0bd014a 0xe141ff80690566)) (q (w 0x30c05e806d014a 0x17424e840d0812 0x8202ec00302f2 0x3e420e4021894a) (w 0x12d41b582a080db 0x51c22a84468187 0x126418380c281e7 0x10fc0798103022a))) (q (q (w 0x126c25a40c388ca 0x4fc03c83f70402 0x40e032817d0e7e 0x3411b80d90ca9) (w 0xe5c2cf81870206 0x2940b08095022a 0xc02e80c3010e 0x81c12a8208812b)) (q (w 0xdac150842101f2 0x126418384b7096a 0x1aec00580bb082e 0x30c04a8013032a) (w 0x19ba04ac05d0006 0xca061c6630f5a 0x40e1b582af08fa 0xe6c1be8499025d)))) (q (q (q (w 0x46c249848d02ba 0xc04a846f05ea 0x4f43b4409580ba 0x1f2085c06308de) (w 0x42c052806100be 0x102425a836b0de2 0x125c24e840b081a 0xc02e8021012a)) (q (w 0xbb4178841a8043 0x5bc0b5841c80bb 0x1cec0048160812b 0x1de410440a58796) (w 0xfb41c981328217 0x2060a18080822b 0x49e0f1828903ed 0x1cfc3cf83f502c9))) (q (q (w 0x292097c4710306 0x29602e812f0016 0x1e408a80810045 0xfb414b80a1053a) (w 0x8402e8133014a 0x1aec00540818006 0xc010805d0102 0x17c0cb810a8103)) (q (w 0x5dc33040a180ca 0x4560bc869c814b 0x45423285f11001 0x3a405d8065024e) (w 0xf2c00183db0f76 0x5d208ac0210102 0x82c08980a50982 0x21c36e854d0be2)))))) (q (q (q (q (q (w 0x3a408a84990942 0x2041e583db0176 0xee400181790e06 0x4bc09040818042) (w 0x8425a836b0de2 0x21e0018081092e 0x148c01686cb0045 0x8e206840b071e)) (q (w 0xfa41b6812d0529 0xcbc025402d87da 0x12d4011802d07ae 0x8404386f10e06) (w 0x204206849d092e 0x20424b86dd0006 0x2ec07480a08047 0x102c20684090046))) (q (q (w 0x8600180210102 0x1d5c011c46d0ae9 0x1c940108003065a 0xf7c40e402d8042) (w 0x8c21780ac8097 0x1e1437887670f02 0x12c2538757008a 0xb2c0cc844c8097)) (q (w 0xa82040c2cb0892 0x181438440878816 0x10740438422814b 0x15d405284830246) (w 0x11b402583df07ba 0x29605f820e810f 0x21e236808709d9 0x1e3a03dc24300f5)))) (q (q (q (w 0x1932043c08708da 0x21c05fc4270862 0x21e043804b0cd6 0x138a089c4290c9d) (w 0xe7c2558459043e 0x2c41af80b8822b 0x1c1be837f0576 0xb9c1398416800f)) (q (w 0x17b427f85ea8173 0x109c01180ac8243 0x1e14093c55b0247 0x4be1ef83dd0096) (w 0x4bc40f413d89e6 0x2e605c8384827f 0xdfc27880e10149 0x1daa052c4730602))) (q (q (w 0x2941d0839d103a 0x4f409f84ed08e6 0x1bfa052c12f0602 0xdf41c28571030e) (w 0xc042cf82390e6e 0x117a09ec087050a 0xbcc383848d030e 0x13c209fc7130a52)) (q (w 0x61c38387050dd2 0xdf41c283a10ae2 0xa14279813d027e 0x21c1148301014a) (w 0x1c8c2b640a5825e 0x3b4133412f8aea 0x2ae05585ac827b 0xab423385750e45))))) (q (q (q (q (w 0x5760c3848e827f 0xf7c156813f0ab5 0x4fe02580a507ba 0x12c097415f89e6) (w 0x119c003815f0d46 0x1e18080a5027e 0xe842b8835f02b9 0x1e0528467000e)) (q (w 0x21c00383c90729 0x12e13d859c800f 0x1e141ee83df024d 0x21c0118002810f) (w 0x1c1ee83df0f0a 0xcd414b83728047 0x29601184f2810f 0x13b2093c15702a5))) (q (q (w 0x8c40f82dd0826 0x8c2ae412f814a 0x55e011881e827f 0x4be0ab812f0d9d) (w 0x4bc0aec46709e9 0x43c20e415f8046 0x59607c812c82c3 0x192423b840900f5)) (q (w 0x5ae09780a50046 0x5ac0af82430e45 0x11dc03d415f814a 0x8c168407b8c92) (w 0x5820afc12f02be 0xb0420480310b36 0x1024052807a82c3 0x8c003815f039e)))) (q (q (q (w 0x11dc0b0812f02ae 0x4bc0ab815f039e 0x24015407b800e 0x38405c80588057) (w 0x13c402cc30701ca 0x1ec05283070056 0x90c0ae40b98046 0xc1c01180a50056)) (q (w 0x8e3ab807b0172 0x9da015c0bb082d 0x38435684990d8a 0xf2427883990976) (w 0x1c44391407b8046 0x1ec0528023027e 0x1ec09f871a80f7 0x24005858e80f7))) (q (q (w 0x4fc39140b9801a 0x3863ab80a50e4a 0x1ee07087c100f5 0x1e8c07785370a3d) (w 0x4fc342852d0c4a 0x15b439280070046 0xf3a070c07b014a 0xf242b680e100b2)) (q (w 0x1d5c03d80a50046 0x115438b848e80b3 0xf2420a805880f7 0x157400140598046) (w 0x8c02c80070792 0x1e0e884b28007 0x1132011c2cd009d 0x127c10d8447059e))))))) (q (q (q (q (q (q (w 0x109c348405981fe 0xb6c1d840a58d0e 0xf9c00183ec81c3 0x127c2508278825f) (w 0x55e073812e827f 0x198208dc11b058d 0xe3433c86810712 0x57e218869282bb)) (q (w 0x58626384c90ce9 0x182a04ac0950e7d 0x17dc332416b8fca 0x173400185e482df) (w 0x9bc3a1804e82eb 0x4069840f05ae 0x4cc073833682ef 0x125c24c813380ba))) (q (q (w 0xd8c14b87010ff6 0x5f625386f082f3 0x11a0c1c4270ad9 0x11e005800d0012) (w 0x66602481470ab1 0xa41a488150b51 0x2c0068009005e 0x6940d18420834b)) (q (w 0xf0c006802f067a 0x68e00480770016 0x68c2ca85a10251 0x2c0068009005e) (w 0x157a00bc017067a 0xbec2cc8015068e 0x240178029055e 0x1e0419e800b001a)))) (q (q (q (w 0x1e0413e86d3002e 0xbc01483c3002e 0xcf4005800d0012 0x4a61b58814802f) (w 0x240f186ed0231 0x164a08cc00d0016 0x34004853f0996 0x11403e41a38016)) (q (w 0x541b18338834b 0xfac2af838903d6 0xbc01481290b32 0x242cb81190ace) (w 0x842e7800b001a 0x1f40d18593034a 0x8438187e68043 0x2c00480290dea))) (q (q (w 0x15a010c077001a 0x2c00480290dea 0x1f8a02bc077001a 0x165c2af83890776) (w 0x1e0409480450b32 0x24017802900ae 0x4642b3800b001a 0x1c0c3f380030b9e)) (q (w 0x130c15540578042 0x173c02b80150376 0x157a010c0210006 0x79c08287e70ebe) (w 0x1dc09d81370392 0x3400580090052 0x84023856c80af 0x1f60c48764808f))))) (q (q (q (q (w 0x41601081230ad9 0x46608284c90b25 0x138a091c49b05b9 0x1dc37941298502) (w 0x132c29f40298052 0x2c00483530466 0x4de0828593001a 0x2e423184230159)) (q (w 0xbc03b8461008e 0x164c005800d0012 0x131c2c9402f820a 0x15c2cb4047820a) (w 0x1de1d181f880af 0x160c03b81230441 0x2c004822f097e 0x1de0828593001a))) (q (q (w 0x1d6c0c2811500ad 0x542c183b9060e 0x1dc35984bf09d2 0x145c006800b0012) (w 0x4dc2b386a90a86 0x5c25985410a9e 0x842b681050b26 0x14ec01780470172)) (q (w 0x4642af84cb0a7e 0x2400581050b26 0x4dc2c84015801a 0x243f38015039a) (w 0x842b6800d0016 0x540f38028802b 0x26004800d0016 0x1552005c0210305)))) (q (q (q (w 0x56010856d0012 0x1340ad83b100b5 0x87410382990092 0x12940544017831a) (w 0xa620487628043 0xba421285b70061 0x1024237835d0082 0x11c42378014805f)) (q (w 0x30c2848788808f 0x49401440578cde 0x167c11b826680b7 0x2a6218865280ef) (w 0x1194349849305f6 0x2c41c140ad8312 0x74404d878a8173 0x1c842ff85a70cde))) (q (q (w 0x2b402d86350d26 0x1194204841b0516 0x106a04dc6930152 0x18400a40ad8872) (w 0x77202fc05f00c6 0x3a436440618ba6 0x21e043833a80c7 0x30e187830d00bd)) (q (w 0x2b2082c2370029 0x2b620482cf0a32 0x2e12182410015 0x146a08ac14f0a4d) (w 0x85c1004119861a 0x4de25286f08247 0x171a09dc3e30029 0x9141e0415b8d32)))))) (q (q (q (q (q (w 0xc2c184805e8307 0x696173844c8347 0x111c22682cf0589 0x6a623c8772834f) (w 0x6e622382eb0895 0x15da0dec18d040d 0x11ac00a41bf8956 0x9c3a341c188d2)) (q (w 0x65e0cb805e8387 0x24e049817301fe 0x4ba0e2c3d50029 0xf4c0e241cf85e2) (w 0x776074812e838b 0xc5c12782510029 0x137c07084dc83cb 0x7a62f4860081c3))) (q (q (w 0x1efa0f5c1cf09dd 0xc8c25284b704ba 0x7de25284db09ba 0x16bc32084d10ce9) (w 0x83e023823703f3 0x106c211840d0c31 0xdb41078493054e 0x108c206812c8423)) (q (w 0x1b7c034829f0ad2 0x99c1088363041e 0xb64228834b0002 0xcc4066845d0802) (w 0x1b7425284b503ee 0x5844084069894a 0x1a4228845d05b2 0x3fc0a9406983ee)))) (q (q (q (w 0x83e06581a10406 0x99a108c7b30a1d 0x33400082198486 0x4bc27940cd8662) (w 0x6ec10880cd002a 0x114422e834b00d2 0x1a625286f103ee 0x108c20d80fd0259)) (q (w 0x96406b81f8819b 0xb6403484a5096e 0x1a60fb845108ba 0x19ec06bc4cd0d1d) (w 0x22402f40fd82c2 0x19c03284848113 0xcc403487348377 0x1d82034c4a503ee))) (q (q (w 0x7de02680490762 0x1b5a108c41f04d5 0xf84287421b823e 0x61c0ac8358843f) (w 0x1b1c2dd841c8443 0x1ef41b7868c8453 0x9261268014848b 0x18a2127c0690489)) (q (w 0x1a72128c623098e 0x93e127800300d2 0x9ac13180db01d9 0x1e6074807881db) (w 0x95626f83af0a69 0x1b520cac195032d 0x1b1a0cbc3410626 0x1b5212dc5f10bae))))) (q (q (q (q (w 0x19b212ec3410a7a 0x97e33c86810776 0x302007c00f0181 0x64c02f40118022) (w 0x1fe03f805e8183 0x17a0c9c30500bd 0x27402f40bd817a 0x2de05b805e813b)) (q (w 0x30202fc0b300bd 0xc0c0c940b38322 0x4c607381308183 0x1b8a0c1c18f0305) (w 0x2dc05041938186 0x98600186d08143 0x22134c1d10bdd 0xbc41ac826702f6))) (q (q (w 0xcc41a5879101e2 0x1f424a845108ba 0x72004c18905f6 0x10c431f863708a2) (w 0x84321401d884e 0xc3b6401d803a 0x7e2010c645018e 0x8400e81f984c2)) (q (w 0x9862188642803b 0x772136c0690041 0x125c24841dd85d2 0x9b43ee42718936) (w 0x9de31582710c06 0xbec04a80470145 0x28a13dc497012b 0x125c2b5846d0b96)))) (q (q (q (w 0x190c13484b28147 0x10fc0fc426984da 0x150400d83270516 0x18f41a283bf04d2) (w 0x9dc31c826d0c86 0x7600e80a30c8e 0x125c00e85a503f1 0x18fc13683fa803b)) (q (w 0x1ec087401d803a 0x28e23284970052 0x13b422282e90015 0x2e24b846709de) (w 0x7431b826d04c1 0x8660778218803b 0x4604180df0021 0x3e00880df001d))) (q (q (w 0x52008c46d007d 0xbf2041c23b047a 0xb9424240df85a6 0xf5c00a423b891e) (w 0xf4400a423d87b6 0x2ec3504261879a 0x9de179801484d3 0x3bc24582f900ed)) (q (w 0xa160e284ec84fb 0xbec24a4287865a 0xf8409d428f8312 0x3d623f80f48277) (w 0xa4e19681c5103d 0x272124c24909e1 0x714287409d8816 0xa661208243002a)))))))) (q (q (q (q (q (q (q (w 0xa6e27784af09d9 0x13bc27682410389 0xa8623a81c48483 0x904150829909e1) (w 0xa8606782048533 0xb418084a70945 0xa961c886ea8547 0x52153c0bb0d85)) (q (w 0x5cc1bf838305d2 0x26c34442a7854e 0x26e25887c9084e 0x14ba155c29b0de1) (w 0xbac16242ad805a 0x1c2a157c4470896 0x9ec14882b10632 0xbec25a81030066))) (q (q (w 0x1ec4408803386d6 0x9ee15687b68207 0x11434a82a50cc5 0x1a0c2ff81d300d2) (w 0x18a408487b10206 0x128a081c6170e06 0xb406341d3832a 0x50433e42918a5e)) (q (w 0xaba0a0c46b088e 0x222152c0130822 0x34c06780b90586 0x7c426f40b98186) (w 0x161c12a41f189b6 0x2ec27541f183e2 0x64c38f838284ab 0x1bc408141938186)))) (q (q (q (w 0xabe048831e855b 0x16b2158c4310b81 0x17403c42b383ae 0x40c09b829080bb) (w 0x1e425382ac80f3 0x1e404d869280f3 0x194c03c815e8137 0x4de03c87d08207)) (q (w 0x32c24d84eb0145 0xc8c027875509c2 0x5a416f82c9002a 0x1114247848d00f6) (w 0x10242328451088e 0x28e034855080f7 0x111c1af80b50159 0x13142de82070062))) (q (q (w 0x119405185e10812 0x65426285bc815b 0x178421f803104e6 0x85415440318146) (w 0xc405684c50b7a 0x119405185e10812 0x28c25f85e08063 0x2b402085e4815b)) (q (w 0xc40ac8029021e 0x1c54062800e8083 0x10cc2ee82a303c6 0x63c20482330bbe) (w 0x28c2f084c50b7a 0xa40a180f9025a 0x1040188409026a 0x77a007c551049e))))) (q (q (q (q (w 0xdc01d800f0856 0x144029803900aa 0x1d1c14a8026801f 0x109c2ea812500c2) (w 0x7242d681d10b72 0x9e00785b10312 0x9e01382b30b69 0xc61dd83bf02e9)) (q (w 0x1ca020c0970155 0xc60188073804e 0xc8a051c05f009d 0x26147800908b6) (w 0x3bc10c80010805 0xa3c0c48473002a 0xbec0c081c500fa 0x11b40c082848157))) (q (q (w 0x131c2f240ad85f6 0x17540148043015a 0x14400785b1084e 0x15401d8053006e) (w 0xd1401840298072 0x28426585bc8063 0x11c23680630bca 0x1274204840d0816)) (q (w 0x172436b861d052e 0x175401485d10062 0xff2014c2b1084e 0x16c201bc2f50f66) (w 0x10c42e0800f0012 0x2ac25f85e48073 0x3c2d880390bc2 0x1ca01cc4310b82)))) (q (q (q (w 0x17241ad83b906ae 0x175401c85d10062 0xee21885c1084e 0xee428980410675) (w 0xd3425980730a8a 0x68c14b803b0b8a 0x1bc03880310b92 0x47c21885c1004e)) (q (w 0x3c2d884270baa 0x3e01c85d10052 0x1772013c46d0555 0x1782007c00f00d2) (w 0x5d2014c00f0986 0xa400785e1097e 0xa614d84b6801f 0xc636f82e10925))) (q (q (w 0x1e9201cc0690ced 0x6c4309403b844a 0xbdc03d86850856 0x106191845100d2) (w 0x19aa021c67f05b1 0x1cb4296405180d2 0x61c00a80d904aa 0x6b40a0804306ee)) (q (w 0x13841d682d9074a 0x137424d8499092e 0x189403d80510082 0x3ac22880690076) (w 0x14402084dd0016 0x1ec034868508a2 0x1a1400580ea80a7 0x1ec028804109ba)))))) (q (q (q (q (q (w 0x1cb2005c45100d2 0x954110852d07e6 0x70400582d90086 0xeb402984450896) (w 0x126c24c849709c2 0x1ec028804109ba 0x1144034803b0c4a 0x2bc15c804e8017)) (q (w 0x1060a78147016e 0x4ea021c76d0651 0x14627784ed0d6a 0x14e092829500c1) (w 0x1a6c0ad871d0139 0x5202ac29703c2 0x82030c21f09e6 0xba40d340218086))) (q (q (w 0x20340704043889a 0x1472031c4ad043a 0x3c01e406f8382 0x30c05e8382801f) (w 0x38c15b859e807b 0xc042b881530fea 0x13a038c01300ca 0x202415d85f10172)) (q (w 0x128a039c0bb0406 0x2ec10480a10202 0x654033802b01d2 0xc34e402b8602) (w 0xae01584ab00cf 0x1ce1bc80730fe9 0x65418080e901ce 0x8dc404402b8056)))) (q (q (q (w 0x2ec0ca802b0eb2 0x1d3c039810a8057 0xc0424d8131046e 0xac00980bb00ca) (w 0x1ce0a3874080cb 0xb0c3fa854b0ae2 0x8dc01580bb0602 0x1d040aa8076813b)) (q (w 0x8dc05d8571073a 0x124048407781ba 0x1dc0c9832100e2 0xac00980bb0602) (w 0x27411b826900ca 0x1d341cf869c8057 0x2ec001809d0056 0x196208844a8057))) (q (q (w 0x1384200818701d9 0x8b40d540718662 0x65203bc4ad01a2 0x774222409d827e) (w 0x2340cf40a189de 0x79414481ce811b 0x8414c803f103e 0x18b4252824f0a5e)) (q (w 0x1bc40f6808d0396 0x19e4188827a807f 0x99435f8202811b 0x3d40f6808d0472) (w 0xfc105820d04da 0x1bc424d84a50cf2 0x11fc338403f8336 0xfc1a8834f0c96))))) (q (q (q (q (w 0xfc0ec86f0807f 0x5f432b403f8bea 0x1c0c07a403f807e 0xe40be803f02ba) (w 0x10ac339403f8962 0x129413d8678811b 0x5aa055c3110dba 0x182c046803f02f2)) (q (w 0x1f8c2fa408d807e 0x2ac31687030c3e 0xfbc333831102ba 0x12c401c808d0cca) (w 0x11401f816a811b 0x19ca046c08d0cae 0x10d4215864b0066 0x442019c03f0c16))) (q (q (w 0x1340c38147054a 0x2340198670809b 0x19c408486ea8067 0x12c401c815d0cae) (w 0xa40e480450532 0x10ac339846d0bea 0xcc30584350c96 0x1c0c30f4033807e)) (q (w 0xa1c29740338066 0x182c01987da8073 0x125c24e831c807f 0x624018841a811b) (w 0x1e4c12c87b28063 0x1574236870d0052 0x194428a80270a0a 0x1f8c3818626804f)))) (q (q (q (w 0x592014c2990d02 0xd9425a40ab82e2 0x198401483f0815b 0xda412f866d02ba) (w 0xc2fe80ad06c6 0x9e1b280270532 0x185421a80450ca1 0x9e013829102fa)) (q (w 0xcb410f813b0491 0xcc21886768053 0x1ef42338038815b 0x5a01cc4d30a5e) (w 0x18c0d780cb01ee 0x12b410e818d01c2 0x119c05084ec802f 0x7cc26e406388a2))) (q (q (w 0x18c17484970892 0x11cc01484510a1e 0xa6126824b002a 0x17f2031c1eb0df5) (w 0x1e3488633000e 0x2e601984270ced 0xe43b640c58ce6 0x346218864a8073)) (q (w 0x19dc30f81d70be9 0x7442fa40dd8066 0x18b2075c0330cee 0x192c33980eb00a6) (w 0xcc33b8431084e 0xcc33b87d301ba 0xe2c240801480a7 0x98a06ec2410ad6))))))) (q (q (q (q (q (q (w 0x41207ac18903ce 0xafc0514105846a 0x51c0208015056a 0x1f43054041829a) (w 0x19dc21884330c96 0x1eac2ed407d8066 0x192c14787d28147 0x2b60198677015a)) (q (w 0x42607482f10029 0x99c201810b82f6 0xcc419183ab01e2 0x3c6243848908b6) (w 0x2b407880390cf1 0x10940a5403980fa 0x1f602180e901f2 0xd542d5835b0c95))) (q (q (w 0xe433880330cee 0x3c62328222815b 0x3c4087c4cb0c75 0x4ac13a40f18cf6) (w 0x724075862d0322 0xa2c230877481d7 0xbfc3fc832709d2 0x158a088c0130272)) (q (w 0x1fe419384e90516 0x74c087411f85fe 0x6c088862d023e 0x12cc2a0854f0d52) (w 0x19ec208801301d6 0x8bc01986770072 0x2b200dc4ab01e2 0x3c4208801b00ba)))) (q (q (q (w 0x69402c401b8a5e 0x104435e80fb01fe 0xb9c08e405988ee 0x6cc35886c7022e) (w 0x150426286a90c76 0x12ac33c80530966 0x18b423b80330cee 0x6c056822f0a4a)) (q (w 0x11dc208841a80a7 0x1b40d3405d8036 0x11dc208801305ce 0x16402e82290036) (w 0x6c23b841100a6 0x11dc208801300fa 0x1b402140538036 0x6c23b80530c92))) (q (q (w 0x91406284110026 0x12b43aa401b8656 0xcac00b4043844a 0xe40fc84ad00ea) (w 0x18200bc437048a 0x1e1409d4053903a 0x10c33a405380a6 0x173a02cc52f002e)) (q (w 0x1642b5802f0b96 0x31400b867508ca 0xd642448798802f 0x13c427781cf0a9a) (w 0x83a017c2170472 0x1d43aa841f0e72 0x1660fb821701c2 0x41423c829f0835))))) (q (q (q (q (w 0x5342e7405d8812 0x6541018201016e 0x16240db40618cbe 0x25c25985410d52) (w 0x1024199833b067a 0x1b632f81a3039a 0x1b414f829d00c1 0x19dc00b861f00ba)) (q (w 0x85c05c86730066 0x18b400f87d280bb 0xee4019867700ba 0x19cc01c86710f9a) (w 0x11ec2f140618172 0x21400280b3013e 0x102409281a90106 0xd340568656800b))) (q (q (w 0xe433880330cee 0x19ec02e87ca80db 0x1411840758772 0x1d4030862d0c76) (w 0x187c01c835d0cf6 0xee405c8673002e 0x141ae8666800b 0xee405c86730072)) (q (w 0x182c02a80d0800b 0x19dc05c86730866 0x1407e40558066 0x2e433983b90aba) (w 0x18ec02e80fc800b 0x19ec02a862d0996 0x15605c86730aba 0x58432f804100d5)))) (q (q (q (w 0x125c24d81230406 0x18ec10b832b00b2 0x157433d80390996 0x197202cc0b90ce6) (w 0x11c1458161022e 0x8bc11b825d0366 0x1aa419580590cae 0x132c259863b0a82)) (q (w 0x5c30f862d039a 0x1b400280330cee 0x2e4339855d0cf6 0x154a02cc0550cca) (w 0x1dd4223863b0082 0x119422886c10a02 0x5c01c840900b6 0x16405c86730aba))) (q (q (w 0x1412e828b01fa 0x19cc02a86650aba 0x1601986770172 0x16002832b0cad) (w 0x754305801f0f95 0x157433d8059000a 0xcc33b80170c3e 0x6d2002c0b90ce6)) (q (w 0x12cc2a086a902de 0x19dc3388345039a 0x5c30f862d0066 0x1419283e50a4a) (w 0x148405c86730072 0x19cc01c832507ca 0x4ea00bc0050172 0x85c087401f8ad6)))))) (q (q (q (q (q (w 0x19ec01f818906b2 0x1400b8665003e 0x1f4a01fc0b90ce6 0xe401f83eb0972) (w 0x199400f80330cee 0x2e43398005002e 0x18ec008852e800b 0x19e405c8673098a)) (q (w 0xa42774005800a 0x6c060401788ce 0xa603c86928037 0xc82019c26d0c85) (w 0x130c00240398122 0x166a020c027007f 0x51c0858207093e 0xe742b883850b3e))) (q (q (w 0xc0408285850582 0x129c180828d00ab 0xeb411c852e80b3 0x129c0f8405980b2) (w 0xc041d6852e80bb 0x186253828d0472 0x13422480230641 0x114378835f0102)) (q (w 0x7d408286fd08d2 0x30402f807f03fa 0x18425387b5017a 0x202011c05903f6) (w 0x234022c32106d2 0x1b841d9404d894e 0x30424f85b3009a 0x3cc011804f0446)))) (q (q (q (w 0x11418e404d809e 0x8c11180c1094e 0x1140d0804c808b 0xb34224404d8046) (w 0x116022804d05b6 0x65404887f30541 0x1360228023031a 0x1343da807f0411)) (q (w 0x8c11184a7008a 0x1ed405e8208808b 0x127c30d8194809b 0x88c2538045009a) (w 0x7fc04c40458046 0x541748565007a 0x51c01585c30ae2 0x11401f802b829a))) (q (q (w 0x9c25380230446 0x11040e9403f80d2 0xac2a44045832a 0x9e26180268057) (w 0x7c4253802b0081 0x8c01f8045051a 0x33c048404d894e 0x1d0202cc4a70642)) (q (w 0x81400080590506 0x1ed40c6804d0876 0x129c01f8023008a 0x11405781c0808b) (w 0xaba026c35f007e 0x112c137818d06ce 0x1ed40ff840f009a 0xeca02cc045094e))))) (q (q (q (q (w 0x63402c803900ba 0x9bc15c828d0056 0x7fc207804d0896 0xae02284a70f6a) (w 0x9bc01581a10a71 0x103c0ff804d0896 0x11401184a70f6a 0x8c05b81c08047)) (q (w 0xfc253828d008a 0xc04013801a8047 0x10200dc3ad0046 0x93c00d802d00d2) (w 0x8e07b81268037 0xa2013c0030009 0x134426580050006 0x6e00d826d0962))) (q (q (w 0x138200fc01f0ab9 0x16c38d402b81da 0x1c6a016c01b0d22 0xbb400d8691087e) (w 0x14bc06182c1070a 0x22201cc6950d4e 0xc9c145859d013a 0xfe06183b906ee)) (q (w 0xa9a020c1950111 0xaec16181950b3e 0x30c00180c70706 0x7a40168632808b) (w 0x1a4431387e1039a 0x8cc350402d8036 0x31c377802d000e 0x9fc37385430e32)))) (q (q (q (w 0x1984348866d0116 0x13600180078036 0x97202cc0030071 0x14341458545005a) (w 0x1a840bb803f04f2 0xee402c81050406 0x22420782c30232 0x198400180c70d22)) (q (w 0x6c02280c30cda 0x65c145804a807f 0x4640e683b904ba 0x63c0ca86270c66) (w 0x12e00d8691031a 0xfc104814d0479 0x31c02c81050232 0xb6c3a0403f8006))) (q (q (w 0x19b202dc14d0e66 0xfc02d823d0096 0xb0c08c8059020a 0x198400180c7081e) (w 0x31c0208045070e 0xb201fc0c30006 0x1b9c08285430d42 0x13418a86ef0e1e)) (q (w 0xc06386910cc2 0xb600d808b070e 0x15c402a839d00e5 0x104016803e8083) (w 0xb600180c7008a 0x39c082805b0019 0x103c161811900b2 0x17f201fc003018e))))))))) (q (q (q (q (q (q (q (w 0x80c313820b0a16 0x31c0ca86910d42 0x29a022c01b0006 0x41411982370e1e) (w 0xc063803f008a 0x6540a2403f8cc2 0xe0c08282bb0586 0xfa022c0c30b0a)) (q (w 0x31c01680450082 0x2ec037402d8006 0x4c016403f816a 0x31c20782c3007e) (w 0xe400a403f8006 0x34c0658173022a 0x2f40164039818e 0xfc0ca80390a56))) (q (q (w 0x1b1a01cc003018e 0xc06380bb0382 0x2ec0e0404186f6 0x147400180c7008b) (w 0xdec02080bd081e 0x10600180c7016a 0x814071817b0019 0x103c0a386f902c6)) (q (w 0xd34330400d85e2 0x1a441cd85710d02 0x343bf404b8036 0x4641c1803f0096) (w 0xc06382c3061a 0x12740848384801b 0x81c0bd81630896 0x26a01fc1471012)))) (q (q (q (w 0x224003804d897e 0x8240a6823d02ae 0xe1c1cd85710216 0xbc412d80c3007a) (w 0xc0638195007e 0x1940008114800f 0xe141c080c3029e 0x600180c7000e)) (q (w 0x822003c0030135 0x41608443020a 0x600180c7032a 0x1b1c01e804b0059) (w 0x31c109859f0576 0xc02680010006 0x1e25f8006805b 0x3941c287510111))) (q (q (w 0xe201ec0c301d2 0x543878697000e 0xa9c1cd8571007a 0x81c08a81470186) (w 0x401680930406 0x6c00180c7032a 0x4026800c8003 0xd7c2b040018006)) (q (w 0x31c00080b50082 0x11400040078006 0x412006c003018e 0x3422683a70582) (w 0x65405e814f0822 0xc0638001000e 0x1426180a48003 0x14bc008801b0002))))) (q (q (q (q (w 0x912000c0010042 0x44a000c00100ce 0x119c12040038036 0x13bc1668150800f) (w 0x13b402880a0801b 0x11440038467092e 0x89c00683228023 0x114400887df09ba)) (q (w 0x40038467002e 0x3600d8684800f 0x1892008c01b0bf5 0x6c1b940178036) (w 0xb600d83708043 0x18c201cc01b0c9d 0x6c345403d8036 0x10600d857c807f))) (q (q (w 0xd0a022c01b0c25 0x6c043404b8036 0x1361c280048037 0x102028c40d0435) (w 0x11bc37b40198032 0xbe149802e8083 0x15a02ac23f00c5 0xc1c002404b8096)) (q (w 0x166061800480af 0x1202dc2bb0009 0xf5c002405d8586 0x186160800480bf) (w 0x12031c3990009 0xf2c0024065878a 0x1a61ed800480cf 0x12035c3a30009)))) (q (q (q (w 0x2d4002406d8176 0x1ce058800480df 0x1203ac37b0009 0x2f40024079874a) (w 0x1fe1bf800480fb 0x12040c37d0009 0xdd416240058706 0x21e1ba83b0810b)) (q (w 0x212017c053005d 0x1134009845705d2 0x4e055812d088e 0x32042c42b0089) (w 0x131c01f40898852 0xe604480388117 0x137426d806b0645 0x1a402f80148113))) (q (q (w 0x1a6215800c80bf 0x8e0de81730045 0x23603c806b009d 0x46a048c05f00fd) (w 0x24e026807f059a 0x52008c1cb0021 0xb9413e83f90e72 0xea40c3844f092a)) (q (w 0x1204bc21709c2 0x48401e409980de 0x27602d8080807b 0xf40908011002d) (w 0x111402d804e8023 0x41403a8740802f 0x81a01ec1470df2 0x1d624f840f00fa)))))) (q (q (q (q (q (w 0xf603a81b90079 0x94c27080df02d9 0x111203ac2570be6 0x1f202ec05d081e) (w 0x176037805d0a56 0x20203ec1330665 0x1b14064409f80c2 0x137c0b1808100fe)) (q (w 0x24042408189b6 0xe0068003001a 0x361dd83bd0cdd 0x17602e806d0381) (w 0x162c002c05b000a 0x452042c45109c6 0xa0400b40a180de 0x29610e87a4802f))) (q (q (w 0x23204ec06b0139 0x1d72053c7270456 0x13a055c07900d6 0x27604e807f00f2) (w 0x13c03080790131 0x1641238147002a 0x162c08a8203040e 0x162056c183031e)) (q (w 0x1ac02d800502ce 0x16228805d015a 0xcc40d780cb0045 0x12b410e818d014a) (w 0x153409740238e4e 0x80c057828080b7 0x29610b823709c2 0x51c0c2810d0079)))) (q (q (q (w 0x1e40358281009e 0x28402c403d842e 0x13e10b80850252 0x29404c80610029) (w 0x126c24c828102fe 0x16a02cc03d009e 0x1bc04c809d00c2 0x126c24c82170092)) (q (w 0x1b400a4049809e 0x5a02dc09f00fe 0x15340e780490332 0x126c3a5805b00be) (w 0x16402784970932 0x48a00bc217007a 0x109400a403d8466 0x11dc20485cb0026))) (q (q (w 0x4e2ae856b004e 0x126232845109cd 0x13e00f80290116 0xcc202cc1e10385) (w 0x18c03f80a300e6 0x414133405b81de 0x132402d4061842e 0x6742b48261002a)) (q (w 0x202035c4970932 0x1324031806500ae 0x13c00f80a900d6 0x35404940638012) (w 0x1f402f829d0036 0x1cd202fc057033a 0x22422e8331011a 0x12402f849700cb))))) (q (q (q (q (w 0x17c26480a880bf 0x62402c801f0042 0x6a00fc063009e 0x9da00dc0d906b2) (w 0x6c0238493085a 0xa5c36d81a30646 0x18c0c4801f00a2 0x2fc001401b8656)) (q (w 0xe2001c01b0012 0x8600d801f817e 0x70406c83590e59 0x1d5427381b10932) (w 0x62436d832308a2 0x6ec0bd813c8073 0xc8c273823b09c2 0x242023c1890db6))) (q (q (w 0x7e402b806f02fe 0x132404684df0936 0x11740c486db0646 0x8401c80470662) (w 0xe029801b0006 0x14c00184fb0051 0x2c04540038036 0x8600480be8037)) (q (w 0x1afc3d9872b0099 0xc8c2b7826b0106 0x12640f081890db6 0x136a01cc0bf00ca) (w 0x844191845b0f7e 0x136213801a808f 0x125c24d84910071 0x9c4023403980ca)))) (q (q (q (w 0xe2023c1e10312 0x11c010801b0992 0xc8c01540398036 0x5a015c1890db6) (w 0x124265863f0992 0x6c024804d0042 0xcc40158074802f 0x3d4083840501b6)) (q (w 0x12b411281e70a22 0x3c2fc40218312 0x94400c83bf0c5e 0x442d5843d098e) (w 0x840fc84f903de 0x6c01c801709ca 0x52007c32b0006 0x85c03081050f5e))) (q (q (w 0x11bc02080308023 0x3c3348011002b 0x125c24d81f902fe 0x5c0c4800300ca) (w 0x16a007c4c9009a 0x5c0fc401980ce 0x4426a8036802f 0x125c0c4819d012e)) (q (w 0xb405f85770936 0x3c0048017037e 0x152007c0030036 0x5e37d823f0f3a) (w 0x5c014804709f5 0x3c001818903c2 0x86013809a802f 0x4421380150d11))))))) (q (q (q (q (w 0x126c01081f902fe 0x9c0328029092e 0x12a008c00f0312 0x18a43418389001a) (w 0xcac02180070cc6 0x4406b80038006 0x7e2006c017001e 0x44001800d005e)) (q (w 0x7a001c00f002e 0x24007810301ba 0x1c3403440038006 0x11400d8029047e) (w 0x140400e40098006 0xc0028065001b 0x132409b4005800e 0x1c002800f8006))) (q (q (w 0xc28087ce800b 0x8fc386857a800f 0x1e0048003000e 0x99c07c818702a5) (w 0x9435f81c70e72 0x8cc2a9818f007a 0x460028007042e 0x179c0a485690af5)) (q (w 0x61c0a981010f2a 0x1afc01a873904ce 0x8cc2a9818f007a 0x440028007042e) (w 0x1c2002c0030012 0x21a003c225011e 0x1c9c01d807705b6 0x62c0ed8007014e)))) (q (q (q (w 0x14c0074005800a 0x4bc17680cc800f 0x1574386846d0486 0x1c007857b0ad6) (w 0x1842003c0050006 0x4dc0018433098e 0x2600380270006 0x1742b980ab040d)) (q (w 0x1144032849b042e 0x9c0328009001a 0xa2003c003000e 0x2c00380098116) (w 0x133c019400d800e 0x3e003803f005e 0x34007801300d1 0x1c0018045000a))) (q (q (w 0x7e40218022800b 0x15ea002c0050086 0x1324219861701ba 0x62003c0050006) (w 0x1812006c0650932 0x125c006857b012a 0x14001800700ca 0x1406e8068800f)) (w 0x1c0048003008a 0xc03d857a800b 0x80050016 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h50 h52 h58 h59 h61 h64 h76 h96 h114 h120 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1476 u125 125),(R Z2484 u128 128),Z4032⟩,⟨(R u65 Z402 65),(R u50 Z1710 50),Z2849,Z4145⟩,⟨(R u65 Z837 65),(R u121 Z2096 121),Z3337,(R u65 Z837 65)⟩,⟨(R u120 Z1196 120),(R Z2326 u125 125),Z3935,(R u120 Z1196 120)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1517,(R (R Z2644 u116 116) u123 123),Z4057⟩,⟨(R Z521 u76 76),Z1794,(R u121 Z2944 121),(R Z521 u76 76)⟩,⟨Z929,Z2168,Z3579,Z929⟩,⟨(R (R Z1293 u25 25) u58 58),Z2362,Z3968,(R (R Z1293 u25 25) u58 58)⟩⟩,⟨⟨(R u70 Z272 70),(R u96 Z1569 96),Z2739,Z4085⟩,⟨(R Z628 u69 69),Z1892,(R u61 (R u57 Z3110 57) 61),(R Z628 u69 69)⟩,⟨Z1034,Z2226,Z3858,Z1034⟩,⟨(R Z1371 u123 123),Z2394,Z3991,(R Z1371 u123 123)⟩⟩,⟨⟨(R u71 Z309 71),(R u96 Z1630 96),Z2806,Z4121⟩,⟨(R u71 Z726 71),(R u71 Z1991 71),(R (R Z3208 u125 125) u128 128),(R u71 Z726 71)⟩,⟨(R u70 Z1102 70),Z2255,Z3910,(R u70 Z1102 70)⟩,⟨(R u96 Z1406 96),Z2425,Z4011,(R u96 Z1406 96)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1480 u125 125),(R u121 Z2525 121),Z4038⟩,⟨Z417,(R Z1744 u114 114),(R u120 Z2889 120),Z4157⟩,⟨(R u50 Z860 50),(R u121 Z2104 121),Z3372,(R u50 Z860 50)⟩,⟨(R u120 (R u96 Z1207 96) 120),Z2330,Z3942,(R u120 (R u96 Z1207 96) 120)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u96 Z1523 96),(R u52 (R u50 Z2650 50) 52),Z4062⟩,⟨Z550,Z1847,(R u121 Z2976 121),Z550⟩,⟨Z937,(R (R Z2193 u41 41) u59 59),Z3708,Z937⟩,⟨Z1317,Z2369,Z3976,Z1317⟩⟩,⟨⟨(R u70 Z277 70),Z1573,(R Z2750 u125 125),Z4102⟩,⟨(R u70 Z667 70),(R u70 Z1935 70),(R u61 (R u57 Z3117 57) 61),(R u70 Z667 70)⟩,⟨Z1041,Z2231,Z3866,Z1041⟩,⟨Z1375,Z2411,Z3995,Z1375⟩⟩,⟨⟨(R u71 Z313 71),(R (R u96 Z1638 96) u128 128),(R u120 Z2835 120),Z4126⟩,⟨(R u71 Z732 71),(R u71 Z1999 71),(R (R Z3236 u59 59) u64 64),(R u71 Z732 71)⟩,⟨(R u71 Z1139 71),Z2263,Z3917,(R u71 Z1139 71)⟩,⟨(R u96 Z1414 96),Z2431,(R Z4015 u76 76),(R u96 Z1414 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1508 96),(R u121 Z2532 121),Z4043⟩,⟨(R Z468 u76 76),Z1775,(R (R u120 Z2909 120) u128 128),Z4165⟩,⟨(R Z895 u114 114),Z2117,Z3390,(R Z895 u114 114)⟩,⟨(R u121 Z1257 121),Z2341,Z3950,(R u121 Z1257 121)⟩⟩,⟨⟨Z164,Z1547,(R u52 (R u50 Z2661 50) 52),Z4074⟩,⟨Z610,(R Z1851 u116 116),Z3052,Z610⟩,⟨Z949,Z2214,Z3718,Z949⟩,⟨Z1321,Z2377,Z3981,Z1321⟩⟩,⟨⟨(R u7 Z285 7),Z1579,(R u120 Z2781 120),Z4111⟩,⟨(R u70 Z677 70),(R u70 Z1944 70),(R u61 (R u57 Z3124 57) 61),(R u70 Z677 70)⟩,⟨(R Z1051 u69 69),Z2238,Z3881,(R Z1051 u69 69)⟩,⟨Z1385,Z2415,Z3999,Z1385⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u65 Z1676 65),(R u120 Z2839 120),Z4132⟩,⟨(R u96 Z781 96),(R u71 Z2004 71),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u96 Z781 96)⟩,⟨(R u71 Z1148 71),(R Z2273 u76 76),Z3922,(R u71 Z1148 71)⟩,⟨Z1455,(R Z2460 u64 64),(R Z4021 u76 76),Z1455⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1512,Z2633,Z4048⟩,⟨Z478,Z1783,(R u121 Z2933 121),Z478⟩,⟨Z907,Z2160,Z3569,Z907⟩,⟨Z1263,Z2358,Z3960,Z1263⟩⟩,⟨⟨(R u6 Z256 6),(R u96 Z1564 96),Z2729,Z4080⟩,⟨Z619,Z1884,(R (R Z3101 u123 123) u128 128),Z619⟩,⟨(R Z1001 u116 116),(R Z2221 u123 123),Z3762,(R Z1001 u116 116)⟩,⟨Z1349,Z2382,Z3985,Z1349⟩⟩,⟨⟨(R u71 Z301 71),(R u96 Z1618 96),Z2788,Z4115⟩,⟨(R u71 Z717 71),(R u70 Z1950 70),Z3204,(R u71 Z717 71)⟩,⟨(R u70 Z1091 70),Z2243,(R Z3904 u76 76),(R u70 Z1091 70)⟩,⟨Z1395,Z2420,Z4005,Z1395⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1687,Z2844,Z4138⟩,⟨(R u65 Z830 65),(R u120 Z2051 120),Z3319,(R u65 Z830 65)⟩,⟨(R u71 Z1155 71),Z2306,Z3929,(R u71 Z1155 71)⟩,⟨Z1462,Z2476,(R Z4027 u76 76),Z1462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1477 u125 125),(R Z2485 u128 128),Z4034⟩,⟨(R u65 Z405 65),Z1724,Z2850,Z4146⟩,⟨Z840,(R u121 Z2098 121),Z3339,Z840⟩,⟨(R u120 (R u96 Z1198 96) 120),(R Z2327 u125 125),Z3936,(R u120 (R u96 Z1198 96) 120)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u96 Z1519 96),(R (R Z2645 u116 116) u123 123),Z4058⟩,⟨(R Z522 u76 76),Z1795,(R (R (R u121 Z2945 121) u123 123) u125 125),(R Z522 u76 76)⟩,⟨Z931,Z2169,Z3602,Z931⟩,⟨(R Z1295 u58 58),Z2363,Z3969,(R Z1295 u58 58)⟩⟩,⟨⟨(R u70 Z273 70),(R u96 Z1570 96),Z2742,Z4087⟩,⟨(R u6 Z648 6),Z1895,(R u61 (R u57 Z3111 57) 61),(R u6 Z648 6)⟩,⟨Z1035,Z2227,Z3859,Z1035⟩,⟨(R Z1372 u123 123),Z2406,Z3992,(R Z1372 u123 123)⟩⟩,⟨⟨(R u71 Z310 71),(R (R u96 Z1635 96) u128 128),Z2817,Z4122⟩,⟨(R u71 Z727 71),(R u71 Z1993 71),(R Z3209 u125 125),(R u71 Z727 71)⟩,⟨(R u70 Z1103 70),Z2257,Z3911,(R u70 Z1103 70)⟩,⟨(R u96 Z1408 96),Z2427,Z4012,(R u96 Z1408 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1481,(R u121 Z2528 121),Z4039⟩,⟨Z421,Z1746,(R u120 Z2895 120),Z4159⟩,⟨(R u50 Z863 50),(R u121 Z2106 121),Z3373,(R u50 Z863 50)⟩,⟨(R u121 Z1246 121),Z2332,(R Z3944 u76 76),(R u121 Z1246 121)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1525,(R u52 (R u50 Z2651 50) 52),Z4063⟩,⟨Z552,(R Z1848 u116 116),(R u121 Z2978 121),Z552⟩,⟨Z939,(R (R Z2194 u41 41) u59 59),Z3713,Z939⟩,⟨Z1318,Z2371,Z3978,Z1318⟩⟩,⟨⟨(R u70 Z278 70),Z1575,(R Z2751 u125 125),Z4104⟩,⟨(R u70 Z668 70),(R u70 Z1938 70),(R u61 (R u57 Z3118 57) 61),(R u70 Z668 70)⟩,⟨Z1043,Z2233,Z3868,Z1043⟩,⟨Z1378,Z2412,Z3996,Z1378⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R u96 Z1639 96) u128 128),(R u120 Z2836 120),Z4129⟩,⟨Z735,(R u71 Z2000 71),Z3257,Z735⟩,⟨(R u71 Z1142 71),Z2266,Z3918,(R u71 Z1142 71)⟩,⟨Z1416,Z2432,(R Z4016 u76 76),Z1416⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u96 Z1509 96),(R u52 (R u50 Z2557 50) 52),Z4045⟩,⟨(R Z469 u76 76),Z1777,(R (R u120 (R Z2910 u116 116) 120) u128 128),Z4166⟩,⟨(R Z896 u114 114),(R (R Z2138 u41 41) u58 58),Z3437,(R Z896 u114 114)⟩,⟨(R u121 Z1258 121),Z2342,Z3952,(R u121 Z1258 121)⟩⟩,⟨⟨(R Z188 u76 76),(R u96 Z1561 96),(R u52 (R u50 Z2662 50) 52),Z4075⟩,⟨Z612,Z1880,(R (R (R Z3075 u58 58) u59 59) u64 64),Z612⟩,⟨Z950,(R Z2217 u123 123),Z3722,Z950⟩,⟨(R (R Z1344 u25 25) u59 59),Z2379,Z3982,(R (R Z1344 u25 25) u59 59)⟩⟩,⟨⟨(R u7 Z286 7),Z1586,(R u120 Z2782 120),Z4112⟩,⟨(R u70 Z679 70),(R u70 Z1946 70),Z3158,(R u70 Z679 70)⟩,⟨(R Z1053 u69 69),Z2239,Z3898,(R Z1053 u69 69)⟩,⟨Z1389,Z2416,Z4000,Z1389⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u65 Z1679 65),(R u120 Z2840 120),Z4134⟩,⟨(R Z787 u76 76),(R u120 Z2043 120),(R (R Z3262 u123 123) u128 128),(R Z787 u76 76)⟩,⟨(R u71 Z1150 71),(R Z2275 u76 76),Z3924,(R u71 Z1150 71)⟩,⟨Z1456,Z2462,(R Z4022 u76 76),Z1456⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1513,(R (R Z2641 u116 116) u123 123),Z4049⟩,⟨Z484,Z1784,(R u121 Z2934 121),Z484⟩,⟨Z925,Z2165,Z3570,Z925⟩,⟨Z1269,Z2359,Z3962,Z1269⟩⟩,⟨⟨(R u6 Z257 6),(R u96 Z1565 96),Z2730,Z4081⟩,⟨Z622,Z1886,(R (R Z3102 u116 116) u123 123),Z622⟩,⟨(R Z1002 u116 116),(R Z2222 u123 123),Z3763,(R Z1002 u116 116)⟩,⟨Z1353,Z2383,Z3986,Z1353⟩⟩,⟨⟨(R u71 Z302 71),(R u96 Z1621 96),(R u120 Z2793 120),Z4117⟩,⟨(R u71 Z720 71),(R u70 Z1951 70),(R (R Z3205 u125 125) u128 128),(R u71 Z720 71)⟩,⟨(R u70 Z1093 70),Z2251,Z3906,(R u70 Z1093 70)⟩,⟨(R u96 Z1402 96),Z2421,Z4006,(R u96 Z1402 96)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1693,Z2845,Z4139⟩,⟨(R u65 Z832 65),(R u120 Z2054 120),Z3320,(R u65 Z832 65)⟩,⟨(R u71 Z1156 71),Z2311,Z3930,(R u71 Z1156 71)⟩,⟨Z1466,Z2479,(R Z4029 u76 76),Z1466⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1478 u125 125),(R Z2486 u128 128),Z4036⟩,⟨(R u65 Z408 65),Z1730,Z2858,Z4155⟩,⟨Z845,(R u121 Z2100 121),Z3341,Z845⟩,⟨(R u96 Z1200 96),(R Z2328 u125 125),Z3938,(R u96 Z1200 96)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u96 Z1520 96),(R Z2646 u123 123),Z4060⟩,⟨(R Z524 u76 76),Z1798,(R u121 Z2973 121),(R Z524 u76 76)⟩,⟨Z933,Z2170,Z3620,Z933⟩,⟨Z1296,Z2365,Z3970,Z1296⟩⟩,⟨⟨(R u70 Z274 70),Z1571,(R Z2747 u125 125),Z4088⟩,⟨(R u70 Z661 70),(R Z1900 u69 69),(R u61 (R u57 Z3112 57) 61),(R u70 Z661 70)⟩,⟨Z1037,Z2229,Z3863,Z1037⟩,⟨(R Z1373 u123 123),Z2409,Z3993,(R Z1373 u123 123)⟩⟩,⟨⟨(R u71 Z311 71),(R (R u96 Z1636 96) u128 128),(R u120 Z2833 120),Z4123⟩,⟨(R u71 Z729 71),(R u71 Z1994 71),Z3211,(R u71 Z729 71)⟩,⟨Z1105,Z2260,Z3912,Z1105⟩,⟨Z1410,Z2429,Z4013,Z1410⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1488,(R u121 Z2529 121),Z4040⟩,⟨Z437,Z1754,(R (R u120 (R Z2906 u116 116) 120) u128 128),Z4160⟩,⟨Z872,(R u121 Z2107 121),Z3376,Z872⟩,⟨(R u121 Z1249 121),Z2335,Z3946,(R u121 Z1249 121)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1526,(R u52 Z2656 52),Z4068⟩,⟨Z553,(R Z1849 u116 116),(R u121 Z2979 121),Z553⟩,⟨Z945,Z2201,Z3715,Z945⟩,⟨Z1319,Z2372,(R Z3979 u76 76),Z1319⟩⟩,⟨⟨(R u70 Z279 70),Z1576,(R Z2752 u125 125),Z4107⟩,⟨(R u70 Z674 70),(R u70 Z1940 70),(R u61 (R u57 Z3122 57) 61),(R u70 Z674 70)⟩,⟨Z1045,Z2235,Z3875,Z1045⟩,⟨Z1379,Z2413,Z3997,Z1379⟩⟩,⟨⟨Z315,(R u65 Z1670 65),(R u120 Z2837 120),Z4130⟩,⟨Z739,(R u71 Z2002 71),(R (R (R Z3258 u123 123) u125 125) u128 128),Z739⟩,⟨(R u71 Z1144 71),(R Z2271 u76 76),Z3920,(R u71 Z1144 71)⟩,⟨(R u96 Z1419 96),Z2433,(R Z4017 u76 76),(R u96 Z1419 96)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u96 Z1510 96),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z4046⟩,⟨(R Z473 u76 76),Z1778,(R (R u120 (R Z2911 u116 116) 120) u128 128),Z4167⟩,⟨(R Z897 u114 114),(R (R Z2140 u41 41) u58 58),Z3563,(R Z897 u114 114)⟩,⟨(R u121 Z1260 121),Z2356,Z3956,(R u121 Z1260 121)⟩⟩,⟨⟨(R Z189 u76 76),(R u96 Z1562 96),(R u52 (R u50 Z2663 50) 52),Z4076⟩,⟨Z616,Z1881,(R (R (R Z3099 u116 116) u123 123) u128 128),Z616⟩,⟨Z951,(R Z2219 u123 123),Z3724,Z951⟩,⟨(R (R Z1345 u25 25) u59 59),Z2380,Z3983,(R (R Z1345 u25 25) u59 59)⟩⟩,⟨⟨(R u7 Z287 7),(R u96 Z1614 96),(R u120 Z2783 120),Z4113⟩,⟨(R u7 Z706 7),(R u70 Z1947 70),Z3201,(R u7 Z706 7)⟩,⟨(R u70 Z1086 70),Z2240,Z3900,(R u70 Z1086 70)⟩,⟨Z1390,Z2418,Z4003,Z1390⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u65 Z1682 65),(R u120 Z2841 120),Z4135⟩,⟨(R u65 Z821 65),(R u120 Z2045 120),(R (R Z3263 u123 123) u125 125),(R u65 Z821 65)⟩,⟨(R u71 Z1152 71),Z2276,Z3927,(R u71 Z1152 71)⟩,⟨Z1457,Z2470,(R Z4023 u76 76),Z1457⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1514,(R (R Z2642 u116 116) u123 123),Z4051⟩,⟨Z516,Z1786,(R u121 Z2942 121),Z516⟩,⟨Z926,Z2166,Z3572,Z926⟩,⟨(R (R Z1291 u25 25) u58 58),Z2360,Z3964,(R (R Z1291 u25 25) u58 58)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u96 Z1566 96),Z2733,Z4082⟩,⟨Z625,Z1889,(R (R (R Z3103 u116 116) u123 123) u128 128),Z625⟩,⟨(R Z1003 u116 116),Z2223,Z3776,(R Z1003 u116 116)⟩,⟨Z1362,Z2385,Z3987,Z1362⟩⟩,⟨⟨(R u71 Z303 71),(R u96 Z1624 96),(R u120 Z2794 120),Z4118⟩,⟨(R u71 Z721 71),(R u7 Z1976 7),(R (R Z3206 u125 125) u128 128),(R u71 Z721 71)⟩,⟨(R u70 Z1099 70),Z2252,Z3907,(R u70 Z1099 70)⟩,⟨Z1403,Z2422,Z4009,Z1403⟩⟩,⟨⟨(R u65 Z396 65),(R u50 Z1701 50),Z2846,Z4142⟩,⟨(R u65 Z834 65),Z2059,Z3328,(R u65 Z834 65)⟩,⟨(R u120 Z1193 120),(R Z2323 u125 125),Z3933,(R u120 Z1193 120)⟩,⟨Z1468,(R Z2482 u128 128),(R Z4030 u76 76),Z1468⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z1479 u125 125),(R Z2487 u128 128),Z4037⟩,⟨(R u65 Z411 65),(R Z1742 u114 114),(R u120 Z2888 120),Z4156⟩,⟨(R u50 Z854 50),(R u121 Z2102 121),Z3352,(R u50 Z854 50)⟩,⟨(R u120 (R u96 Z1204 96) 120),Z2329,Z3940,(R u120 (R u96 Z1204 96) 120)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u96 Z1522 96),(R u52 (R u50 Z2649 50) 52),Z4061⟩,⟨(R Z525 u76 76),Z1830,(R u121 Z2975 121),(R Z525 u76 76)⟩,⟨Z935,(R (R Z2191 u41 41) u59 59),Z3707,Z935⟩,⟨Z1316,Z2367,Z3974,Z1316⟩⟩,⟨⟨(R u70 Z276 70),Z1572,(R Z2748 u125 125),Z4089⟩,⟨(R u70 Z664 70),(R Z1901 u69 69),(R u61 (R u57 Z3116 57) 61),(R u70 Z664 70)⟩,⟨Z1039,Z2230,Z3864,Z1039⟩,⟨(R Z1374 u123 123),Z2410,Z3994,(R Z1374 u123 123)⟩⟩,⟨⟨(R u71 Z312 71),(R (R u96 Z1637 96) u128 128),(R u120 Z2834 120),Z4124⟩,⟨(R u71 Z730 71),(R u71 Z1997 71),(R u61 Z3227 61),(R u71 Z730 71)⟩,⟨(R u7 Z1127 7),Z2261,Z3916,(R u7 Z1127 7)⟩,⟨(R u96 Z1412 96),Z2430,Z4014,(R u96 Z1412 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1505 u32 32),(R u121 Z2531 121),Z4042⟩,⟨Z466,Z1774,(R (R u120 (R Z2907 u116 116) 120) u128 128),Z4161⟩,⟨(R Z894 u114 114),(R u121 Z2109 121),Z3384,(R Z894 u114 114)⟩,⟨(R u121 Z1255 121),Z2340,Z3948,(R u121 Z1255 121)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1534,(R u52 Z2657 52),Z4072⟩,⟨Z609,(R Z1850 u116 116),(R u121 Z2982 121),Z609⟩,⟨Z947,Z2203,Z3716,Z947⟩,⟨Z1320,Z2374,(R Z3980 u76 76),Z1320⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1578,Z2753,Z4110⟩,⟨(R u70 Z676 70),(R u70 Z1941 70),(R u61 (R u57 Z3123 57) 61),(R u70 Z676 70)⟩,⟨Z1048,Z2236,Z3880,Z1048⟩,⟨Z1383,Z2414,Z3998,Z1383⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u65 Z1673 65),(R u120 Z2838 120),Z4131⟩,⟨(R u96 Z775 96),(R u71 Z2003 71),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u96 Z775 96)⟩,⟨(R u71 Z1146 71),(R Z2272 u76 76),Z3921,(R u71 Z1146 71)⟩,⟨Z1428,Z2435,(R Z4018 u76 76),Z1428⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u96 Z1511 96),Z2632,Z4047⟩,⟨Z474,Z1780,(R u121 Z2932 121),Z474⟩,⟨Z898,(R (R Z2141 u41 41) u58 58),Z3564,Z898⟩,⟨(R u121 Z1261 121),Z2357,Z3958,(R u121 Z1261 121)⟩⟩,⟨⟨(R u6 Z255 6),(R u96 Z1563 96),Z2700,Z4078⟩,⟨Z618,Z1883,(R (R (R Z3100 u116 116) u123 123) u128 128),Z618⟩,⟨(R Z1000 u116 116),(R Z2220 u123 123),Z3757,(R Z1000 u116 116)⟩,⟨(R (R Z1346 u25 25) u59 59),Z2381,Z3984,(R (R Z1346 u25 25) u59 59)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u96 Z1616 96),Z2787,Z4114⟩,⟨(R u71 Z714 71),(R u70 Z1949 70),Z3202,(R u71 Z714 71)⟩,⟨(R u70 Z1089 70),Z2242,Z3902,(R u70 Z1089 70)⟩,⟨Z1391,Z2419,Z4004,Z1391⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u65 Z1684 65),Z2843,Z4137⟩,⟨(R u65 Z824 65),(R u120 Z2049 120),Z3317,(R u65 Z824 65)⟩,⟨(R u71 Z1153 71),Z2304,Z3928,(R u71 Z1153 71)⟩,⟨Z1460,Z2472,(R Z4024 u76 76),Z1460⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1516,(R Z2643 u116 116),Z4054⟩,⟨Z519,Z1789,(R u121 Z2943 121),Z519⟩,⟨Z928,Z2167,Z3578,Z928⟩,⟨(R (R Z1292 u25 25) u58 58),Z2361,Z3967,(R (R Z1292 u25 25) u58 58)⟩⟩,⟨⟨(R u70 Z271 70),(R u96 Z1567 96),Z2738,Z4084⟩,⟨(R Z627 u69 69),Z1890,(R u61 (R u57 Z3106 57) 61),(R Z627 u69 69)⟩,⟨Z1032,Z2224,Z3823,Z1032⟩,⟨(R Z1370 u123 123),Z2388,Z3988,(R Z1370 u123 123)⟩⟩,⟨⟨(R u71 Z308 71),(R u96 Z1625 96),(R Z2804 u114 114),Z4120⟩,⟨(R u71 Z723 71),(R u71 Z1988 71),(R (R Z3207 u125 125) u128 128),(R u71 Z723 71)⟩,⟨(R u70 Z1100 70),Z2254,Z3908,(R u70 Z1100 70)⟩,⟨Z1405,Z2424,Z4010,Z1405⟩⟩,⟨⟨(R u65 Z399 65),(R u50 Z1707 50),Z2847,Z4144⟩,⟨(R u65 Z835 65),(R u121 Z2093 121),Z3331,(R u65 Z835 65)⟩,⟨(R u96 Z1194 96),(R Z2325 u125 125),Z3934,(R u96 Z1194 96)⟩,⟨Z1471,Z2483,(R Z4031 u76 76),Z1471⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
