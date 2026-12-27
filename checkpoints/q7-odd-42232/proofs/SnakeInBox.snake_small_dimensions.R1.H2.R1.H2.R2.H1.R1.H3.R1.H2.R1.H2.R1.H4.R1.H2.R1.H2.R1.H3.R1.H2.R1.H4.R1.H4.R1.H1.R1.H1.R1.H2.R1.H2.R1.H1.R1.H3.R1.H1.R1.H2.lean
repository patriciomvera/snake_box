import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (lf 286739) (lf 35737953558569) (lf 122610379350171) (lf 3211569)) (node (lf 1253401) (lf 106115557187765) (lf 23891640356) (lf 3441021)) (node (lf 56628003282983) (lf 5704884293) (lf 69826572574799) (lf 98967321215016)) (node (lf 16040468655) (lf 16040730831) (lf 1711436585126035516) (lf 139650862661696))) (node (node (lf 9887797121271134814212) (lf 106115288719541) (lf 68725718556701) (lf 3408193)) (node (lf 14631010459) (lf 69823350956091) (lf 136904835915977) (lf 14227767303)) (node (lf 10920724715757726105608) (lf 127008023060679) (lf 131407411994799) (lf 102266661453876)) (node (lf 106114751783085) (lf 132506252353743) (lf 141304358904001) (lf 131955623329876))) (node (node (lf 270353) (lf 106115288604825) (lf 123710025195727) (lf 3375461)) (node (lf 4228112407) (lf 140200551833775) (lf 131407411962059) (lf 14227767313)) (node (lf 8560118009301034107016) (lf 8560226109437932765320) (lf 132507057856721) (lf 116560447045686)) (node (lf 1482805) (lf 120960574849172) (lf 3416479) (lf 136354072559706))) (node (node (lf 99516339658901) (lf 855787295844155546) (lf 12986944728738600452128) (lf 3441009)) (node (lf 1351717) (lf 7121298999747529801888) (lf 8389501005) (lf 92369177608216)) (node (lf 12684992683) (lf 13758980293) (lf 140754200363192) (lf 126456320278586)) (node (lf 1396149973103861798) (lf 6510272537) (lf 3326223) (lf 15704490090)))) (node (node (node (lf 303109) (lf 66524279136297) (lf 122060556427418) (lf 3473717)) (node (lf 88520954929289) (lf 103916399665309) (lf 196819964190790) (lf 3383707)) (node (lf 56628540203047) (lf 14295867589) (lf 110621361574202983892762670) (lf 109962437656616)) (node (lf 12819226791) (lf 14966972615) (lf 141304358756543) (lf 123158724870216))) (node (node (lf 1417373) (lf 106115288719529) (lf 123709890977949) (lf 3547567)) (node (lf 6241361941) (lf 69823350956063) (lf 136905372803241) (lf 1015815)) (node (lf 128104447402149) (lf 127008023109831) (lf 140203773452463) (lf 117659824472116)) (node (lf 132504104607919) (lf 132506252353737) (lf 141303956119745) (lf 119861129461846))) (node (node (lf 1319057) (lf 7084382990303170461848) (lf 140202833862863) (lf 3539301)) (node (lf 53330676293661) (lf 35738356260913) (lf 1071986469458690218) (lf 14630920282)) (node (lf 129205167055019) (lf 14698520779) (lf 132506789224625) (lf 126456051843126)) (node (lf 1387141674337476628) (lf 14899929286) (lf 3383707) (lf 128657893703776))) (node (node (lf 98966516727957) (lf 35738222026805) (lf 123710025113761) (lf 3375481)) (node (lf 29140078370853) (lf 9445602264933327044768) (lf 132507057873069) (lf 105563317338136)) (node (lf 12684992677) (lf 14832771277) (lf 1040509) (lf 12483264570)) (node (lf 101717107957927) (lf 6510256201) (lf 3178789) (lf 139654083887216)))) (node (node (node (lf 581639) (lf 66524816023605) (lf 1810525) (lf 3424567)) (node (lf 720660063086346376) (lf 864795044787683484) (lf 131407277777123) (lf 1187845)) (node (lf 127005875314855) (lf 56630687899719) (lf 132507192090799) (lf 123156577386536)) (node (lf 1450033) (lf 1712209) (lf 140754602934462) (lf 136352864600136))) (node (node (lf 647215) (lf 136901614297257) (lf 123709890928797) (lf 3178833)) (node (lf 14832345243) (lf 106115691405487) (lf 1117024664621465768) (lf 11275477032)) (node (lf 128104984289445) (lf 40136939708425) (lf 62129856716849) (lf 128654940913716)) (node (lf 132504104607913) (lf 8855446076609906933904) (lf 1157564758318907584) (lf 131955757547606))) (node (node (lf 1234000593027235859) (lf 105016045559963) (lf 140202699579599) (lf 3457383)) (node (lf 123705863938201) (lf 11806208975238511067168) (lf 1941613) (lf 15704342545)) (node (lf 1417261) (lf 15772278987) (lf 9445818464106941382832) (lf 12214829110)) (node (lf 99517816152213) (lf 122060220711062) (lf 3244301) (lf 139653010145376))) (node (node (lf 30238650343447) (lf 35738221977645) (lf 1153045214564941984) (lf 3473785)) (node (lf 88253503491431971867082756) (lf 1859781) (lf 131957301805228) (lf 119856968712216)) (node (lf 3288719399) (lf 15906611405) (lf 1040491) (lf 117660629778496)) (node (lf 828762948696850582) (lf 5704851481) (lf 3309863) (lf 828762948696850582)))) (node (node (node (lf 110512261243017) (lf 35737953443865) (lf 68725987057749) (lf 3277117)) (node (lf 828750302635262088) (lf 1564735) (lf 1071983720075411622) (lf 1187847)) (node (lf 126456052433063) (lf 14430052551) (lf 140203907735759) (lf 136350717116456)) (node (lf 62126769446953) (lf 101553310987325458780586000) (lf 141304358969585) (lf 119860995244116))) (node (node (lf 1695919) (lf 136902151184565) (lf 1826911) (lf 3318163)) (node (lf 14832345237) (lf 140200686117039) (lf 1925227) (lf 12483436602)) (node (lf 8560118009301034123428) (lf 128107132035269) (lf 1657386792527724592) (lf 139650057355316)) (node (lf 12282405043) (lf 14765695172) (lf 3195139) (lf 123159932829786))) (node (node (lf 29139004497941) (lf 102816351084699) (lf 1144036915530088654) (lf 3285391)) (node (lf 1008894837687255184) (lf 141300197744825) (lf 8389533805) (lf 1015825)) (node (lf 4094009381) (lf 6241755205) (lf 2039929) (lf 116560715481146)) (node (lf 828761849185206420) (lf 8120885333) (lf 3211535) (lf 15436054630))) (node (node (lf 118209782161559) (lf 68723839311901) (lf 15772475619) (lf 3219847)) (node (lf 12081004709) (lf 124258371551428) (lf 62129856929871) (lf 131951596797976)) (node (lf 7449600047) (lf 7449747535) (lf 876603) (lf 128655746220096)) (node (lf 35737953558581) (lf 8120967193) (lf 3424553) (lf 35737953558581))))) (node (node (node (node (lf 1161947396767268868) (lf 35737953558553) (lf 121510733373595) (lf 3375413)) (node (lf 88520954929301) (lf 106115557187757) (lf 23891312676) (lf 3473789)) (node (lf 56628540153895) (lf 11953868503918762827780) (lf 69826438324327) (lf 100066832859176)) (node (lf 11745452199) (lf 13893198023) (lf 1720444884026638398) (lf 116561655005256))) (node (node (lf 1286289) (lf 101717107974313) (lf 105180088500219139439820828) (lf 3440961)) (node (lf 4093911069) (lf 35738356211759) (lf 136904835915945) (lf 14630469639)) (node (lf 10920724719606218145800) (lf 14430101703) (lf 140203773485263) (lf 105565196386356)) (node (lf 132503030849709) (lf 123709085556937) (lf 141304358772929) (lf 136353669906516))) (node (node (lf 401425) (lf 136902151184553) (lf 140202833862875) (lf 3391845)) (node (lf 6375596055) (lf 864796144299327662) (lf 131407411962027) (lf 14228267092)) (node (lf 102816082665643) (lf 1044945627757707400) (lf 141303419347121) (lf 117659958689846)) (node (lf 33538930286629) (lf 120960574849172) (lf 3449251) (lf 14630748250))) (node (node (lf 117108525703317) (lf 846779546229620890) (lf 123710025212113) (lf 3457393)) (node (lf 2751766563) (lf 9445602264933595545776) (lf 8389500973) (lf 98966247473176)) (node (lf 15906218155) (lf 14832738507) (lf 17181909176) (lf 128655343566906)) (node (lf 1396149973103861782) (lf 8120885321) (lf 3522835) (lf 139653681234026)))) (node (node (node (lf 565253) (lf 66524279136281) (lf 999920078253801626) (lf 3522869)) (node (lf 88520954912905) (lf 106115557138605) (lf 196819964190758) (lf 3408255)) (node (lf 88859811084653856798556166) (lf 117111747322053) (lf 132507192090855) (lf 116559507521576)) (node (lf 16040452263) (lf 16040714439) (lf 140203773386943) (lf 126457259802696))) (node (node (lf 1679517) (lf 106115288719513) (lf 121510733455565) (lf 3195205)) (node (lf 10805813403) (lf 69823216705591) (lf 132506789159081) (lf 17046683655)) (node (lf 128104984289447) (lf 1035945575865450695) (lf 8855513644349823500462) (lf 119858847760436)) (node (lf 106114751766697) (lf 8265082710607389065360) (lf 141303419248833) (lf 123159664394326))) (node (node (lf 1450129) (lf 9150449853405433594024) (lf 122610245099727) (lf 3359079)) (node (lf 53330676293657) (lf 35738222010417) (lf 1071986469458493610) (lf 15033171985)) (node (lf 102266259734699) (lf 15772262603) (lf 9445818464107210014928) (lf 128655075131446)) (node (lf 1387139475112755220) (lf 122060220711062) (lf 3178761) (lf 131956428636256))) (node (node (lf 116558702772373) (lf 35738222026797) (lf 141302345474209) (lf 3408249)) (node (lf 3020234789) (lf 9445602263833815416992) (lf 131957302051020) (lf 109961363914776)) (node (lf 15906218149) (lf 15906513101) (lf 1024107) (lf 139650460008506)) (node (lf 105015642742935) (lf 8120967253) (lf 3195173) (lf 16644014200)))) (node (node (node (lf 1122313) (lf 31339638497305) (lf 53332555817045) (lf 3473719)) (node (lf 828750302635278484) (lf 864795044787617948) (lf 1071984270166999238) (lf 14630469637)) (node (lf 127005875364007) (lf 56630687948871) (lf 140203907735783) (lf 126455112319016)) (node (lf 62126769446959) (lf 62128917192783) (lf 1153061708313116862) (lf 13422788680))) (node (node (lf 9961593105864873607174) (lf 136901614297241) (lf 1008927827197264028) (lf 3211601)) (node (lf 10805813397) (lf 140200686117051) (lf 1080992019110232232) (lf 12080783412)) (node (lf 128105521160357) (lf 5436416069) (lf 1657386792662171728) (lf 131953475846196)) (node (lf 7084346957107568115856) (lf 1744981) (lf 1157561459784024256) (lf 136353804124246))) (node (node (lf 1220629) (lf 103916399648923) (lf 1008928926708973774) (lf 3539303)) (node (lf 123708011454621) (lf 11806208974138999439392) (lf 7584194667) (lf 15704662122)) (node (lf 3288703013) (lf 129207314800843) (lf 9445818463007429755056) (lf 139650191573046)) (node (lf 103915996881045) (lf 122060220711062) (lf 3260685) (lf 128658296356966))) (node (node (lf 47832447000599) (lf 35738221977629) (lf 9445746397716005126304) (lf 3506553)) (node (lf 99517413531813) (lf 1663175) (lf 1957999) (lf 123155503644696)) (node (lf 4228259887) (lf 8707854109071898132676) (lf 1040475) (lf 119859653066816)) (node (lf 855785096552431766) (lf 8120868889) (lf 3326247) (lf 855785096552431766)))) (node (node (node (lf 92369178460297) (lf 66524816023593) (lf 68725987057741) (lf 3277119)) (node (lf 1269787) (lf 35738356244535) (lf 136905372803303) (lf 10200743943)) (node (lf 1384489) (lf 15503794375) (lf 140203907735727) (lf 11275305000)) (node (lf 91880723694654925561987088) (lf 114912858317001) (lf 141304358969569) (lf 123159530176596))) (node (node (lf 13825851536) (lf 101716973658265) (lf 69825498701911) (lf 3408225)) (node (lf 14832607389) (lf 105015911309487) (lf 7449976939) (lf 12886089792)) (node (lf 8560081976655523119240) (lf 128106595131529) (lf 141303419363561) (lf 102266795671606)) (node (lf 12550840499) (lf 120960574849172) (lf 3219847) (lf 126458467762266))) (node (node (lf 46732801155093) (lf 7010609527555859234970) (lf 1843297) (lf 3342703)) (node (lf 1008911880453062800) (lf 141300197744801) (lf 7584194637) (lf 1187964)) (node (lf 7315365933) (lf 7315497029) (lf 25233924152) (lf 117660227125306)) (node (lf 846776247694688404) (lf 5839167513) (lf 3244303) (lf 139653412798566))) (node (node (lf 12215058583) (lf 68723570810925) (lf 1892579) (lf 3375485)) (node (lf 1368103) (lf 1613893) (lf 69826572574823) (lf 136349643374616)) (node (lf 11879702699) (lf 7449731143) (lf 745531) (lf 131954281152576)) (node (lf 31339772813353) (lf 8120770585) (lf 3457321) (lf 31339772813353))))) (node (node (node (node (lf 73733) (lf 66524816023607) (lf 122610245001371) (lf 3391797)) (node (lf 84122774184073) (lf 106115557187741) (lf 195720318058532) (lf 3539325)) (node (lf 56628003266595) (lf 13758963909) (lf 69826438291535) (lf 102265856147496)) (node (lf 12819226795) (lf 14966972619) (lf 141304358887647) (lf 117661166649416))) (node (node (lf 1417361) (lf 101717107974297) (lf 123709890978005) (lf 3473729)) (node (lf 6241394717) (lf 35738356211743) (lf 128108608430249) (lf 15033171975)) (node (lf 10920724719606218129416) (lf 15503843527) (lf 140203773485231) (lf 109963242962996)) (node (lf 106114751783081) (lf 132505178579145) (lf 141303956250849) (lf 14228095060))) (node (node (lf 663569) (lf 136902151184537) (lf 123710025162959) (lf 3424613)) (node (lf 1318945) (lf 1144019321196298414) (lf 129207851638955) (lf 14362484822)) (node (lf 129204361732267) (lf 1044949476249747592) (lf 141303419314385) (lf 119858981978166)) (node (lf 33538661720085) (lf 1761367) (lf 3482023) (lf 139652607492186))) (node (node (lf 117110136316053) (lf 855786745484361882) (lf 141302345490653) (lf 3482023)) (node (lf 3020202019) (lf 9445602264933595545760) (lf 110016824881924623630434348) (lf 100065759117336)) (node (lf 11879686309) (lf 15906480331) (lf 16712007864) (lf 131953878499386)) (node (lf 1396146674501730326) (lf 5839069209) (lf 3227925) (lf 136355548954736)))) (node (node (node (lf 73735) (lf 35737953542185) (lf 120960977551514) (lf 3359031)) (node (lf 101715094446217) (lf 106115557138589) (lf 1612349146650951718) (lf 3441023)) (node (lf 100617059377319) (lf 116561924391109) (lf 140203907735787) (lf 117659019165736)) (node (lf 16040583343) (lf 16040845519) (lf 140754603065566) (lf 128656283091016))) (node (node (lf 1679533) (lf 136902151184567) (lf 121510733455517) (lf 3227973)) (node (lf 10537361557) (lf 96114251527134608856825886) (lf 136904835670185) (lf 10200743953)) (node (lf 128105521160359) (lf 1646665) (lf 9372026984762097385646) (lf 123157382692916)) (node (lf 132503030833321) (lf 8855378520966094717072) (lf 1157564758855909600) (lf 126458199326806))) (node (node (lf 1712273) (lf 9150449853405433495704) (lf 140202699612375) (lf 3408231)) (node (lf 87046200935750735069642768) (lf 11806208975238779568176) (lf 1062978719843958954) (lf 15033573472)) (node (lf 128654538801323) (lf 129207314784459) (lf 8892402629997261095088) (lf 131953610063926)) (node (lf 11363464596172608667668) (lf 14899929238) (lf 3178765) (lf 136354475212896))) (node (node (lf 116560313417877) (lf 68723839311931) (lf 1153045214564942032) (lf 3424633)) (node (lf 3557105701) (lf 1630405) (lf 131957302050988) (lf 116558433779736)) (node (lf 15906349229) (lf 14832738501) (lf 1024091) (lf 109964048269376)) (node (lf 855785096552530086) (lf 6510256153) (lf 3227941) (lf 139654620758136)))) (node (node (node (lf 40134926082057) (lf 66524279119913) (lf 68725987057755) (lf 3522871)) (node (lf 828746454143238280) (lf 851282596235411612) (lf 1071984270166999206) (lf 15704342533)) (node (lf 100067236446375) (lf 12027664488512367419398) (lf 132507192058063) (lf 128654135607336)) (node (lf 35737416605737) (lf 62128917192781) (lf 1153061708313116862) (lf 139651399532616))) (node (node (lf 1433745) (lf 106115288703145) (lf 995415378645057692) (lf 3195229)) (node (lf 14832378013) (lf 106115691372719) (lf 1117020816129196200) (lf 12215001142)) (node (lf 128104447385737) (lf 128106595147973) (lf 1657386792662171696) (lf 136351522422836)) (node (lf 8855234388183685070992) (lf 6241820741) (lf 3162371) (lf 14362312790))) (node (node (lf 29138736029715) (lf 105015911276699) (lf 1144037465621479630) (lf 3178861)) (node (lf 123708011454617) (lf 141300197744829) (lf 68727060930667) (lf 16107315312)) (node (lf 4094042157) (lf 15772377291) (lf 1859763) (lf 105565599039546)) (node (lf 846777897163571364) (lf 6510272597) (lf 3326221) (lf 131956831289446))) (node (node (lf 47832446984211) (lf 68723839311925) (lf 1153045214564843680) (lf 3539321)) (node (lf 11544101029) (lf 1859783) (lf 62129856929895) (lf 126454038577176)) (node (lf 7449485359) (lf 1695823) (lf 1040443) (lf 123158187999296)) (node (lf 855784546461073558) (lf 8120967241) (lf 3375401) (lf 855784546461073558)))) (node (node (node (lf 109961364504713) (lf 66524816023577) (lf 68725987057693) (lf 3350935)) (node (lf 120409073885339) (lf 35738356244527) (lf 132506789404873) (lf 12482723847)) (node (lf 31339370061863) (lf 118211393167559) (lf 140203773485287) (lf 139649252048936)) (node (lf 91882494582086001678942224) (lf 123709085573321) (lf 141304358969537) (lf 126458065109076))) (node (node (lf 1187857) (lf 136901614280873) (lf 69825364418639) (lf 3490145)) (node (lf 2214846487) (lf 140200551866551) (lf 131407546245291) (lf 13422362641)) (node (lf 8560118005452542083208) (lf 1044949476249747652) (lf 132507192074449) (lf 105565330604086)) (node (lf 12550856883) (lf 14765695124) (lf 3227907) (lf 128657491050586))) (node (node (lf 46732801187861) (lf 855787295844221098) (lf 6510321745) (lf 3375473)) (node (lf 1008911880453030032) (lf 141300197728441) (lf 7584194605) (lf 17046683665)) (node (lf 11879686315) (lf 7315628109) (lf 141303956185273) (lf 119859250413626)) (node (lf 846777897163456660) (lf 6510272585) (lf 3260687) (lf 131957099724906))) (node (node (lf 14362542231) (lf 68723570810909) (lf 1925347) (lf 3391869)) (node (lf 56627600613411) (lf 5167980613) (lf 62129856897103) (lf 10201563160)) (node (lf 11879702695) (lf 14027448523) (lf 8389500989) (lf 136352327729216)) (node (lf 31339772813337) (lf 1794139) (lf 3522857) (lf 31339772813337))))) (node (node (node (node (lf 172037) (lf 31339772715033) (lf 122060556427466) (lf 3424565)) (node (lf 101715094462613) (lf 103916399665325) (lf 1892455) (lf 3359103)) (node (lf 56628540137507) (lf 14295834821) (lf 110621361578709332567638062) (lf 105564391079976)) (node (lf 16040452267) (lf 16040714443) (lf 141304358887615) (lf 119860189937736))) (node (node (lf 1679505) (lf 136901614297269) (lf 123709890977997) (lf 3522881)) (node (lf 4093878293) (lf 69823350956087) (lf 136905372803273) (lf 15704342535)) (node (lf 97318121824421) (lf 15503909063) (lf 140203773452495) (lf 116560312827956)) (node (lf 132503030849705) (lf 132506252353741) (lf 141303956250817) (lf 139652204838996))) (node (node (lf 1187977) (lf 136901614182553) (lf 140202833862871) (lf 3457381)) (node (lf 53330676293663) (lf 1581121) (lf 1071986469458690250) (lf 14630469649)) (node (lf 129205167038635) (lf 1044949476249731208) (lf 141303419314353) (lf 123157516910646)) (node (lf 1387141674337476644) (lf 122609976533143) (lf 3547567) (lf 126458870415456))) (node (node (lf 117110136348821) (lf 1548349) (lf 141302345490641) (lf 3252619)) (node (lf 3557072931) (lf 9445602264933595480224) (lf 132507057873101) (lf 102264782405656)) (node (lf 15906250925) (lf 14027432133) (lf 140754200363192) (lf 136351925076026)) (node (lf 105015777091763) (lf 8120885273) (lf 3277089) (lf 16107143280)))) (node (node (node (lf 319495) (lf 35737953542169) (lf 122060489179290) (lf 3408183)) (node (lf 101715631349897) (lf 864795044787683500) (lf 196819494158374) (lf 3539327)) (node (lf 127005338443943) (lf 1630279) (lf 132507192090831) (lf 119858042454056)) (node (lf 8781505959783715651750) (lf 8781650092566125297862) (lf 140754603065534) (lf 131954818023496))) (node (node (lf 112161730035856) (lf 101717107875993) (lf 123709890928845) (lf 3227975)) (node (lf 12684861595) (lf 106115691405495) (lf 1117024664621465800) (lf 10201735192)) (node (lf 128104447402121) (lf 44535120453701) (lf 1974385) (lf 126455917625396)) (node (lf 132504104607917) (lf 8855446076609906966672) (lf 1157564758855909568) (lf 128657222615126))) (node (node (lf 1543675923) (lf 1531963) (lf 140202699612367) (lf 3424615)) (node (lf 106113677893785) (lf 11806208975238779568160) (lf 1071985919098699946) (lf 15436226662)) (node (lf 128655344107691) (lf 14698537163) (lf 9445818464107209818288) (lf 136351656640566)) (node (lf 101716973740181) (lf 14430027926) (lf 3195149) (lf 15033401440))) (node (node (lf 1237015) (lf 68723570860085) (lf 1013431976714698912) (lf 3449251)) (node (lf 3557138469) (lf 1663173) (lf 130307833036972) (lf 117657945423896)) (node (lf 8707709976289488486564) (lf 15906480325) (lf 1024059) (lf 116561118134336)) (node (lf 855785096552530070) (lf 8120868937) (lf 3162407) (lf 17046683772)))) (node (node (node (lf 79791760533807327459983364) (lf 66524279119897) (lf 68725718605909) (lf 3178813)) (node (lf 828750302635278472) (lf 864795044384964764) (lf 1044962122311188646) (lf 1015813)) (node (lf 126455515512999) (lf 13893181639) (lf 132507192058031) (lf 131952670539816)) (node (lf 62126769446957) (lf 62128917192777) (lf 140203706269886) (lf 117661971955796))) (node (node (lf 1695889) (lf 106115288703129) (lf 1008927826794610844) (lf 3277149)) (node (lf 12684861589) (lf 140200686117047) (lf 1117024664621220008) (lf 12482723857)) (node (lf 6789194545579406164104) (lf 114912455614601) (lf 1657386792661942320) (lf 12080611380)) (node (lf 8855301943827497287824) (lf 121510330671253) (lf 3187075) (lf 139652339056726))) (node (node (lf 46732801122323) (lf 105015911211163) (lf 1144037465621446862) (lf 3342701)) (node (lf 864779649611399312) (lf 106115691389089) (lf 8389501035) (lf 16644186232)) (node (lf 7315267629) (lf 5436448837) (lf 1851570) (lf 109963645616186)) (node (lf 846777897163571348) (lf 5839167561) (lf 3162383) (lf 136354877866086))) (node (node (lf 47832447049751) (lf 68723839311917) (lf 1153045214430625952) (lf 3187075)) (node (lf 12080971941) (lf 1859787) (lf 69826572574827) (lf 128653061865496)) (node (lf 7449468967) (lf 5436465223) (lf 876635) (lf 126456722931776)) (node (lf 1515577) (lf 6510157849) (lf 3408169) (lf 1515577)))) (node (node (node (lf 109962438246537) (lf 66524279021593) (lf 68725718556749) (lf 3375425)) (node (lf 12483526811) (lf 35738356244511) (lf 132506789404841) (lf 13422362631)) (node (lf 10920724719606218145828) (lf 127007486189767) (lf 131407411994831) (lf 100067638165556)) (node (lf 97318524526761) (lf 132505178595529) (lf 141304358904033) (lf 128657088397396))) (node (node (lf 139273) (lf 136901614280857) (lf 123710025195735) (lf 3514795)) (node (lf 4228128799) (lf 140200551866543) (lf 130307900334251) (lf 13422960712)) (node (lf 8560118009301034123400) (lf 936859236700815496) (lf 141303419347177) (lf 109963377180726)) (node (lf 102266796671155) (lf 14295793812) (lf 3350935) (lf 131956025983066))) (node (node (lf 83418980732527781374738436) (lf 855787295844221082) (lf 53332555735073) (lf 3408241)) (node (lf 2617548835) (lf 141300197630113) (lf 68727060930605) (lf 17046839422)) (node (lf 11611234469) (lf 14027432139) (lf 17181909224) (lf 123157785346106)) (node (lf 1499191) (lf 8120967255) (lf 3293455) (lf 136355146301546))) (node (node (lf 14362787991) (lf 95509714830349899919622172) (lf 23891640388) (lf 3416479)) (node (lf 30239724216359) (lf 5704851525) (lf 62129856897071) (lf 139648178307096)) (node (lf 12819243183) (lf 14966989007) (lf 8389369917) (lf 12885917760)) (node (lf 66524279136309) (lf 122610379350219) (lf 3178801) (lf 66524279136309))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e8c3d983d50f99 0xfac1ec87aa8fe3 0x1e5c1ef879a8fe7 0x1fc63f887f38fe6) (w 0x1fd60ff82050e45 0x1fd439e82110e3d 0xf7c1f187888fef 0x1eac1fa87848ff3)) (q (w 0x84439e47f98ff2 0x1ff603281d88ff7 0xf3a3ffc065077d 0xbbc263480180f2) (w 0x170c340480385e2 0x201e2ec8032900b 0xcc2dc86790bb1 0x41c08488098006))) (q (q (w 0x203622887f09017 0xf22407c34f05f1 0xa0412f48118642 0x113c20348138376) (w 0x122240bc353102b 0xc241dc48198c96 0x2076344860c9037 0x173240fc1e10cd2)) (q (w 0x208601085b50cee 0xd5426648238006 0x16d4001482588fa 0x209e27a848a8b6b) (w 0x16ec2e748298f8e 0x17642e7c0210b77 0x1494291803a8bb3 0x1f3a416c7d11057)))) (q (q (q (w 0x15b43e7482f8ad2 0x20bc3e848318f72 0x1f3c2b4882c9067 0x20c43668355099e) (w 0xc641e7482d88fa 0x20de17d83be906b 0x133c0b68365005d 0x3bc41048398992)) (q (w 0x172440c48218006 0x20ee256855e9033 0x72241ec4790aad 0xea41fc5c10c0a) (w 0x1b344198841889e 0x210e41681491062 0x20c225fc4bf0aad 0x131a418c843081e))) (q (q (w 0xbc203884386e2 0x274420882b08fa 0x1b343e7856d0f72 0x20c44168149028e) (w 0x40c0f048319066 0x211e03981e2908b 0x11fc323c5c50c8d 0xf5c3c448498ce2)) (q (w 0x1ee41a9803a9097 0x20b40a486cd0ada 0x1942416c7cf1062 0x213630988318cca) (w 0x202e03b80751015 0x190c427c67f0cd5 0x192c34485f490a3 0xd942064853823e))))) (q (q (q (q (w 0x1f242b587ce90ab 0x1632416c82d10af 0x63401d48598b32 0x166c2b1485b8716) (w 0x217e17f848290bb 0x180c430c6890c95 0x7ec08181cb091e 0x219613781c690c7)) (q (w 0x7c2433c321079d 0x1812434c1b9044e 0x111c23a484f909e 0x199c317486b8b46) (w 0x8b42b145db8bb6 0x21b611685608c5f 0x1982437c44d07a5 0x19a2438c66d0cde))) (q (q (w 0x1a24343487390c2 0x21d61b884328d0f 0x120c43bc6470c11 0x21ee11e856490f3) (w 0x1022305c5c70c15 0xd54207487d884a 0x220622383cc90ff 0x1582441c81d0c05)) (q (w 0x16a42af48858472 0x222633f867c910f 0x144c2c7488b8cd6 0x223e1218560911b) (w 0x112c448c353081d 0x17ee2e285fa9127 0x22560dc822703dd 0x19c444bc8310915)))) (q (q (q (w 0x226e0de81ee9133 0x21ea44ec4d90901 0x19a42ad487b895a 0x19b62e1866c913f) (w 0x187e30686890c3d 0x17d2450c4a70abd 0x190a451c1e1103a 0x10fc1e648a58cfe)) (q (w 0x22a633f8604914f 0x9fa455c2390ac5 0x22a431046178c2e 0x22be1138562915b) (w 0xea458c49b0abd 0xc8424948b38312 0x22de293858c916b 0xaf412f48b988a2))) (q (q (w 0x44424a48bb837a 0x226e157889a917b 0x122245fc4fb0915 0x201430348c189f6) (w 0x2c0048482900b 0x17e633785f89187 0x123a2fec5c70bf9 0x227e44f85c90c96)) (q (w 0x1592462c44d0799 0x16fc2f048c7844e 0xa040ea45bf8066 0xedc0ed45e18376) (w 0x232e18884889193 0x186e2ee86590c35 0x17da466c8610c81 0x143442c48cf8cfe)))))) (q (q (q (q (q (w 0x234e11f856291a3 0x156a46ac1f70ac9 0x23662e088d78cd6 0x181246dc1bb1079) (w 0x145424948d991b2 0x237e18e83d091bb 0x25a470c8cf0c09 0x1642471c24101aa)) (q (w 0x146c2ca48e5856e 0x154a473c2b90b2b 0x94013804d09de 0x23ae28b855091d3) (w 0x124c24b85170229 0xca446e48ed864e 0x23be11481ec91bb 0xa3a478c111027d))) (q (q (w 0x1202147c2910052 0x16c0e4429190ee 0x23d62b586d291e7 0x23de35a82b705d1) (w 0x11fa2dac5b70b69 0xacc17345b785fe 0x23ee2b586da91f3 0x173401048fd8da6)) (q (w 0x7fc47b86ba8b9b 0x23de02580490422 0x23fe06382a505a1 0x240629988190cb9) (w 0xca481c311072e 0x241606485d98bb2 0x11fa2dcc6790b71 0x40c247490789a6)))) (q (q (q (w 0x242e14d81e29213 0xbf423f490d80e6 0x243e1cb853885fb 0x752488c3970a65) (w 0x1202489c2270372 0x189a48ac5c30c8a 0x190c24045c78b8e 0x245e33586278b82)) (q (w 0x126c27988cb0d9d 0x13402588e90a9e 0x13be013802509de 0x163248cc23d0ac1) (w 0x13cc244491b89e6 0x129c27786be923b 0x247e0cc853489df 0x22bc490c3d90dad))) (q (q (w 0x262491c6c500fe 0x8c03f823300da 0x1aba492c049008e 0x1b14492892787b6) (w 0x248436184651246 0x1b32491c6c30d8a 0x1b14361892307aa 0x2496187833e9247)) (q (w 0x242493c23f124d 0x249c1ed86af00da 0x1b0c02480470046 0x1b6a491c9230d8a) (w 0x15a436f49278ad2 0x248e49185629253 0x8c4918465086d 0x1b0c3628921004e))))) (q (q (q (q (w 0x248e2b786da9243 0x25c357492b8d72 0x12402381f7043a 0xbd41788340925b) (w 0x24c6083848a925f 0x8c21b843f0869 0x25a490c921004e 0x24d6357893380f2)) (q (w 0x12402381f7042e 0x71c43b885e926f 0x19bc327485f81da 0x184633786108c9f) (w 0xd1249cc1030915 0xca49dc3210942 0x134423f45db8bb6 0x9c2238432927b))) (q (q (w 0x78249fc44d0046 0x171632885c50c26 0x932328c0ed0901 0x1ad2126c24b00ca) (w 0x7dc102821d126a 0x163a49ac049008e 0x14c41b494189e6 0x2476187891c906f)) (q (w 0x12c24a1c4f50911 0x3b40e349458642 0x1e41198096928f 0x159411685b09293) (w 0x253649386de9297 0x19404c493f927e 0x82c35986af129f 0x12402381f703fe)))) (q (q (q (w 0xa6413382e092a3 0x25560dd825e92a7 0x71a4abc6890cb9 0x256607686850c16) (w 0x23d24adc08700f5 0xadc2c7895d8a1a 0xf7c366495f8db6 0x15b436489618886)) (q (w 0x1b4c286854e92c7 0x16044b2c56b09a2 0x7924b3c04d0096 0x144c03986cf0206) (w 0x9142c786b10d5e 0x172436b860d0486 0x99c4b3867b12c6 0x12417482e703ee))) (q (q (w 0x257c35a86db0096 0x258e2b786b892bf 0x1b6c4af89698566 0x1afc25586b092bf) (w 0x156c1f1820912d7 0x123c14c85c492db 0x40c10083110b1e 0x129c36786b10d7e)) (q (w 0x12c2a8849b0952 0x171636d895d009a 0x1b6a474c04b11d1 0x12fc131496f92ba) (w 0x1b4c36481bb0802 0x15ac2b686b30d72 0x259c133827504da 0x25b433585c10cfa))))))) (q (q (q (q (q (q (w 0x1b5c4b785510a9e 0x1b6c026804b0b8a 0x1b144a6895f0d76 0x25aa25fc411127e) (w 0x17162ad83e30436 0x9b435c82bd0b1d 0x19ac2e0867d12ce 0x13402585510b8a)) (q (w 0x1aca2e0c6db12ba 0x171636d8275115e 0x120435980e11225 0xaf426882930ca2) (w 0x13bc286858f0a9e 0x17242e1864b0c8a 0x17144b3867b0d02 0x1b5c2af84a90d62))) (q (q (w 0x1aec25f86b50b82 0x12c012802312be 0x24fc3628411009a 0x97a149c6db129a) (w 0x1b4c35c84c70aaa 0x16042b5856f09a2 0x1b341ef86d6897f 0x1b1414984650b32)) (q (w 0x1b22149c94d127e 0x170636d84ef8ada 0x24fc362894d12c2 0x1726108855a8b8b) (w 0x160233dc42509dd 0x1b6c20886c989b2 0x256413382930daa 0x90c13386b30d62)))) (q (q (q (w 0xba417381f70472 0x1b5c2ce804b0092 0x1b6c4b4894d0b8a 0x19ec3664913929a) (w 0x1b6c49083e112b3 0x258649f86c512bf 0x160408f88cf0cf9 0x1b3c08184d901da)) (q (w 0xf744ac467d8942 0x9d40cc867d0d7e 0x234c12386b30d62 0x158c0fb89610d5e) (w 0x1aec14986d50abe 0x1b6c2e286d71226 0x1044490893f0d8a 0x11c11f894e8527))) (q (q (w 0x3b4358467d8092 0x7240298099048e 0x1a042e18607038e 0xa5c13a81f9097e) (w 0xf84357867d0d66 0x1b3422983ff0802 0xa4c23285890b0a 0x11c01b80250046)) (q (w 0x24fc36284110092 0x171436b86db129a 0xa4e48986bb1242 0x1ae445d84010141) (w 0x9401182971246 0xa4c35a8913129a 0x12fe1f086cc8527 0xa4c33e895f0d5d))))) (q (q (q (q (w 0x24fc36285c50dae 0x25742cb42939242 0x1b6c2d982930b8b 0x11f4295467d8502) (w 0x1b3e01b803508f6 0x244e2cb88cf8aae 0x19f6149867d0b32 0x244a33dc67b0db5)) (q (w 0x19f633e859f0526 0x19f414b85a11225 0x19f614980250046 0x244e207835511e9) (w 0x94c14b85a30866 0x8c36d867d0376 0x19f61498027004a 0x103c12c84f11049))) (q (q (w 0x10cc47e892186aa 0xa4c01380250046 0x209412c840e9247 0x1bc0f1493f86aa) (w 0x156c4458580929b 0xa4c208893f09a2 0x1acc0de86b503fe 0x9d427788f50376)) (q (w 0x248c2d186db0d76 0x233c36b81bb0d66 0x1202445c2930b2e 0x181c0e448cf89a6) (w 0x1b6a491c5c300a6 0x1716149888b0b8a 0x130c25e893f0aad 0x12f4490825c897b)))) (q (q (q (w 0x12f61498027004a 0x14c1df82fb08fd 0x170c30386450392 0x7e413a85810d02) (w 0x6f40dd86b50d66 0x1b4c26a84110aae 0x10cc21b84bd0d9e 0x1b6c36a85970d76)) (q (w 0x17142cc859d0b36 0xa4c01380230cfa 0x12f623e88f4804f 0x95448944c38db6) (w 0x9c14984c30aae 0x170e36d84ef0db6 0x18f22e2c94d0799 0x9c2c8463d8c7e))) (q (q (w 0x78c40581e0804f 0x19f633286628c7f 0x1b3e4a889370d69 0x1b12405c47d0aad) (w 0xc9c1e4488b87be 0x15ac40586d291eb 0x16de26c85b69227 0x190e335867f0c86)) (q (w 0x992013c293004d 0x136429944c5898a 0x170e2e189629243 0x24de35780790d69) (w 0x18524a6c20503c5 0x109436146158c52 0x169c45549518d9a 0x257603d83cc92b3)))))) (q (q (q (q (q (w 0x1b6a4afc5a71161 0x9c49449139226 0xf24179840f04aa 0x9e2e082930d8a) (w 0x258a4b0c59d0ac5 0x9e36d8913004e 0x155a4b3c66f0c89 0x191423f4969837a)) (q (w 0x21fa322c66f05f6 0x164425e855704aa 0x15ac36f86b90da6 0x170414985690ade) (w 0x15a436f85c30db6 0x66429c44bd8db6 0x3a413881c68b87 0x1ae61e287f081d3))) (q (q (w 0x165c2c682b30b65 0x1224466847e92d7 0x71a4b6c311119b 0x19dc2eb496f90ee) (w 0x3b44b786508baf 0x25c62bc87ae92df 0x1d7a4b9c4a90abd 0x15424bac75707d2)) (q (w 0x163a4bbc1a70a36 0x22c24bcc51b057e 0x15ec3de497b8b32 0x25fe2cc855e92fb) (w 0x8044c0c29b03c1 0x13d426a85329307 0xb540f64985872e 0x15a43d342d585ba)))) (q (q (q (w 0x16744c3c7a505bb 0x13ac01684ec9313 0x13b614082e089d7 0x99412e80af1071) (w 0x262e2b487a4815f 0x163c2c8838d0075 0x1e6c22283c8931b 0x1bb401d83f90646)) (q (w 0x1b24c7c6c300f2 0xb844c8c281050a 0xc5c1ce83450256 0x6406a80990076) (w 0xf8c1f387830dda 0x15644c787970fe2 0x7b4086889b0d86 0x2632095c229037a))) (q (q (w 0x12b42b3498d8b3a 0x255e4ab864a931f 0x26344c349938a66 0x7b4086812b0f46) (w 0x4ae3618229037a 0x1e7a4c6c391067d 0x15ac3d249958ad6 0x2ac06c49978f3e)) (q (w 0x2636187898c81b3 0x15b43cc499985f6 0x267622685969337 0x15b43cf87991056) (w 0x1e5c3d286c30ad6 0x1e642bb879e933f 0x163c2c8844d1056 0x268618c83c89057))))) (q (q (q (q (w 0x1e824cfc99f130d 0x12b42b249a38362 0x269e0dd825c934b 0xab24d4c4d90f49) (w 0x13f427f80330c36 0x186e07d81e4855b 0x165a4d5c5a30fe1 0x16744d549ad89e6)) (q (w 0x26ae4c3899f078a 0x1b24d7c019012d 0x12b43f849b1815a 0x2644c882e49367) (w 0x644cf86b901aa 0x1e8a4c8c9ab131e 0x1bb44d5898f07ce 0x18aa4c8c99f1322))) (q (q (w 0x199c316462b8cf2 0x842dd86008c5b 0xf9c4cf45bb8336 0x90c3d182410dda) (w 0x16e400149919322 0x267e21f83c88b73 0xb744c486c31055 0xccc299482b8f4a)) (q (w 0x122432586890cba 0x13642c784f3119a 0x1e8416e83110f4a 0x1e0c25184a90f3a) (w 0x1e9441587971322 0x262444743339312 0x10543cc43338666 0x192e1fa879a882b)))) (q (q (q (w 0x1e8c4c887830b46 0xb763d282dd0666 0x1bb232ec3e30f2d 0x722415c24107f6) (w 0x78202cc05904fa 0x16420bcc17902ee 0xec1fa879b0892 0x1b0c14082e3034a)) (q (w 0x1e8c16e89910f06 0x14342c7488f8666 0x26441fa87829313 0x16424d5c3330f46) (w 0x186c09b49b5888e 0x1bb400e80e100e6 0xba413380d5038e 0x14d24dbc6c305c6))) (q (q (w 0x6444d189411352 0x1e6c4da8797136e 0x1814331860d1356 0x19a433f86650d12) (w 0x7fc2ad866b0ce2 0x1e8c4c8888f0e4e 0xb7409587410666 0x1e8c4c887831056)) (q (w 0xca095c7a70666 0x15a409541918bae 0x13a4017412b8f4a 0x15c43cf42dd89ce) (w 0x175e33786068667 0x211a302c0190131 0xacc4c3460783fa 0x147c263412b8256)))))))) (q (q (q (q (q (q (q (w 0xcfa306c35308f2 0xb414b46638736 0xb3a332c0bb086e 0x362337c0cb041e) (w 0x12406d40d98092 0x37602480dc81b7 0x6da06bc04901ad 0x12c0d941b78096)) (q (w 0x6d602581b48367 0xeba1d6c04d0759 0x1341d543af809a 0xec602683b08757) (w 0x5a33fc2390bc1 0x1141cc4005800a 0xc0e0058302802f 0x42a18ac0110629))) (q (q (w 0x24078410b801e 0x66e021819a81e3 0x332003c00700bd 0x10c0ce40418082) (w 0x17e0fb88f68087 0x263a066c5a111cd 0x13d4465419d848e 0xab627d82ac8733)) (q (w 0x82001c5bd0005 0x174401045bd8ba6 0x862ea80208ba3 0xca2e9c5dd0065) (w 0x178c02840338bbe 0x19dc2f740518c52 0x177633c85ea8bab 0x17922efc6790c69)))) (q (q (q (w 0x199c2f645e38cce 0xe33380028bcb 0x174a2dec6590b79 0x18e401945d38cb2) (w 0x17ae30e85f28067 0x12010c61d0041 0x23b2002c03f001a 0x187c166400d88f6)) (q (w 0xa6c100810303c2 0x32c10c82d2807f 0x131c0b184ce8bdb 0x17ce1aa82f88bdf) (w 0x159230ec20d128d 0x5a407a46298942 0x10b42f7802e8c6b 0x17bc278463987fe))) (q (q (w 0xf8437d4659898e 0x1962333c7cd0f66 0x1bba33bc2ef0612 0x1d7233cc3df07f2) (w 0x20ae2b686898ade 0x18e6149842b0c71 0x2e61df80b90771 0x19e43d583e70de5)) (q (w 0x1bc403987448cf3 0x86410086e4911f 0x1c0c10186e091cf 0x11c00f48e791ce) (w 0x23b623d8492803f 0xcfa333c6790ccd 0xfdc3c848f7860e 0x1baa4a0c7cd0df6))))) (q (q (q (q (w 0x1bca4c8c78907f2 0x25044c883f507f6 0x26462b4876a9283 0x14fc26349a38ade) (w 0x24243a949a98a76 0x1f724d5c71d0fb6 0x1f8a4dbc4d909ae 0x15ac3de49b989ae)) (q (w 0xbe24dec56d1377 0x1d8a4dfc389070a 0x52a4e0c56f0ad6 0xe144e1c4cf0bde) (w 0xb7426343858072 0x19c14681d6938b 0x27262b587ae938f 0xe4e1ca83930bb1))) (q (q (w 0x17661bf83890689 0xf3a4e5c4510075 0x273e1df89cd85da 0x18724e8c1450995) (w 0x854391461d84d2 0x84438049d38e0e 0x225a4e9c9d30436 0x9142b148978206)) (q (w 0xfe0cc803e93ab 0x158a4ebc4a10abd 0xaac0f149d98466 0xf541ee878293b7) (w 0x2774425879a93bb 0x1f741cb878c9097 0x17b60cc85ec93bb 0xf324efc1990599)))) (q (q (q (w 0x20dc0e549e180f2 0x20de45288a90906 0x274c2ad49e381da 0x1394010865693a7) (w 0x195e441861c8043 0x71a441c50b0925 0x1740e448d991b2 0x19bc45681c893cb)) (q (w 0x5dc08f49e780b6 0xa6c3a9417782ea 0x9a44f349e98f02 0x27ae002812093cf) (w 0x1fba4f6c3ed0dfd 0x127445a49ef8aea 0x27bc12789a293e3 0x27ce03c809493df))) (q (q (w 0x1e41e782ed0771 0x108c2de863693eb 0x105620c84148c6f 0xea4fbc3df0f6d) (w 0x32c16749f98d66 0xd7c1d549fb84da 0x40c40f855a8757 0x27fe056806893fb)) (q (w 0x1262500c0ed0241 0x174c2f34a038226 0x179e134866e8ba7 0x178c0034a058542) (w 0x178e18782f8800f 0xe4a4f3c20f13cd 0x20140e44045808a 0x20161cb87088727)))))) (q (q (q (q (q (w 0x14ca020c5d30081 0x1e9a1cac39506b6 0x3f424545d387d6 0x86406582d081fb) (w 0x173c26d85388433 0x1592503c807008a 0x9a44ef4a098936 0x162e5800493bf)) (q (w 0x282e024804d08e9 0x11da506c65f0a65 0x282c024804d0526 0x282e222803a8527) (w 0xef2467c0ed119d 0x83c4794a0f884a 0x28462d4862e91e7 0xa509c5a913a9))) (q (q (w 0x10fc4f0400380ae 0x213e42781c8942b 0x12520d7c1af0a9d 0x15544e14a178a16) (w 0x286600c83429387 0x4f202ac0550391 0x2752088c1110462 0x8dc2f04a1b8b3a)) (q (w 0x220e23c8882943b 0x1d7a410c0e71041 0x97250fc56f105a 0xd542064a21857a) (w 0x1094512c9ff1447 0x229432f4a27941e 0x2452515c91f1453 0x9b401f4a2d81da)))) (q (q (q (w 0x78406082ac945f 0x218440e848b03ca 0x25bc081864104ea 0x58413242ad8ca2) (w 0x20fc307416184be 0x21e643c81c6907f 0x28c6340896708fd 0x1032519c0530779)) (q (w 0xc4c4044a35813a 0x202625383468627 0x120251bc06503ad 0x9dc2c04a3981de) (w 0x16742c8427789c6 0x14742c744e38566 0x28f606d80989477 0x66448a86230599))) (q (q (w 0x9d44a3491581da 0x28fe0cc811e928f 0x22aa520c2470ac5 0x245c2ad4a438b52) (w 0x782522c0ed122f 0x5242644a47854e 0x43415a81f29493 0x293622185909497)) (q (w 0x293e0c981790a69 0x28e16880a30599 0x10f6280843d0b05 0x156a528c1810369) (w 0x40c10488999132 0x295630a81e494a7 0x9fe13f85bd0c31 0x159a2dec1150931))))) (q (q (q (q (w 0x159230cc5a7094e 0x167c2c64a578946 0x279613989e494b3 0x99252dc149099d) (w 0x9c40e44a5d8292 0x298628685b294bf 0x9c40e381530599 0x299615f825c94c7)) (q (w 0x7b2533c5a51161 0x62c08b4a698446 0x29b60c4811694d7 0x165a537c0d708e9) (w 0x1e444d4a71857a 0x1642539c22b1137 0x165a53ac5970a76 0x131a53bc523089e))) (q (q (w 0x29ee2038a79871a 0x131a088c4a30221 0x47a53ec3530a1e 0x2962075c19501d6) (w 0xde400b41958886 0x11e42908a4894b3 0x159e254856694ff 0x40608081770915)) (q (w 0x16020bbc3011041 0x147424c482184ea 0x7fc46c4a8188f2 0xab60fd82ac91b3) (w 0x2a0e05d80b104c1 0x1c82542c8450f59 0x1c7c3998723007e 0x1bd2543c7010e5e)))) (q (q (q (w 0x7840f1810300e6 0x2dc0344a85950a 0x2a260fc81e0816f 0x21462ad8851120d) (w 0x2e00580090909 0x12161d485ab08ed 0x1dfc3b489810ea1 0x260603d8866920f)) (q (w 0x14a4545c2b90b1d 0xbf627082fc951b 0x127c547c10f0929 0x2a4e1d4846c9523) (w 0x28da54ac0ab0141 0x2ec0174a978376 0x15a43a94a9986e2 0x156c43885349537))) (q (q (w 0x8fc00d48718332 0x16fc32d4a9d847a 0xa1c144802e953f 0x2a8e0dd81d51543) (w 0x29b60f88a6d03dd 0x64407185cb13d5 0x122c18881790626 0x30433888310bf6)) (q (w 0x79403a807303c2 0x1872189c669103a 0xb822e5c0ed0522 0x97c05580f5024e) (w 0xabc11081dd03da 0x2b440941278052 0x13b2093c2af024e 0xd1a276c04b0092))))))) (q (q (q (q (q (q (w 0xef24f5c34505da 0x1fc04b4aa580ca 0x11c1128096954f 0xa4c25f4aa98092) (w 0xba41598294897f 0x12c02488f8852b 0x2aae17883b891f3 0x2592556c50d0da5)) (q (w 0x11fa4b2c04d0096 0xe5c17f85331452 0x2ac613a81c8955f 0xf22559c4d70901) (w 0xf644a84ab585ea 0x17062e0802707be 0x1b120abc1570599 0x814496821d126e))) (q (q (w 0x24de0cc82d2925b 0x1a024a8c355080d 0x111c2374ab7945a 0x13402486c5004e) (w 0xa4c2cd86d707b2 0x137c0cb8534804f 0x2ae6119856489bf 0x9e36d80271251)) (q (w 0x19ee013867b0d85 0x1b0c26186770771 0x1614369867b004e 0x134024846f11f6) (w 0x1b7c149859f0cf6 0x1943594027924e 0x4da149c0530392 0x291a33dc4a30232)))) (q (q (q (w 0x40c24586530c2a 0x13742e646b38402 0x23ee10d855a8da7 0x1b342ad83df1259) (w 0x130c4b44929804e 0x9cc13a8020925b 0x291424181cd06b6 0x27e452f86b101da)) (q (w 0x25c5548053045e 0xd434880370122 0x22940248047007a 0x1e4494866b1152) (w 0x297e2d388a0839b 0xf7c36186cf0d89 0x9c36683eb0ab6 0x254c0f14aa98dae))) (q (q (w 0x25c04c806f0526 0xa4e0258049008e 0x254e01383f90d99 0x1b5a55dc3e10d89) (w 0xbec1a34abd87f2 0x23be15b88ee957f 0x120254fca9f0a11 0x2afc23f4ac181be)) (q (w 0x254e4a986d6957f 0x208a561c23d0ac5 0x83c13a805500b2 0x16634c803d0d22) (w 0xfa435f8319067d 0x13402383b90d86 0x12f417d80270d9a 0x1b6c26c847f1576))))) (q (q (q (q (w 0x23a234cc0270d9a 0x13402585510a1a 0x163a411c9270dbe 0x2aee2d088e98566) (w 0x5cc0214ac58a1a 0x254a021c2cf05a6 0x1b7c36d89650b32 0x5ce34c86d5124e)) (q (w 0x199a4a9c1bb12c5 0x165c2c7844d0b32 0x1a142e382cf0532 0x9d4013850d1042) (w 0x188c2eb8058958f 0x10742e786010086 0x9d42778ac70836 0x3b407780e7041e))) (q (q (w 0x5cc2ab895313f2 0xf401a8691006e 0x1b3406580810986 0x1b5436d88fd004e) (w 0xf649386df0d32 0x16844b1828111f1 0xf435d86990daa 0x10e36d89270dbe)) (q (w 0x1ac425484ab1281 0x208c02189f901da 0xdc01e86bb0b42 0x249c36f8027006a) (w 0xf634c86d50102 0x249c36f89650901 0x6ec2ab40438db6 0x10c2cc8abc80b3)))) (q (q (q (w 0x1b3434c86d5007a 0xf649386df004e 0x10e26189530aad 0xfb40e48a330d85) (w 0x10c4fc820f04ea 0x1b5c25e859d0d76 0xd401b86db07f2 0x249c36f80270d9a)) (q (w 0xf601e86490c16 0x1b52021c4d90559 0x249c36f84d912ca 0x256c496882a82e7) (w 0xcd41e483cf089a 0xee42af83bd0ac6 0xfdc36186c50d7e 0x1b5c25e83ed097e))) (q (q (w 0x1b7c01386cd07f2 0xf601e86db124e 0xab645281730ca1 0x94011829505d5) (w 0x235a011c04b0092 0x8c12086b1055a 0x17c36d803d0d5e 0x1b7c01b803513f2)) (q (w 0x14c1dd4295924e 0x72436182fb055b 0x2084208841908fe 0x19ac45288891152) (w 0xa5435d82751252 0xd401b89f900be 0x1b6c0b989270dbe 0x1b0a02fc0270d9a)))))) (q (q (q (q (q (w 0x1b341f585c1154a 0xf43578295804e 0x153202fc6d700be 0x12c26884d7155a) (w 0x12f649386df009a 0x22941fa8abf0d7d 0x13402389290cd6 0x1aec36b80270d9a)) (q (w 0x249c36f805f0b42 0x2914358404d897a 0x27e449a84ab097b 0xfd414a86c50d7e) (w 0x1b3401a803707be 0x1b5c01e86af004e 0x1b7c02f85a10d76 0x1ad225fc04d124e))) (q (q (w 0x1ac407688d9039a 0xfd436286bf0956 0x1abc01386cd07be 0x1aec36b8211007a) (w 0x1b7c02f86d50b42 0xdc4fc8275124e 0x135c2d086bb006a 0x13449386df097e)) (q (w 0xa5402f86d50db6 0x13636b803d0d5e 0x8dc4b182b309d9 0xf435789270dbe) (w 0x13429785b30db6 0x27e20e6c05f004e 0xdc01a81cd1552 0x1ad43678292852b)))) (q (q (q (w 0x222c01e86af13ea 0x160420884190d86 0x19a444488a9103a 0xb8413382950cd6) (w 0x12c024892b0566 0x1b5c49386df0d9a 0x14bc2d986db09b2 0x27e402f8027009a)) (q (w 0x12601b8035039a 0x1240fb82410979 0x13642d981cd13f2 0xdc36d804d0a5e) (w 0xf43578027006a 0x24aa013c05f0dae 0x19ec0a04049837a 0x12c0238035048e))) (q (q (w 0x11e013803d0d5e 0x3e4023896f0d61 0x1ad401281f904ea 0xdc01a89f90092) (w 0x1aec1228022804b 0x249c36f8173004a 0x1b6c013803d0d5e 0x1aec26c80248047)) (q (w 0x8c2cc859d0daa 0x9c49386df0db6 0x8c0dd892a8047 0x9655b88208047) (w 0x194a011c0231225 0xa9c544402794aa 0x19411d81d8806b 0x1e411281f0806f))))) (q (q (q (q (w 0xaf40f6403d8372 0x31c4824047837a 0xa9c0818a888093 0x1360fc81c68097) (w 0xaac0f0405f84ea 0x7361ea87b482e7 0xea0f8c0231165 0x15bc3ac403b8046)) (q (w 0xa560de8a208527 0x2a42114c2291495 0xe341c244bd8a2e 0x3a610680e8870b) (w 0x291225fc2f10ced 0x240bb44c3842a 0x5de10689148013 0x13b601180ad005d))) (q (q (w 0xea277c0231395 0x640a045c18316 0x1364106896e8cef 0x1dc43d8870d04ea) (w 0x1a462cd858c8cf7 0x1f0a34cc83f108d 0x15ec3e146af8aee 0x1ad6292858e8d63)) (q (w 0x114435dc5230b19 0x1b0e16086b48d7f 0x1b1630e88ad13bd 0x37405980190129) (w 0x4340f640dd81b6 0x2c41b684368d9b 0x1b3e177840f080e 0xdf61be835f075d)))) (q (q (q (w 0x2c436ac369086d 0xdf61be840f080e 0x10543cd84170f71 0x1b5e244872e882f) (w 0x1b6e101829b13f5 0x1c8c38f86e30e42 0x208e2b787548dbf 0x15bc41fc4d90ec9)) (q (w 0x222e2b78720908f 0x27a459c029086d 0x103c20388d78162 0x1c841368a8691f3) (w 0x3b438248fd8e46 0x1cec34e8042920b 0x1d9438287610d6e 0x1ade0fc890a8d3b))) (q (q (w 0x25b2485c56b0e61 0xbb41a2491385fe 0x914121801b1012 0x8c25383a90c32) (w 0x20262b487368c33 0x125248ac5690e71 0xbfc46649278226 0x245648a8736919b)) (q (w 0x153a063c0c70089 0x8c23480d305ba 0x24a61d6846c88d3 0x16322a9c4ab0aa5) (w 0x35423a492b8a32 0x17345278190925b 0x254e2b78736926b 0x256e081810701e1))))))))) (q (q (q (q (q (q (q (q (w 0xf224b1c019154d 0x14a42cb4965863a 0x90c2d385669397 0x277e0c2814a8acf) (w 0x132a31fc2050c7d 0xfb437349f593be 0x291652987049443 0x133426381870295)) (q (w 0x1f9c2b487e89497 0x15a42b987c294ab 0x2a462b687c4950f 0x160a554ca870fde) (w 0x13fc5034aad854e 0x20c4247848b06f6 0x78413586130cfa 0x9ae47f82cd0146))) (q (q (w 0x75407088a3023d 0x40c13587690376 0x99c36c86a90d2e 0x86437e823f059a) (w 0x10c4017426b8332 0x452451c023085e 0x281e24b88ed0316 0x64430b4ab78aaa)) (q (w 0x3040aa82c9014e 0x47c0e381cb06f6 0x123c0f081e50202 0x20742fe860b0916) (w 0x120c320864910c2 0x47e0fd810301da 0x7720aac38711f1 0x2a822fec16d02d6)))) (q (q (q (w 0x169445046178046 0x16340c682c29143 0x78a550c447136a 0xeb255ec943109a) (w 0xeb6238847506d2 0x2afe3f482a70ef5 0xef2420c0231081 0x2b260328ac7816a)) (q (w 0x8c216842b005d 0x24ce11789329597 0x3bc240815b038d 0x29c1ad85d081df) (w 0x2b360e381cb0906 0xba41cc0231071 0x8c42d402f8046 0x76011801c90b7))) (q (q (w 0xb7200dc0230035 0x8c05742dd8046 0x271601189c4815f 0x2a8a505c0231415) (w 0x8c54e4aa38046 0x8e0118a98953b 0x55a4efc25713bd 0x9340ed415782b6)) (q (w 0x15b43d4415b83aa 0xa14141802e849b 0x2a66294858e850b 0x25fa10cc1990431) (w 0x15dc3ae4acf894e 0x35c23b45778af2 0x2b4e118856495a3 0x8c400d4ad5895a))))) (q (q (q (q (w 0x22b40e34ad78466 0xd3401742cd859a 0x2b662048407013a 0xa36146828b005d) (w 0x2b6e2a3853f02dd 0xea56ec06103ad 0x25e42c78adf8a32 0x2b8e0be81b495c3)) (q (w 0xf4a572c0f503b9 0x16cc2c643d389de 0x44c16081ec95cf 0x2bae45183bc95d3) (w 0x1b32576c1650369 0x165a577c1b90446 0xd545254af18a46 0x17962f285d09497))) (q (q (w 0x15442a581670365 0x148428f803a8367 0x2bd623d849895e7 0xe3457bc18d0075) (w 0x2bee0bf854e95f3 0xb3a57ec3270931 0xd542634aff84ea 0xec19183d29603)) (q (w 0x2c0e23283b887a7 0x1a2582c10d03e5 0xea583c3bf0172 0x134c5154b098582) (w 0x31c1684b0b919e 0x2c3607981dc818f 0x165a587c55503b1 0xa3456e4b118a3a)))) (q (q (q (w 0xd7c17c4add805e 0xea1a0c3050682 0x176a287c50f0a22 0x7840bc83150182) (w 0x19a440e831303ca 0x19c4418848b06f6 0x10fc3db41798206 0xc4e1f583d90fa2)) (q (w 0x24b218ac8730ab5 0x83409045db8b56 0xd344e2412181da 0x15ac3f54b13805e) (w 0x214258bc7df162b 0x1c7c39987310fea 0x26143a348518e6a 0x1cfc3a6874b0e92))) (q (q (w 0x2c662b587d28e93 0x1eac3cb83ed0ddd 0xf541ed86f29637 0x1bb41f0879a963b) (w 0x1f7a58dcb1b163a 0xccc3d34b1d8ad6 0x2c7e2b887e08667 0x27dc3f64b218fde)) (q (w 0xf543d349f78fa2 0x15ac3f14b238fa2 0x2c8c3db4b258ad2 0x2c9e5928b209647) (w 0x2ca63da83dd0f9d 0x1f6c39c80430ea5 0x2cae36e86ab0e3a 0x1fbc3da843b0f9d)))))) (q (q (q (q (q (w 0x1d4408f87368877 0x1aa436c87d90e36 0x2cb65948792823f 0x130c39c4b2f964a) (w 0x1fbc3f6871d1372 0x2cc62b487d89373 0x28da599c5690e35 0x15a458f4b35846e)) (q (w 0x1edc1ee87d0963f 0x268c5904b378f2a 0xcd619a83c89673 0x1be259dc2b715cd) (w 0x1dec39987cb13ce 0x2cc0364b3d8eca 0x1c9259fc095012e 0x1cbc39487310732))) (q (q (w 0x2d0e4ab89849683 0x1e443d983dd0f99 0x27bc3b447918ff2 0x1fe6056809e8f9b) (w 0x1f825a2c9a30f99 0x2d1e4e087690af2 0x1322189c3130f4d 0x1da25a4c18d030a)) (q (w 0x2d364d18b4b8aea 0x2d3e38e88fb0f01 0x1f9a37dc3db0df5 0x26de4db87e109a6) (w 0x1ed25a8c5b10ac5 0x1bf25a9c79307c6 0x2d563c987b507ca 0x1e7a5abc27512dd)))) (q (q (q (w 0xd9c1864b5987b2 0x187438d4b5b8672 0x2d763b487370efe 0x1e945afc3d90f69) (w 0x1e941f587ce96c3 0x1e541f487d096c7 0x1e125b3c7a716cb 0x1fea5b4c3d907de)) (q (w 0x7e43be47fb8fea 0x823a7c7fb0e9e 0x40c41347fb93ca 0x1eae1f487aa93cb) (w 0x5da2dec4a30b79 0xbbc203417784ea 0x2db62b7876496d7 0xea5b7c3230075))) (q (q (w 0x25b43ed4b718896 0x1d4c0ff873896e7 0x1d9c2b787ea96eb 0x2416482872096ef) (w 0xea0ecc1b903b1 0xbbc59382bf102a 0xe41614b79968e 0x1e541eb87b696f7)) (q (w 0x197632e878296fb 0x2dfe3f1856b0fdd 0x2e063f68b750ab5 0x27d60c689d113e9) (w 0xec20382f10709 0x1fba5c1c2ef13ea 0x2e1e3b58b858ade 0x1fb45c4c5690fd5))))) (q (q (q (q (w 0x213e427855a9717 0xef25c1cb8316f1 0x2e3e2048b8d8ff2 0x10325c8c8170075) (w 0xea5c9c4cb04ae 0x2be45c94b95871a 0x2e0c5bc82ef080e 0x2e0e102855a96f3)) (q (w 0x1fa25cbc3e70dfd 0x47c5ccc5691656 0x2e7630b81da9737 0x1e943da83d90fd5) (w 0x235e46b840e973f 0x2e863e783df0f69 0x1f643f3803f0e35 0xfe3b487510efe))) (q (q (w 0x75a5d1c0390589 0x63457d42218442 0x2e9614681d695f7 0x103a5d3c2ed0791) (w 0x2eae2168ba9813e 0x2eb61b6830d05de 0x1c6a5d7c56f0ecd 0x1d443ec87eb13fa)) (q (w 0x2ece17788d69763 0x23f647e856f0d39 0x1cdc5dac269007d 0x23f647e87690efe) (w 0x1da25d9cbb316f1 0x21045a24bb79322 0x2de45d983ff13ea 0x8940ec49f5968e)))) (q (q (q (w 0x24b62d1892c83b3 0x1bba5bcc22503a9 0x11d25d9c3f307b2 0x163216bc2d705b2) (w 0x2d043994bb9831a 0x2eee214802e9683 0x2ef63e889ed0f4d 0x27f246bc35511ad)) (q (w 0x162c2634bbf8412 0xe342964bc187fe 0x1d325e1c3ff098e 0x2e725e2c74b09aa) (w 0x11341e44b9d8376 0x2126424855a978f 0x216c2c64bc9936e 0xf225e5c44d178e))) (q (q (w 0x11e45934bcd96e2 0x2f461fc86fc979f 0x155a5e9c1470999 0x210212ac40f04aa) (w 0x2f5e5938bd5857e 0x9525ecc56b0fb9 0x95617882ef17ae 0x200c12b8b95081d)) (q (w 0xbc417784cd1692 0x6140bf816e9007 0x2e560dd80f69693 0x9564fa880304a9) (w 0x140e3ea85030fb9 0x140c27d84f70fa5 0x1b7e36f872c8a07 0x1dfc104829b1761))))))) (q (q (q (q (q (q (w 0x1da43f5871b0ea2 0x27d607687369007 0x2ec63b482a10efd 0x1df439a84d70b95) (w 0x1d9c3ef87190fd6 0x1c661fa87d089af 0xce423647358fda 0x1fd43a7871e8ecf)) (q (w 0xaae15587408efb 0x2f5e221844d0f21 0x1cea5edc7f90819 0x21425eec755054e) (w 0x15a43bf474f8e9e 0x2f7e07981d490a3 0xbbc20384430fe1 0x14a4087849897c3))) (q (q (w 0x7d4117807c97c7 0x2f9601d810d03da 0x2a0426481830075 0x11e43068a3b0b0a) (w 0x15bc3b04a819622 0x211e423858097cf 0x1d825f4c52513a1 0x15d43b24beb8aea)) (q (w 0x2fbe5f584fb17db 0x2fc626381870999 0x2fce2ba85690ed1 0x1e8a5fac44d0fe1) (w 0x3c237dc7b30df6 0x20a43e445e58bca 0x1ece2c282e68f47 0x1bb2414c56f0eb5)))) (q (q (q (w 0x1bec5d9879707ce 0x1c2c2f6876e8df7 0x17040f94bb38dda 0xd4c220840697ef) (w 0x6e411181d497f3 0x1ce4108878097f7 0x29e61a98a7897fb 0x29ea5ffc1a102dd)) (q (w 0xa9c3aa4a7b86a6 0x1d8415087769803 0x1d7c20c87589807 0x27a43b54c058ed2) (w 0x29605282d293d3 0x21e0f6808703e9 0x260a603c43f080d 0xf643ad49838206))) (q (q (w 0x166c5264c098eb2 0x22ae2ce88aa949b 0x302e3f384190f95 0x1e5a5dacbb50efd) (w 0x212c3cbc7850f56 0x212e2b787ce8f57 0x212e425856f0399 0x212c606c56f0f49)) (q (w 0x1d641ea875a9097 0x212e4258c0f8ebe 0x1d5c3ad83e50dcd 0x1844311826a9823) (w 0xef2135c29b0402 0x13042ab4c1397b6 0x15bc34e87208983 0x30561f086fc8d3b))))) (q (q (q (q (w 0x30663e78c178f6a 0x1e3c3d883e50df1 0x307608981ec9837 0x1d44359c4fb0d65) (w 0x1f643f3871b0efe 0x308601c8456983f 0x14b62638bf10a59 0x1e7a589c50d1625)) (q (w 0x15ac2c0882d0832 0x1dfc27a891e9847 0x1c6c3ec87e70fc2 0x2294341865f1846) (w 0x308e4db847f0c8e 0x2c9a612c443164d 0xa0459a4c27889a 0x302c3d04b358376))) (q (q (w 0x30a64e487b49817 0x1cda55fcabf0e99 0x1c6a615c71b0986 0x4a40c749f593ea) (w 0x30be1f986f6985b 0x30c61c4838d0931 0x1c543a580ed11b1 0xba46cc7df0e62)) (q (w 0x101c2048361013a 0x1d3e3a78bc89867 0x13125e4c3130fd9 0x2622262c555080a) (w 0x9642ab49898b32 0x16644bc44cd899a 0x30de1ee87b6986b 0x29ee53d8bf10075)))) (q (q (q (w 0x1c1e10282090e0d 0x30b60a18c2d02dd 0x1e261f583ef0f11 0x2ffa61cc10d031d) (w 0x29ec5934bff8286 0x155a61dc2ef05e2 0xbc0cf8c2d04a6 0xbc41838309096a)) (q (w 0x1e4261ec7f10a36 0xec12a8c3d093a 0x30ec2268443089e 0x30f6177840d013a) (w 0xc1c2578be3096d 0x113401d8c3d17c2 0xbc41768c3b089e 0x2f860be8498896f))) (q (q (w 0x2f8e0c181870931 0x694170812d031d 0xbc453d8b46825b 0x12de17784b7187b) (w 0x4b609681a50f65 0x192e3c4864b0f05 0x5bc56d854908e5 0xbbc25b84068a93)) (q (w 0x1e0e5f88b26896f 0x1e261eb83db0dd5 0x95425b8a4d164d 0x113c61a803a8f67) (w 0xbbc1788a7b164e 0x146c01d4c3f896e 0x2d1a620c44f0b1e 0xbbc1788a7b187e)))))) (q (q (q (q (q (w 0xa145ff802e987f 0x1ebc3c4879e97ff 0x9740bd82e28f13 0x5bc0c08be09887) (w 0x12cc2ab8253172a 0x29ec3d94b958286 0x310a3d9c2ef05e2 0x2f860dd82810472)) (q (w 0x12cc14280d90259 0x61c18383091436 0x2ffa06cc59d0b1e 0x4b607b84b3060a) (w 0x4b4622c4ad0f55 0xec5f08a9901b2 0x30ec227844d0b3a 0x27461f84b704aa))) (q (q (w 0x3663d982ef081a 0x158a096c307165d 0x30b40b785850266 0x94c12c8b95033e) (w 0xc1c1848557005e 0x1bf2099c2f105da 0x1e943e7825987da 0x1b40488b1a965f)) (q (w 0x97414a81bb00fe 0xbc611814304ce 0x1eac19d83050942 0xec0998c4505f6) (w 0x36c61d844f089a 0x29ec25b825501b2 0x103404e8c3f05e2 0xea036c7b305de)))) (q (q (q (w 0xbbc61e40d98882 0x29442c7406d80da 0x101a099c59d05ce 0xea036c2ef00da) (w 0xffc1788bf114f2 0xc1c3c844b780da 0x2c9a3d9c06d084a 0x12dc17687b3178e)) (q (w 0x294625b8c248f67 0x12dc5288c270fe1 0x2a6401d44b78f66 0x2fcc59b47b3889e) (w 0x29e6412814714a3 0x129c18684251596 0x2c9c03684b706da 0x2cde2cc8c409637))) (q (q (w 0x2c6c612c7831799 0x95417682f1166e 0x2c6e25b806d07fe 0xffc178878301b1) (w 0xf743da478380da 0x29e2613c793166f 0x1e0c0368acb060e 0x2c9a096c783025a)) (q (w 0xbc418684a11786 0xdb43c18c21025a 0x4b658d84b700da 0x26dc5aa8a310b01) (w 0x1e0c12380928f07 0x984133828501b6 0xbec259803b0286 0xc1c0b081bd00fe))))) (q (q (q (q (w 0x1e0e0b0855517a6 0x1e0c01d8be9168d 0x10041ff836d0822 0x12dc2278255149a) (w 0x1b456583b7085a 0x2cb23c1cb1b025a 0x11fc32386830b02 0x2d1c4db826104ce)) (q (w 0xec29484990306 0x1e0c2508a8105e2 0x1b4200841105f6 0x95425b8a4d1636) (w 0x1e0e096844f05da 0x9d4518c56b0ef1 0x6f4611811f1216 0x2d1c127825f0376))) (q (q (w 0x128401d813317e2 0x2ec178830d095a 0x1e0c21b8029016a 0x10041ff836d05f6) (w 0x12dc5268b1b00da 0x4b6096844f04aa 0x1f9a099c28504c1 0xbc461244b796da)) (q (w 0x4b422683ff05da 0x21344c1412d80da 0x29e6250830c8f07 0xbc41778bd31689) (w 0x2a060368acb164e 0x2c6e3c683f50f91 0xe3a5e1cbd3164d 0xe3e28c85930a8a)))) (q (q (q (w 0x2ea2610c1471049 0x25b43d74c2385de 0x1f62612c78d0fa6 0x15ac3da879312da) (w 0x103c26689b7184a 0xc1c17d82ef05e2 0x9542cb84f314ea 0x4b417683c91502)) (q (w 0x4b4036842d1846 0x1ebc5ac87de9503 0x30262b78c089847 0xbbc5e1c2f11785) (w 0x4b43678429005e 0x27c036836d1502 0x1b3c21482ef081e 0x30960368a81025a))) (q (q (w 0xe3c2cf85950075 0x2e7c3a78b1c871f 0x122c58c459592d2 0x3ec23f864110c2) (w 0x5742cb813709e6 0x3cc0dd823b04ba 0x2e7c37d85950c2e 0x1bea2cac9b7005e)) (q (w 0xe3c2588595125a 0x2d6c17882fb17a6 0xbc177830d0676 0xbb46128bc70852) (w 0xdb4540812d0d9e 0x2dda186c25500da 0x2f1c1868b9f1812 0xc3654082ed184a)))))))) (q (q (q (q (q (q (q (w 0xc346128a4d0d9d 0xc36540812d04aa 0x10a40178bd31649 0xbc41e486cf173e) (w 0xdb4176812d05de 0x2f0c565433b80da 0x2d14177833b00da 0xe3e4e5803a8677)) (q (w 0x4b419d85970a4e 0x2c9a19dc255061a 0x2e542de803b0a4e 0x128c24d84cd12d2) (w 0x4b42078acb05da 0x29e425082f105de 0xc3419d806d06da 0xf242128a50899b))) (q (q (w 0x29e409684cd05da 0xcec250806d06da 0x2c445a3406d861a 0x4b412a84cd00da) (w 0x50c5b7406d861a 0x5a60b48296825b 0x255413181850299 0x95601688b2829b)) (q (w 0x2b2a14bc34f0075 0x87c37e416182c2 0x133621283b88677 0x29222cac4271775) (w 0x8dc56e45bd8a22 0x1d3e2ca84708df7 0x1f9a459cacb0771 0xba524c7e11286)))) (q (q (q (w 0x1024203809d0692 0x294650a86e88693 0xf02540c31905f1 0xe2c2964add9596) (w 0x2d6e1aa82f9098e 0x2dbe12f840114e9 0xea5cac44f1255 0x58c12e4bbb857e)) (q (w 0x13ec55641638506 0x15a43ec87510efe 0x7fc3a84bc394aa 0x10945524c258e6e) (w 0x2b760338adc985b 0x30ee2078429013d 0x199a5accb590f5d 0x30fe3f88c3d8ffe))) (q (q (w 0x1f743e489dd0a65 0x1f5448887c693bb 0x15d43ac4c418f16 0x2ace0768ab2988b) (w 0x35a549c4251525 0xc0e540ab8156 0x130c07e80e9159a 0x229433888311152)) (q (w 0x3b410a855b0cd6 0x195407784e48007 0x1fea07ec2150322 0x141407e82a902ae) (w 0x19d42e388a90006 0x19c441885fb0202 0x229424184c306b6 0x3b410a855b0cd6))))) (q (q (q (q (w 0xc04270847e8007 0x4060af80f481fb 0x55e17d893d0619 0x123a154c34d06e5) (w 0xdca007c011001e 0x46273834d084e 0x974180c147005d 0xa340dc82af024e)) (q (w 0xbc069874e89c3 0x34c27481ae81a7 0x1cf2069c3a90b56 0xd7423f44e594a2) (w 0x3d427681da86bb 0x185c12e825f028e 0x76e14c8bb10376 0x2d8a069c50f01a5))) (q (q (w 0x11f42f944ed8ad2 0x1d1c4f086f28a0b 0x1d444f086fc8be7 0x139c03680108cab) (w 0x15a44d08b5e8023 0x274180474f9316 0x1fee12f830184ba 0x442b480d30efd)) (q (w 0x1d3c25a40d38752 0x27f415d87508e9f 0x185c0dd81db04ba 0xc01d87370292) (w 0x230c25c8b4d0ad2 0x20c4007866b114a 0x262c163855b0ce2 0x15a436c40038a5e)))) (q (q (q (w 0xac423482e683b7 0x16ac14285110352 0x2d342b4877f0076 0x6ec180881285cf) (w 0xc1734301851a 0x443a7844103b6 0xe59384b50752 0x86c069844105cd)) (q (w 0x12d41d480110006 0x1d42001c4ed164e 0xc04270829913fa 0xe0018b328023) (w 0x98a069c9ef0ebd 0xddc24442e78806 0x9cc1ad80208603 0x22a40e380e90906))) (q (q (w 0x86c47d866b114a 0xc59840218986 0x51c17384ca8007 0x10ac1b942e79596) (w 0x139c1a683a50616 0x138603684cc88d3 0x1d3e0dd86170ff5 0x82461c7ff17a1)) (q (w 0x1dfc461873713ea 0x20bc34b86d90e36 0x42010c4b90ad2 0x9fa008c7ff0676) (w 0x72c0e3835b014e 0x2294454848301de 0x854261855b0cd6 0x1c6c008873713ea)))))) (q (q (q (q (q (w 0x15d42b486970db2 0x14bc01082c7169a 0x138403684b508d2 0x465988b270006) (w 0x8656580670779 0x1c12053c09d1445 0x29c077c7210986 0x844f78acb09a2)) (q (w 0xc00884e905ba 0xd545404003964e 0x2b2c56c401188fa 0xcee23e8b0084ff) (w 0x1972001c0031711 0xfbc3d2435b96d2 0xc25585690f26 0x29f42de803a89c3))) (q (q (w 0x165456c465d88fa 0x24f62b787569187 0x27f623e83550bdd 0x27124a0c7ff1281) (w 0x11f41aa82f9123a 0x292e23e8a4a94a3 0xa1c07981bb03a9 0x250626689409503)) (q (w 0xeee1dd87f90811 0x1fea270c4e11711 0x6f41578285850a 0x2c062b48792959b) (w 0x267a001c0030956 0xf8c3da8c0705e6 0xc2708569084a 0x274216840c89c3)))) (q (q (q (w 0x1f3a528c35514a2 0x1384001856907ea 0x138641487b48007 0xb741aa8acb1469) (w 0xc5c44a3589d2 0x8d407981368007 0xb7428889d096bf 0x2da6452815693a3)) (q (w 0xdca5c4c14304b9 0x61412f437380da 0x120c43b804c9763 0x10a416e865c988f) (w 0x13a413f85d29893 0x1dac62487d10cba 0x1fbc3f68b7f0ade 0x1fbc4a88b2496ff))) (q (q (w 0x1eda5bfc00316fe 0x13a432e4c4987b2 0x31361f587d09897 0x2f22627c5fd0619) (w 0x251c39c4c51899a 0xc4c1fc86ff0ffe 0x22a40ab8c510fa2 0x2d3c10d866b114a)) (q (w 0x1fbc5bf87ed0f02 0x2e5a4a3c0030e3a 0xc4c212848501aa 0x2dfc3f6843f0f6e) (w 0x2e5e4a38003096a 0x2f265bf80031791 0x2cd4628c3f90dfd 0x20c45284c538fa2))))) (q (q (q (q (w 0x156c268867100da 0x1ce44dc82150986 0x251c5cb8bc918a6 0xc38e87db0fda) (w 0x251e00187ef1346 0x10fc3db83e30fd9 0xc5bf84ab0f2a 0xeac26549b9928e)) (q (w 0x26e438c43ab8a9e 0x1fb44a384ab0f2a 0x4458f40038006 0x153e33588a502ae) (w 0x153c38cc5690f69 0xe8c236494787b2 0x16541a449b9884e 0x2a8c5bfc0f314a3))) (q (q (w 0x251c2ad81f71372 0x4459349479316 0x12bc2d789469547 0x2d340018b8b0962) (w 0x230418783c8928f 0x2e5e338883114aa 0x139450a82110dc5 0x156c1f987f50efa)) (q (w 0x1c62272cb8b172e 0x2e2c27287f587b2 0x2cc44a3898b0006 0x10fc3fa898a89cb) (w 0x1332272cb8b09ca 0x2b423b3c4250ece 0x283c1dc80670672 0x2f924a3c425185a)))) (q (q (q (w 0x1a1c5e182bb037a 0xec2e48b4d0cd2 0x251c2b4877f0e6e 0x1d9c21c843f0882) (w 0x2e2c25784b109ca 0x1d42272c0030b5e 0x1d9e14c82a714d2 0x29a65c584e509d9)) (q (w 0x1c64032801913e5 0x2f0c1e5843a93e7 0x9fc540822300f6 0x10e43b385828797) (w 0x3ec0dd8b1f0796 0x22fc5a587ff061e 0x20c434381571182 0x19ac3388669114a))) (q (q (w 0x15a43f384fb0efe 0x1d444f986fc8797 0x2e0c1fc83df03ee 0x1f3c3bf83cb0ab6) (w 0xf7c38c43cb8ad2 0x22940ab8b1f0022 0xf2c39b85c90cd6 0x2cc42b4877f0f9e)) (q (w 0x12bc25884e514d2 0x78a1e5c0031716 0x2dfc2f0443b83fe 0x139611a85750ed2) (w 0xc3c3fa84390791 0x2e2c33888311182 0xc4c585690fce 0x7fc27287368d0f))))))) (q (q (q (q (q (q (w 0x1bf4272ca150ea2 0x1a1c2ad8b6107e6 0xf2c5c584b11316 0x1a1e21c80030ad2) (w 0x22943b3c1570999 0xf9c38c47f58cd6 0x262e61689a10dfa 0x35423783390999)) (q (w 0x262c39b82170dfa 0x1a1c21287f50ab6 0xf2c5c584af0872 0x1e92237c0030ad2) (w 0x267c38c83d90fea 0x19c441888c1061e 0x10fc27246878fce 0x1e944c5873689cb))) (q (q (w 0x139437e83f3042e 0x43404344e5887e 0x2fe43fac1bd0076 0x160c58f8b4d0532) (w 0x259c3b3498b884a 0x7fc3a8898b0d1a 0x35400c87370132 0xf9c21286fd154a)) (q (w 0x7dc272871916c2 0x13ec23786870ab6 0x12bc25885690fce 0x2cc41e580031716) (w 0x15a45e887ce88df 0x1a1e18387fe89cb 0x13924c5ca811595 0x12ba276c4ed0d0e)))) (q (q (q (w 0xea2a7c0030a9e 0x1e422589f38452 0x7fc3a88a6993c2 0x15a439b854f0ab6) (w 0x2e2c1e5846f09da 0x139400184b1095e 0x2e821e5c46f1716 0x313c56544e58ad2)) (q (w 0x13b655280650ffe 0x11bc5c583cb09c9 0x22940ab8aa28797 0x11be3358003095e) (w 0x1e9a272c3d90f4d 0x11bc3db83d9099a 0x2e2c33588a502ae 0x2854624446f8796))) (q (q (w 0x251c3a986ff0f4e 0x16bc5fe8b83043a 0x28722a7c55b0f02 0x30b418989a316fe) (w 0x11bc2a787ef0962 0xc2578b8b0796 0x251e21f89a08b5f 0x16bc37f83e70f6e)) (q (w 0xc2578b8b0796 0x2fe415787f48b5f 0x1e9c2128b271346 0x285404c87b707b2) (w 0x85c37f80d50032 0x153c2d787391702 0x12bc237855b03ee 0x1fbc0018b8b0962))))) (q (q (q (q (w 0x17f4565446f8796 0xfac27687a68a9f 0xc5c584b10476 0x31441e5846f0fa2) (w 0xf2c23787d11716 0x213c15687a689db 0x55c41084110832 0x9d433588a51112)) (q (w 0x13b439c8bfd0b92 0x1fbc26c8b8b0f02 0x11bc3e880030fd2 0x2cd44d142ad8796) (w 0x2e2c1f587a718a2 0x9fa276c7d10fde 0x444fb45af8bde 0x19ac4528157164e))) (q (q (w 0xf2c001846f095e 0x2e0453489f68b93 0x12c415684ed0b92 0x31441e5800308de) (w 0x2e2c1e5846f0fa2 0x1d7c1f587588007 0x12244c68532855b 0x190445288610cbe)) (q (w 0x1f221e5c4fb0902 0xfcc3cd446f8ae2 0xfac37944ed87f2 0x156a2b8c4ed0dda) (w 0x2f6c1e045c9843a 0x2602b80088feb 0x14d202bc1050915 0x19f427f848b02e2)))) (q (q (q (w 0x18c1de41059062 0x5c6286819480c7 0x277c20741958006 0x11342f9498d8b12) (w 0x156c1f587f10e0e 0x2e4c2a2858e8be7 0x1434017834d0552 0x143419d42a980da)) (q (w 0x11342c6433b8006 0xcec29f87f10a8b 0x656001850d032a 0x6ec30b82e70771) (w 0xc2c488d685cf 0x277e23e86388677 0xc286833b14ea 0x163423e8bc08677))) (q (q (w 0xb9c1dc833b0b1e 0x12d403684690a1a 0x2b72173c003032a 0x12ac4a0433b8052) (w 0xb9e0ca806d05ce 0xb9c16e84e90041 0x131453a4021832a 0x2b6c0a28b90832b)) (q (w 0x954610828f01ee 0xea0b8c00302e2 0x5c45ca858f1692 0x308428680f7051e) (w 0x22445dd41718006 0x26a2147c00314ea 0x16241ff87fb0aaa 0xc017809d051e)))))) (q (q (q (q (q (w 0x15544c68b6e85cf 0xac1a68b130996 0xb9e001850d05ce 0x2e54262cbbb0b1d) (w 0x14342ca866505ce 0x2fd414742e78006 0x113c26280030b3e 0xb9c154809d051e)) (q (w 0x840b880030a1a 0x5c601081711496 0xea147cac50005 0xb9e2c782a98572) (w 0x14342d081af073e 0x12d40b8828f1496 0x167c32541718006 0xa3e221858c835f))) (q (q (w 0x14340d7854506b5 0x5c60b884ab0006 0x6be3a8856f0e75 0xd6e23e835514f5) (w 0x5c4262cc211596 0x1b41dd88d71123 0xea448c1711122 0x113c56583ff17d2)) (q (w 0xc0b8889106b6 0x103c3fc83be82e3 0x168454547f986a6 0x2506361803a9123) (w 0x12ac077856f1006 0x13440108b950f22 0xc286853f0a8a 0xc286828f02e2)))) (q (q (q (w 0x288a010c1710a7e 0xb74010809d085a 0x14342a287f102e2 0x3be00181710a7e) (w 0x8407784431185 0x860b884e90006 0xc2c6844f05cd 0x14340b8853f0042)) (q (w 0x1c1c3a040218006 0x1fc425585f313c2 0x156c2b8864b09da 0x845a340ef8b3e) (w 0x11345e58a7482e3 0xb9e160858e851f 0xbf454481090091 0x1f243c6874b15fe))) (q (q (w 0x1b4435386950ef2 0x1263e987e10e62 0x1242b585c50ea1 0x19d4452881d0b8e) (w 0x1df42ad866b0cd2 0x12601d837502a2 0xafc02487ff12b9 0xc4ce8a710532)) (q (w 0x15ac5a940499596 0x84024879082a3 0x14ec001859f02e2 0x2e7a024c53f00da) (w 0x12432544ed8ad6 0x2c6a024c0030b3e 0xbcc1e481510b3e 0xc0248021080e))))) (q (q (q (q (w 0x101c17983c88093 0x1de413a88d88a8b 0x17ce3f087310ae3 0x1c6c49c84bb0985) (w 0x15ac3ec87370ea2 0x17cc4e986711062 0x12425584bb94e2 0xc01081710a76)) (q (w 0x30fc538895c8be7 0x14fc036859f0ffe 0x259401d46958a76 0x123a383c99d057e) (w 0x1c6c102810302f2 0x1b643ec877f0ea2 0x29c42b586970d52 0x20c4255832d0a76))) (q (q (w 0x1c1c61180030ce2 0x1242f9869501de 0xc29d81710042 0x1f241ef87ae8093) (w 0x5e62b58ba081df 0x167c01080ef089a 0x1260018049089a 0x1e420b0c40102c1)) (q (w 0x14ee0018049051e 0x19c4418891b1195 0x1e343d782110ab6 0x5443e987310ef2) (w 0xa3c010853b0886 0x29d229dc0030092 0x8425d85191776 0x14ec255800302e2)))) (q (q (q (w 0x14664bc803a8977 0x12ec227804902e2 0x5ac5ce44bb8006 0x194186836f1596) (w 0xa3c33c8c3f154a 0xc02481710976 0x14ee15e8ae0861b 0xbc12b80f30a91)) (q (w 0x14f41af85930c2e 0x12d406b84730a82 0x2a4c5528407013a 0xc34221842510fa) (w 0x12ec02481710006 0xa3c0108b5882e3 0xc36001804902e2 0x1240b8828f09d9))) (q (q (w 0x3ba024c30d0006 0xc02485a1051e 0xf8c3c640ef8042 0x3bc2218a9302e3) (w 0x168414780210f5e 0x5e2077c0030092 0xc07785a1051e 0x146c56f40ef8092)) (q (w 0xeec159859302f3 0x110c212840705de 0xc02485a101de 0x842768b5881df) (w 0xc02485a1051e 0xb7453e402181de 0x3be5d68b8e8093 0x2c72186c02116ed)))))))))) (q (q (q (q (w 0xc343f5853f0cba 0xd4c2d743bb8042 0xec1dd8b94896b 0x29d4001830d057e) (w 0x65426543bb8006 0x52428d82bf0b7a 0x65429f8978832b 0xc341dd8841162e)) (q (w 0x2422010c0210006 0x6561888983109a 0xd4c0018bab102d 0x1e941ed87b4861b) (w 0x103c014809e8777 0x148c01c84cb0296 0x205a04fc3530006 0x52e2d983531876))) (q (q (w 0x1f6225dc371080d 0x840a544ed97ce 0x168c12a414b8006 0x12ec27888170296) (w 0xc1a9830d013e 0x258c33c409f8042 0xc3600c89248297 0xea04fc09f168d)) (q (w 0x15064ce853d8a4a 0xb6c0a542a98552 0x16cc2c38b3b05b2 0xb6629e85968297) (w 0xb6216dc1ab05c1 0x27c2d982a90296 0xc01084b1095e 0xaa62128b8e8297)))) (q (w 0x210a2a4cb470296 0x8d45d2434d869a 0x52e0a58b468b5f 0x8425783350021) (w 0xcd65a385491812 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1144050660432199899),(2,213310087823369),(3,14647093112288856678418),(4,210470662604424519480112185350),(5,23891640325),(6,8892375605649576738984),(7,24025817095),(8,1058466323385360580),(11,12396644407632502292552),(13,11275534473),(14,13423018121),(15,13423149193),(16,1117025214377279707),(17,130306960498860),(18,4612172457769041305641),(19,1616823056242884630),(23,13691617436),(25,14942214005766452543494),(26,11437553318590417379366),(27,7859128224800700661913),(29,1687726),(30,968374537346662553),(31,594280739175997867031117398076),(32,1947304454500553425822304321011718),(33,2535581006037317224051904484605958),(34,2292152470062705267505270049783812),(35,1148520721666203814),(36,8892389113699948421276),(37,93696436957034982704324649),(38,11363487116369903132708),(40,1950072933779144723),(42,11363464596172608577555),(43,1612349146650763299),(44,15168135349),(47,11363757335096324431908),(49,120960574529689),(54,129758010237125),(67,7010587004609114611861),(79,636376142190720256630417121466),(81,11806208975238511067165),(82,96717496956335008839499805),(83,1058466873409495197),(85,105563922063512),(87,71939757254703061325463722),(91,103915929665685),(92,14295793821),(99,29231292870764793461572785248373097691872525074436),(102,1148550411030372527),(105,139653010636896),(107,105563922071704),(108,123710025195694),(109,123158188531868),(110,67707262354329159890903190),(116,1387144422915153961),(117,10920765256401179451430),(119,8191340774156846801082),(120,10773132750418941878306),(126,195721459048525),(128,11476992165),(130,1914091971288031279),(133,10847144907794660253730),(136,9187518980837935972488),(143,69519950053424308047872058),(144,10920765254751643549704),(147,58337607614451320251367581),(149,954869236425367636),(150,968383333842395307),(153,7527140881267734954138),(165,5213193356826380351325226386538617),(166,70729097265500169579102362),(168,117661166936171),(170,1076482371430768826),(171,1603409575885365445),(173,5030565002197725974164590453653668),(176,67405768890801585246396594),(177,8744625990132565426349),(180,864795044384907420),(184,1053952272088514647),(185,11437553315291949621286),(187,37783101313542318113333289),(188,17114734831),(200,14351918195407746891782),(202,31133049917344037596487721),(205,11215908654132681343016),(206,1153058407294771353),(215,12483739702),(217,633898146676441610717519790248),(218,1080961229026328744),(219,1080969475564880040),(230,117656066465877),(236,824258248618221716),(237,1040401),(248,13825990823),(268,96718234970215894479085593),(272,7121289989799294681236),(276,869295345141883030),(294,119861129748566),(298,123160135106733),(300,83571206004821),(309,423352640342439435601632133959858642149417),(315,1711436584052072493),(319,8670969634171584471212),(322,71032472495104188405473458),(326,112163139592373),(327,9445881516151059210455),(328,20737523748),(329,116560715817044),(330,1148521271623344298),(331,14698504366),(340,1013431976647631034),(341,7822239212209657339963),(342,1008922877246775354),(358,19647332235249631598346276),(362,9482495752530923241638),(363,8302034746648737341625),(364,1148547112495595710),(365,58337681405931763935813792),(366,132507057873052),(371,1153061708312797359),(382,195721458982985),(384,1612349146651041871),(385,1459212463857270853),(390,7674750865951757115463),(393,9371950412572107194489),(394,24093073464),(409,139653681938516),(410,5213193356826380342316375649263737),(413,986405429537317021),(416,8560307176430450032776),(420,999920078253678764),(422,8781708649257825427661),(429,129758144463067),(430,195719311499332),(441,71335220530913798463791306),(446,8855446083757605028049),(450,1058470172212977850),(455,1148544913472340158),(457,1715904447135522836),(458,13577312605487772573765),(460,13208377722364716834889),(469,42540184515162581979670905412962877610),(470,77380107905923623541080224),(471,1080987069898670284),(472,1080987069898670280),(477,117661972267033),(485,497711138175970394670338203684),(489,140202162372758),(522,981901275388715101),(523,1008926177526521949),(541,11437526295343385714710),(542,14093884491595019575358),(564,8892389109851255054537),(567,128657893875808),(578,8892344074403931758752),(602,589330491430671611160809824443),(603,16107651184),(605,1067475172176011466),(606,1085494518957334697),(607,1080994768224952517),(608,131407411765426),(609,66527701671977),(610,1062978719374287035),(614,123709756711108),(619,74962034757126900019429496),(623,13577366650333440778285),(624,14362820694),(625,1148554809076883643),(626,1144030862041358423),(629,16108069098),(630,15436562534),(631,140202699579566),(641,1080992568865448047),(642,129207314727108),(647,16175194347),(652,1153061708514312379),(662,628946084214071732561583390922),(669,1153061708514156727),(670,140203773485262),(672,9408897943915256725694),(674,122060556427479),(676,5213193356826380342316377461702777),(679,71637009259452786955165844),(681,77380144848943669944123561),(691,136905372475561),(696,5030616995679154590192902064652341),(699,14631256171),(714,123709890977964),(727,7527140876319328641172),(730,1751918947952803844),(731,1603350194404630601),(732,1769933346462285828),(733,1541621601013594069809542570573828),(735,15089787958356128956422),(736,16040706215),(737,13577312604387119996969),(738,11437981243018859446327),(739,3547457),(740,206716306726937),(741,486424497843773481),(742,14315015698961427202052),(743,14499483139698522718212),(744,14610163604140780027908),(745,1144030862041358433),(746,3186983),(747,3449141),(748,1044957722989633672),(749,8892344075503913148569),(750,3219749),(751,3219805),(752,869297544769216676),(753,124258371534919),(754,1541591888941272553707278082113540),(755,96717644530288698228908057),(757,3350823),(758,96718234970215894344867865),(759,1071985919098699949),(764,3449129),(765,3481897),(766,1067454278904684692),(770,7416419872882147139732),(771,11437373172956055117849),(773,3547445),(774,1062978720179642575),(776,3449143),(778,3547447),(779,112162871140533),(780,1121528813467541697),(781,1396207697464320022),(782,1387144423317872681),(783,2629943),(787,27985281060),(788,136904701452472),(789,3219781),(790,3252549),(791,140754200043703),(794,12684951717),(795,1947341606001797778061369811271684),(796,71939757254721205549359317),(798,3514721),(799,421970241644703555866571731599844341497860),(801,1697925786579411017),(802,28254445676),(803,3481957),(805,123159531028601),(807,3449191),(808,195720317935657),(810,999917323098177560),(811,1400655222199984169),(812,8855509141299683492042),(814,1085497268340744379),(817,7637875394953573073032),(818,8265136757100646998196),(819,136354475983000),(822,3449209),(823,96717644530288698296016921),(827,70125113957525223174865049),(829,72543445248124793991643189),(830,3481969),(831,1121502422638174372),(835,117111478722713),(836,119859250700378),(840,1148554810150887646),(844,215420307399721715249061240852),(846,72544035516921255206125693),(855,14630748267),(856,14630748219),(857,4685981958109330333737),(858,1153061708111528111),(859,11437274092114985525270),(860,136354475966551),(861,1153061708111790287),(863,1153061708111732943),(865,1153061708111470767),(866,34154552760098472675680297),(868,1711436585461579836),(870,7010591510958326538409),(871,1008928377020252357),(873,117269973957713831009583108),(874,1008927826794651804),(875,13208904683653763219508),(877,96718677692073663307112473),(879,6490925728341436736077993987776564),(893,7527140876319328665753),(908,14362337366),(922,1144050659827368009),(932,7464521016093318657190533075542070),(935,8670956115124821647541),(947,13135131245653316559061),(961,13245226151423164997673),(964,8634040113377983004778),(968,136354475983048),(971,1008923978503880790),(977,108207494967686874387972134),(981,123159665344712),(985,9445881510652829982910),(998,17047175292),(1016,136354475983060),(1017,123159665344633),(1018,8117553797862142804154),(1019,864791196093849657),(1020,71032583243133621330542778),(1021,71032472495102539003814066),(1022,7859141737249454194841),(1023,117111143178393),(1024,118210789040281),(1026,7379454296350136082472),(1027,14462598659850004201478),(1028,12080635956),(1029,1925298),(1030,9408956493459728531663),(1031,1017933926202130628),(1032,127008492937417),(1033,869299194237984922),(1034,1148538865957069002),(1035,1148547112361484495),(1036,227056533954630),(1037,14765695181),(1038,3383607),(1039,1697891148137685030),(1040,14020088505352482988085),(1041,105565599539264),(1042,129758144454826),(1043,1612350796187099174),(1044,117660227444822),(1045,14631256189),(1046,15033917536),(1047,15033426016),(1048,3481959),(1049,17047486560),(1050,14430052502),(1051,1878118146360385572),(1052,8781708649255677542556),(1053,140754200109225),(1054,15772475570),(1055,1080966173539803194),(1056,140202699612334),(1058,11437445230550160171049),(1059,14020606462192798892092),(1060,66527701794872),(1061,123159665344698),(1062,2941239),(1063,544968544019193876),(1064,12885942336),(1065,13245014472893621649444),(1066,1067474072664383642),(1067,15705309280),(1068,1148554810352320734),(1069,16040648895),(1070,140204444491960),(1071,3136275288292529184809),(1072,3383655),(1073,31132422646974139901181972),(1074,11363757331797856657444),(1075,127008023060630),(1076,1121496924677259414),(1077,9408852905719489896608),(1078,1153058409375342775),(1079,1148538315932745878),(1080,36574175502958527894716457),(1081,3088743),(1082,1067476271821963420),(1083,2924853),(1084,306277763768557604),(1085,136902688022697),(1087,129207516225690),(1088,140202833797270),(1089,1085496718383702214),(1090,1153058409375342773),(1091,136904768757953),(1092,3416445),(1093,102266662002740),(1094,1153061708514517182),(1095,8043600154838470156311),(1096,1148550412104114351),(1097,1058466323385409690),(1098,1121500773102297238),(1099,1914090321684652073),(1100,544996034964029478),(1101,7932969249239876427929),(1102,195721459277860),(1103,544992184458739750),(1104,136905372737737),(1105,123709890928812),(1106,3416421),(1107,123709756727446),(1108,3416373),(1109,140204444229813),(1110,2629941),(1111,140754199961781),(1112,140754200436967),(1113,120410819035308),(1114,8781695141208057897161),(1115,1153061707843354831),(1116,1153061707843297487),(1117,1148521271623344282),(1118,8781695141208057634985),(1119,1612358493171146790),(1120,1612358493171146822),(1121,8670983146620136677548),(1122,140202431144086),(1123,136904768413877),(1124,66801010733996155004666020),(1125,1612349146651091017),(1126,4058770141606411051078),(1127,1603343596931948585),(1128,1148554810352296158),(1129,140754199945369),(1130,16712007737),(1131,1058467973055602874),(1133,129208119943349),(1134,8892375605650315206863),(1135,999917328669417622),(1136,2531625),(1137,8301904120816382165128),(1138,1153061707239137463),(1139,819747501359243321),(1140,1153061708312879291),(1141,77380144830941916288123055),(1142,130857454854342),(1143,9408708772937214533798),(1144,70126220762173494508462216),(1145,11363577191111565156377),(1146,15503966423),(1147,959381083329708168),(1148,122060489179322),(1149,206716306726953),(1150,72544035543945052127920296),(1151,96717644530285399425548319),(1152,4169459615997910188102),(1153,34156213174254881401921609),(1154,837768498012176421),(1155,93698835407627660078546982),(1156,1612345296145539113),(1157,128654941069364),(1158,93694961046369001632358425),(1159,13577312604388260913200),(1160,13577312605488510935113),(1161,4058770141606545367113),(1162,17047126068),(1163,66527701696548),(1164,1153058409375244457),(1166,196828622020711),(1167,13577312605488510672937),(1168,1657393389933281360),(1169,1896097360766238773),(1171,8781695141208057634991),(1172,633897843965326331745513603272),(1173,1153061708514443471),(1174,9408852909567780593817),(1175,1044959922079998088),(1176,1612349146650828835),(1177,7932924203346387214472),(1178,2256065416017525220485614090073118354050607751473861279748),(1179,96718234826097957221507104),(1180,1612349146650828841),(1181,9187518998432739565704),(1182,109963646050376),(1183,8707921670763829485747),(1184,1153061708111659191),(1185,1612350796187099206),(1186,74962256302719313584382120),(1187,123709756727497),(1188,9187446923243293974664),(1189,77682855977757633108770999),(1190,11437526296993122934806),(1191,7859141737248246145160),(1192,129207516233947),(1193,12080078900),(1194,855787295844245658),(1195,3023207),(1196,136905372475573),(1197,88255385108873683681992741),(1198,122060220579992),(1199,136905372786881),(1200,140204444229816),(1202,122060220784841),(1203,3449189),(1204,15168135351),(1205,77078171666487937311948987),(1206,4058770141606545268804),(1207,486421748863377449),(1208,128657222451259),(1209,140754200436905),(1210,1008916280176713786),(1211,77380661380308926557708457),(1212,1153061708514156719),(1213,140204444623079),(1214,128657491050555),(1215,140204444623080),(1216,1040449724912943256),(1217,11437445232199628939305),(1218,111225787599529900138831945),(1219,17047388244),(1220,1148554810352296126),(1221,66801232166982084002750633),(1223,1153058407294894249),(1224,139650460000314),(1225,1616854396015837264),(1226,128657088553044),(1227,15705210964),(1228,905298297328558149),(1229,119860995530836),(1230,1148548761561784510),(1231,123709756727494),(1232,14899929289),(1233,17047175293),(1234,136902688047273),(1235,855787295844245674),(1237,108208232837426736717086790),(1238,140202632265839),(1239,7416419872882147139734),(1240,116560313409685),(1241,8597191662327154942121),(1242,1153061707440644286),(1243,16108044397),(1244,9445746397715937992905),(1245,128657491206234),(1246,15705260157),(1247,124259780911300),(1248,15704998013),(1249,8781708636061336756398),(1250,8892402629447102578844),(1251,7859182271295569412253),(1252,128657222770774),(1253,1148544913472209071),(1254,14430019734),(1255,118211795402900),(1256,8892389100502855819420),(1257,1693459025088544889),(1258,140754200043673),(1259,140754200355017),(1260,140754199961753),(1261,11437553315291949621270),(1262,911196413097301902847384584298),(1263,8781708647608557986005),(1264,122060220588185),(1265,1878118146360385577),(1266,13208377722364716572713),(1267,29319587364915352709799961),(1268,9371810782839703584831),(1269,127557309112456),(1270,1143997876692328533),(1271,2080827),(1272,8892402627248079429833),(1273,927847638392709270),(1274,98967321804837),(1275,1144050659828088958),(1276,113261778681908),(1277,792319407653467451461401509913),(1278,130857656082605),(1279,98966449619093),(1280,10920724722354997215240),(1281,8781690634857772146863),(1282,96718751479049958145302553),(1283,8560329705973257519272),(1284,136905372786872),(1285,123710025162926),(1286,1873559574775955536),(1287,123709756711060),(1288,136904298733751),(1289,136904298733721),(1290,1013430327111508121),(1291,8892389116999288766630),(1292,8560194582591139291289),(1293,140204444229785),(1295,15033409632),(1296,837753100084879418),(1298,8670960626970114850965),(1299,8670983144970466525336),(1300,3023205),(1301,13171484235866900537385),(1302,231454445838377),(1303,37783101291024319775170601),(1304,128655746375744),(1305,14765694997),(1306,8892398125847005536443),(1307,7859159753297432559769),(1308,195720317935661),(1309,1153061708111863998),(1310,67706930276891641863372936),(1311,89464679908407982143356964),(1312,140754199847065),(1313,136904298733749),(1314,56221249263085057997226039),(1315,11437553318590484504614),(1316,13208949749337790668870),(1318,1148554809278423230),(1319,911217564834510601242796285999),(1320,1013431976647418028),(1321,544996034964021289),(1322,17047617648),(1323,136904701313193),(1324,12396711969873451384904),(1325,8781708649256550097071),(1326,8670825501388973662362),(1327,136905372541121),(1328,77682892866741631346016448),(1329,96725429056287803458363437),(1330,9408686257138100986026),(1331,136905372786913),(1333,131407075934375),(1334,8486331036855090610326),(1335,77379554490082915851141272),(1336,1148548761762881719),(1337,968380035307593881),(1339,1148547112294277310),(1340,9187528014428355788997),(1343,1062978720179380399),(1344,842274297536159913),(1345,995399983804268701),(1346,767592345487454656394670039081),(1347,1785983),(1350,1153061707843117231),(1351,8781695141208057569449),(1352,139652607492221),(1353,77380144799411771832705225),(1354,14631051419),(1355,7859159754946901352601),(1356,1153061707843092655),(1357,139650191564854),(1358,136901614280841),(1359,2555858464789129534723152861593606),(1360,77380661308241985597292726),(1362,120960574726297),(1363,7896035225945421062280),(1364,2080986),(1365,15235514581),(1366,14093884489946221781047),(1367,4169459615997507575881),(1368,11363757335096391540756),(1369,1603350194001715241),(1370,15235530967),(1371,8560329690579020964008),(1372,136904768413849),(1373,1148550412104114363),(1374,279806791444515198704328040470),(1375,9372026958920352137279),(1376,195720317820963),(1377,140754199945385),(1378,1148550411902787771),(1379,117108794171540),(1380,959366237238042777),(1381,121510733455532),(1382,8670956115125022974135),(1383,140204444623049),(1385,136904768413865),(1386,136902688039081),(1387,136901614297225),(1388,8670969634721742938284),(1391,140203907735726),(1393,1080961228892078247),(1394,6936804533563573993620),(1395,77078171666487937311948992),(1396,9408879910273146044591),(1397,123709353722004),(1398,1080961229026295973),(1399,855784546662473897),(1400,1148547112495603902),(1401,16040943847),(1402,130857387475110),(1403,16040706239),(1404,16040845503),(1405,9445818463005819003055),(1406,1071983720075550886),(1407,96718677547956825762471968),(1408,13422813256),(1409,1157548814259364036),(1410,7010591510958125162646),(1411,117111143170200),(1412,140201558532279),(1413,4169459615445604016169),(1414,6936804533563641110676),(1415,1022418282630906004),(1416,1148547113099706558),(1418,16643981419),(1419,16644915320),(1420,128658296512614),(1421,1053965471529771114),(1424,17047568508),(1425,1144037465017450622),(1426,17047568509),(1427,2081002),(1428,123159664623689),(1429,5152301546758361939615233331830842),(1430,123159665246332),(1431,123159530635388),(1433,11275329576),(1434,959372836052836505),(1435,117656066465865),(1436,17047568570),(1437,631424382291869182459486134455),(1438,4868332960049303093139618782683198),(1439,7822248248550601441416),(1440,886437612311621326649788104756),(1441,108505704505396984495743049),(1442,2080954),(1443,1917114),(1446,17047175295),(1447,13873095563299326509177),(1448,9372067517708096766136),(1450,117661167190140),(1451,4612172442925030350889),(1452,1053959974776938602),(1453,628946084214071732561583497412),(1454,11364059142800201285756),(1455,58337349310489194053025928),(1456,117661972267129),(1457,123159530406009),(1458,1144037464077221973),(1459,1144037464883134590),(1460,1878129153154965701),(1461,122060556427461),(1462,131953878605936),(1464,122610245099694),(1465,628943057840675982739585441860),(1466,9371765743541136859193),(1467,16644522104),(1468,6936800029964349243545),(1469,932350688801276086),(1470,1144031966519083093),(1472,13873095594086592053374),(1473,206716306726967),(1474,17046683707),(1475,17047175294),(1476,7010609527555859275949),(1477,17047683192),(1478,120960574767259),(1479,999920078253891770),(1482,1153061708514418895),(1484,628946083992472085405134463034),(1485,628946083992472085405133996090),(1488,123159664623737),(1489,1144028117624897718),(1491,14899929285),(1492,999919527357005980),(1494,8191349784654636425402),(1495,136351925117048),(1496,6936818042713390014618),(1497,6490896017779829669019916712968252),(1498,4868347815329774526718913725030453),(1499,17047175226),(1500,1153061707239121071),(1501,140201558532283),(1502,1144037464882741374),(1503,544992183921860649),(1506,8855491097757337100342),(1507,140202431144134),(1509,1153061707037991103),(1510,120410953269422),(1511,17047544035),(1513,8707921672961711890605),(1514,1148540515224379579),(1515,1148554259388391624),(1516,131957099831408),(1517,990912328102264981),(1518,7084387493899240202298),(1519,6936804533563976687785),(1520,77380439803184168775884975),(1521,1040455772025512107),(1523,126456320467046),(1525,126456320483430),(1526,131953878622320),(1527,1080990366889402479),(1528,1062978719843958959),(1529,1523839),(1530,9408956493459728589012),(1531,8818471513222358163606),(1532,1058469622255935695),(1533,846777347407683748),(1534,9371810779537410564153),(1535,71334150498142738969821340),(1536,7084387463658375430199),(1537,8486367067297953923135),(1538,1008922877246545978),(1539,1013430877136019658),(1540,963886880973103225),(1541,1080987070099226717),(1542,14227767355),(1543,1008923978503766074),(1544,963880283903557690),(1545,990912328840593594),(1546,83571206004823),(1547,117657945735265),(1548,123159664853116),(1549,1080981571736109168),(1550,8523251547150365376687),(1551,72544035543942852164706428),(1554,819754096550420537),(1555,117661166960737),(1556,15705227350),(1557,810740300225912940),(1558,1013430326977274009),(1559,1053925883809448021),(1560,1040455773703495846),(1561,8191345281054807646380),(1562,1148554810351902895),(1563,1144031961552789577),(1564,71938096854073946102120617),(1566,9150593984538508558517),(1567,1117015867253096629),(1568,911196412949727950257708171366),(1569,633883637795520634162293129391),(1570,116560715833428),(1571,2509049960989318357028),(1572,1144031961552986197),(1573,1085496717510926509),(1574,1144037459111125077),(1576,1143997876692525153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1846902 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec160894d0ea1 0x122427985970532 0x2f1c1e6830f00de 0x207433888310fb2) (w 0x152404f8b610cd2 0xc0a585a30efe 0x2e0c32a409f866a 0x1dfc04f8b6107e6)) (q (w 0x52c2d183350f4a 0xea04fc0030a92 0x2d1a0a5c18d02aa 0x16340c6803b0a46) (w 0x27e001809f0b22 0x164219ac3530cb1 0x52c2c843cd95ee 0x12be59d85968297))) (q (q (w 0x2f1a2a4c3530bdd 0x3cc5fd45bd863a 0xd661ac835c8be7 0x2ea21aec3ed0dc9) (w 0xb042cb4655869e 0x1de4102874a8cf3 0x1c1e1a686588d2b 0x2204fc09f16ed)) (q (w 0x6543a8400980ba 0x1da43c9871b0efe 0x1f4c2b587d880bb 0x1df617988f8832b) (w 0xaac3ac48038792 0x210e0dc880a8557 0x27c5a388d11699 0x236630f898290fb)))) (q (q (q (w 0x2d1c468887d170d 0x2fac3ed487d813e 0x24962ce88e49237 0x1c2c3a08a2f0edd) (w 0x148c01d494d8f42 0x16442c682b912c7 0x9e402249838b3a 0x170c364827709fe)) (q (w 0x198434088ff123e 0x263610081990c46 0x303a4d4c3d50ebd 0x7343e74a1d8ade) (w 0x24e2511c7a5039b 0x1cec4abc91f12ae 0x1d9441f87050eaa 0x22bc2c684f30ade))) (q (q (w 0x27c4d1859b1486 0x1d5a41fc84b10fa 0xa4c2b7875b1226 0x244e2798b6d09b2) (w 0x12b44d1859b0b1a 0x212c04f887d107e 0x1e0e3c18938907f 0x290c457877f0ea2)) (q (w 0xf5c3c984ad0e36 0x1f342cd858d09e6 0x20fc3b487a50f6a 0x1e5241fc09f1096) (w 0x20fa525c7a705fe 0x25343ac483f9006 0x1d1c5178774929b 0xbdc47c4a2f8e22))))) (q (q (q (q (w 0xee2534c1b90aae 0x21f4259830711ae 0x140c27a87e294eb 0x20fc53a8b4694f7) (w 0x141432a832a94eb 0x27c25688030676 0x13c41db85fc94fb 0xbbc03684070612)) (q (w 0x27c11e887d14fa 0xede53a883f168e 0xf2e3f789f50795 0x1bfa41fc56f0ed5) (w 0x29d63d387b707b6 0x1bf253ec37109e1 0xf5c3da43bb8776 0x2a263d283d78f26))) (q (q (w 0x2a2e3f384fb0fdd 0x1e52551cbed0fd1 0xfa43ab4ad1919a 0xa4c2b7897495b7) (w 0x9439049759446 0x15bc60287050eaa 0x288c2568b6d09b2 0x244c544402592ea)) (q (w 0x1d540bb87209227 0x2db426c856f0e0a 0x172c29189b682ef 0x1c6c39b877f079a) (w 0x244c25681770ed2 0x29342cd82990b1a 0x21f44928803004a 0x965a2809f076e)))) (q (q (q (w 0x1eac4b684f30d21 0x1d6c3ac875705fe 0x21f45b684d90ade 0x5de5448b45013e) (w 0xf3604f84ad0d39 0x260c3bf8657120d 0x1cdc0fd8103168e 0xf343b4871b0ea2)) (q (w 0x21f404f8177095a 0x961db8025168a 0x920bbcbb50ed1 0x1d9c3e740259006) (w 0x230432683dd114a 0x1e4c3f787b50622 0x9443e89a30fce 0x195e43e8b6c879b))) (q (q (w 0xb0401d80ef0ff1 0x13cc27a85970ec6 0x3bc4c988ca81df 0x15bc3ab875f072e) (w 0xf3441484d90552 0x181a077c657004a 0x7f455e4607909a 0x1b9c3b1829900e6)) (q (w 0x167450d89830b22 0xefc49186808d23 0x2e3c2088bad0d92 0x1a443aa81f904ea) (w 0x1cec3ab87210622 0xedc07788290ade 0x195c04f8025079a 0x3be01282a9165a)))))) (q (q (q (q (q (w 0x1c843aa820d16ad 0x1364492856f0e0a 0x3bc2568b4516da 0x1a7404f887d076e) (w 0xedc04f80ef095a 0x29dc16c42a990fa 0x9a416689b70532 0x1dfc10685cb0332)) (q (w 0x279216cc7e7124a 0x260c41b87e10c9a 0xb643a8817703f6 0x1f9c38d873713ea) (w 0x12b45a282a90ed2 0x941db887d01de 0x1cc2012c803013e 0x1cb43928b411686))) (q (q (w 0x94276409f8e66 0x1e9c55787d0804b 0x26a43ad40ef8f2a 0x246c3598aa28553) (w 0x27bc382873b0eaa 0x1e8455f8b3c85b3 0xf3659e87a0876f 0x13b6380891f0e45)) (q (w 0x1592237c46f0fa1 0x2b40354657848e 0x2d144688b4680d7 0x1ace01285648d23) (w 0x1b9a391c3e91279 0x1a7239dc3ed0ade 0xa4c39d82470466 0xa4e34886b3143e)))) (q (q (q (w 0x1c8a39dc94d0f39 0x94367837d068e 0x89c11e873b153a 0xdf634882930d66) (w 0xdf43af8a2f0f95 0x1acc11e82270d22 0x1c6a149cbe70526 0x22a41188621126e)) (q (w 0x16c14d81c90ea2 0x9a40fb80cb13ce 0x91c119803e86fb 0x1da4134837d0dfa) (w 0xfe3f3877f0f9e 0x1bf414d88d90431 0x8f411f87510e36 0x1acc01f8737044e))) (q (q (w 0x1e943e7877f0fce 0x1a4414987690fb2 0xfc4c18b46807f 0x7f4374403f968a) (w 0x80c486421983f2 0xa6e2cd855e8527 0xfc012856f1322 0xfc012829a86fb)) (q (w 0x218a01fc37d0f9a 0xdf63a8871b13ea 0x1b8a149c61f0525 0x102a101c2190406) (w 0x1a62055c4730156 0x158202dc05b03fa 0x23644fd41fd8b3a 0x1bfc4f487530e3a))))) (q (q (q (q (w 0x157a10cc7810fa2 0x134c557440b804a 0x1ce44f3878088e7 0xa841e646918dfe) (w 0x11cc3c542a18ef6 0x1e743e387d50fa6 0xa861508764879b 0x1e7a239c56f0efd)) (q (w 0x13f440346998af2 0x15e27f80568d67 0x16d233bc2410ced 0x173c2e6880700ae) (w 0x8e0b6802280af 0x49a101c2c70405 0x235c4a841278372 0x17362438a7a8b6b))) (q (q (w 0x2742374c1ab16bd 0x10b403147238052 0x1cee1588be080c7 0x310a0a6c1bb0299) (w 0x121c04f47658562 0x2e0058934813f 0xec0c282f3099d 0x163c3b3c1f10932)) (q (w 0x166c2c684790892 0x22e43b347ab8a3a 0x1d9e28e84791476 0x1732093c289024d) (w 0x86c43842898a5e 0x1fe6577803a8b9b 0x28e2414c4d91319 0x22b430e484d89ba)))) (q (q (q (w 0x1dbc134870b1766 0x13d4269890090c7 0x73650e81cc89a7 0x21c62cc851b0b1d) (w 0xae435a487d8572 0x22e626c87e88d6b 0x263a46bc44313dd 0x8bc58248d98486)) (q (w 0x17602e87b49203 0xec438c2c110e1 0x1c643db490d889e 0x4f40be81188e33) (w 0x235c01f49138282 0xfc2218bb691af 0x15a43a848d791ae 0xbac0bf82e49237))) (q (q (w 0x24d65ca803a9247 0x212c49bcc350b32 0x25362b48b22927b 0x288a49eca23127a) (w 0x95453e494d929a 0x29f412b84ca92db 0x148c40a840f04aa 0x9562278a7706a6)) (q (w 0x11f440ac355099d 0xec4bac5250292 0x1e7c4c8c255131b 0x1f2a4d4c84b0ad6) (w 0x195a4e8c7b107aa 0x1c3437789e5895a 0x19441f683d50f2e 0x1e5e41684d912ce))))))) (q (q (q (q (q (q (w 0x106441089910ef1 0x1e5c3408a1f0ad6 0x26a442589d109b2 0x10664a68a23127a) (w 0x242c4ba825513f1 0x106439b85690e72 0x14d220cc93d1096 0x264c1cc47978326)) (q (w 0x19421ccc4f5072e 0x9d42f6493d9456 0x264e53b803a929b 0x2740a649a992ea) (w 0x1db20a6c617005e 0x15ac3a5476d8732 0x1e4c1cc87e093a3 0x29f442a49f98fce))) (q (q (w 0x307c3f7485589e2 0x20cc1ea898693f7 0x159250ec84b1322 0x28ae11e8a238952) (w 0x212c517c1bb1015 0xf5441644198832 0x10644cb4a399096 0x13d44ab44199472)) (q (w 0x1dfc3f087510e36 0x2a2620c871894f7 0x2a2461489371321 0x11a20cc84b0832) (w 0xf541994991845a 0xcce50e846f143a 0x1e9438580430e81 0x1a8409587270f42)))) (q (q (q (w 0x11be127879d0d82 0x264423783d510ad 0x16442c7844f0b82 0x2874199859d0566) (w 0x2bb2237c4191096 0x7f439d82e30262 0x8e4199859d0566 0x212c237867f0502)) (q (w 0x28e44c341318832 0xcce43e893483fb 0x4c4425893703f9 0x27220fec7190263) (w 0x7f415987b51352 0x4c642584190262 0x263c3c983e91065 0x20ca0fec2470b62))) (q (q (w 0x29b20fec1fd04b2 0x10660de80790466 0x7f441989fb04b2 0x16c452041fd8262) (w 0x20cc2b489ec88df 0x1b060c0813e8d43 0x11be0fe846f0d41 0x93c35084191731)) (q (w 0x261c098846f03fa 0xd743a341fd945e 0x1d34585870286bb 0x11be38f874b0e7a) (w 0x1a860fc82010e01 0x1b360de82bb0d99 0x1f243c683f70ded 0x1e7617883428e7b))))) (q (q (q (q (w 0x1f220fec1fd164d 0xbd426747a18ad6 0xf3c0c2818d05e6 0x2b6a425c0791202) (w 0x279c3b0487d8aea 0x240660186f50e5e 0x21f6622887d105d 0xfc5b8884b177a)) (q (w 0x1b9a425c13103fa 0x27bc3af875707ee 0x7f442584b31572 0x24d603c88349097) (w 0x7f449a89ef1441 0x1d624c7c1311096 0xa844c7872710c6 0x212c56a8843126a))) (q (q (w 0x7f406981fd0262 0x7f459c81fd170e 0x21a40f8889481a7 0x7f443e8b668543) (w 0x218e48087769097 0x2fbc2ba8bdd0b05 0x1c9c2f3875890fb 0xaae155876f0dda)) (q (w 0x1bcc396826911e5 0x179e3af879b0eea 0x27a43d386910fa1 0x276c60046918ed6) (w 0xf3c037835d03c6 0xaac43188c1061e 0x193c2e385e711aa 0x1a3434785d70c22)))) (q (q (q (w 0x27941db869110fa 0x4c442584ad10f6 0x34c0fe803f0872 0x34c0fe82d88557) (w 0x34e0fe8b870556 0xd141a18367075d 0xaae32b89ec83fb 0x20d212cc2590f49)) (q (w 0x15a412c42d980f6 0x12a432b8259905e 0x12a4155435d81a6 0xd743e887a701a6) (w 0x1e4c17f811e8557 0x93c20c85690f4a 0x96612c81310556 0x1e54106885f0f4d))) (q (q (w 0x1c7439c87ef04ea 0x28bc15582590f02 0x6f44054259964e 0xbfe36780108557) (w 0xd545b8851114b5 0x34c17f835d88fa 0x1d42069c13104b2 0x1cdc3bf871b0096)) (q (w 0x2ec4131404b8fb2 0x34e0698b2684b3 0x195a17fc4a915a5 0x34c5a243b78952) (w 0x86610c876a81a7 0x2c9a20cc10d027d 0x179e0de85119016 0x151455a896d16b5)))))) (q (q (q (q (q (w 0x27443f46118d9e 0x1844098468f886e 0x1bb608c813e8c23 0x1bce3f38aaf0f25) (w 0x1bcc2b480ef0fd1 0x209426784d109e6 0xec0a4847d06aa 0x269409580ef9066)) (q (w 0x34c2b3844b0486 0x159c59386110262 0x1a3c2a2472781a6 0x112c077468f8262) (w 0x3be09889870c22 0xd7434784e70cb9 0x2e6a077c13101de 0x202c00881bb05f6))) (q (q (w 0x1c9c07785e7049e 0x34c0778a5f0262 0xa427840d3964e 0x34c5a240ef8056) (w 0xd761918bc681a7 0x27742b586f30f49 0x1224327866110ae 0x13cc1e683c9061e)) (q (w 0xafc4ba899d136e 0x34c226803f0076 0x4c4069835d0262 0xf36159859086bb) (w 0xd742cc828f0abd 0x1f9a147c13101a6 0xc645e3435d94f6 0x4c4069828f0c23)))) (q (q (q (w 0xa3e2b48b7c8263 0x261a32ec91b0ea5 0xa3e4c383d7051e 0x29041ebc4b30abd) (w 0x1bce0a183488d1f 0x157a393c5a512e5 0x2740b4479b8b4a 0x1704132825d0276)) (q (w 0x1bf209dc039030e 0x5a63d2879307e2 0x2ae055842914dd 0xa3c4f28b9913f5) (w 0x29d21f8c5e7049e 0xeee1f883bb0ad2 0x1dfc39b893d0e35 0x225c30943f18fce))) (q (q (w 0x1d44025871b1516 0x144241ac7d90fde 0xa3c45083bb0376 0xbec1e543bb8262) (w 0x2e643ec87e7023e 0x914268811f8036 0x26e41428563127e 0x28442d488d9049e)) (q (w 0xa16098828f0776 0x93c2b18245023d 0x2094268811f9422 0xa14220803b0292) (w 0x4c42d4828f11b2 0x26dc08f42858776 0xa3c2d488d9050a 0x97208fc3bb0262))))) (q (q (q (q (w 0xb5c2b1428582f6 0xac401d8441073a 0xeec2d4828f023e 0x1ac131411f8262) (w 0xbac0eb810101aa 0xa0411c873b15da 0x236408f81bb0cfe 0x4c41dd85a9051e)) (q (w 0x4c414783bb0c32 0x1f62035c13111ae 0x1f6a08fc793119a 0x13cc08f856915a2) (w 0x2ad441284cf09a2 0x16540968987061e 0xfc1e482f30a8a 0x2c9c098806b087e))) (q (q (w 0x1ac21f83c90632 0xbd44b4406b8262 0xb42138ad8823f 0x75e1c1833c825b) (w 0x2aa147c23f10b9 0x16345dd83870702 0x15ac38a40ab8886 0x2aa16bc661123e)) (q (w 0x166c52684e30d1e 0x4c40358443007e 0x1ac221803f126e 0x23c19f40ab8262) (w 0x13ac214806d01ae 0xe74291846d08ea 0x157c2b184a71776 0x163442d84e30156)))) (q (q (q (w 0x110c01f8a4d0b36 0x124a01fc06b0262 0xea035c4970b82 0x29fc01d408f8a42) (w 0x4c614b84068157 0x18321c1c951164d 0x2aa1ddcb2712da 0x2c9c1c1803f12da)) (q (w 0xf2e192880e8157 0xfc1c183bb0155 0xe0e33282608157 0xeee01f849b00d5) (w 0x109e20382f300d5 0x5f41b883690a99 0x145c04e8495086e 0xeec179803b081e))) (q (q (w 0x5f601f849b084e 0x1454192c3250925 0xfc24d847b02fa 0x216c24a40ab8156) (w 0x19620bec06b03e2 0x2ac096808f06aa 0x1322047cb27007e 0x2aa096c14709d2)) (q (w 0x23e01f808f14ce 0x147c2a48595080d 0xfc0478b2706a6 0x23e01f8bcf0156) (w 0x124c25189690229 0xe46188389071a 0x1252047c08f007e 0x2052055c183030e)))))))) (q (q (q (q (q (q (q (w 0x2c9c01d85210292 0x29e2047c03f011e 0xe3424943bb86de 0xa9c3a843898712) (w 0x2f3c04744278efe 0x169c2af408f807e 0x11062d3886c886f 0x110c2cd88b71775)) (q (w 0x11b60478a4d007e 0xe3a192c5270649 0xeba1c7c32502fa 0x11ec1c7436986d2) (w 0x1e221c7c08f007e 0x2cfc0b4c1690ad6 0x26c406d809088eb 0xafc4e54091813a))) (q (q (w 0xfc36783ca8a23 0xfc04785110076 0xf2e01f847b08da 0xec294831b11d9) (w 0x23c1e5844f007e 0xe0e1c1840c8a2b 0x7c1c1809102d1 0x12540558059021e)) (q (w 0x25d4476847b05e6 0xfc01d8529057e 0x113428a807f089e 0x246236808f0796) (w 0x11d20b4c23f0c51 0x2a6423d855d00b2 0x113c01d82bf12ea 0x24425084a3003e)))) (q (q (q (w 0xf2c226807f007e 0xfdc37e4091811e 0x11b63c987cf0707 0x11b423ac56b0e79) (w 0xacc3d984e28a2b 0x145e047803f0b3a 0x44c24ac47b0929 0xe3c227803b0a52)) (q (w 0x145c048808f007e 0x2ba42ae8a98871f 0xe3c1e5844f0076 0x24415e81bd007e) (w 0x1952048c08f0a2e 0xe3e20784070162 0x1b21e5c521099d 0xcd21ddc03f0776))) (q (q (w 0x148454743358a3e 0x1cc01389088a2f 0x9e1888103040e 0x2c1a199c59d0665) (w 0x152650d83071156 0xe5c4678a290a65 0x18663e987c70e5e 0x27c32688a50ca1)) (q (w 0x18643c546299272 0x194451487488c33 0x186630c809f0c52 0x1c5438483990e19) (w 0x26dc30c87110e26 0x12cc4428b551836 0x163c22684f30a92 0xec15c8a4d0b22))))) (q (q (q (q (w 0xcce1998a1b0b3a 0xcce199824312c1 0x11342c7807d17ed 0x167449282b7045a) (w 0xccc35a803a845b 0x8b650d859d045a 0x113c1a784e311f1 0x13ac036422d845a)) (q (w 0xd3e2af83bf0667 0x138e45283971419 0x152601d844f116d 0x8b62ce822d151a) (w 0x1ddc3ba876d0ee1 0x27e04f872e8c33 0xee2314c47516a9 0xda6036833f06d2))) (q (q (w 0x6c275862903fa 0x15bc5aa462985ea 0xf0232ac44d1822 0x63409d80b700da) (w 0xdcc30b40b78302 0x99420280b71232 0xec432a816104ba 0x11342aa8629003a)) (q (w 0x61c275822d0b22 0x1134314883b031a 0xefa05bc18d0b22 0x13ac0368b07039e) (w 0x2dc2ab855f0ac6 0x13ac1b484b2816f 0x72436b413b85ea 0x160434085d70c9e)))) (q (q (q (w 0xc3c0df826104ce 0x10ac20083af067e 0xfc403683b90822 0x155c25989b709d6) (w 0x234c2af8a410276 0x23402981f713b2 0x164405b834f0ac6 0x8b4279818d030e)) (q (w 0x163c15f8b46811b 0x110c5b5408d811a 0x1f6205bc425099a 0x25e45a3405d80ba) (w 0x163a046c0b7011a 0x187c57f40b78586 0x23401d413b83c6 0x6060138716811b))) (q (q (w 0x1c22132c3990e9a 0xda63c7873f12ae 0x240c37c82650fb9 0x1de2132c3690f42) (w 0x27221b4c77b0c32 0xda41ae826584ca 0x6c47b8195136e 0x6dc0b780f711a6)) (q (w 0x8f454040f789d6 0x29044ff834e82df 0x94412b80f702de 0x2b2c2128b47057a) (w 0xe1c5e68407081e 0x163442d84f30702 0xe42278b950b22 0x133a046c22d011a)))))) (q (q (q (q (q (w 0x1c8207bc2ef05e2 0xee20dbc56f1042 0xeac2748acb01ee 0x8b405b818502fe) (w 0x2b3c286858f172a 0x243404688d10886 0x2de49b808d11a2 0x5ac464425187ae)) (q (w 0x155417a833f0046 0xffc31c83af0996 0xee217acacb0856 0x61417a834f897e) (w 0x157c012858b0586 0x2dc1168b7b04a2 0x29dc29e4251811a 0x52c2c642f58b1e))) (q (q (w 0x2a742b1414b889a 0x94604682f504a2 0x8b412880b711f9 0x2dc221840a816f) (w 0x16342918bba816f 0x26a404680b717aa 0x23e205bc08d016e 0x942b081e70982)) (q (w 0x264c36188410b1a 0x79e04680b70d86 0x1b0c0f382bd1325 0x2b0c05bc08d016e) (w 0x171c55886de83cf 0x6dc34086850bae 0x10440298b2d1046 0x134407b83b9077e)))) (q (q (q (w 0x158c1aa81f70996 0x52c0c281e70886 0x2342c5822d0586 0x2dc52080b71076) (w 0x52c29e858e8297 0x52e205808d089e 0x25d442089630b19 0x21040124185811a)) (q (w 0x52c36182310ac2 0x23604680b7030a 0x2de4db835d0fb1 0xda20a5c2930db5) (w 0x6163bd877909aa 0x15bc3ad83e10dcd 0x79e60c81b7943e 0x79a128c4730ea9))) (q (q (w 0x79e046844d0b36 0x1d345e283990e95 0x1ffc03685648527 0x19411f854f047e) (w 0xf743ab42c3954a 0x1a7217ac56f0eb6 0xb0c50f82f513ca 0x5140cf818e85eb)) (q (w 0x5140978aa6828b 0x304c2168acb01b6 0xc4426987e106aa 0x27942b28793072e) (w 0x1ed401d8177048e 0x1cdc3ec87e70f9e 0x16140f382f50586 0x8b4226844f0b12))))) (q (q (q (q (w 0x4be04685990b36 0x5de01d85c10d81 0x3064046859b036d 0x4bc401808d0b36) (w 0x166416188fc833f 0x1594123808d045a 0x4be0cf812f004a 0x1d343d881810f1d)) (q (w 0x1c520c0c7d50df2 0x1d2c3d7878d004e 0x13d4132419f8dee 0x6de4db8181033e) (w 0x1bd43d683e50f15 0x16642cd81b703cf 0x4bc0dd880b011a 0x2c642b5819e836f))) (q (q (w 0x9964ba8840833f 0x136451686610b85 0x1cfc38f8703072e 0xa644d442f58e8e) (w 0x48c2fa881d03c2 0x1b8a091c103002a 0xd76356869b0086 0x1a7c35e80430e49)) (q (w 0x93c0cc835d0246 0x240c14c89ac8247 0x32c03984d90276 0x1b8438687090e02) (w 0x1c42091c2650246 0x1a94365872d0086 0x234127859b0246 0x1cc14c813a8247)))) (q (q (q (w 0x1eb439789a90196 0xbd409186f50f8e 0x239c0c081b7033e 0x4bc04685990b36) (w 0x1cfc14987428247 0x166c23a41818e8e 0x2b2c555419f811a 0x5be0dd816f0aae)) (q (w 0x6de37283f70e7d 0x9961fb83dd0ddd 0x1cc09d82991325 0x1bac3c287250196) (w 0x25d40db820304ca 0x48c0cf816f105a 0x1ce097808d0b36 0x25bc38483990e29))) (q (q (w 0x2082091c9b70cf6 0x1044029813b8726 0x159403683b9077e 0x13ac4db8123048e) (w 0x6040fc885704ea 0x2c64161809f17b2 0x36c0598ac68247 0x5be23e84b48167)) (q (w 0xec0c0c44f0a46 0x4bc0dbc975033f 0x8b42cd85990246 0x2eea039c08d00e6) (w 0x26a42c4858702de 0x166c1168073030a 0x1ce097808d0b32 0x15ac37b83e10f5d))))))) (q (q (q (q (q (q (w 0x13d43a5412390ae 0x1c5a0b7c74d08de 0x80e350873316ae 0x1b4438a80430e61) (w 0x5bc101856b0d4e 0x48c16189e51632 0x8b40db824f136e 0x4bc04685990b36)) (q (w 0x6dc518407380e6 0x1ce097822d00e6 0x9d441081f90725 0x26dc51889d11216) (w 0xf2417683bf00a6 0x25742a282c30822 0x2342cc81b7045a 0x1ce0978073089a))) (q (q (w 0x1f643da89b713f1 0x166c03987cf0b32 0x279460a4123811a 0x48c3da87cf016e) (w 0x6dc2cc859b045a 0x48e046812f00e6 0x193c33089b70a65 0x13d43c983971286)) (q (w 0x5be3f387d90fc2 0x5bc4ae89e5016d 0x48c22683c9061e 0x4bc03987cf036e) (w 0x2342cc859b045a 0x2de03e886880e7 0x101a091c07d14d9 0x4344208a691316)))) (q (q (q (w 0x155c05b82f70246 0x2de03981b9044e 0x1bdc38a820f12dd 0x48e13a89b70ad6) (w 0xec086807d03e5 0x7ba097c44f0b12 0x5be15e81bd00fa 0x27c0918231168e)) (q (w 0x16640c28073016e 0x48e116808d0b36 0x7b40f7c55505f1 0xffc195803b021a) (w 0x31020f6c44f0b12 0x11c27980fb0916 0x19f40f6802514e2 0x208434086830c9e))) (q (q (w 0x12cc03683b90822 0xb0c1198565013e 0x1cc4db84eb0246 0x2342cd8599030a) (w 0xaf44d4409f845a 0x4340a28aca8247 0x16141aa803b1826 0x12cc012844f0b12)) (q (w 0x48c2cc82330aca 0x920a2c08d00e6 0x16642b284b3025e 0x514039808d0246) (w 0x15bc482412f813e 0x211c34085d7038e 0x1044445882304ea 0x7dc091822d12a2))))) (q (q (q (q (w 0x1cc11382310b32 0x277c6094145811a 0x4bc0a2858506aa 0x1cc04f808d0246) (w 0x2342cd8b2c813f 0x29ac023409f813e 0x582012c02514e2 0x2dc583412f837a)) (q (w 0x16240978b46816f 0x159403683b9004a 0x13ac039809f15aa 0x7d20a2c08d0b32) (w 0x172c39b418580fa 0x7b63bf871b0ed2 0x5141198307016d 0xee205bc073013e))) (q (q (w 0x7d6183814593be 0x7d2101c96702ad 0x2dc2b280250b0a 0x234039809f15aa) (w 0x2dc4218b06804b 0x7d603980250466 0x1b9a132c2ed03f9 0x15bc167875f0196)) (q (w 0x9d442386850b8e 0x1cda149c88b1046 0x1dfc38d87690d8a 0xa6425b829305eb) (w 0x99440b8a770822 0x8cc2ae8ad703ea 0x48c421802503ee 0x8b404f8ad5016e)))) (q (q (q (w 0x1cc04685990b36 0x1cc08f8802804b 0x96012844d0792 0x6f40b084910b2d) (w 0x1ce01282bd12d2 0x23639483dd0e49 0xee403989c103d9 0x15944db84eb00da)) (q (w 0x8b41618a0914ae 0x29a45834073804a 0x233c4028710813f 0x2de4ee853309da) (w 0x113c03e82a1160d 0x1ce039816f013e 0x1cc50483330ac9 0x8cc5834073804a))) (q (q (w 0x11ec4b4409f844e 0x125a091c025023f 0x155c2c881e90aba 0xbb423d838f1612) (w 0x14a4501416f85de 0x5bc17682f11082 0x1cc012809f0246 0x2b2c25f87f480e7)) (q (w 0xd544e185ef10e2 0x11e428e883d12d2 0x2a9a039c02500e6 0x2084485409f8166) (w 0x259c05b865f1112 0x7c04f40b385ae 0x1cc012822d14ae 0x9d409d409f90ba)))))) (q (q (q (q (q (w 0x14442a440b79216 0x144c42c4123804a 0x27c42e85148277 0xa1c12c8840813f) (w 0x2c1a0b7c249039e 0x8b40b781e9847a 0xee42008acb077e 0x724046872c82df)) (q (w 0x309a046c6810bae 0x99c04688570b02 0xec2aa80ab04c2 0x942ae858902c2) (w 0x26dc227809f03ee 0x1eca046c4010822 0x5bc161808d17aa 0x1cc1dc83bf00a6))) (q (q (w 0x23601284cd013e 0x2ae124847b00b1 0x8f459680b71461 0x7dc03980250156) (w 0x104411689b7013e 0x13341dc83bf00a6 0x2cc27984948157 0x197a059ca3117b2)) (q (w 0x27d41cb85c3106e 0x1f3c3c9871b0e6e 0x157405987e70efe 0xb0c1238123022a) (w 0xee44db84110156 0x1cc116808d0a22 0x94266809f03ee 0x133428a408d926e)))) (q (q (q (w 0x6fc23d85568157 0x1cc01280ab0586 0x11ec035408d811a 0xccc012844f05da) (w 0xc9401d40ab811a 0xccc055851108f6 0x944bd808d004a 0x2adc11e81be8157)) (q (w 0xccc176847b0aae 0x23404f8073004a 0x1ce012897b0156 0x18e41e0835517b5) (w 0x6dc012851d08f2 0x2f8c07b408d80e6 0x113c046803b05da 0x11e428e81b70b6a))) (q (q (w 0x23d2039c02500e6 0x1ce0128073089a 0x10ac1d7831b0679 0x23b2046c3070772) (w 0x2b3c0468527063e 0x94250855f0b36 0xc6c249402580e6 0x213a039c4790a3a)) (q (w 0x144401d408d84ea 0x27e012896b0a4e 0x16ca055c56b0ae1 0x10ac20081430266) (w 0x943c840b39596 0x2ae055890a816f 0x48e45489c116b9 0x5be2c682b90b65))))) (q (q (q (q (w 0x6de212844312a1 0x20620dfc02512d5 0x2f5a0f6c66909ea 0xafc2c841f5804a) (w 0x146c15f8596845b 0x6f416a82948467 0x9962d0859084b3 0x992149c17914e1)) (q (w 0x3cc0a042658566 0xfd43c94141835a 0x15ac58d42a18f9e 0x9458b42a18542) (w 0x5c43d742a18542 0x267c0128b1702a2 0xa84212840705e6 0x5742a6415183ea))) (q (q (w 0x149457341718996 0xa8601281f502a2 0x149415082b90b2d 0x6fa150c1f502a2) (w 0x544150896303ea 0x6fc40180b6837f 0x2eec2cb40b783ea 0x5440fa850d0302)) (q (w 0x5440fa85b48303 0x54205bc0b70302 0x7d405b842512a2 0x2dc18383b8816f) (w 0xcfc00c84b082a3 0xc6c17c4181867a 0xafc059858e837f 0x11ec0df40b3804a)))) (q (q (q (w 0x5440598b46837f 0x12243ec40b39082 0xc3c44488310b02 0x156c17c866b0ce2) (w 0x9842aa87f704ce 0x10440b0812f0266 0x2d1c1ff84010856 0x13cc0a88307136e)) (q (w 0x14a40c380b70b16 0x9461e40b38166 0xc1c0598151889a 0x2c52059c841016e) (w 0x9405987df004a 0x4be15e812e8167 0x2cc20382ef0771 0x1f641868a4883eb))) (q (q (w 0x2ffa150c9b71856 0x7fc18a42d581c2 0xa8639b87510542 0x156c3fb82d50901) (w 0x7ba16ac9670cda 0xf7c20187af0632 0x20b42b5825d04c2 0xb54340858104ce)) (q (w 0xafc4db84eb0542 0xe41d78acb0286 0x7d4208842d0856 0x62c04341f5816e) (w 0xafc0fa84af037a 0x21e059809f004a 0x94059852b12d5 0xe2c1c081808317))))))))) (q (q (q (q (q (q (q (q (w 0x2dc059818b12d6 0xefc04f8087004a 0x2dc1838b070166 0x2992043c025162e) (w 0xd2414382970de6 0x2cc04381bb080e 0x60615f8b88813f 0x2dc01d8965187d)) (q (w 0xa1c0c080250166 0x21c0dd809f1596 0x26ba043c0b7060e 0x21c5a3409f8482) (w 0x101c17784cd010f 0x21e04384250886 0x21c42085250289 0x14940b785968167))) (q (q (w 0x5be0438025028b 0x21c2da819f010d 0x2da059c0b302de 0x21c0db80b3060e) (w 0x2ce0d38c38810f 0x48e091866b13a5 0x7dc58b889f0329 0x153419b8b07012e)) (q (w 0x8c07d8021061e 0x63c2aa81bf05f2 0x50c0b0807f04c2 0x2dc01282bf025e) (w 0xffc200851b089a 0x21c1dc8acb0346 0xee421680db168e 0x2104043851b1122)))) (q (q (q (w 0xc1c0a880b7060e 0x12740104097816e 0x21c04b82328043 0x48e09184d6825f) (w 0x286403d886f0ccd 0xbcc33c80cd0246 0x146c04b812f11f2 0x9405b80870042)) (q (w 0x4be4ae86668247 0x1f620a8c39f03ad 0x2ae055873706fa 0x92c029807f0125) (w 0xc3c18f80ab12ca 0xe7c1a3833d0032 0xa4c21680db0076 0x9401081230262))) (q (q (w 0x2c1c04b8087016e 0x2d1c04b808704ca 0x4ba049c0b7060e 0x25c01280870526) (w 0x4ba055c0930ffe 0x9404987ff012e 0xec0a888f88127 0x5e404380b70cf2)) (q (w 0x9404380210126 0xc1c05580b7012e 0x1c8c4204093816e 0x24c1dc8acb07fe) (w 0x25e05b8307010e 0x102404989751719 0x27f45654097812e 0x21c049850d012e))))) (q (q (q (q (w 0x24c40b803b012f 0xe7c1a981708157 0x2b2c21682dd0076 0x8404b80ab0a1a) (w 0x24c01280b7010e 0x110c2cf8a92804b 0x9605b8087004a 0x2fd2043c6990eb1)) (q (w 0x943f84093804a 0x24c0488086812f 0x15e41544087804a 0x940498091089a) (w 0xf543d74093810e 0x21c22680930f92 0x11e42518516810f 0x25d460687588127))) (q (q (w 0x25d40e68025010e 0x21042268025010e 0x11ec3be8498810f 0x2de01286b88157) (w 0x652091c5dd01e1 0x4be043851112ea 0x1c2a098c97510ad 0xfac3a0812b14a6)) (q (w 0x16442d9899d09e6 0x2dc4ba812f1852 0x4c404382bf004a 0x17040c385b304b2) (w 0x21c614899d0b22 0xafc4ba80b70072 0x146c4ce8c288257 0x2dc4ba82bf0256)))) (q (q (q (w 0x2dc4b8875a8257 0x1844325412f8256 0x514097c12f004a 0x8142e24131810e) (w 0x33433c87510efe 0x2074292899d0532 0x21c270856f0cd2 0xab40978131016e)) (q (w 0x1d0205bc0250256 0x1dd2095c76f1706 0x4ac1f587471706 0x19e409880cd016e) (w 0x21c012812f0a4a 0x165c28d85b2816f 0xafc5d740cd8b22 0x2dc3f58087019a))) (q (q (w 0x165c2928b16819b 0x21c05b80cd0572 0x3360488b46816f 0x2444e581890155) (w 0x9405b803f0a52 0x28c06340ab810e 0x165c5308590816f 0x4ae012864a818f)) (q (w 0x4aa097c0ab0075 0x4ae09780970b7a 0x4be538838b0791 0x4c60aa8b7b1339) (w 0x2c520a2c2dd1049 0x54609587df0256 0x95404e82570289 0x54401d889314ee)))))) (q (q (q (q (q (w 0x2ebc04b80ab004a 0x33204bc12b0fd6 0xcd2066c097004a 0xec1a9860d0976) (w 0xfc066813b08f2 0x9404b80ab010e 0x941ec8996810f 0x2e0a04bcb171852)) (q (w 0x1f643bf87e703da 0x15ac055c7e10ea2 0x144404b8bc7061e 0x21c2cf85a30886) (w 0x12244398b82819b 0x3343a587790fa6 0x26742798bc7061e 0x168c22182bf0a22))) (q (q (w 0x3365a38097010e 0x943d283f30df9 0x1e7a095c087142a 0x4ac50a856b185e) (w 0x21c0128097019a 0x110c1164097962e 0x25e5a38097010e 0xb42066cbb91369)) (q (w 0x1060cc80ff0082 0x2f1a09dc02516c1 0x25c09d803b0652 0x2ac1878bc6828b) (w 0x2ae0438443025e 0xec055812b0261 0x167c2d181450276 0x2ae04b80870886)))) (q (q (q (w 0x4ec095cbcb1369 0x2d62055c0870156 0x4c601280ab0ad6 0x4ba09dc56b0155) (w 0x1e32097c0870886 0x1a5418e855b0c86 0x168c01d812f178e 0x167c3ee80250f3e)) (q (w 0x4c409d8b47010e 0x4c204bc0ab012e 0x2c5c04b80870256 0x2ae32f8538812f) (w 0x1502095cc0916c1 0x81403781e30532 0x8142ad8669103a 0x944c6812b118a))) (q (q (w 0x21c2d1898d04a2 0x4be04b898d035e 0xec098c5250cf1 0x25c09780870886) (w 0x110c4fe88c2825f 0x23e209dc523010e 0xd4c09d80870886 0x4aa097c097025e)) (q (w 0xea095c98d004a 0x4ac0438443019a 0x4bc35d8097025e 0x33604b80870886) (w 0x1fac5d7898d012d 0x4ec5bb412b819a 0x25e04b80cd0256 0xfc04887ab168d))))) (q (q (q (q (w 0x960438097004a 0x944fb40878626 0x2fc05e81e2812f 0x15d45228760817f) (w 0xa2452940cd8a06 0x336066871d0fb6 0x1adc03788a70d21 0x9a44798603103a)) (q (w 0x1bfc3d3808f0ed6 0x1edc39c87530f02 0x1bfc3b5826900b6 0x1ce43a987a7048e) (w 0x23c4f48781047a 0x16e11882431552 0x16e02d8a57007d 0x80408188531271))) (q (q (w 0x8fc5648098811f 0x2c34017409980ce 0x33c1b3812b851a 0x6430283450686) (w 0x7c4170412f8482 0x4ee01c81a5027e 0x4fc17081eb0231 0x105c42341198276)) (q (w 0x43c0d2813e8277 0xa3416d802e821f 0x22f445a807e828b 0xc7c1a283810f3a) (w 0x64252810f0076 0x6ac08c410f8482 0x466182828d005e 0xec03f81a50831)))) (q (q (q (w 0x4641a183170632 0x90400c80610106 0xc6403f4119821e 0x640d2813f021a) (w 0xea0a8c12f0482 0x4640978151062e 0x4be1ec87188233 0xa0a8c9871716)) (q (w 0x9343da4003804a 0x58606a87f082ab 0xefc2d7836d1549 0x266c3d2416f80ca) (w 0x9040b0860482e3 0x6e40b78119095a 0x26cc08c416180fe 0x60603f81b902de))) (q (q (w 0x24b415b84490ff1 0x5bc0c084ad02a2 0x54608c807f0372 0xe8c01d82b50289) (w 0x20c0c08151073a 0x90403f816100c2 0x184182814482a3 0x4aa0b0c2410c0a)) (q (w 0x58404180cf060a 0x20c0a241618482 0x4aa0a2c24100c2 0x9040a28605019e) (w 0x302c23087ca8257 0x189c31d865f0a66 0x384094818f09e6 0x3160628083161e))))))) (q (q (q (q (q (q (w 0x1f7a094cb630fd5 0x5163f287d7104e 0x5141f587a30f95 0x4ec340864f132a) (w 0x74c09b80fb0252 0x31430282e104ce 0x204c4db814f0872 0xbe40d2847d1342)) (q (w 0xe6c1af80a10076 0x4ac015802d0746 0x58418c833f0722 0xc25582410032) (w 0x12b408781510d0e 0xe8c37d40c58232 0x7c415c86e908aa 0x268419f837f0076))) (q (q (w 0xc00c855505e2 0xc640878119095a 0x33c302412982a2 0xf22095c24100c2) (w 0xacc5a3413b88a2 0x12b408780031552 0x4ea0a2c0c50232 0x53e01d813b863a)) (q (w 0xc1433141618572 0x6ec1318147005e 0xec162831d0502 0xc6409482f882df) (w 0x1ba401783050696 0x640b0816f0312 0xc09580a100f2 0x5440878119095a)))) (q (q (q (w 0x115a062c0c5028a 0xf3c087c453004a 0xc6400c80c511c6 0x31400c88e3021e) (w 0x261c1f588328233 0x1764256880d1716 0x25403288e30232 0x46606280190482)) (q (w 0x25403288e30fe1 0x4a606280190482 0x2b540ce82df0dd9 0x90400c8129095a) (w 0x4a601c80c5013e 0xbc07981ab0ced 0x129418f83450736 0x237c094812b0032))) (q (q (w 0xf42094c119018a 0x1b544f541458632 0x940698003080e 0xdac2658b4681a7) (w 0x17040c1802f04b6 0x3cc0e981d103e2 0x6944f58913027e 0x34c54a803b0452)) (q (w 0x464094831b05e6 0x254471812b00ca 0x31404f80190482 0x51403288e31366) (w 0x6412080950232 0x504017409f818a 0x27ac1a181fd06ce 0x4a40a2809f1366))))) (q (q (q (q (w 0x238c09580650232 0x3141208019012a 0x90400c86ec812b 0x4f40d580f8813f) (w 0x15b43f340c5827e 0x1f3c20987a481a7 0x1b4a08cc4170f86 0x24744fe412989b6)) (q (w 0x2f7c017412b8a0a 0x1ce455887ee827b 0x9d4236413f8f02 0x4fc0e488510283) (w 0x202402986230bae 0x14c31185d7027e 0x5461fb86fe828b 0x5862b487d10f2a))) (q (q (w 0x32c1538141059d 0x1bf43a887370efe 0x5140b087ef0f9e 0x32e2b2824303ee) (w 0x32e065807b139d 0x50630b830b0ffd 0x27320a2c10d11dd 0xa9c3b9416180f6)) (q (w 0x223c3d4416f8e8a 0x60e2ba875c8303 0x2aa20c3c49b118d 0x62e2b4883f0122) (w 0x1bc20cac0290865 0x15a437f80250ada 0x6761f08a09047e 0x15b43d487671375)))) (q (q (q (w 0x6760ce80250b32 0x15ac3b588db0fc5 0x6762b4819d0ade 0x287a0cfc3f70f29) (w 0x10ca0ceca67033a 0xb0c3ff8aa506da 0x9436e41a38132 0x169c4ea41ab8d8e)) (q (w 0x6de2d488d8835f 0x4b20dfc3c700d5 0x2c9c56584790a16 0x10dc124412d9552) (w 0x7340e78556839b 0x16943e741cd88f6 0x32a0e7c8b1182e 0x8f43cd897f1302))) (q (q (w 0x1f320e6c49b039a 0x7344bf83bd025a 0x4b62b2849b039e 0x1fbc5938a2f17e5) (w 0x1e4c00a8120839b 0x159430984a70bf6 0x1cdc124804b106a 0x1fbc38d8103039a)) (q (w 0x1f6437e87510efe 0x12e03d83ce802b 0x1f3c60b8161160d 0x159425485b0839b) (w 0x7461238a41039f 0x28ac5a841cd839a 0x11b20e6c1cd047a 0x4b20e9c5b113ae)))))) (q (q (q (q (q (w 0x73400a81d30936 0x8f45044015965e 0x7360e78562825b 0xbe20e7caf31029) (w 0xea0e9c3b907fe 0x75e2ce86b50d7e 0x1efa0f5c5d903f9 0x7b62c1857309f6)) (q (w 0x11fa0f8c3e10de1 0x112435d41f590ee 0x8b635a82298076 0x37449942338b36) (w 0x21b206ec01900f2 0x943d4424b8b3a 0x9362ba857b0f6e 0x29f2128c479142d))) (q (q (w 0x11e430685ef0092 0x112c20380b10a3e 0x12f2024c89306a6 0x15441d0803b08f2) (w 0x152a058c49f0a16 0x11da12ac4e7074e 0x95e1ec87a71146 0x1bfa12cc5951551)) (q (w 0x1edc1f3825701a2 0xbc01d88dd0742 0x2c40d681a704aa 0x127c28584790fda) (w 0xec3068aa88163 0x2aa2068c543034e 0xe8401d41a797f2 0xea0d6c50b0a9a)))) (q (q (q (w 0x69e23c84bd034e 0x69a12ac9f10f29 0x12f40d684e904b2 0x2c4068849f08f2) (w 0x3461fa87948163 0x1fb41fa825513ed 0x2c423c850b0fa2 0x271c146813c8163)) (q (w 0x7bc0ea413d846a 0x19c21883bc834f 0xf3c0df83c880cf 0x11ec19383c9088a) (w 0x95601f8aa8835b 0x1e1a12bc9a50f0d 0x91c52b425987d2 0x9962cd8aa884b7))) (q (q (w 0x1bfc3e883e10f6d 0x12fc4fe88b2850f 0xa4e15d8a5c8513 0x14ca14bc4c30e39) (w 0x16c2150c4fd0602 0xaa62b28563094e 0xb94175817f0369 0xad61c6810e855b)) (q (w 0xea162c5910b1e 0x7ac1e442d58892 0xb6e35f894085af 0x239216fc0d508ed) (w 0x15a438e42f185aa 0x6f414281b485ef 0x6d40ae825c836b 0xbaa0aec1bd05c2))))) (q (q (q (q (w 0x24a20dac0d50b56 0xae1d6802b016a 0x1d8a05ac59d11d1 0x2812142c57712fa) (w 0x120a175c61d115a 0x242407681210662 0x17ec30788a50206 0x1ee2090c6131062)) (q (w 0x2344142430187ba 0xc2e1f286f0850b 0xc360dc8327140d 0xb664d2823105b1) (w 0x14f2189c59d0c5d 0x114449543158a46 0xeb401580d6863f 0x35e15382cc8057))) (q (q (w 0x1a3a153c4470b19 0x1abc3f042cd93ca 0x945934325937a 0x59407c432b864a) (w 0x269400e811111e2 0x16c207cc4a30462 0x157c088c5650486 0xcd60328a3c8667)) (q (w 0x13aa19bc3271001 0x74c5f1806d039e 0x11ec19388f5179a 0x253a036c2450aca) (w 0x8fc55281a308d6 0x9406987be8347 0xacc17240d394aa 0x3a447080ea839f)))) (q (q (q (w 0x50451b40e9841a 0x7ec50040eb8376 0x7ec4f141418206 0xd1603c89cc83a7) (w 0x234a0ecc06503b1 0xd2600f81a38346 0x16442c7852505a9 0xafc114434b8b36)) (q (w 0x63a114c59b0696 0x109c3f743538292 0x168c36182f086bb 0xe4087813085e3) (w 0xa4e0de82928263 0x2d6a02dc02500b5 0x7e406b4367804a 0x33629780cc81af))) (q (q (w 0x102007c00f00ad 0x4a42e140418402 0x23fc05180b70322 0x39c2dc40578332) (w 0x8bc06e40a38902 0x376012882a816f 0xf22094c8430655 0x128419082d708ce)) (q (w 0x6c16bc9d71276 0x434505432190f6 0x2d1201ec03d13c2 0xdae3b4836981ba) (w 0xd221b9c4ab12ed 0x252c4eb437d82d2 0x129400143818942 0xabc0508812870f)))))))) (q (q (q (q (q (q (q (w 0x144c4744127824e 0xb542c9438f8b42 0xe4e17d89be8723 0x167c4bc82d50b19) (w 0x6c41d48552872f 0xc1c50c43998b56 0x74c307439b8632 0x28ac1db80ca873b)) (q (w 0x12b414d40cb8952 0xd2e1a5832a8743 0xdaa1d3c7ab0655 0x8a6195857b0452) (w 0xec16a859b1255 0xb9c16a43ab8572 0xafc16a42e78b1a 0xb9a1d6c58f0b1a))) (q (q (w 0x8a43e142e78b36 0x1dfa1d7c02509b2 0x941d7882b0b96 0x8cc2cd83ad06d6) (w 0x8cc415871a8467 0x9419580d312a6 0x129c2cd83ad06d6 0x172119c3a10536)) (q (w 0x111c142405d9056 0xeb401284b300ba 0x166c14d82e7074e 0x2dec01542858466) (w 0x15ec185402b8b26 0x1e1a126c24d004a 0x936012824d0452 0xdaa185c2290e89)))) (q (q (q (w 0xb340158447049a 0xe9c1d682850952 0x8cc2cd829b05ce 0x12cc1d5834a8057) (w 0xa6c1d3802b0486 0xae119859b0ac6 0x8ce2cd83ad1541 0x8f401282290e1d)) (q (w 0xee2114c59b0ac6 0x1e9447b84630672 0xc3c3da86fd07b6 0x2a143098831091e) (w 0xa6454e82290206 0x8cc0fb80dd0b1a 0xa6c2b184a1051e 0x166c1d68a43115e))) (q (q (w 0xa6c25080dd0fb2 0xc2c2cd83ad0056 0x166c01588af004a 0x121c02e40dd8696) (w 0x1741d381e680bb 0x158c11e80dd004a 0xac521828f115e 0x166c153859b075a)) (q (w 0x1f643c1871a8057 0xcaa02ec77f0ea2 0xcaa06ec2d50a4a 0x16440c6803b0a46) (w 0xac06e802b0b36 0x37627f86b28057 0xfa0f3c0a104c1 0x2caa114c545084a))))) (q (q (q (q (w 0x2d142b4824f035a 0xac55c80d30cae 0x1fbc0d68c1e8467 0x221c32b8ab90466) (w 0x10fc55442338056 0x8cc25983270792 0xac5a2424d8056 0x2aa421f8228850b)) (q (w 0x93425182298056 0x99446942338466 0x93614280910466 0x2a943ff8465174d) (w 0x8ce11988d3049a 0x93617684cd04c9 0x4dc0798309005d 0x4360868aef02fe))) (q (q (w 0x307423d8af70931 0x231c08684b30226 0xec03d82270372 0xf241e784451606) (w 0x19c119801d049a 0x12cc193804a803b 0x157c2b188af047a 0x2c1a00ec233003a)) (q (w 0x19e176801d0466 0x267c03dc02b1551 0xafc277406780ce 0xd6a086c58d0b1e) (w 0x44e3a784e70856 0x14e40a981750b75 0xeec0f741378a66 0x155c1868355064e)))) (q (q (q (w 0x1e4536415388f2 0x2a2c3ec4175837a 0x9960128b44849b 0x26611f80990669) (w 0xa163df84f70f79 0x124c194817d0b2d 0xa3e122856482fb 0x2d1214dc1d30c99)) (q (w 0xa4402f42a78122 0x1fbc38e80ed09b2 0x16a4148c7810fd2 0xb36450875313ae) (w 0x1ce45c2805906d5 0xb36166832b08f2 0x1fbc16689691345 0x2d5a166c32b08f2))) (q (q (w 0x8343f487ef09b2 0xcaa173c71d0f02 0xc1c2664309945e 0xb34554803f0617) (w 0x148446587da859b 0x21840a480f709e6 0x1edc23f86410076 0x2fe4266806705f6)) (q (w 0x268c5548091084a 0x2dca048c32b0f2a 0x52407b84f30a42 0x24207bc2fb0f2a) (w 0x1fbc166852f09b2 0x275401386fe8123 0xca61f287b6861b 0xc363a9830d0f29)))))) (q (q (q (q (q (w 0x1fa42d288b104a9 0x299c11442558122 0x17a19ac0910fd2 0x26ac3c0864d1152) (w 0x1bfc4ec8753061a 0xcd43db83110652 0x1fbc2d2873901da 0x2443f48a670fb6)) (q (w 0xc3616687950e3a 0xd2437f82290651 0x1fa412a8a67061a 0x24616687950122) (w 0xcaa12ac959160d 0x1f420a9c03f02a6 0x5463ca809102a2 0x311a166c09116c9))) (q (q (w 0x5044d582750662 0x6bc2fb864d0f02 0x2cac06980ed03a6 0x1d4c3ca87db13de) (w 0x1e9c0d187390e3a 0xc3600f8151059a 0x1d4c148849b0019 0x1e9c0d18739058e)) (q (w 0xc3400f8151059a 0x6bc0368a90801b 0x1e9c186800d0f02 0x363f78151059a) (w 0x2e406d85a70965 0xcdc55c83451292 0xb343d3800d13b2 0x30dc00f809102a2)))) (q (q (q (w 0x3604887d10f2a 0x62a00fc091050d 0x7c3f789a3166a 0x40c0948752803f) (w 0xa2206dc7db0e3a 0x42094c48b09e6 0x4a432688a502ae 0x15943ed8aa902a6)) (q (w 0x7c52f832b0472 0xaa200fc0db001a 0x7c0068091044e 0x4a611f82a881b7) (w 0x4a418482190fdd 0x1c7406d87530402 0x1e043ed800d0122 0x5a4143401f803e))) (q (q (w 0x36e00f8091001a 0x5a4190819d0fdd 0x7e006801f01b6 0x2441c0831b140d) (w 0xcac23c800d0942 0x24418d88828123 0x246195800d0942 0x2caa06dc18b0fdd)) (q (w 0x2442b7836b0556 0x7c52f832b0fd2 0x1ce2094c7ef001a 0x546094801f05ce) (w 0x26ac009830f0685 0xbec2fd88310282 0x1d4c02f8c470c12 0x9d43ed871d01da))))) (q (q (q (q (w 0xe7c149803a8027 0x5061df834713fe 0x3b40a082fb10f1 0x1e043f78275041a) (w 0x2e1c2538ab90e72 0x4c55c801b0656 0x1e040a884a70fde 0x1ce404880db0252)) (q (w 0x36006871d003e 0x1f0a009c2a71551 0x22e43f7401f8ad2 0x208420883c28123) (w 0x19ac046888900a6 0x1ffc39c8bfd0ab6 0x1bfc3d383070f02 0x1fb43e883f907d6))) (q (q (w 0x1cd43ca80910fde 0x4a608784068123 0x200438e831d13e5 0x1ce45c0821500f2) (w 0x1e543d386ff0d0e 0xfd41f583f913ee 0x1e63f687d10ab6 0x1f1443380030735)) (q (w 0xc06241418ada 0x12940df40c5890e 0x1f6c23c80491022 0x79407d8b27018a) (w 0x1d4c5ba814100de 0x1bfc00c82411136 0x15b43e287ed07f2 0x1263f7856f0ed6)))) (q (q (q (w 0x31613e841d0b01 0x1ce44fb8049052d 0x1fbc26c87ed0fa2 0x24403c8669103a) (w 0x1a1c37f40498fd2 0x1243f687d107f2 0x174c3f687d101a2 0x2d12024c7ed0fa2)) (q (w 0x10942b085b1159a 0x3419582310856 0x16c0064079804a 0x1e603c805b804a) (w 0x10ac0e68acd107d 0x128c01f84250fde 0x34118832b00f2 0x9400682ff004a))) (q (q (w 0x94511800c807f 0x1dac6258b2680f3 0x1e412386ff0296 0x1fbc3a985670f02) (w 0x32c3db87d11596 0x9401f8425001a 0xc1c03483be8123 0x24403c8247047a)) (q (w 0x1a6012842d001a 0x1a60348025054d 0x7a203cc4a30665 0x1edc02581cd05da) (w 0x1bfc3e8800d07c2 0x1f444d2819e8097 0x109402582430dfe 0x94006803f00b6))))))) (q (q (w 0x244427989fc807f 0xcac33089e50f2a 0x136421287d11596 0x3402d803f0fde) (w 0x12e01280690fd2 0xbec327812b1595 0x1364025896708fe 0x1fa412d87db0fde)) (q (w 0x1a4195805b007e 0x25c01fc025001a 0x12c21284e48097 0x9401f87ed078a) (w 0x3cc11d89128097 0x5b8032 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,136355080093915),(2,213310087823369),(3,14647093112288856678418),(4,25692219556204164505796614),(5,2256099855298882340245098690839372538149239665133755695110),(6,139654688211070),(7,487303126865505672409721798386293636464644),(8,1058466323385360580),(9,17047691476),(10,76775977032989541812863100),(11,12396644407632502292552),(13,11275534473),(14,75264487721594174664409269),(15,14630772826),(16,1117025214377189577),(17,15906611389),(18,2089179),(19,3800421132487614603289),(21,17114800353),(23,13691617436),(25,14942214005766452543494),(26,11437553318590417379366),(27,7859128224800700661913),(29,1687726),(30,8302003207706644914329),(31,136904030511230),(32,239462751186150732049535891444347039587652787075416070),(33,2535581006037317224051904484605958),(34,2292152470062705267505270049783812),(35,1148520721666203814),(36,1144050660901912702),(37,121510732742743),(38,11363487116369903132708),(40,1950072933779144723),(42,11363464596172608577555),(43,2256072898905785700608135625170750344762764851147006066692),(44,15168135349),(45,574473698879455161011573956761),(46,69520318997312981493989435),(47,11363757335096324431908),(49,120410818715801),(51,9187559536327413899464),(53,1044962122311254214),(54,616566683636678423234248974489),(57,1148547113166889161),(60,9372067517708566790313),(61,16711950554),(67,1004423127654973561),(70,4612230989720186167316),(71,33249260361445702042460196),(73,1121525515335098537),(74,905329640121639065),(76,75263897371727973898723464),(79,4706088541220902511881684694409369),(81,118790096345335695637790724),(82,96717496956335008839499805),(83,1058466873409495197),(85,1873559574641508400),(87,71939757254703061325463722),(88,76775940216086230847529086),(89,72846562137745039782396073),(90,1148554810150625467),(91,67707778903700019390783641),(92,14295793821),(95,1396146674501689375),(98,14020088505352818434077),(99,77078171643962242459238590),(102,628944270603760671259657904183),(105,1966192),(107,38385793119740276307787812),(108,123710025195694),(109,139654688571518),(110,118478899786350502980222982),(116,292763115857453094),(117,7859218301742057169049),(119,16108069021),(120,10773132750418941878306),(123,5152313931599548256577650755993687),(124,9187518980838674210968),(126,195721459048525),(128,11476992165),(130,1914091971288031279),(133,10847144907794660253730),(134,1153061708313059515),(135,123160269340878),(136,77682855977757633108770985),(137,72846451587901480400019637),(140,123159933780061),(143,15503679671),(144,93997782833115113118408745),(145,14499375053308271304738),(147,981890834189705397),(148,8265132257350786859210),(149,13208927223098149019751),(150,1121528813870031017),(151,139652339015765),(152,9408897946663968497839),(153,7527140881267734954138),(155,500914421643760210727410191128293347033092),(157,140202162643145),(158,7859231815839272812713),(159,93096659921105983862407188),(162,9408708772937214582953),(166,8634062626977201168556),(167,140202162593966),(170,14631485526),(171,1603409575885365445),(173,5030565002197725974164590453653668),(174,4868256207162478308274349630881952),(176,118210721923224),(177,8744625990132565426349),(180,1121523314298626201),(183,8043645207329901330495),(184,14631469140),(185,11437553315291949621286),(186,69521167570067170323136665),(187,8818588615608762704008),(188,17114734831),(190,77077802695573817945473239),(192,8043744286523381202967),(193,119859250716762),(194,7896062248094149165208),(195,1121528813870047413),(197,139654688571517),(200,14351918195407746891782),(202,1008927827197264045),(205,11215908654132681343016),(206,1121528813870030973),(211,61058059684000855712243876),(213,8456454161),(214,127558852813015),(217,633898146676441610717519790248),(218,72846082535912671599263897),(219,1121520015763841193),(231,77380661164111953778901152),(232,9372067508909856071833),(233,1878118146293276713),(235,1148554809949479105),(236,959367338091905177),(237,1040401),(243,8043636203433208660124),(245,72544109475056877282312328),(246,115461271192207011437330494),(247,111063963566259),(248,981868288160776279),(250,20737523780),(254,72544109475047531433476232),(257,1896143551664447685),(272,7121289989799294681236),(276,136904634540247),(278,1153061708111814849),(281,9187559536327413792921),(293,1148554809747972279),(294,1144046262183493743),(296,1085496718383702182),(298,9187564033328696271000),(299,9187460434592535363656),(300,981894676439842901),(301,136904701190297),(306,1794234),(309,423352640342439435601632133959858642149417),(315,1711436584052072493),(319,8670969634171584471212),(322,8855491117548680634458),(326,112163139592373),(327,136904768495769),(329,1058448729051619482),(330,1148521271623344298),(333,1616909367905787945),(336,13578415989046484197455),(341,15772115127),(342,633897842784581568847280406688),(346,131406673731798),(353,1121516718034165913),(354,1153061707373527230),(362,140202833862830),(363,9187559539625948684424),(364,1121514518205505688),(365,1153061708111732919),(366,132507057873052),(367,9445746396615688069273),(373,38386973733881190879141913),(376,1148547112696815799),(378,475425196777782645268029095992),(379,139649252040744),(382,195721458982985),(384,1008926169338929225),(385,1459212463857270853),(388,1532085),(389,123709756711113),(393,140204444229815),(394,17114718443),(399,1153061708514386127),(402,1917146),(405,234),(409,9372067517708633899177),(413,986405429537317021),(416,8560307176430450032776),(420,9187437925391297478809),(422,8781708649257825427661),(423,1080994768225009877),(425,71939757092571824734462118),(428,23891517517),(429,129758144463067),(430,1144019870683201599),(435,72544257098552912828391620),(436,1523837),(437,1523770),(441,77380661380295731948413097),(446,9187518997331415728281),(449,83571206004809),(450,1058470172212977850),(451,1117020815391006889),(452,1044962122311393487),(455,1148550411634352315),(456,9445881514501254660270),(457,124259780911173),(458,13577312605487772573765),(459,1148550412104376507),(460,8892393616748611903657),(462,1400736585792004137),(470,1153061708313141435),(485,8671010170415783207082),(486,1153061707239137467),(489,140202162372758),(504,72542633537342355176013932),(522,981901275388715101),(541,11437526295343385714710),(542,14093884491595019575358),(544,1121528813937238199),(564,8892389109851255054537),(578,8892344074403931758752),(607,1080994768224952517),(609,66527701671977),(610,1062978719374287035),(614,123709756711108),(623,13577366650333440778285),(625,13171484235866900799561),(631,140202699579566),(642,129207314727108),(647,16175194347),(652,1153061708514312379),(662,628946084214071732561583390922),(669,1153061708514156727),(691,136905372475561),(714,123709890977964),(731,1603350194404630601),(732,1769933346462285828),(733,1541621601013594069809542570573828),(735,15089787958356128956422),(736,16040706215),(737,13577312604387119996969),(739,3547457),(740,206716306726937),(742,4464621033075992174633),(743,14499483139698522718212),(744,14610163604140780027908),(746,3186983),(747,3449141),(748,1044957722989633672),(749,8892344075503913148569),(750,3219749),(751,3219805),(752,869297544769216676),(753,124258371534919),(754,1541591888941272553707278082113540),(755,17047183543),(757,3350823),(758,96718234970215894344867865),(761,846777347407716521),(764,3449129),(765,3481897),(766,1067454278904684692),(771,13245154092179591176217),(773,3547445),(778,3547447),(779,112162871140533),(781,1396207697464320022),(782,1387144423317872681),(789,3219781),(790,3252549),(794,12684951717),(795,1947341606001797778061369811271684),(798,3514721),(799,421970241644703555866571731599844341497860),(802,28254445676),(803,3481957),(807,3449191),(808,195720317935657),(811,136904768299161),(814,17047142454),(822,3449209),(823,96717644530288698296016921),(830,3481969),(835,117111478722713),(836,119859250700378),(856,14630748219),(868,1711436585461579836),(870,842274297670394025),(899,72544330885527008307798218),(908,17047404630),(915,136905372737705),(935,8670956115124821647541),(946,77378373745328265700458671),(971,13577312605488510672943),(998,17047175292),(1016,136354475983060),(1017,123159665344633),(1021,71032472495102539003814066),(1022,7859141737249454194841),(1023,117111143178393),(1027,14462598659850004201478),(1029,1925298),(1032,127008492937417),(1037,14765695181),(1038,3383607),(1039,1697891148137685030),(1040,14020088505352482988085),(1044,571695147906778088109560628041891235020804),(1045,14631256189),(1046,15033917536),(1047,15033426016),(1048,3481959),(1049,17047486560),(1050,628946083992517122501725454460),(1051,1878118146360385572),(1052,8781708649255677542556),(1053,140754200109225),(1057,15772082357),(1058,11437445230550160171049),(1060,66527701794872),(1062,195720653479981),(1066,1080994217395060890),(1072,3383655),(1074,11363757331797856657444),(1077,9408852905719489896608),(1082,1067476271821963420),(1085,136902688022697),(1087,129207516225690),(1088,140202833797270),(1092,3416445),(1094,1153061708514517182),(1100,544996034964029478),(1101,7932969249239876427929),(1102,195721459277860),(1103,544992184458739750),(1106,3416421),(1108,3416373),(1117,1148521271623344282),(1119,1612358493171146790),(1120,1612358493171146822),(1121,8670983146620136677548),(1125,1612349146651091017),(1128,1148554810352296158),(1129,140754199945369),(1141,77380144830941916288123055),(1149,206716306726953),(1151,96717644530285399425548319),(1155,93698835407627660078546982),(1159,13577312604388260913200),(1160,13577312605488510935113),(1162,17047126068),(1163,66527701696548),(1167,13577312605488510672937),(1168,1657393389933281360),(1169,9445602263833815408800),(1171,8781695141208057634991),(1175,1044959922079998088),(1176,1612349146650828835),(1180,1612349146650828841),(1186,74962256302719313584382120),(1187,123709756727497),(1190,792319408243907378657047683097),(1192,129207516233947),(1194,855787295844245658),(1197,88255385108873683681992741),(1199,136905372786881),(1200,140204444229816),(1201,140203773485230),(1203,3449189),(1209,140754200436905),(1212,1153061708514156719),(1215,140204444623080),(1217,1148554809949536449),(1218,111225787599529900138831945),(1219,17047388244),(1220,1148554810352296126),(1228,905298297328558149),(1232,14899929289),(1233,17047175293),(1235,855787295844245674),(1245,128657491206234),(1246,15705260157),(1247,124259780911300),(1250,8892402629447102578844),(1258,140754200043673),(1266,136902687924377),(1271,2080827),(1272,8892402627248079429833),(1274,98967321804837),(1278,130857656082605),(1285,123710025162926),(1287,123709756711060),(1289,136904298733721),(1290,1013430327111508121),(1293,140204444229785),(1295,15033409632),(1298,8670960626970114850965),(1299,8670983144970466525336),(1301,136905372377257),(1302,231454445838377),(1303,15772115125),(1305,14765694997),(1306,8892398125847005536443),(1309,1153061708111863998),(1311,89464679908407982143356964),(1312,140754199847065),(1315,11437553318590484504614),(1317,1144030867007455301),(1319,911217564834510601242796285999),(1320,1013431976647418028),(1321,544996034964021289),(1324,12396711969873451384904),(1327,136905372541121),(1329,96725429056287803458363437),(1331,136905372786913),(1336,1148548761762881719),(1337,968380035307593881),(1342,131957301944492),(1343,1062978720179380399),(1345,995399983804268701),(1347,1785983),(1355,7859159754946901352601),(1357,139650191564854),(1359,2555858464789129534723152861593606),(1361,139654084378736),(1362,120960574726297),(1364,2080986),(1366,14093884489946221781047),(1368,11363757335096391540756),(1369,1603350194001715241),(1372,136904768413849),(1373,1148550412104114363),(1376,195720317820963),(1377,140754199945385),(1378,1148550411902787771),(1381,121510733455532),(1382,8670956115125022974135),(1383,140204444623049),(1386,136902688039081),(1387,136901614297225),(1391,140203907735726),(1393,1080961228892078247),(1394,6936804533563573993620),(1397,123709353722004),(1400,1148547112495603902),(1401,16040943847),(1402,130857387475110),(1403,16040706239),(1404,16040845503),(1405,9445818463005819003055),(1406,1071983720075550886),(1408,13422813256),(1409,1157548814259364036),(1414,6936804533563641110676),(1416,1148547113099706558),(1424,17047568508),(1426,17047568509),(1427,2081002),(1428,123159664623689),(1430,123159665246332),(1433,11275329576),(1434,959372836052836505),(1435,117656066465865),(1442,2080954),(1447,13873095563299326509177),(1456,117661972267129),(1457,123159530406009),(1460,1878129153154965701),(1464,122610245099694),(1466,9371765743541136859193),(1468,6936800029964349243545),(1472,13873095594086592053374),(1473,206716306726967),(1477,17047683192),(1488,123159664623737),(1489,1144028117624897718),(1503,544992183921860649),(1510,120410953269422),(1513,8707921672961711890605),(1528,1062978719843958959),(1532,1058469622255935695),(1533,846777347407683748),(1534,9371810779537410564153),(1539,1013430877136019658),(1545,990912328840593594),(1546,83571206004823),(1548,123159664853116),(1551,72544035543942852164706428),(1554,819754096550420537),(1557,810740300225912940),(1558,1013430326977274009),(1560,1040455773703495846),(1561,8191345281054807646380),(1562,1148554810351902895),(1572,1144031961552986197),(1574,1144037459111125077),(1576,1143997876692525153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1846902 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x212459282fb0021 0x1e5450a805b16ea 0x13641f983ef0dfe 0x165421287ef0f4e) (w 0x1fa401f87ed0006 0x124012804b0f6e 0x10d2025c025007e 0x2bea02dc02d0052)) (q (w 0x3540da82e90046 0x43a034c1a90b56 0x8b2048c58f0a46 0x28ac51240978b46) (w 0xef40068081007e 0x74437f40cb807e 0x2aa400685670196 0x138a065c013164e))) (q (q (w 0xee425f815709e6 0x1e5426c8aa9007e 0x3419984ad0fde 0x32c19587e90fa2) (w 0x3406580790026 0x3dc268835a807f 0x304c603803b0f6e 0x109419582ef17f2)) (q (w 0x3203cc03f099a 0x1ea065c03f0e4e 0x1e6009803f00f2 0x3403c887b0e71) (w 0xbec0fa813e80f7 0x2aa450784cd00a6 0x2b543a981f90382 0xfc0db878100f6)))) (q (q (q (w 0x1fbc06587e909b2 0x3606d800d00f2 0x134426c83990fd1 0x82c61686fe807f) (w 0x7dc366875316ea 0x133203cc00d0fda 0x19ac452847f05f6 0x2fe401d80790ab6)) (q (w 0x343f68425007e 0xfe5548b251346 0xc5c0958acb0251 0x441aa85051062) (w 0x44c5c08671060e 0x27c628407b801a 0x2b343ed807b0562 0x12ac0d884690162))) (q (q (w 0x1fb401f87d10092 0x2aa459289a3001a 0xcec16e8048807f 0x229423f82fb099a) (w 0x1bfc10f855b0cd6 0x1c742618739166a 0x134400687ed007e 0x268c5928aa9098a)) (q (w 0x1ee1fd86fe807f 0x13442618739166a 0x2aa459289a3098a 0xfc3ca800d0fda) (w 0x2c611a85e0813f 0x14c13380790391 0x90406a83c305c2 0x1ec0d282b1084a))))) (q (q (q (q (w 0x38417d80b10e72 0x2294454848108fe 0x1fb426284d10cd6 0x1c7401f8795001a) (w 0x10945fc803b013e 0xfe4d18aa9164a 0xec01f80790ab5 0x2c944d1842517f2)) (q (w 0x1c7400687ed1552 0x28d4024403f813e 0x268c00684c5007e 0x1fb201fcaa9164a) (w 0xfc3d3800d189a 0xd6c5e9859480f3 0x29a03dc47d06aa 0x1c7204fcaa90852))) (q (q (w 0x147c02587db14a6 0x2be43a9803b080e 0x58c56684f30562 0x343f6802d13fa) (w 0xac412e40a786aa 0x29c46180d90292 0x292c0088c48814f 0x19ac452847f05f6)) (q (w 0x29c0de81bb1702 0xb74268803f0f4e 0x2c944d18079013e 0x4600687ed1552) (w 0xa0c42a82531015 0x1e404f82dd0022 0x1ec5548b251346 0x268c5928aa900f2)))) (q (q (q (w 0xfe0dc82208023 0x11e41938af30931 0x1ee2b4800c80f3 0x3cc575409f8056) (w 0x1b62053c065006e 0x25e456f40b18ada 0x6aa065c59f072e 0x5f2058c0b103b6)) (q (w 0x34623c851d09de 0x15b450f81f10f51 0x3ce1f087ce81b7 0x36e06d80f78f6a) (w 0x36c378856d0df9 0x128c04980d1004a 0x1eea049c25b0056 0x1ac2068c56d0912))) (q (q (w 0x223206dc36b1056 0x43e24e88eb02fe 0x13ba089c5690d51 0xa040dd83cd0eca) (w 0x942b686a28253 0x44e35481130d56 0x2cd4382856f0e35 0x1a4505413f812a)) (q (w 0x2cca034c3a90bb6 0xa341564141812a 0x21ac2d1805b0746 0x1a40a0871d004a) (w 0x3541ec870d046e 0x4fc38583eb0e22 0x111c2384141812a 0xa34491414b8b46)))))) (q (q (q (q (q (w 0xb7c22283a30076 0x54606a823708e2 0x1c6c0a0814b05ed 0xfac386871101aa) (w 0x25409f870b07b2 0x16e02d82ac827f 0x1d44012856d0e89 0x1d4454d813f0412)) (q (w 0x2a6a09fc13f0412 0x1d442b68745004a 0x269c0bd82e08283 0x54e5a2814b8562) (w 0x2aa4616812f130d 0x73a097c6870fe6 0x3542d180db0502 0x1a1c3f98025046e))) (q (q (w 0x334551412f825e 0x115407d83851862 0x19a4037881d03ca 0x268418c855b079e) (w 0x1d92066c5550376 0x8dc13282810376 0x2dc401285590b5a 0x58e09789a1025e)) (q (w 0xe94045892f0681 0x50c0a4814d15ca 0x25411b82b1134e 0x99418c8bcd0502) (w 0x58c09785590042 0xcf41b68c328117 0xa040a5831916e2 0x156401083a504ca)))) (q (q (q (w 0x86016812f046e 0x16b415682811689 0x25411b802d0042 0x860458559004a) (w 0x26820a1c319025d 0x54c01d414b8896 0x8414682370296 0x8609780250116)) (q (w 0x22e172854705c1 0x6845718af50961 0xb94170808b0b0a 0x156455484ef0572) (w 0x4bc04a89a1046e 0x22e09783190042 0x20e0ee8083079d 0x63a0a5c0211551))) (q (q (w 0xf3c0af806f0c36 0x25140d082370106 0x16142ad8669103a 0x68415c82e30b42) (w 0x25411b855909de 0x52c4d080cf005e 0x4bc0a0813f0116 0xbc0308ae48107)) (q (w 0x25411b82e10342 0x7aa030c4ef0572 0x168418c83cf0112 0x33c01781a105c6) (w 0x268427782b900c2 0x26840974061846e 0x3341318ba28117 0x57c05082e10a9a))))) (q (q (q (q (w 0x25401481650bfa 0x840978141027e 0x77407a823703ba 0x17641bf838d010a) (w 0x18404a823708aa 0x22c09780210106 0xa60a1812f079e 0x11542ec8089079d)) (q (w 0x1840a1808b0052 0xa6010812f0106 0xa4016809501e9 0xcfc1af81a680c3) (w 0x4bc1e78085060a 0x8dc03081dd0052 0x36a014c12f0632 0x8601080290502))) (q (q (w 0x25411b805b02a1 0x2aa2014c0d50d0e 0x1212014c0290b46 0xa202dc0d500d2) (w 0x8402d80db0502 0x844a38237025e 0x2c42e74021825e 0x16e05885d08053)) (q (w 0xce08980b10065 0x18608980b10b7d 0x1a605881130321 0x20e08980b1100d) (w 0x112042c1130b71 0x2c431b40458226 0x44c05880428113 0x2c4089800a8087)))) (q (q (q (w 0x44c058863e8017 0x2c408980088117 0x25608988288013 0x3a066c0b10b75) (w 0x44c020400f8162 0x2c42f240418162 0x2c40898a9e819f 0x2c4089805681eb)) (q (w 0x28e08980a280af 0x37608980b101b9 0x1e5a058c0b1026d 0x25fc00a411389fe) (w 0x612097c55f0b4a 0x8ec5864137857a 0x5060168194827f 0x291c14c89890019))) (q (q (w 0x165a0a1c103108a 0xf6418a87a9088e 0x20ac55483eb105a 0x1d120a5c56d064a) (w 0x1bc4395889b03fe 0xf7c1fc82810f52 0x163c5818a1f0b66 0xbec18a81f70b2e)) (q (w 0x259c336847f0ab6 0x2aa413385810d02 0x15642b683251056 0x21241c98af0829b) (w 0x15540a481ff0076 0x97c130872b0e8a 0x2aa40a689551176 0xc940a581710ada))))))) (q (q (q (q (q (q (w 0xc8c296414b9056 0xac15b8090829b 0x2b7c2c6409183ae 0x5320a8c36b186a) (w 0x7c006414d85e6 0x1ee40afc02b02a7 0x9620b2c3ed02c7 0x1ee40b286f113ca)) (q (w 0x166403d416582be 0xc043c3407b8f7e 0x24c4dd417190f6 0x1ea2049c2c70b62) (w 0x7720afc15f02e2 0x4d41b684330176 0x2643ff8065154a 0x342ce83f70de2))) (q (q (w 0x15943e187b90ad2 0x2b0c0af8a2b003a 0x1e6411e887b0f0e 0x2e4219401d82ca) (w 0x11f426340998772 0x2640a08a7d06c6 0x24443de84f30772 0xac3dc84d9130a)) (q (w 0x2e63df8569001a 0x21415282a10105 0x1bc43a280550cde 0x95c4f28ad503ee) (w 0x39c17d80b90f0e 0x171c44e847f0226 0x259c2eb864f0cfa 0x208434086830d0a)))) (q (q (q (w 0x16743dc877304ea 0x1a4c2b4800d0056 0x7439581650f32 0x1eea02ac7bf09b2) (w 0x24e22d80550126 0x1dcc12183f704ad 0x1eec12d86f10126 0x27c3dc405580aa)) (q (w 0x54a02ac7c300aa 0x25cc02ac0550b32 0x27e02a855e8127 0x2e641d83f70f0d) (w 0x2ee02a8a410de2 0x232c3a2816f0c0d 0x1ea427d82430462 0xac033800d0ac6))) (q (q (w 0x128c3dd80bb0f72 0x1bc404987bf013e 0x15441d8a410f0e 0x5943cc801d0e56) (w 0x1dcc1078ab0803b 0x34324859d0c16 0x1ec26c856908fe 0xef43e182fb00a6)) (q (w 0x14e00e84110772 0x8f412b83f702c5 0x58c05c80530e56 0x13cc1a7832a80a7) (w 0x195c254801d0822 0xee202ac0530de2 0x15448886610c8a 0x7420887c309b2))))) (q (q (q (q (w 0x12a43df824704ae 0x58c02986f10cae 0xac0c587c280a7 0x76029801d0232) (w 0x2aa2029c19d0f85 0x234c378405592fe 0x14ec3d48745004e 0x93c4bc815109de)) (q (w 0x2aa42cc801d0e1e 0x129c3c380530f76 0x2aa2029c0db00aa 0x24e43a240559436) (w 0x2d429d87bb09e6 0x182c432836b071e 0x2acc320864910c2 0x3b43e18aa90b32))) (q (q (w 0x1c3c02a86f10426 0x156029872b003a 0x1543de8ac506d1 0x50a02ac7c31552) (w 0x126c30187bb103a 0xdfc3a281b300be 0xdac4bc8519057a 0x1434468858f0ade)) (q (w 0x3b43e18aa90b32 0x1cac02a8773041a 0xcac00e870f00a6 0x4a415a80b480a7) (w 0x8e42ce802b079a 0x17e517872a80ab 0x136400e870f145a 0x36c19580530f7e)))) (q (q (q (w 0x25414a874480f7 0x5a40ea87bb0202 0x1cac13381bb047e 0x1a4c34088210b02) (w 0xac3dc801d0e1e 0x14c3df84d91552 0x1ec049c0db0ee6 0x1e1c554802b0232)) (q (w 0xac3dc879907d2 0x8fc3fe407b9552 0x120439580e10376 0x743878967145a) (w 0x36c02987bf09b2 0x210c395407b80f6 0xb4c100820d0e8a 0x24c22f857f0656))) (q (q (w 0x1ee40cc890f0f0e 0xac03d86610b86 0x14c3df84d91552 0x188c00e870f0ee6) (w 0xc2406d407b80f6 0x13643118a2d0e56 0x14c3df801d0e1e 0x24c4a6805e8127)) (q (w 0x1dcc06d807b0de2 0x1efc3dc801d0e1e 0x2aa419580530056 0x244021874480f7) (w 0x93c05a851d0f76 0x14c3df801d0e1e 0x2aa403d89830b3a 0x36a00ec0db0656)))))) (q (q (q (q (q (w 0x1ec00e872b00aa 0x1e6200ec7c31552 0xeb4554405387d6 0x554012871880ab) (w 0xc1c23e89be80f7 0xf7c50f409195e2 0x256a03dcba100f6 0x101a049c48b09be)) (q (w 0x1e9204ac36d06c2 0x2fc44b1409f87d2 0xb41b18a7d098e 0xac01280990772) (w 0x26418a84be8133 0x1f3c04f832b08fa 0x1f3a04cc7930056 0xd8c219409f87ee))) (q (q (w 0xafc0a48a830996 0x43406d40b5804a 0x5e404c8599004a 0x1f3c3c98b370132) (w 0x15ec00e40998056 0xaf416240b9804a 0x2e601580b90ed2 0x2e605c82db0655)) (q (w 0x120c24689990a6d 0x17e445288610cc2 0x3ec51f85f70bea 0x6640ba80470036) (w 0xb4c06480448177 0x22a433e86210a6e 0x187414f829d0c12 0x2ec1b582f504d2)))) (q (q (q (w 0x1f3c34b83f109ba 0x66425087d90056 0x2e42ae84a70fce 0x1c6c39b820d13ea) (w 0x2ee3bf8099095a 0x1a409285ed0009 0x22a414f85fb0c42 0x9a430e82f50c12)) (q (w 0x8344fa8199049e 0x163bf871b0e6e 0x13fc00282ab0ed1 0xac3e780bb09fa) (w 0x12843ec84ad065a 0x210c04c84a70fce 0x45c02340bb8656 0x12b406d802b0262))) (q (q (w 0x2ec01280b90aba 0xc4c19580990942 0x25841228c148173 0xac3e781d70f6a) (w 0x1da451789f48177 0x1d443ec805d011e 0x17638d877f0332 0x136c139804f001d)) (q (w 0x1340e581e511fe 0x218440e86250ca2 0x17d42fd88a51152 0x28fc07484fd0bee) (w 0x1a5c39b89f5011e 0x6643ec81030f9e 0x1d443bf82010fce 0x9ac483404d8e36))))) (q (q (q (q (w 0x1dfc100810306d6 0x134047ca2f0ea2 0x12843ec802b0f9e 0x129c3f380bb0172) (w 0xcac04c84ad0e36 0x2e4039832a8173 0xc640fe40738132 0x159456b802b0276)) (q (w 0x305205dc0b90132 0x2ec064c7b51572 0x2ee05c802b0f9e 0x172074c02b01ed) (w 0x20407481d705b2 0x1cc3f3832b0132 0x8fc026405d8176 0x27942af85650b3a))) (q (q (w 0x2ec02e86fd009b 0x1cc05c80990056 0x264015804c80bb 0x922026c0730172) (w 0xac3e7871b011e 0x1343ec87e70656 0x2e42af859d0aca 0xb6460c408f80e6)) (q (w 0x13404c802b011e 0x1f3c05c80c9009b 0xc640f5408f8056 0x89c002876914e2) (w 0x23c2b2823115ae 0x13f427f804d0496 0x1f3c3f3805d09e6 0x2e404c832d0056)))) (q (q (q (w 0x26456780730fb2 0x2fe4176806a800b 0x2aa423c84cd084a 0x14bc2d88b21106a) (w 0x29fc08a402b800a 0x18c195825105ba 0x27bc3b485730f86 0x157c147802b0fce)) (q (w 0x159411f80050fde 0x1f641ce88448057 0xa3c1ae871b0056 0x8fc39b81f7000a) (w 0x102015c7510aca 0x1e43da843d00ae 0xb4407d80ff017e 0x188432f868b147e))) (q (q (w 0x9cc41b85f70c1e 0x2c840cc80d704e2 0x20434b877f06ba 0x1f9c4fa80050fde) (w 0x1c6c0fd802b0936 0x1063a8837d0e6e 0x1e4c594806d1551 0xac24d8a130942)) (q (w 0x1e4a020c0050082 0x20d401a84a70242 0x40c00287ef0e6e 0x1dfc38d87510fb2) (w 0xd242538c1e806b 0xac00287ef006a 0x74c39b402b8082 0x22fc3268aa90586)))))))) (q (q (q (q (q (q (q (w 0xac4ea85a70fce 0x1d4402087d90206 0xae38d80050fde 0x145a280050bcd) (w 0x1f32015c02b006b 0x2da43264041800a 0x1ed455488cb099a 0x9344f287930466)) (q (w 0x1f6400286570952 0xd9a026c02b04b6 0x19840ab891109a2 0x1f9c326864f114a) (w 0x198410181ee80af 0xd545f884d11222 0x15c244830f179a 0x155412687e70656))) (q (q (w 0x143ec8b2d0f9e 0x27943c9825b009a 0x2aa401586570952 0x202c195402b800a) (w 0x1361c1802b8056 0x20cc03383e50f69 0xac37e832d009a 0xc2c580404d800a)) (q (w 0x15e00287ef009a 0x1da202ec005164d 0x194c30a8173145e 0x1d4410381031272) (w 0xac37e805d1086 0x143f787d9049a 0xa6c49c405d8e36 0x1d44155832a80c7)))) (q (q (q (w 0x17439b87cd00c6 0x143ec824d0e36 0x20ec256811080bb 0x134580805700ba) (w 0x1455480050fde 0xac07986fc809b 0x16402040578f6a 0x11e42b987c3144e)) (q (w 0x1fbc026802b1642 0x27a020c057000a 0xac37e879300ce 0x134015801b05ae) (w 0x6b4199401b8082 0x134020801b0946 0x1064af801b800a 0x6c24d802b025d))) (q (q (w 0x1060ef8041009b 0x1dfc175811f0ed1 0x299c3e7849b0882 0x61c39b802b0dfa) (w 0x1fbc02087510036 0x3e40264041800a 0x6c0158567025a 0x134020871a809b)) (q (w 0x159c254812e8083 0x13601a801b0056 0x1ed402680270e35 0x1043ec802b0dfa) (w 0x952013c0350ea2 0x129c097404d82c2 0xd400d802b14be 0x8a4026801480af))))) (q (q (q (q (w 0xd402b8793004e 0x14015801b0082 0x1a002c0050026 0x10ec337805b009e) (w 0x171c334881d14c6 0x19ac45481c90cea 0x16ac0ae4007840a 0x89414082af05ca)) (q (w 0x9e4052401381aa 0x167c2868054802b 0xb3a00dcaa9137a 0x19a440e82a5017e) (w 0x342013c6750b8e 0x374041853306ee 0x16dc00b402b890e 0x13f429c80690c62))) (q (q (w 0xac01484df032e 0x107c3498415004e 0x20c445287990842 0x19ac338867d0226) (w 0x136400e87c10ab6 0x1c3c012871c802f 0x10618f8518806b 0x1e64026c3d90f51)) (q (w 0x1bc40de80a7007a 0x84410e87450e56 0x743e0855b1706 0x7402687c0809f) (w 0x1c3c11d81d480ab 0x170a02bc26701c2 0x18cc02b891f14b2 0x56426c80fd0052)))) (q (q (q (w 0x1d740dd827907d6 0x19ac45286930ade 0x1dcc5c186710cfa 0xfbc3c381df0042) (w 0x743e083f30de2 0x1d140dc8b7880af 0x1f041f986f100ae 0x15e13380e1003a)) (q (w 0x863c380210de1 0x743e083ef07e6 0x26f41788aa880b3 0x6e00d882a80bb) (w 0x1ec1fc80b70de1 0x1e1c3dc801d0f82 0x1ee400e87c107ea 0x14d41ca80cc80c7))) (q (q (w 0x2f4061846080cf 0x28c0a5809b00a2 0x17fc300835900d2 0x14bc0cd80cd0a62) (w 0x1bc2028c8a50986 0x18b4181406b87f2 0x14e4487835700b6 0x18f4150806700a2)) (q (w 0x19d433e8831020a 0x156c33586710ce6 0x9f434981c3038a 0x1ee41f584c304f6) (w 0x1d74159801d0f82 0x15a43e2877304de 0x1bc4539874480a3 0x245c03d83f903fe)))))) (q (q (q (q (q (w 0x1f04137875d00a2 0x1463b987b9003a 0x1e1c3cc86870de1 0xfd41f583f900b7) (w 0x144395801d0f82 0x1ffc37840518f72 0x1f0402b83f90f32 0x1cac17d87b9003a)) (q (w 0x1bc2033c05104ea 0xfe40fb8799152e 0x1cac033891707d6 0x14413682750eba) (w 0x1ee4133801d0f82 0x1e64053815a80a3 0x6ec163826700ae 0x38400e856f0eba))) (q (q (w 0x664560810a80af 0xa942f582d103c2 0x142407a865b017e 0x229410284d9149e) (w 0x2074338867d0cd6 0x2e0c33a85c70cd2 0x1b656081e080cf 0x1f042b5856900cd)) (q (w 0x170c1bc8067803a 0x19c433e84d9123e 0x1ce00e87c11706 0x52403cc2d50b65) (w 0x2062cb80af1476 0x175408581e10532 0x7040dd80f10bd2 0x16cc51d408f88f2)))) (q (q (q (w 0x224003845b0532 0x208400480a906b2 0x23c3958275011a 0xb1c297848108fe) (w 0x2224452875d040a 0x1eec334881d0cd6 0x1ef401884f300e6 0x15bc28087c509f2)) (q (w 0xde429c81970d26 0x19c433e84d900ce 0x1e00e87c11706 0x1c24080e700bd) (w 0x136403384f90f7a 0x19ac452856f0eba 0x1e00e87c11706 0x6ec23c851d0101))) (q (q (w 0x1f142b5872b0f7a 0x1204523829901ce 0x8141638ac100da 0x19a440e866b114a) (w 0xc600e87c11706 0x26f4554851d011d 0x229410282c70902 0x1cc334881d0cd6)) (q (w 0x14d4018819309be 0x2e0c338867d000e 0x13642b7875d0f76 0xc6297801d0f82) (w 0x2405480450111 0x9d40468821004e 0x11fc01883570e56 0x14d449081930902))))) (q (q (q (q (w 0x81426c800709be 0x19ac44488a50d26 0x1f045c186710cfa 0x2a40054007803a) (w 0x2294102884d011a 0xa84334881d0cd6 0x19c433e84d91062 0x117c21140099706)) (q (w 0x14c41d982d3002a 0x177c0048093002e 0x15fc013802b0bba 0x171c418867d040a) (w 0x120433881050cea 0x2294003847f06ae 0x743e08b830cd6 0xa94041400b89b2))) (q (q (w 0x9e40678029108a 0x2c36482771042 0x2224102869306ae 0x11fc0828669103a) (w 0x19c433e88310542 0x19ac45280070902 0x743e084d91706 0x208413c80ce8017)) (q (w 0x48a00ac4d90d92 0x15fc013802b0012 0x19f44448205002a 0x120433881051062) (w 0x13645c1866b114a 0x1bc403880688013 0x3c402b81e30bd2 0x208402882c90e56)))) (q (q (q (w 0x65c00483590d92 0x1a4c00585c30a72 0x2074444820503be 0xa8423f81050cd2) (w 0x1204338867d1062 0x2e0c33588a5000e 0x2600e87c109b2 0x20740368bfb0e89)) (q (w 0x156c3358669114a 0x743e082cb0592 0x1c3c070826709b2 0x13c028400b81c6) (w 0x19844b3866d08fe 0x38c387800b0a72 0x2e136875d09b2 0x245c45282cb0155))) (q (q (w 0x743e0800b0902 0x172402d400b89b2 0x259c33682fd01fa 0x1f0400586c90d02) (w 0x39c48b400b803a 0x1bc200ac4d90422 0x1e6433885c9154a 0x10441ac841f0c8e)) (q (w 0x1f0400a872b0016 0x13c031400b803a 0x15bc3a2870f0eba 0x1f043388b8311f6) (w 0xda013c2c7003a 0x1bc43a287990372 0x1f042e48b83076a 0x1e42c7402b803a))))))) (q (q (q (q (q (q (w 0x88c53882bd0d9a 0x1ee444081808063 0x3c00b841d006e 0x78403780c10592) (w 0xc43a2820503ca 0x20742b7875d0376 0x14bc349802b0cd2 0x11fc2b487c5058e)) (q (w 0x407088310542 0x39456080150e56 0x14e400586470902 0x14cc27985c30e1e) (w 0x743e080270cfa 0xd5c29c400189b2 0x2e13c82c90052 0x41d9832f0605))) (q (q (w 0x2c364801706b2 0x78415280dd0c56 0x123c444881d01ca 0x19a423f84811262) (w 0x19f441881070cd6 0x1c004855b0c8e 0x81434984d9004e 0x1e62000c01d0f82)) (q (w 0x1743a2400780aa 0x8443b981ff0013 0x1a22005c01d0f82 0x1dcc0fb80071136) (w 0x1bc40ff87450422 0x1e00e87c1042e 0x1f04007c3f50f0d 0x24401d4015803a)))) (q (q (q (w 0xabc44d8131002a 0x1ee441589bd1552 0x1d1437880070016 0x8440ff82170ee6) (w 0x7dc00e87c10e56 0xfe407586f0800f 0x7dc00e87c11056 0x1f0400787b9000e)) (q (w 0x1ee402987b9003a 0x1d12005c01d0f82 0x82437887730026 0x1f04387821f0436) (w 0xf4026400f803a 0x1f04003800b001e 0x1643b9400f803a 0x1f040078745040a))) (q (q (w 0x1dca007c007003a 0x1bc410e820b0012 0x2c00e87c1001e 0x6e4053400981b6) (w 0x87438787450de2 0x743e0821b040a 0x4f4217881a801f 0x243cc800f0ee6)) (q (w 0x4e00381b90016 0x194575828b027d 0x4c3a2820b0de2 0x3c3b9801d0f82) (w 0x1c00580090f32 0x76431a803e8027 0x824378874500ca 0x1dcc009870f043e))))) (q (q (q (q (w 0x2c0048799001e 0x1e00e87c1000e 0x2600e855b0f81 0x22005c01b0f85) (w 0x25c4de4009800e 0xc92007c7c31552 0x1dca009c2d50a4a 0x743e0800f1706)) (q (w 0x1f1200ac68d0cda 0x2aa2009ca870026 0xaec0c1401785aa 0xa654387c4804f) (w 0xa422383e30f51 0x1eea015c01d0f82 0xdcc087870f177e 0x1d1401587870752))) (q (q (w 0x1f0401485890582 0xa600b8299003a 0x1dcc015c0010f85 0x5c1608745001e) (w 0x2bf2018c0290f7e 0x7b414287bb08f2 0x9c3a28015155a 0xa401887c508b2)) (q (w 0xa6400b80390312 0x4c21c800f0ee6 0x1d1401587be802b 0x2ba00bc00f0ee6) (w 0x6f4192814908fa 0x4c3e1856f0eba 0x7c3e282d5002a 0x1efa005c00b002e)))) (q (q (q (w 0x1dcc3a280010036 0x29c2000c7c3001e 0x1f142b7875d062a 0xc9400587c30ad2) (w 0x1f0403d80018002 0x13bc03d400b803a 0x29c40a484ee801f 0x2a0c43a4013852a)) (q (w 0x16242778149016a 0x29cc0354015821a 0x43dc801d0f82 0xfd41fc8020802f) (w 0x43dc801d0f82 0x6c09380da8037 0x7e028847e8037 0x8600d80430e55))) (q (q (w 0x45c023822b026d 0x15a43e281bd0262 0x1d1424380170002 0x26f4127870f0042) (w 0x1ee426c80c4802f 0x117405840218002 0x71c26c85810836 0x22a416387b90d26)) (q (w 0x46c01086710cfa 0x156c3358889002e 0x743e080070002 0x7a00bc01b0e56) (w 0x42ad866b114a 0x15f4003801d0f82 0x2b141924017802e 0x1a2455480170f7e)))))) (q (q (q (q (q (w 0xd9409940178f86 0x29fc1e580ef0142 0xe3c4dd84790292 0x13bc15c87c30eba) (w 0x15bc00b87bb0016 0x2c42005caa90f86 0x15bc3ae8aa90566 0x1f0c00b87bb0016)) (q (w 0x28ca005c7c3137a 0x22a406381c9002a 0x53c33582bf0a4a 0x1ec3cc87870012) (w 0x743e083eb07ea 0x20ac00380010f72 0x1dcc13a8aa9137a 0x202c4de40018016))) (q (q (w 0x20ac000872b0376 0x343f640018f86 0x262b68004800f 0x9400685690009) (w 0x140048000800b 0x260428082800b 0x2e0a482bb0165 0xfac5b08c07105d)) (q (w 0x943f787eb0766 0xc1c3c9400d800a 0xf1c3e7850507ea 0x141aa87eb180e) (w 0x8bc0bb84ce802b 0x30ac0a483870032 0x2a945fc80d90f26 0x1fc03e8ba107c6)))) (q (q (q (w 0x343d280150f6a 0x25441aa847d0fd6 0x945a2835b09a2 0x4e438d4015800a) (w 0x14d407d81f7023a 0x19c432f848b0ab6 0x190432388a510c2 0x59c0b584d108fe)) (q (w 0xbec1b6802f17a6 0xe2c3ec80030a0a 0x11f4201809d0a3e 0x1fac28787e709e6) (w 0xe0028025168a 0x20c423f82fb0255 0x5e3358671114a 0x1d3c2ad81bd1849))) (q (q (w 0x13c400b80230ff6 0x2fc43ec84d106e2 0xc01d8521031a 0x11f420187eb0a1e) (w 0xe0028025168a 0x11f400189c50e0d 0x945a2809d0806 0x5b457b82608007)) (q (w 0xe3423e814717a6 0x16545658b628033 0x27f200dc0050fd6 0x103400d80198032) (w 0x945a2835510fe 0x21fc1aa80188037 0x6456580868033 0x6c2068569000e))))) (q (q (q (q (w 0x945a2835510fe 0xdbc1dc80868033 0x1e9200dc02f06b6 0x6c2b4800d0772) (w 0x10041ad836f1716 0x6404e802f06aa 0x360028025168a 0xbe428783270299)) (q (w 0x2541b8834d0fe2 0x342038a5104fe 0x2d1400c809d005e 0x141aa847d004a) (w 0x1f6c00b8b4e801b 0x1e543db88110096 0x10943d383ef07b2 0x15a400380490022))) (q (q (w 0x2f4c26884070006 0x27f4287847d06aa 0x945a28019001a 0x7fc32e401b800a) (w 0x17043a781f3122a 0xb44fe838d15f2 0x542ad800d03ee 0x643f5800312a2)) (q (w 0x560028025168a 0x23040a483cb0fb1 0xbe44df830f0076 0x2294418847f05f6) (w 0x34c00a866b0ce2 0x25441ad84d105ba 0x11f404e85690006 0x945a2801906aa)))) (q (q (q (w 0x12241b785e28007 0x19c400b8831005e 0x56268835508fa 0x2ff43a9816d0be5) (w 0x542ad8b83001a 0x1f6c27985cd006a 0x1e040a483cb099e 0x34c024801101b2)) (q (w 0x10041ad84d105ba 0x1fbc1aa847d013a 0x1c1fe8b450032 0x6c00280250006) (w 0x81440f8b828007 0x3ec562877f000f 0x1d443f580db1552 0x1400180010ada))) (q (q (w 0x4603d87ea801b 0x15b40084015800a 0x5e00280118002 0x165c2a1835309dd) (w 0x32c00b80198082 0x5e00180db1552 0x1ed403b80750011 0xafc01d837507a6)) (q (w 0x20740f1806f002e 0x1c3348109020e 0x2aec3bf82051706 0x1a5c06d8aa9001a) (w 0x15b43f587d90ea2 0x2600280030002 0x15b407d80190029 0x2aa414c80cb0002))))))))) (q (q (q (q (q (w 0x196a006c00301b6 0x22641bd850700c2 0xa8c152800d113e 0x12e455d877f040a) (w 0x14bc06d8aa9150e 0xc000856d0fd6 0x1d443ec8009000a 0x2600180010ada)) (q (w 0xfd45d089f10f25 0x240658479105a 0x15b43f580db1552 0x2600280030002) (w 0x11e449383890075 0xc55480db14e2 0x45c1128136801b 0x4c056814915ca))) (q (q (w 0x30ac30b88bb052a 0x4e00281bd0fd6 0x34009800b001d 0x29c41cb858f0a7e) (w 0x36c5548009057a 0x42b684d10fd6 0x13a427382dd0006 0x1a5c0454009800a)) (q (w 0x1fac5c18669103a 0x22042d9400b800a 0x1406d8aa9021a 0x17c42e6810a801b) (w 0x1dc005803301ea 0x78c037800d0f6a 0x37c33e881d149e 0x245c00386710cd2)))) (q (q (q (w 0x1dfc1ba82051706 0xa6415f82b30076 0x36c5548a870972 0x42b687eb01a6) (w 0x165a003c0050006 0x2e002858f00f2 0x243a880071552 0x42b6803909a2)) (q (w 0xc008400d8006 0x168c1c84011800a 0x1c554800d0022 0xc000856d0ea2) (w 0x3601c84d10012 0xe400684ef0b2d 0x15b43a880071552 0x134400480030002))) (q (q (w 0x79c23e8838801b 0x1c07780db0292 0x15b426880090ea2 0x3401d80030002) (w 0x30ac0a2800e800f 0x15b43f582f1024e 0x2aa406d81bd0002 0xa4a000c0050006)) (q (w 0x29c4000800b0142 0x240778007057a 0x134400180db1552 0x5241a8803a8003) (w 0x426380db0992 0x2aa418a847d0006 0x32b0006 0x0))))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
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
  intro h44 h50 h52 h58 h59 h61 h64 h79 h97 h105 h114 h122 h123 h126
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u81 := (R u97 (R u65 Z33 65) 97)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u33 := (R u97 Z1640 97)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1380,Z2306,Z3546⟩,⟨Z527,Z1508,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3876⟩,⟨Z905,(R u50 Z1710 50),Z2814,Z4032⟩,⟨(R u71 Z1146 71),(R u71 Z1994 71),(R (R Z3184 u58 58) u64 64),Z4101⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1402,Z2348,Z3615⟩,⟨(R (R (R Z628 u69 69) u73 73) u79 79),Z1538,Z2681,Z3957⟩,⟨(R Z975 u52 52),Z1780,Z2845,Z4049⟩,⟨Z1191,Z2045,Z3299,Z4119⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1418,Z2410,Z3775⟩,⟨(R u7 Z703 7),Z1578,Z2738,Z3993⟩,⟨Z1003,Z1848,Z2897,Z4066⟩,⟨Z1269,(R (R Z2168 u105 105) u122 122),Z3331,Z4137⟩⟩,⟨⟨Z459,(R Z1478 u125 125),(R Z2459 u64 64),Z3828⟩,⟨Z845,Z1634,(R u50 Z2770 50),Z4015⟩,⟨(R u70 Z1091 70),(R u70 Z1938 70),(R (R Z3100 u122 122) u123 123),Z4084⟩,⟨(R (R Z1344 u25 25) u59 59),(R u44 Z2230 44),Z3390,(R Z4160 u126 126)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1384,(R (R Z2325 u105 105) u125 125),Z3568⟩,⟨Z558,Z1513,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3881⟩,⟨Z916,(R u97 Z1724 97),Z2832,Z4036⟩,⟨(R u71 Z1153 71),(R u71 Z2002 71),Z3247,Z4105⟩⟩,⟨⟨(R u70 Z277 70),Z1406,Z2359,Z3620⟩,⟨(R u6 Z651 6),Z1544,Z2691,(R Z3975 u126 126)⟩,⟨Z981,Z1789,Z2850,Z4053⟩,⟨Z1198,Z2054,Z3309,Z4123⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1422,Z2416,Z3783⟩,⟨Z755,Z1589,(R Z2748 u125 125),Z3998⟩,⟨Z1045,(R u97 Z1883 97),Z2904,Z4071⟩,⟨(R (R Z1292 u25 25) u58 58),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3341,Z4142⟩⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z1482,Z2470,Z3858⟩,⟨Z856,Z1638,Z2783,Z4019⟩,⟨(R u70 Z1100 70),(R u70 Z1946 70),(R u61 (R u57 Z3106 57) 61),(R Z4088 u126 126)⟩,⟨Z1350,(R u44 Z2234 44),Z3488,Z4164⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1388,Z2329,Z3575⟩,⟨(R Z575 u108 108),(R Z1530 u126 126),Z2621,Z3900⟩,⟨Z933,Z1754,Z2836,Z4040⟩,⟨Z1163,Z2011,(R (R Z3260 u123 123) u125 125),Z4110⟩⟩,⟨⟨(R u7 Z297 7),Z1410,Z2368,Z3689⟩,⟨(R u70 Z668 70),Z1562,(R Z2695 u114 114),Z3982⟩,⟨Z990,Z1803,Z2869,Z4058⟩,⟨Z1207,Z2062,(R Z3314 u126 126),Z4128⟩⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z1457,Z2425,Z3789⟩,⟨Z778,(R Z1612 u64 64),Z2753,Z4005⟩,⟨Z1057,(R u97 Z1890 97),Z2910,(R Z4075 u126 126)⟩,⟨Z1303,(R (R Z2221 u108 108) u123 123),Z3375,Z4146⟩⟩,⟨⟨Z480,Z1492,(R Z2484 u108 108),Z3862⟩,⟨Z866,(R u97 (R u65 Z1676 65) 97),(R (R Z2805 u114 114) u126 126),Z4023⟩,⟨(R u7 Z1116 7),(R u70 Z1951 70),(R u61 (R u57 Z3116 57) 61),Z4092⟩,⟨(R Z1372 u123 123),(R u44 Z2238 44),Z3505,(R Z1372 u123 123)⟩⟩⟩,⟨⟨⟨Z187,Z1392,Z2341,Z3602⟩,⟨(R Z579 u108 108),Z1534,(R Z2646 u123 123),Z3940⟩,⟨(R (R Z950 u67 67) u81 81),(R u97 Z1774 97),Z2840,Z4045⟩,⟨Z1181,Z2033,Z3295,Z4114⟩⟩,⟨⟨(R u71 Z313 71),Z1414,Z2382,Z3756⟩,⟨(R u70 Z677 70),Z1569,Z2700,Z3988⟩,⟨Z999,Z1837,(R (R Z2885 u52 52) u64 64),Z4062⟩,⟨(R u121 Z1246 121),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3319,Z4132⟩⟩,⟨⟨Z433,Z1471,(R Z2434 u79 79),Z3823⟩,⟨(R Z787 u79 79),Z1620,(R u50 Z2764 50),(R Z4011 u126 126)⟩,⟨(R u6 Z1074 6),(R u6 Z1923 6),Z3052,Z4079⟩,⟨(R Z1319 u122 122),(R u44 Z2226 44),Z3384,(R Z4156 u126 126)⟩⟩,⟨⟨Z510,Z1497,(R u121 Z2525 121),Z3868⟩,⟨(R (R (R Z896 u66 66) u81 81) u114 114),(R (R u97 Z1687 97) u105 105),Z2809,Z4028⟩,⟨(R u7 Z1130 7),(R u7 Z1968 7),(R u61 (R u57 Z3123 57) 61),Z4097⟩,⟨Z1376,(R u44 Z2242 44),Z3510,Z1376⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z1381,Z2311,Z3563⟩,⟨Z554,Z1509,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3877⟩,⟨Z907,(R Z1715 u33 33),Z2817,Z4033⟩,⟨(R u71 Z1148 71),(R u71 Z1997 71),(R (R Z3236 u59 59) u64 64),Z4102⟩⟩,⟨⟨(R u70 Z271 70),Z1403,Z2351,Z3616⟩,⟨(R u6 Z647 6),Z1539,Z2682,Z3961⟩,⟨(R Z976 u52 52),(R u97 Z1783 97),Z2846,Z4050⟩,⟨Z1193,Z2048,Z3300,Z4120⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1419,Z2411,Z3776⟩,⟨(R u7 Z704 7),(R Z1581 u79 79),Z2739,Z3994⟩,⟨Z1032,(R Z1849 u108 108),Z2900,Z4067⟩,⟨Z1280,(R (R Z2169 u108 108) u122 122),Z3333,(R Z4138 u126 126)⟩⟩,⟨⟨Z460,(R Z1479 u125 125),Z2463,Z3829⟩,⟨(R u50 Z849 50),Z1635,(R u50 Z2771 50),Z4016⟩,⟨(R u70 Z1093 70),(R u70 Z1940 70),(R (R (R Z3101 u108 108) u122 122) u123 123),Z4085⟩,⟨(R (R Z1345 u25 25) u59 59),(R u44 Z2231 44),Z3410,Z4161⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1385,(R Z2326 u125 125),Z3570⟩,⟨Z564,Z1518,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3882⟩,⟨Z921,Z1730,Z2833,Z4037⟩,⟨(R u71 Z1155 71),(R u71 Z2003 71),Z3257,Z4107⟩⟩,⟨⟨(R u70 Z278 70),Z1407,Z2360,Z3633⟩,⟨(R u70 Z661 70),Z1547,Z2692,Z3977⟩,⟨Z984,(R Z1797 u67 67),Z2855,Z4054⟩,⟨Z1200,Z2059,Z3310,Z4124⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1423,Z2419,Z3784⟩,⟨Z758,Z1598,(R Z2750 u125 125),Z3999⟩,⟨(R (R Z1051 u69 69) u81 81),(R u97 Z1884 97),Z2906,Z4072⟩,⟨(R (R Z1293 u25 25) u58 58),(R (R Z2218 u105 105) u108 108),Z3351,Z4143⟩⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z1483,Z2477,Z3859⟩,⟨(R u50 Z858 50),Z1639,(R (R Z2800 u114 114) u126 126),Z4020⟩,⟨(R u70 Z1102 70),(R u70 Z1947 70),(R u61 (R u57 Z3110 57) 61),Z4089⟩,⟨Z1365,(R u44 Z2235 44),Z3489,(R Z4165 u126 126)⟩⟩⟩,⟨⟨⟨Z141,Z1389,Z2330,Z3577⟩,⟨(R Z576 u108 108),(R Z1531 u126 126),(R Z2641 u123 123),Z3921⟩,⟨Z942,Z1763,Z2837,Z4042⟩,⟨Z1172,Z2019,(R Z3261 u125 125),(R Z4111 u126 126)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1411,(R Z2379 u126 126),Z3690⟩,⟨(R u70 Z670 70),Z1564,(R Z2696 u114 114),Z3984⟩,⟨Z992,(R u44 Z1810 44),(R (R Z2880 u52 52) u64 64),Z4059⟩,⟨Z1210,Z2117,(R Z3316 u126 126),Z4129⟩⟩,⟨⟨Z421,Z1460,(R Z2430 u79 79),Z3792⟩,⟨Z781,(R Z1613 u64 64),(R u50 Z2754 50),Z4006⟩,⟨(R u6 Z1069 6),Z1892,Z2911,Z4076⟩,⟨Z1312,(R (R Z2222 u105 105) u123 123),Z3376,Z4153⟩⟩,⟨⟨Z484,Z1493,Z2485,Z3863⟩,⟨Z882,(R u97 (R u65 Z1679 65) 97),Z2806,Z4024⟩,⟨(R u7 Z1118 7),Z1952,(R u61 (R u57 Z3117 57) 61),Z4093⟩,⟨(R Z1373 u123 123),(R u44 Z2239 44),Z3506,(R Z1373 u123 123)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z1393,Z2343,Z3610⟩,⟨Z580,Z1535,Z2678,Z3943⟩,⟨Z951,(R u97 Z1775 97),Z2841,(R Z4046 u126 126)⟩,⟨Z1184,Z2038,Z3296,Z4115⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u79 79),Z1415,Z2388,Z3759⟩,⟨(R u70 Z679 70),Z1571,(R u61 Z2702 61),Z3990⟩,⟨Z1000,Z1841,Z2890,Z4063⟩,⟨(R u121 Z1249 121),(R (R Z2165 u105 105) u108 108),Z3320,Z4134⟩⟩,⟨⟨Z437,Z1475,Z2435,Z3825⟩,⟨(R Z789 u79 79),Z1623,(R u50 Z2765 50),(R Z4012 u126 126)⟩,⟨(R u6 Z1077 6),(R u6 Z1924 6),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4080⟩,⟨(R Z1320 u122 122),(R u44 Z2227 44),Z3385,Z4157⟩⟩,⟨⟨(R (R (R Z521 u67 67) u73 73) u79 79),Z1499,(R u121 (R u97 Z2528 97) 121),Z3873⟩,⟨Z898,Z1693,Z2811,Z4029⟩,⟨(R u71 Z1139 71),(R u7 Z1977 7),(R u61 (R u57 Z3124 57) 61),Z4098⟩,⟨Z1377,(R u44 Z2243 44),Z3512,Z1377⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1382,Z2317,Z3564⟩,⟨Z555,Z1510,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3879⟩,⟨Z911,(R u97 Z1720 97),Z2823,Z4034⟩,⟨(R u71 Z1150 71),(R u71 Z1999 71),Z3245,Z4103⟩⟩,⟨⟨(R u70 Z272 70),Z1404,Z2356,Z3617⟩,⟨(R u6 Z648 6),Z1540,Z2683,Z3963⟩,⟨(R Z977 u52 52),(R u97 Z1784 97),Z2847,Z4051⟩,⟨Z1194,Z2049,Z3307,(R Z4121 u126 126)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1420,Z2413,Z3778⟩,⟨Z739,(R Z1586 u79 79),Z2745,Z3996⟩,⟨Z1034,(R Z1850 u108 108),Z2902,Z4068⟩,⟨Z1286,Z2170,Z3335,Z4139⟩⟩,⟨⟨Z463,(R Z1480 u125 125),Z2464,Z3830⟩,⟨(R u50 Z852 50),Z1636,Z2777,Z4017⟩,⟨(R u70 Z1095 70),(R u70 Z1941 70),(R (R (R Z3102 u108 108) u122 122) u123 123),Z4086⟩,⟨(R (R Z1346 u25 25) u59 59),(R u44 Z2232 44),Z3415,Z4162⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1386,(R (R Z2327 u105 105) u125 125),Z3572⟩,⟨Z567,Z1519,(R (R Z2617 u49 49) u52 52),Z3883⟩,⟨Z929,(R (R Z1745 u66 66) u114 114),Z2834,Z4038⟩,⟨(R u71 Z1156 71),(R u71 Z2004 71),(R (R Z3258 u123 123) u125 125),Z4108⟩⟩,⟨⟨(R u70 Z279 70),Z1408,Z2362,Z3635⟩,⟨(R u70 Z664 70),Z1558,Z2693,Z3979⟩,⟨Z986,Z1799,Z2857,Z4055⟩,⟨Z1202,Z2060,(R Z3311 u126 126),Z4126⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1426,Z2420,Z3786⟩,⟨Z761,(R Z1609 u64 64),(R Z2751 u125 125),Z4000⟩,⟨(R (R Z1053 u69 69) u81 81),Z1886,Z2908,Z4073⟩,⟨(R Z1295 u58 58),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3372,Z4144⟩⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z1485,(R Z2482 u108 108),Z3860⟩,⟨(R u50 Z860 50),(R u97 (R u65 Z1670 65) 97),(R (R Z2801 u114 114) u126 126),Z4021⟩,⟨(R u70 Z1103 70),(R u70 Z1949 70),(R u61 (R u57 Z3111 57) 61),Z4090⟩,⟨(R Z1370 u123 123),(R u44 Z2236 44),Z3491,Z4166⟩⟩⟩,⟨⟨⟨Z161,Z1390,Z2332,Z3579⟩,⟨(R Z577 u108 108),(R Z1532 u126 126),(R Z2642 u123 123),Z3929⟩,⟨(R (R Z945 u67 67) u81 81),(R Z1768 u33 33),Z2838,Z4043⟩,⟨Z1174,Z2025,(R Z3262 u123 123),Z4112⟩⟩,⟨⟨(R u71 Z302 71),Z1412,(R Z2380 u126 126),Z3743⟩,⟨(R u70 Z674 70),Z1565,(R Z2697 u114 114),Z3986⟩,⟨Z993,Z1828,(R (R Z2881 u52 52) u64 64),Z4060⟩,⟨Z1212,(R u44 Z2128 44),Z3317,(R Z4130 u126 126)⟩⟩,⟨⟨Z424,Z1466,(R Z2432 u79 79),Z3810⟩,⟨Z784,Z1617,Z2755,Z4008⟩,⟨(R u6 Z1071 6),(R u97 Z1895 97),(R u121 Z2943 121),Z4077⟩,⟨(R Z1317 u122 122),(R u44 Z2224 44),Z3380,Z4154⟩⟩,⟨⟨Z490,Z1494,(R Z2486 u108 108),Z3864⟩,⟨(R (R (R Z894 u66 66) u81 81) u114 114),(R u97 (R u65 Z1682 65) 97),Z2807,Z4026⟩,⟨(R u7 Z1120 7),Z1958,(R u61 (R u57 Z3118 57) 61),Z4094⟩,⟨(R Z1374 u123 123),(R u44 Z2240 44),Z3508,(R Z1374 u123 123)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z1394,Z2345,Z3613⟩,⟨Z616,Z1536,Z2679,Z3951⟩,⟨Z956,Z1777,Z2843,Z4047⟩,⟨Z1186,Z2042,Z3297,Z4117⟩⟩,⟨⟨Z315,Z1416,Z2399,Z3762⟩,⟨(R u7 Z691 7),Z1573,Z2730,Z3991⟩,⟨Z1001,(R Z1846 u108 108),Z2891,Z4064⟩,⟨(R u121 Z1255 121),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3321,Z4135⟩⟩,⟨⟨Z440,(R Z1476 u125 125),(R u44 Z2446 44),Z3826⟩,⟨(R Z790 u79 79),Z1626,(R u50 Z2766 50),Z4013⟩,⟨(R u70 Z1086 70),(R u6 Z1925 6),Z3096,Z4081⟩,⟨(R Z1321 u122 122),(R u44 Z2228 44),Z3386,Z4158⟩⟩,⟨⟨(R (R (R Z522 u67 67) u73 73) u79 79),Z1500,(R u121 (R u97 Z2531 97) 121),Z3874⟩,⟨Z902,(R u50 Z1705 50),Z2812,(R Z4030 u126 126)⟩,⟨(R u71 Z1142 71),(R u71 Z1988 71),(R u61 Z3167 61),Z4099⟩,⟨Z1378,Z2276,Z3515,Z1378⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1383,(R (R Z2323 u105 105) u125 125),Z3566⟩,⟨Z556,Z1512,Z2594,Z3880⟩,⟨Z913,(R u97 Z1721 97),Z2830,Z4035⟩,⟨(R u71 Z1152 71),(R u71 Z2000 71),Z3246,Z4104⟩⟩,⟨⟨(R u70 Z273 70),Z1405,Z2357,Z3619⟩,⟨(R u6 Z650 6),Z1541,Z2690,Z3969⟩,⟨Z978,(R u97 Z1786 97),Z2849,Z4052⟩,⟨Z1196,Z2051,Z3308,Z4122⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1421,Z2414,Z3780⟩,⟨Z749,Z1587,(R Z2747 u125 125),Z3997⟩,⟨Z1039,(R Z1851 u108 108),Z2903,Z4069⟩,⟨(R (R Z1291 u25 25) u58 58),Z2214,Z3339,Z4141⟩⟩,⟨⟨Z466,Z1481,Z2469,Z3854⟩,⟨(R u50 Z854 50),Z1637,Z2782,Z4018⟩,⟨(R u70 Z1099 70),(R u70 Z1944 70),(R (R Z3103 u108 108) u123 123),Z4087⟩,⟨Z1349,(R u44 Z2233 44),Z3472,(R Z4163 u126 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1387,(R (R Z2328 u105 105) u125 125),Z3574⟩,⟨Z570,(R Z1529 u126 126),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3886⟩,⟨Z931,Z1746,Z2835,Z4039⟩,⟨Z1158,Z2005,(R (R Z3259 u123 123) u125 125),Z4109⟩⟩,⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z1409,Z2366,Z3645⟩,⟨(R u70 Z667 70),Z1561,(R Z2694 u114 114),Z3980⟩,⟨Z987,Z1800,Z2859,Z4057⟩,⟨Z1204,Z2061,(R Z3312 u126 126),Z4127⟩⟩,⟨⟨(R u1 Z370 1),Z1428,Z2422,Z3787⟩,⟨Z777,(R Z1610 u64 64),(R Z2752 u125 125),Z4004⟩,⟨(R (R Z1055 u69 69) u81 81),(R u97 Z1889 97),Z2909,Z4074⟩,⟨Z1298,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3373,(R Z4145 u126 126)⟩⟩,⟨⟨Z474,Z1488,(R Z2483 u108 108),Z3861⟩,⟨(R u50 Z863 50),(R u97 (R u65 Z1673 65) 97),(R (R Z2804 u114 114) u126 126),Z4022⟩,⟨Z1105,(R u70 Z1950 70),(R u61 (R u57 Z3112 57) 61),Z4091⟩,⟨(R Z1371 u123 123),(R u44 Z2237 44),Z3498,(R Z4167 u126 126)⟩⟩⟩,⟨⟨⟨Z163,Z1391,Z2335,Z3598⟩,⟨(R Z578 u108 108),(R Z1533 u126 126),(R Z2644 u123 123),(R Z3935 u126 126)⟩,⟨(R (R Z947 u67 67) u81 81),(R u97 Z1773 97),Z2839,Z4044⟩,⟨Z1178,Z2028,(R (R Z3263 u123 123) u125 125),Z4113⟩⟩,⟨⟨(R u71 Z303 71),Z1413,(R Z2381 u126 126),Z3746⟩,⟨(R u70 Z676 70),Z1567,(R Z2699 u114 114),Z3987⟩,⟨Z998,Z1832,(R (R Z2884 u52 52) u64 64),(R Z4061 u126 126)⟩,⟨Z1214,Z2161,Z3318,Z4131⟩⟩,⟨⟨Z431,Z1468,(R Z2433 u79 79),Z3817⟩,⟨(R Z786 u79 79),Z1619,(R u50 Z2758 50),Z4010⟩,⟨(R u6 Z1073 6),(R u6 Z1918 6),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z4078⟩,⟨(R Z1318 u122 122),(R u44 Z2225 44),Z3382,Z4155⟩⟩,⟨⟨Z493,Z1496,(R Z2487 u108 108),Z3866⟩,⟨(R (R (R Z895 u66 66) u81 81) u114 114),(R u97 (R u65 Z1685 65) 97),Z2808,Z4027⟩,⟨(R u7 Z1129 7),(R u7 Z1965 7),(R u61 (R u57 Z3122 57) 61),Z4096⟩,⟨Z1375,(R u44 Z2241 44),Z3509,Z1375⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1395,Z2346,Z3614⟩,⟨(R (R (R Z627 u69 69) u73 73) u79 79),Z1537,Z2680,Z3955⟩,⟨(R Z973 u52 52),Z1778,Z2844,Z4048⟩,⟨Z1190,Z2043,Z3298,Z4118⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1417,Z2409,Z3763⟩,⟨(R u7 Z694 7),Z1575,Z2733,Z3992⟩,⟨Z1002,(R Z1847 u108 108),Z2896,Z4065⟩,⟨(R (R Z1263 u73 73) u81 81),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3328,Z4136⟩⟩,⟨⟨Z443,(R Z1477 u125 125),Z2450,Z3827⟩,⟨(R u1 Z795 1),Z1633,Z2768,Z4014⟩,⟨(R u70 Z1089 70),(R u70 Z1935 70),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4082⟩,⟨Z1322,(R u44 Z2229 44),Z3388,Z4159⟩⟩,⟨⟨(R (R (R Z526 u67 67) u73 73) u79 79),Z1505,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3875⟩,⟨Z903,(R u50 Z1707 50),Z2813,Z4031⟩,⟨(R u71 Z1144 71),(R u71 Z1993 71),(R u61 Z3168 61),(R Z4100 u126 126)⟩,⟨Z1379,Z2304,Z3545,Z1379⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
