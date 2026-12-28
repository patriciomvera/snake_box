import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2466517 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3260675) (lf 286725) (lf 286725)) (node (lf 127005338443943) (lf 109961363914776) (lf 127005338443943) (lf 127005338443943)) (lf 106115691405471) (lf 68725718556749)) (node (node (lf 663569) (lf 3473717) (lf 663569) (lf 663569)) (node (lf 8707709976289488486564) (lf 131954281152576) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 117111747322053) (lf 1612349146650951718)) (node (node (lf 88520954912905) (lf 3375461) (lf 88520954912905) (lf 88520954912905)) (lf 11363464596172608782372) (lf 7315628109) (lf 69826572574767)) (node (node (lf 14966579351) (lf 16107044869) (lf 14966579351) (lf 14966579351)) (lf 11584834534455803985946) (lf 14497259716) (lf 1144050660230742198))) (node (node (node (lf 1089541) (lf 3293453) (lf 1089541) (lf 1089541)) (node (lf 128104984289447) (lf 123156577386536) (lf 128104984289447) (lf 128104984289447)) (lf 35738356260913) (lf 122610245099727)) (node (node (lf 84672462880915) (lf 3309885) (lf 84672462880915) (lf 84672462880915)) (node (lf 12819226795) (lf 131955623329876) (lf 12819226795) (lf 12819226795)) (lf 8486430125394151096454) (lf 1080992019110232232)) (node (node (lf 10404224882845128286226) (lf 3309935) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11437260579666835947558) (lf 7449862223) (lf 131407411994831)) (node (node (lf 123708011454623) (lf 12483354682) (lf 123708011454623) (lf 123708011454623)) (lf 68723570860085) (lf 123709622509721) (lf 1711436585126035516))) (node (node (node (lf 1368199) (lf 3424537) (lf 1368199) (lf 1368199)) (node (lf 10994736881380318609451) (lf 138550545711156) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 141300197728417) (lf 1585320401323032608)) (node (node (lf 99516339658901) (lf 3408201) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751783085) (lf 16644784218) (lf 106114751783085) (lf 106114751783085)) (lf 128107668971721) (lf 7584194667)) (node (node (lf 4093878299) (lf 3375485) (lf 4093878299) (lf 4093878299)) (lf 35737953542169) (lf 62128917192781) (lf 132507192107217)) (node (node (lf 11476967587) (lf 2031623) (lf 11476967587) (lf 11476967587)) (lf 103916399665309) (lf 9150593986187708924056) (lf 141304358887647))) (node (node (node (lf 1679517) (lf 3408169) (lf 1679517) (lf 1679517)) (node (lf 7315234859) (lf 116560715481146) (lf 7315234859) (lf 7315234859)) (lf 13356277955) (lf 7181492323)) (node (node (lf 118209782161559) (lf 3391829) (lf 118209782161559) (lf 118209782161559)) (node (lf 3557187603) (lf 138554169589866) (lf 3557187603) (lf 3557187603)) (lf 120410282221763) (lf 139104127639757)) (node (node (lf 4228128799) (lf 12214255621) (lf 4228128799) (lf 4228128799)) (lf 136901614280873) (lf 6107603027) (lf 9445818464106941382832)) (node (node (lf 774711505958748292) (lf 1753105) (lf 774711505958748292) (lf 774711505958748292)) (lf 35738356244535) (lf 14698496154) (lf 141304224686273)))) (node (node (node (node (lf 548899) (lf 3449251) (lf 548899) (lf 548899)) (node (lf 8486322021408760414342) (lf 123155503644696) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 140200686117039) (lf 69825498701915)) (node (node (lf 1712273) (lf 3408183) (lf 1712273) (lf 1712273)) (node (lf 7449485359) (lf 14362935368) (lf 7449485359) (lf 7449485359)) (lf 954875284611965060) (lf 136905372803303)) (node (node (lf 119309428007061) (lf 3506533) (lf 119309428007061) (lf 119309428007061)) (lf 11363464596172608667668) (lf 14027432133) (lf 69826438324303)) (node (node (lf 53328528793629) (lf 16912523388) (lf 53328528793629) (lf 53328528793629)) (lf 103916399583387) (lf 14295793812) (lf 16712016089))) (node (node (node (lf 565253) (lf 3244303) (lf 565253) (lf 565253)) (node (lf 101716705222793) (lf 16644374568) (lf 101716705222793) (lf 101716705222793)) (lf 11806208975238779568176) (lf 140202699612319)) (node (node (lf 46732801122323) (lf 3408193) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040583343) (lf 14631485530) (lf 16040583343) (lf 16040583343)) (lf 1646665) (lf 59930565173291)) (node (node (lf 102814874558611) (lf 3457393) (lf 102814874558611) (lf 102814874558611)) (lf 12819308727) (lf 13893198023) (lf 9372026984762366017742)) (node (node (lf 123708011454617) (lf 14227767303) (lf 123708011454617) (lf 123708011454617)) (lf 68723839311925) (lf 123709622493385) (lf 17181941948))) (node (node (node (lf 79791760533807327459983364) (lf 3244315) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129204227498147) (lf 109963377180726) (lf 129204227498147) (lf 129204227498147)) (lf 9445602264933595545776) (lf 141302345490593)) (node (node (lf 6641530511650192507012) (lf 3195211) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132504104607919) (lf 128657893703776) (lf 132504104607919) (lf 132504104607919)) (lf 8560226109437932765320) (lf 68726792478797)) (node (node (lf 4093878293) (lf 3473789) (lf 4093878293) (lf 4093878293)) (lf 106115288719541) (lf 101553901350691461298487312) (lf 141303419347177)) (node (node (lf 29139809902627) (lf 17046683655) (lf 29139809902627) (lf 29139809902627)) (lf 106115557138605) (lf 51133398278171) (lf 140203773386943))) (node (node (node (lf 9961593105864873607174) (lf 3162411) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094009381) (lf 128655343566906) (lf 4094009381) (lf 4094009381)) (lf 1613893) (lf 7315677221)) (node (node (lf 7896026202252887867526) (lf 3539285) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3959840803) (lf 139654083887216) (lf 3959840803) (lf 3959840803)) (lf 129206509461699) (lf 1135039063399416012)) (node (node (lf 6375596059) (lf 12885991488) (lf 6375596059) (lf 6375596059)) (lf 136902151184537) (lf 6107586579) (lf 679987)) (node (node (lf 1368103) (lf 15033573472) (lf 1368103) (lf 1368103)) (lf 69823350956087) (lf 68725987057755) (lf 141303956119745)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 10920724719606218145828) (lf 139648178307096) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 140200551866551) (lf 69825364451359)) (node (node (lf 1812127763) (lf 3522871) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 16644636744) (lf 4228243495) (lf 4228243495)) (lf 12027628456416746422278) (lf 136904835915945)) (node (node (lf 7969822190145161576596) (lf 3424615) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103366442524820) (lf 1695823) (lf 110620845065368920025317422)) (node (node (lf 53328528777241) (lf 1187975) (lf 53328528777241) (lf 53328528777241)) (lf 855787295844155546) (lf 14430036119) (lf 141303956054201))) (node (node (node (lf 1613957) (lf 3473683) (lf 1613957) (lf 1613957)) (node (lf 8560118005452542083208) (lf 102266661453876) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 11806208974138999439392) (lf 1843297)) (node (node (lf 46732801187861) (lf 3547567) (lf 46732801187861) (lf 46732801187861)) (node (lf 62125695672361) (lf 16107880560) (lf 62125695672361) (lf 62125695672361)) (lf 1477224663142154308) (lf 130307900137643)) (node (node (lf 120407194820755) (lf 3424627) (lf 120407194820755) (lf 120407194820755)) (lf 1515577) (lf 16040714439) (lf 1974385)) (node (node (lf 1335331) (lf 15033171975) (lf 1335331) (lf 1335331)) (lf 68723570810909) (lf 119311307448473) (lf 69826438225983))) (node (node (node (lf 7379382255801213173892) (lf 3277089) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129205167055019) (lf 123157516910646) (lf 129205167055019) (lf 129205167055019)) (lf 9445602263833815416992) (lf 1153045214564909216)) (node (node (lf 30238247673875) (lf 3178833) (lf 30238247673875) (lf 30238247673875)) (node (lf 132504104607913) (lf 139653010145376) (lf 132504104607913) (lf 132504104607913)) (lf 1663051) (lf 7584194605)) (node (node (lf 10805813403) (lf 1105925) (lf 10805813403) (lf 10805813403)) (lf 106115288719513) (lf 132506252353743) (lf 141303419314385)) (node (node (lf 3020234789) (lf 11274616849) (lf 3020234789) (lf 3020234789)) (lf 139101174472861) (lf 12765570287955625000986) (lf 141304359002337))) (node (node (node (lf 1695879) (lf 3309867) (lf 1695879) (lf 1695879)) (node (lf 12684992683) (lf 139650460008506) (lf 12684992683) (lf 12684992683)) (lf 5704818755) (lf 195720318304292)) (node (node (lf 13745439023113) (lf 3277149) (lf 13745439023113) (lf 13745439023113)) (lf 31339638579237) (lf 1053955576194228418) (lf 1135039063399170220)) (node (node (lf 10805829787) (lf 1753221) (lf 10805829787) (lf 10805829787)) (lf 9150449853405433594008) (lf 51132995624981) (lf 2040023)) (node (node (lf 56628540137507) (lf 2031761) (lf 56628540137507) (lf 56628540137507)) (lf 69823216705583) (lf 51133398294557) (lf 9482770506747171569856)))) (node (node (node (node (lf 1335443) (lf 3178765) (lf 1335443) (lf 1335443)) (node (lf 10920724719606218129416) (lf 105564391079976) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 9371810785588751483038) (lf 140202833862875)) (node (node (lf 82814444134824463330082835) (lf 3440955) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879702695) (lf 119860995244116) (lf 11879702695) (lf 11879702695)) (lf 127007083520195) (lf 132506789159081)) (node (node (lf 1269787) (lf 3391851) (lf 1269787) (lf 1269787)) (lf 1499191) (lf 6375989323) (lf 132507192090799)) (node (node (lf 87046200935750735069642768) (lf 12080701492) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738222026805) (lf 136903762043093) (lf 68726792364093))) (node (node (node (lf 319495) (lf 3211543) (lf 319495) (lf 319495)) (node (lf 32438613270563) (lf 126455917625396) (lf 32438613270563) (lf 32438613270563)) (lf 106115691323553) (lf 1585320401457348688)) (node (node (lf 117108257235091) (lf 3162439) (lf 117108257235091) (lf 117108257235091)) (node (lf 91882494582086001678942224) (lf 123159932829786) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 128106595147973) (lf 1071986469458493610)) (node (node (lf 981871590655615122) (lf 3252619) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953558569) (lf 62127843434569) (lf 13577312605488510795824)) (node (node (lf 3422904355) (lf 15704342535) (lf 3422904355) (lf 3422904355)) (lf 106115557187757) (lf 136904298930329) (lf 69826371108926))) (node (node (node (lf 630829) (lf 3457315) (lf 630829) (lf 630829)) (node (lf 1417261) (lf 16644489270) (lf 1417261) (lf 1417261)) (lf 6644342851) (lf 843875)) (node (node (lf 87421443301523) (lf 3162451) (lf 87421443301523) (lf 87421443301523)) (node (lf 8855301943827363070096) (lf 138553901154406) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 12175328513094859710530) (lf 8389500973)) (node (node (lf 12684894365) (lf 10201636888) (lf 12684894365) (lf 12684894365)) (lf 106115288703145) (lf 132506252353737) (lf 9445818464107210014928)) (node (node (lf 95119098552483) (lf 12482723857) (lf 95119098552483) (lf 95119098552483)) (lf 9298023808194401632412) (lf 122610245001371) (lf 141304224751857))) (node (node (node (lf 927837191354318982) (lf 3227955) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906250925) (lf 119859653066816) (lf 15906250925) (lf 15906250925)) (lf 97926090784102505085681668) (lf 1892455)) (node (node (lf 88520954929301) (lf 3408225) (lf 88520954929301) (lf 88520954929301)) (lf 29140480991253) (lf 5436448837) (lf 69826572574823)) (node (node (lf 10671579287) (lf 15435874309) (lf 10671579287) (lf 10671579287)) (lf 34638710399003) (lf 1531274456545771540) (lf 2089143)) (node (node (lf 96218610196643) (lf 98966247473176) (lf 96218610196643) (lf 96218610196643)) (lf 96111964126363120197550110) (lf 68725987057749) (lf 3187075))))) (node (node (node (node (node (lf 155655) (lf 3326211) (lf 155655) (lf 155655)) (node (lf 100617059360931) (lf 116558433779736) (lf 100617059360931) (lf 100617059360931)) (lf 140200686117051) (lf 68725718556701)) (node (node (lf 1187977) (lf 3506485) (lf 1187977) (lf 1187977)) (node (lf 1433647) (lf 16644571200) (lf 1433647) (lf 1433647)) (lf 918844288368394372) (lf 16040927463)) (node (node (lf 101715631349909) (lf 3391845) (lf 101715631349909) (lf 101715631349909)) (lf 11363464596172608782356) (lf 14027432139) (lf 69826438324327)) (node (node (lf 14966841503) (lf 16107217008) (lf 14966841503) (lf 14966841503)) (lf 11584825526706189451290) (lf 118761551593620) (lf 17249018089))) (node (node (node (lf 73733) (lf 3326221) (lf 73733) (lf 73733)) (node (lf 128105521160359) (lf 126455112319016) (lf 128105521160359) (lf 128105521160359)) (lf 35738356228129) (lf 140202699612375)) (node (node (lf 1220629) (lf 3277119) (lf 1220629) (lf 1220629)) (node (lf 16040452267) (lf 16644735060) (lf 16040452267) (lf 16040452267)) (lf 8486466154191170060422) (lf 1117020816129196200)) (node (node (lf 10404368998033204142098) (lf 3375473) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11437260579666835947542) (lf 14027448523) (lf 131407411994799)) (node (node (lf 106113677893785) (lf 12885426183) (lf 106113677893785) (lf 106113677893785)) (lf 68723570860077) (lf 136903762043081) (lf 141304224653501))) (node (node (node (lf 1630343) (lf 3490073) (lf 1630343) (lf 1630343)) (node (lf 102816082665643) (lf 139650057355316) (lf 102816082665643) (lf 102816082665643)) (lf 106115288670369) (lf 123710025179345)) (node (node (lf 117108525703317) (lf 3457353) (lf 117108525703317) (lf 117108525703317)) (node (lf 132503030849709) (lf 138553095848026) (lf 132503030849709) (lf 132503030849709)) (lf 119311039013001) (lf 68727060930667)) (node (node (lf 6241361947) (lf 3391869) (lf 6241361947) (lf 6241361947)) (lf 31339638497305) (lf 62128917192777) (lf 141303419363561)) (node (node (lf 11476983971) (lf 2031751) (lf 11476983971) (lf 11476983971)) (lf 139100906021045) (lf 1794139) (lf 141304358756543))) (node (node (node (lf 1679533) (lf 3424553) (lf 1679533) (lf 1679533)) (node (lf 3288703013) (lf 14362820666) (lf 3288703013) (lf 3288703013)) (lf 13624713411) (lf 6913024067)) (node (node (lf 118209782145171) (lf 3424597) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959873587) (lf 139653681234026) (lf 3959873587) (lf 3959873587)) (lf 129206375243971) (lf 139104127639725)) (node (node (lf 6375612447) (lf 12214902838) (lf 6375612447) (lf 6375612447)) (lf 136901614280857) (lf 5704933443) (lf 9445818463007429755056)) (node (node (lf 810740302977712260) (lf 1753233) (lf 810740302977712260) (lf 810740302977712260)) (lf 35738356244527) (lf 122060489179290) (lf 141304224555201)))) (node (node (node (node (lf 9518817198302440767492) (lf 3482023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8486322024707362447494) (lf 128653061865496) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 140200686117023) (lf 69825498701903)) (node (node (lf 1204243) (lf 3424567) (lf 1204243) (lf 1204243)) (node (lf 3154468903) (lf 123158724870216) (lf 3154468903) (lf 3154468903)) (lf 1630279) (lf 132506789404873)) (node (node (lf 101715631349897) (lf 3539301) (lf 101715631349897) (lf 101715631349897)) (lf 103916265447573) (lf 15906513101) (lf 69826438324271)) (node (node (lf 53328528793625) (lf 17046683653) (lf 53328528793625) (lf 53328528793625)) (lf 105015911211163) (lf 14967054551) (lf 16712016057))) (node (node (node (lf 1122437) (lf 3260687) (lf 1122437) (lf 1122437)) (node (lf 6789194545579406164104) (lf 138549740404776) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 11806208975238779568160) (lf 9371954918371161129118)) (node (node (lf 29139004497941) (lf 3440961) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781505959783715651750) (lf 15034138720) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 44535120453701) (lf 61030076801067)) (node (node (lf 120407060603027) (lf 3482023) (lf 120407060603027) (lf 120407060603027)) (lf 105015642742935) (lf 14966972619) (lf 9372026984762366017710)) (node (node (lf 7084274890716363292816) (lf 1753095) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723839311917) (lf 136904298930389) (lf 140754468831420))) (node (node (node (lf 79791760605864921497911300) (lf 3277083) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 129205167038635) (lf 116560447045686) (lf 129205167038635) (lf 129205167038635)) (lf 9445602264933595545760) (lf 123709622460577)) (node (node (lf 7822122132367603810436) (lf 3244363) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751766697) (lf 131956428636256) (lf 106114751766697) (lf 106114751766697)) (lf 8560262138234951729288) (lf 68726792478765)) (node (node (lf 6241361941) (lf 3506557) (lf 6241361941) (lf 6241361941)) (lf 101717107974313) (lf 114912858317001) (lf 132507057856721)) (node (node (lf 2751766563) (lf 17046757502) (lf 2751766563) (lf 2751766563)) (lf 106115557138589) (lf 52232909905995) (lf 1153061708313116862))) (node (node (node (lf 1302673) (lf 3195179) (lf 1302673) (lf 1302673)) (node (lf 7315234853) (lf 131953878499386) (lf 7315234853) (lf 7315234853)) (lf 4899512387) (lf 6644342821)) (node (node (lf 7896026205551422750854) (lf 3359067) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959840787) (lf 16913465468) (lf 3959840787) (lf 3959840787)) (lf 129207314800843) (lf 1135039063399415980)) (node (node (lf 4228112407) (lf 13422862408) (lf 4228112407) (lf 4228112407)) (lf 136901614182553) (lf 12470404363979179180050) (lf 203416228479026)) (node (node (lf 56627600613411) (lf 15435874321) (lf 56627600613411) (lf 56627600613411)) (lf 69823350956079) (lf 53332555816989) (lf 141303419248833)))) (node (node (node (node (lf 1204359) (lf 3178761) (lf 1204359) (lf 1204359)) (node (lf 10920688686960707141640) (lf 98967321215016) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 140200551866543) (lf 12913153249393756454942)) (node (node (lf 5570224147) (lf 3277113) (lf 5570224147) (lf 5570224147)) (node (lf 7449468967) (lf 138551887888456) (lf 7449468967) (lf 7449468967)) (lf 12027736546106338197510) (lf 128108608430249)) (node (node (lf 7969822186296669536392) (lf 3457383) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101167217803412) (lf 5436465223) (lf 132507192090855)) (node (node (lf 53330676293661) (lf 10201653272) (lf 53330676293661) (lf 53330676293661)) (lf 103366643761306) (lf 999917878962077846) (lf 136904835801273))) (node (node (node (lf 1105927) (lf 3195157) (lf 1105927) (lf 1105927)) (node (lf 8560118009301034123400) (lf 105565196386356) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197744829) (lf 53332690051153)) (node (node (lf 83418980732527781374738436) (lf 3359043) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62126769446957) (lf 2031830) (lf 62126769446957) (lf 62126769446957)) (lf 1477220814650114056) (lf 131407411765419)) (node (node (lf 120409073901723) (lf 3473779) (lf 120409073901723) (lf 120409073901723)) (lf 35737953558581) (lf 16040845519) (lf 62129856946257)) (node (node (lf 2617548835) (lf 15033491552) (lf 2617548835) (lf 2617548835)) (lf 95507501207548606221221916) (lf 136903762026649) (lf 8523726942))) (node (node (node (lf 7379454313395251101828) (lf 3359011) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 129205167022243) (lf 126456051843126) (lf 129205167022243) (lf 129205167022243)) (lf 1597507) (lf 1153045214564843680)) (node (node (lf 30238650343447) (lf 3211601) (lf 30238650343447) (lf 30238650343447)) (node (lf 7084346957107568115856) (lf 128658296356966) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 58829040083011) (lf 68727060930637)) (node (node (lf 10537361557) (lf 1089543) (lf 10537361557) (lf 10537361557)) (lf 136902151184567) (lf 123709085556937) (lf 141303419314353)) (node (node (lf 3557105701) (lf 12080783412) (lf 3557105701) (lf 3557105701)) (lf 139100905971885) (lf 12765570287955624935450) (lf 141304359002305))) (node (node (node (lf 1433759) (lf 3178801) (lf 1433759) (lf 1433759)) (node (lf 15906218155) (lf 109964048269376) (lf 15906218155) (lf 15906218155)) (lf 5167980613) (lf 195719646969892)) (node (node (lf 10330428900450345598996) (lf 3318163) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 31339638579221) (lf 1053962173398221003) (lf 1957999)) (node (node (lf 10805829783) (lf 14630469637) (lf 10805829783) (lf 10805829783)) (lf 9150449853405433495704) (lf 46734814781461) (lf 2039991)) (node (node (lf 56628540203047) (lf 16912449553) (lf 56628540203047) (lf 56628540203047)) (lf 69823216705567) (lf 68725718605901) (lf 9482770506746634698944)))) (node (node (node (node (lf 1597587) (lf 3195149) (lf 1597587) (lf 1597587)) (node (lf 97318121824421) (lf 109962437656616) (lf 97318121824421) (lf 97318121824421)) (lf 9371810785588483047582) (lf 123710025195679)) (node (node (lf 10134659219) (lf 3522875) (lf 10134659219) (lf 10134659219)) (node (lf 12819243183) (lf 123159530176596) (lf 12819243183) (lf 12819243183)) (lf 118211393167559) (lf 136904835670185)) (node (node (lf 50031738724379) (lf 3441003) (lf 50031738724379) (lf 50031738724379)) (lf 34638441930791) (lf 7449731147) (lf 132507192058063)) (node (node (lf 123705863954589) (lf 12214255623) (lf 123705863954589) (lf 123705863954589)) (lf 68723839311931) (lf 119311441764505) (lf 208915598770268))) (node (node (node (lf 581639) (lf 3227927) (lf 581639) (lf 581639)) (node (lf 58827831894059) (lf 128654940913716) (lf 58827831894059) (lf 58827831894059)) (lf 141300197728441) (lf 1585320401457348640)) (node (node (lf 99516339626131) (lf 3211591) (lf 99516339626131) (lf 99516339626131)) (node (lf 91882494649641645491191824) (lf 126458467762266) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 128107132035269) (lf 129758144315562)) (node (node (lf 1286173) (lf 3449251) (lf 1286173) (lf 1286173)) (lf 35737953558553) (lf 62128917192783) (lf 1657386792661942320)) (node (node (lf 6644129827) (lf 15704580202) (lf 6644129827) (lf 6644129827)) (lf 106115557187741) (lf 136903761928345) (lf 69826371108926))) (node (node (node (lf 9887797121271134814212) (lf 3178789) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3288703019) (lf 138550679928886) (lf 3288703019) (lf 3288703019)) (lf 5033746499) (lf 876643)) (node (node (lf 118207768879251) (lf 3227987) (lf 118207768879251) (lf 118207768879251)) (node (lf 3691421747) (lf 139653412798566) (lf 3691421747) (lf 3691421747)) (lf 12175328519692063703115) (lf 139104396091627)) (node (node (lf 12684861589) (lf 11275378728) (lf 12684861589) (lf 12684861589)) (lf 106115288703129) (lf 8265082710607389065360) (lf 9445818464107210014896)) (node (node (lf 99517145063587) (lf 12483436602) (lf 99517145063587) (lf 99517145063587)) (lf 9298010295745849426076) (lf 14899962058) (lf 141304224751841))) (node (node (node (lf 139273) (lf 3375413) (lf 139273) (lf 139273)) (node (lf 12684992677) (lf 123158187999296) (lf 12684992677) (lf 12684992677)) (lf 112713432342723) (lf 1612349146651181126)) (node (node (lf 84122774184073) (lf 3440993) (lf 84122774184073) (lf 84122774184073)) (lf 33538930286629) (lf 6241787981) (lf 62129856897103)) (node (node (lf 12819095707) (lf 15436128358) (lf 12819095707) (lf 12819095707)) (lf 34638576115739) (lf 1531270608053633044) (lf 1892567)) (node (node (lf 100616656707747) (lf 100065759117336) (lf 100616656707747) (lf 100616656707747)) (lf 96114251527134608856825886) (lf 53332555767837) (lf 3195139))))) (node (node (node (node (node (lf 548871) (lf 3350935) (lf 548871) (lf 548871)) (node (lf 127005338427555) (lf 14362542104) (lf 127005338427555) (lf 127005338427555)) (lf 106115691372719) (lf 105180088500219139439820828)) (node (node (lf 1319057) (lf 3522869) (lf 1319057) (lf 1319057)) (node (lf 3288719399) (lf 138551351017536) (lf 3288719399) (lf 3288719399)) (lf 954873085387358340) (lf 15503777959)) (node (node (lf 119307817394325) (lf 3424613) (lf 119307817394325) (lf 119307817394325)) (lf 11363446580124630417428) (lf 13758980293) (lf 61030076833871)) (node (node (lf 8191210140627843104918) (lf 2031621) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11584834533905444192282) (lf 14497259668) (lf 17249018073))) (node (node (node (lf 172037) (lf 3162383) (lf 172037) (lf 172037)) (node (lf 128104984289445) (lf 128654135607336) (lf 128104984289445) (lf 128104984289445)) (lf 35738356162593) (lf 122610245099679)) (node (node (lf 29138736029715) (lf 3350935) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819226791) (lf 138552693194836) (lf 12819226791) (lf 12819226791)) (lf 8486466157489772093574) (lf 1117024664621220008)) (node (node (lf 102815008792731) (lf 3408241) (lf 102815008792731) (lf 102815008792731)) (lf 11437233557518980268054) (lf 14966989007) (lf 140203773485263)) (node (node (lf 123705863938201) (lf 12886007872) (lf 123705863938201) (lf 123705863938201)) (lf 68723570860061) (lf 119311441666201) (lf 17181941996))) (node (node (node (lf 40134926082057) (lf 3162395) (lf 40134926082057) (lf 40134926082057)) (node (lf 129204361732267) (lf 102266795671606) (lf 129204361732267) (lf 129204361732267)) (lf 141300197630113) (lf 141302345490649)) (node (node (lf 117110136316053) (lf 3490121) (lf 117110136316053) (lf 117110136316053)) (node (lf 106114751783081) (lf 139652607492186) (lf 106114751783081) (lf 106114751783081)) (lf 8560262142083443769540) (lf 8389501035)) (node (node (lf 2214830101) (lf 3416479) (lf 2214830101) (lf 2214830101)) (lf 35737953443865) (lf 101553310987325458780586000) (lf 132507192074449)) (node (node (lf 93469629776035) (lf 16912449543) (lf 93469629776035) (lf 93469629776035)) (lf 139100906021037) (lf 52233044189267) (lf 17114718399))) (node (node (node (lf 918828892453732484) (lf 3457321) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 4094042157) (lf 123157785346106) (lf 4094042157) (lf 4094042157)) (lf 13624729795) (lf 6913024035)) (node (node (lf 6715326495144419672198) (lf 3473749) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3691405347) (lf 16644964464) (lf 3691405347) (lf 3691405347)) (lf 129207314784459) (lf 139104396091597)) (node (node (lf 2080595991) (lf 12483338298) (lf 2080595991) (lf 2080595991)) (lf 106115288604825) (lf 5704933395) (lf 811091)) (node (node (lf 810742502000967812) (lf 14630469649) (lf 810742502000967812) (lf 810742502000967812)) (lf 69823350956091) (lf 53332555817045) (lf 141303956250849)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 16644243480) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 105015911309487) (lf 69825498701855)) (node (node (lf 1812111379) (lf 3473719) (lf 1812111379) (lf 1812111379)) (node (lf 4228243499) (lf 126457259802696) (lf 4228243499) (lf 4228243499)) (lf 56629748359235) (lf 132506789404841)) (node (node (lf 6789122479188201341064) (lf 3359079) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103915996881045) (lf 15906480325) (lf 69826438291535)) (node (node (lf 53330676293663) (lf 17046741118) (lf 53330676293663) (lf 53330676293663)) (lf 104466222637226) (lf 14564384919) (lf 16711884985))) (node (node (node (lf 1220741) (lf 3293455) (lf 1220741) (lf 1220741)) (node (lf 8560118009301034123428) (lf 139649252048936) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 11806208975238779502624) (lf 9371954918370892693662)) (node (node (lf 46731190542357) (lf 3473729) (lf 46731190542357) (lf 46731190542357)) (node (lf 1450033) (lf 15436791910) (lf 1450033) (lf 1450033)) (lf 40136939708425) (lf 13355938164705535475786)) (node (node (lf 120409073885339) (lf 3359091) (lf 120409073885339) (lf 120409073885339)) (lf 12282290327) (lf 16040714443) (lf 9372026984762097385646)) (node (node (lf 8264866511433774596240) (lf 1753223) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 68723839311901) (lf 123709622493337) (lf 16980476092))) (node (node (node (lf 110512261243017) (lf 3522845) (lf 110512261243017) (lf 110512261243017)) (node (lf 102816082649251) (lf 14362787894) (lf 102816082649251) (lf 102816082649251)) (lf 9445602264933595480224) (lf 1153045214564909264)) (node (node (lf 7822230220957683957892) (lf 3293515) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132503030833321) (lf 16644833376) (lf 132503030833321) (lf 132503030833321)) (lf 8560262142083443769480) (lf 8389533805)) (node (node (lf 6241624093) (lf 3539325) (lf 6241624093) (lf 6241624093)) (lf 101717107974297) (lf 123709085573321) (lf 132507057856689)) (node (node (lf 3557072931) (lf 10200743953) (lf 3557072931) (lf 3557072931)) (lf 139101174472885) (lf 52232909905947) (lf 141304359002361))) (node (node (node (lf 1302663) (lf 3244331) (lf 1302663) (lf 1302663)) (node (lf 11879686315) (lf 16644522042) (lf 11879686315) (lf 11879686315)) (lf 46734412128323) (lf 7315431461)) (node (node (lf 1253401) (lf 3391835) (lf 1253401) (lf 1253401)) (node (lf 92484965266054652776169490) (lf 17047683198) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 129207314768067) (lf 1080994218401956012)) (node (node (lf 6375596055) (lf 14227767301) (lf 6375596055) (lf 6375596055)) (lf 7084382990303170461848) (lf 1744981) (lf 2089209)) (node (node (lf 56628003282983) (lf 16107044881) (lf 56628003282983) (lf 56628003282983)) (lf 69823350956063) (lf 51133398294605) (lf 9482770506747171700960)))) (node (node (node (node (lf 1335431) (lf 3211529) (lf 1335431) (lf 1335431)) (node (lf 10920724715757726105608) (lf 100066832859176) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 9371810785588751548590) (lf 123710025195735)) (node (node (lf 3422773267) (lf 3359035) (lf 3422773267) (lf 3422773267)) (node (lf 7449600047) (lf 139651399532616) (lf 7449600047) (lf 7449600047)) (lf 113812943986883) (lf 136905372803273)) (node (node (lf 7969822190145161576584) (lf 3506535) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103366241058964) (lf 6376005711) (lf 140203907735787)) (node (node (lf 53330676293657) (lf 11274616839) (lf 53330676293657) (lf 53330676293657)) (lf 104466155389082) (lf 123709622509781) (lf 1153058409375531192))) (node (node (node (lf 73735) (lf 3227925) (lf 73735) (lf 73735)) (node (lf 8560118009301034107016) (lf 109963242962996) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691389105) (lf 53332690051105)) (node (node (lf 86321931657363) (lf 3195205) (lf 86321931657363) (lf 86321931657363)) (node (lf 62126769446953) (lf 16913186940) (lf 62126769446953) (lf 62126769446953)) (lf 1477224663142154248) (lf 130857723322570)) (node (node (lf 120409073868947) (lf 3506547) (lf 120409073868947) (lf 120409073868947)) (lf 31339772813353) (lf 8781650092566125297862) (lf 1657386792662171728)) (node (node (lf 2885984291) (lf 15435874311) (lf 2885984291) (lf 2885984291)) (lf 95509714830349899919622172) (lf 136904298930377) (lf 8523726910))) (node (node (node (lf 368669) (lf 3391779) (lf 368669) (lf 368669)) (node (lf 837765199746654370) (lf 128655075131446) (lf 837765199746654370) (lf 837765199746654370)) (lf 4765294659) (lf 9445746397715736690848)) (node (node (lf 10256524826167014998022) (lf 3244369) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8855301943827497320592) (lf 131956831289446) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 58829979639883) (lf 68727060930605)) (node (node (lf 12684861595) (lf 1089553) (lf 12684861595) (lf 12684861595)) (lf 101717107875993) (lf 132505178579145) (lf 132506789224625)) (node (node (lf 3557138469) (lf 12214255633) (lf 3557138469) (lf 3557138469)) (lf 139100905971869) (lf 12765561280206010400794) (lf 141304358904033))) (node (node (node (lf 1695903) (lf 3211569) (lf 1695903) (lf 1695903)) (node (lf 11879686309) (lf 116561118134336) (lf 11879686309) (lf 11879686309)) (lf 5704851525) (lf 1603340847549022244)) (node (node (lf 10330428896601853558792) (lf 3342687) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 33538661834789) (lf 1679437) (lf 62129856929895)) (node (node (lf 12819112095) (lf 15033171973) (lf 12819112095) (lf 12819112095)) (lf 1531963) (lf 51132995510293) (lf 2089191)) (node (node (lf 88858040197222780681601030) (lf 17046683665) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823216672815) (lf 68725718605853) (lf 9482770504547611443392)))) (node (node (node (node (lf 1597603) (lf 3244301) (lf 1597603) (lf 1597603)) (node (lf 101716168335525) (lf 14362673192) (lf 101716168335525) (lf 101716168335525)) (lf 9371806279240076607646) (lf 123710025162959)) (node (node (lf 10403094675) (lf 3178813) (lf 10403094675) (lf 10403094675)) (node (lf 16040468655) (lf 126458065109076) (lf 16040468655) (lf 16040468655)) (lf 127007486189767) (lf 1117024664621465800)) (node (node (lf 50031738740763) (lf 3457387) (lf 50031738740763) (lf 50031738740763)) (lf 34638441930775) (lf 6375989319) (lf 132507192058031)) (node (node (lf 106113677910169) (lf 12214919222) (lf 106113677910169) (lf 106113677910169)) (lf 33539064504365) (lf 123709622509769) (lf 208915598770236))) (node (node (node (lf 1122439) (lf 3277079) (lf 1122439) (lf 1122439)) (node (lf 10994520702001000833058) (lf 131953475846196) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115557105825) (lf 12986944728738600452128)) (node (node (lf 117108525670547) (lf 3227975) (lf 117108525670547) (lf 117108525670547)) (node (lf 91882494649641645356941328) (lf 128657491050586) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 128107668906181) (lf 130857655943338)) (node (node (lf 2214830107) (lf 3187075) (lf 2214830107) (lf 2214830107)) (lf 31339772715033) (lf 53331750395977) (lf 1657386792527724592)) (node (node (lf 87650737709102135901454371) (lf 16107044871) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139101174472891) (lf 8265118743802991411352) (lf 17249067247))) (node (node (node (lf 1417361) (lf 3227941) (lf 1417361) (lf 1417361)) (node (lf 3020251173) (lf 139650191573046) (lf 3020251173) (lf 3020251173)) (lf 5570617411) (lf 811075)) (node (node (lf 100615985504407) (lf 3277139) (lf 100615985504407) (lf 100615985504407)) (node (lf 3959857203) (lf 131957099724906) (lf 3959857203) (lf 3959857203)) (lf 120410416455883) (lf 132507057873101)) (node (node (lf 846764701413228692) (lf 12080021509) (lf 846764701413228692) (lf 846764701413228692)) (lf 136902151184565) (lf 8855378520966094717072) (lf 8892402629997261095088)) (node (node (lf 99517413499043) (lf 12885426193) (lf 99517413499043) (lf 99517413499043)) (lf 9298023808193998979228) (lf 14899962010) (lf 141304224751809))) (node (node (node (lf 270353) (lf 3391797) (lf 270353) (lf 270353)) (node (lf 15906218149) (lf 126456722931776) (lf 15906218149) (lf 15906218149)) (lf 117111478853827) (lf 1612349146651181094)) (node (node (lf 101715094462613) (lf 3490145) (lf 101715094462613) (lf 101715094462613)) (lf 33538930286613) (lf 7315529805) (lf 62129856897071)) (node (node (lf 14966579355) (lf 15704342533) (lf 14966579355) (lf 14966579355)) (lf 11584834534455804051498) (lf 1531274456545656852) (lf 1892535)) (node (node (lf 127004935774371) (lf 102264782405656) (lf 127004935774371) (lf 127004935774371)) (lf 106115691405495) (lf 68725987057741) (lf 3219847))))) (node (node (node (node (node (lf 286739) (lf 3416479) (lf 286739) (lf 286739)) (node (lf 8486285992611741450374) (lf 119856968712216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691372703) (lf 1826911)) (node (node (lf 1450129) (lf 3359031) (lf 1450129) (lf 1450129)) (node (lf 4228259887) (lf 139650862661696) (lf 4228259887) (lf 4228259887)) (lf 954875284410613892) (lf 1071984270166769830)) (node (node (lf 101715094446217) (lf 3457381) (lf 101715094446217) (lf 101715094446217)) (lf 11363464594523139899412) (lf 15906480331) (lf 61030076833839)) (node (node (lf 1318945) (lf 2031749) (lf 1318945) (lf 1318945)) (lf 105016045559963) (lf 118761551593620) (lf 17249018041))) (node (node (node (lf 303109) (lf 3211535) (lf 303109) (lf 303109)) (node (lf 128104447385737) (lf 131952670539816) (lf 128104447385737) (lf 128104447385737)) (lf 96716463925156082222497824) (lf 140202699612367)) (node (node (lf 29139004465171) (lf 3375425) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040452263) (lf 139652204838996) (lf 16040452263) (lf 16040452263)) (lf 8486466157489704943750) (lf 1925227)) (node (node (lf 120407194837147) (lf 3441009) (lf 120407194837147) (lf 120407194837147)) (lf 11437260579116744491030) (lf 16040730831) (lf 140203773485231)) (node (node (lf 123708011454621) (lf 13422878792) (lf 123708011454621) (lf 123708011454621)) (lf 35738221977645) (lf 136903762043033) (lf 140754468831420))) (node (node (node (lf 79790579942186610048679940) (lf 3195163) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 102815948431523) (lf 105565330604086) (lf 102815948431523) (lf 102815948431523)) (lf 7121298999747529801888) (lf 123710025113761)) (node (node (lf 117110136348821) (lf 3162443) (lf 117110136348821) (lf 117110136348821)) (node (lf 132503030849705) (lf 126458870415456) (lf 132503030849705) (lf 132503030849705)) (lf 7969930299079227113608) (lf 7315742765)) (node (node (lf 6241394717) (lf 3441021) (lf 6241394717) (lf 6241394717)) (lf 11511056563710617518104) (lf 101553901283135817486237712) (lf 132507192074417)) (node (node (lf 1351717) (lf 16912539772) (lf 1351717) (lf 1351717)) (lf 139100906021021) (lf 52233044189211) (lf 17114587327))) (node (node (node (lf 385055) (lf 3522857) (lf 385055) (lf 385055)) (node (lf 7315267629) (lf 126456320278586) (lf 7315267629) (lf 7315267629)) (lf 111063963566275) (lf 7181459523)) (node (node (lf 7895918115861830975622) (lf 3490133) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3691405331) (lf 138554572243056) (lf 3691405331) (lf 3691405331)) (lf 120410416439491) (lf 139104396091565)) (node (node (lf 4228112411) (lf 12885426181) (lf 4228112411) (lf 4228112411)) (lf 136902151184553) (lf 6107586627) (lf 811059)) (node (node (lf 810742502202318980) (lf 15033171985) (lf 810742502202318980) (lf 810742502202318980)) (lf 35738356211759) (lf 53332555817037) (lf 141303956250817)))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 138548666662936) (lf 1384489) (lf 1384489)) (lf 105015911309471) (lf 69825364451407)) (node (node (lf 5570207763) (lf 3506487) (lf 5570207763) (lf 5570207763)) (node (lf 7449468971) (lf 128656283091016) (lf 7449468971) (lf 7449468971)) (lf 56630151028807) (lf 136904835915977)) (node (node (lf 7969714099905612644488) (lf 3408231) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103366442524836) (lf 1062963875027697860) (lf 69826438291503)) (node (node (lf 35736342732825) (lf 1105937) (lf 35736342732825) (lf 35736342732825)) (lf 104466222637210) (lf 122609976533143) (lf 141303956185305))) (node (node (node (lf 1351813) (lf 3326223) (lf 1351813) (lf 1351813)) (node (lf 8560081976655523119240) (lf 100067638165556) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 11806208975238511067168) (lf 9371950412022486253726)) (node (node (lf 46732801155093) (lf 3522881) (lf 46732801155093) (lf 46732801155093)) (node (lf 62126769446959) (lf 15705227370) (lf 62126769446959) (lf 62126769446959)) (lf 44535120437257) (lf 13355938164705535475754)) (node (node (lf 102815008776339) (lf 3391859) (lf 102815008776339) (lf 102815008776339)) (lf 855785096552431766) (lf 14966972615) (lf 9372022478413690945710)) (node (node (lf 8265006124671624773776) (lf 14630469639) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 68723570810925) (lf 136903762026697) (lf 2089087))) (node (node (node (lf 6198790635083801870468) (lf 3178785) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129204361715875) (lf 119858981978166) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933327044768) (lf 1013431976446263456)) (node (node (lf 1237015) (lf 3342667) (lf 1237015) (lf 1237015)) (node (lf 132504104607917) (lf 138553498501216) (lf 132504104607917) (lf 132504104607917)) (lf 8560262142083443753096) (lf 7584194637)) (node (node (lf 85837127663781805736280084) (lf 3383707) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115288719529) (lf 132505178595529) (lf 141303419347153)) (node (node (lf 29140078370853) (lf 10201735192) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472877) (lf 12765570287955625001034) (lf 141304359002353))) (node (node (node (lf 1433735) (lf 3260715) (lf 1433735) (lf 1433735)) (node (lf 11611234469) (lf 138550948364346) (lf 11611234469) (lf 11611234469)) (lf 5167947843) (lf 195720318304324)) (node (node (lf 18143619768341) (lf 3440987) (lf 18143619768341) (lf 18143619768341)) (node (lf 1482805) (lf 139654889193596) (lf 1482805) (lf 1482805)) (lf 981897982156300482) (lf 1135037413930401964)) (node (node (lf 6375858207) (lf 1753093) (lf 6375858207) (lf 6375858207)) (lf 9150449853405433594024) (lf 51132995625029) (lf 2040039)) (node (node (lf 56628540153895) (lf 2031633) (lf 56628540153895) (lf 56628540153895)) (lf 69823216705591) (lf 68725718605909) (lf 9482770506747171700928)))) (node (node (node (node (lf 1597575) (lf 3227913) (lf 1597575) (lf 1597575)) (node (lf 10920724719606218145800) (lf 102265856147496) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 9371810785588751548574) (lf 123710025195727)) (node (node (lf 5570256915) (lf 3391803) (lf 5570256915) (lf 5570256915)) (node (lf 11879702699) (lf 14363033684) (lf 11879702699) (lf 11879702699)) (lf 118210990497987) (lf 136905372803241)) (node (node (lf 7969822190145161560200) (lf 3359083) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 846777897163456660) (lf 7449747535) (lf 132507192090831)) (node (node (lf 87045020344130017658339344) (lf 11275395112) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1548349) (lf 119311441764553) (lf 2072701))) (node (node (node (lf 188423) (lf 3277077) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 14362771508) (lf 1400875) (lf 1400875)) (lf 141300197744825) (lf 53332555735073)) (node (node (lf 99516071190675) (lf 3227973) (lf 99516071190675) (lf 99516071190675)) (node (lf 91880723694654925561987088) (lf 17047404670) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1477224663142137864) (lf 130857723322538)) (node (node (lf 837756402579759250) (lf 3539315) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339772813337) (lf 1712209) (lf 1657386792662171696)) (node (node (lf 2886000675) (lf 15436144742) (lf 2886000675) (lf 2886000675)) (lf 106115557187765) (lf 123709622395033) (lf 8523595838))) (node (node (node (lf 630813) (lf 3424547) (lf 630813) (lf 630813)) (node (lf 1053937981860438178) (lf 131953610063926) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5033730115) (lf 1153045214162190496)) (node (node (lf 10256632915856606773254) (lf 3342673) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8855301943827497287824) (lf 16644882534) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 12175256455500821782594) (lf 8389501005)) (node (node (lf 10805813397) (lf 1187973) (lf 10805813397) (lf 10805813397)) (lf 136901614297241) (lf 132506252353741) (lf 141303419117745)) (node (node (lf 88253503491431971867082756) (lf 12215001142) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 7084401006900703232156) (lf 12765570287405265141786) (lf 141304358904001))) (node (node (node (lf 1695919) (lf 3309873) (lf 1695919) (lf 1695919)) (node (lf 12685025453) (lf 14362869824) (lf 12685025453) (lf 12685025453)) (lf 5704884293) (lf 195720318058532)) (node (node (lf 10330428900450345582600) (lf 3375457) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 33538661834773) (lf 5167996997) (lf 69826572574827)) (node (node (lf 14966595743) (lf 15033475168) (lf 14966595743) (lf 14966595743)) (lf 34638710399019) (lf 1531274456545771588) (lf 2089175)) (node (node (lf 88859811120685952352403462) (lf 92369177608216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 69823216672799) (lf 53332555767885) (lf 3162371)))) (node (node (node (node (lf 873787397950718084) (lf 3260685) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128104447402149) (lf 119858042454056) (lf 128104447402149) (lf 128104447402149)) (lf 1581121) (lf 123710025162911)) (node (node (lf 10403111059) (lf 3277117) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 128657088397396) (lf 11745452199) (lf 11745452199)) (lf 7896134315035445444742) (lf 1117024664621465768)) (node (node (lf 50031738707987) (lf 3285391) (lf 50031738707987) (lf 50031738707987)) (lf 34638307680295) (lf 7449731143) (lf 140203907735727)) (node (node (lf 123705863954585) (lf 12482723847) (lf 123705863954585) (lf 123705863954585)) (lf 33539064504349) (lf 136904298930391) (lf 208915598639164))) (node (node (node (lf 1237127) (lf 3408153) (lf 1237127) (lf 1237127)) (node (lf 10994736874783114616866) (lf 16644472884) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197728433) (lf 1585320401457250336)) (node (node (lf 117110136283283) (lf 3342663) (lf 117110136283283) (lf 117110136283283)) (node (lf 97318524526761) (lf 131956025983066) (lf 97318524526761) (lf 97318524526761)) (lf 128106595131529) (lf 1941613)) (node (node (lf 1946378261) (lf 3219847) (lf 1946378261) (lf 1946378261)) (lf 35737953542185) (lf 62127843418185) (lf 132507192107241)) (node (node (lf 11208532131) (lf 16107233392) (lf 11208532131) (lf 11208532131)) (lf 103916399665325) (lf 9150593986187843141784) (lf 17249067231))) (node (node (node (lf 1417373) (lf 3227943) (lf 1417373) (lf 1417373)) (node (lf 4094009387) (lf 105565599039546) (lf 4094009387) (lf 4094009387)) (lf 97322144410151951708749891) (lf 811043)) (node (node (lf 118208171548823) (lf 3375445) (lf 118208171548823) (lf 118208171548823)) (node (lf 3557187619) (lf 16644915306) (lf 3557187619) (lf 3557187619)) (lf 129206509478091) (lf 132507057873069)) (node (node (lf 1302559) (lf 12080685108) (lf 1302559) (lf 1302559)) (lf 101716973658265) (lf 8855446076609906966672) (lf 9445818464107209818288)) (node (node (lf 99517413531813) (lf 14227767313) (lf 99517413531813) (lf 99517413531813)) (lf 1564735) (lf 122060489179290) (lf 141304224686305))) (node (node (node (lf 401425) (lf 3424565) (lf 401425) (lf 401425)) (node (lf 15906349229) (lf 128655746220096) (lf 15906349229) (lf 15906349229)) (lf 117111747289283) (lf 1612345298024710182)) (node (node (lf 119307817394327) (lf 3514795) (lf 119307817394327) (lf 119307817394327)) (lf 31339638464533) (lf 6241755205) (lf 69826572574799)) (node (node (lf 12819095703) (lf 15704563818) (lf 12819095703) (lf 12819095703)) (lf 11584834534455804051482) (lf 119311307415701) (lf 1761463)) (node (node (lf 100617059377319) (lf 105563317338136) (lf 100617059377319) (lf 100617059377319)) (lf 106115691405487) (lf 68725987057693) (lf 3227907))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x54c09b806b00c9 0x1ad2578c02d013a 0x20244a34af388c6 0x1a257bc79b15eb) (w 0x24fc4134af9904e 0x2bee00580690ff6 0x119a57ec1f103e6 0xea43ce44e789ce)) (q (w 0x1ed2580c6cd15ff 0xedc1c74b0387de 0x2c1e31385da960b 0x1b840324b0989d6) (w 0x253c4434b0b8dc6 0x1fdc49e8818961b 0x2c460058b0f80b6 0x13b435d4b138162))) (q (q (w 0x1fde3fb800a962b 0x206a58bc6f50cf9 0x209c58cc05b0ffa 0x9fc28380649637) (w 0x2c2a58ec6b70d7a 0x7545874b1f878e 0x23842bc4b0f8016 0x7bc1904b21900e)) (q (w 0x2c9640589069647 0x4d42ee4b278cde 0x2cae0c185dc9653 0x28c2bc4b2d871e) (w 0x244e4958912965f 0xc8433e8b31911a 0x2cd628387a49667 0x2cde283827300c9)))) (q (q (q (w 0x250448bc94f122d 0x1b1457f86ad1673 0x1b143564b3b8cb6 0x1b043574b3d8cb6) (w 0x94c35e4b3f8cb6 0x1fec32e800a9683 0x15843b547fd8ffa 0x2d1632c86709687)) (q (w 0x24325a3c4750ce5 0xe841804b49929e 0x247c4374b4b85ba 0x22f25a6c84b10df) (w 0x203446248bd9272 0x9c0128304918b 0x22564088894969f 0x24e442f4b5186fa))) (q (q (w 0x2d4e32c867290bf 0x1e7a5aac48f0cf5 0x2c944404b578bd2 0x23864a288e096b3) (w 0x239c5adc8ff1105 0x23925afc30516bb 0x15ec5b0c9071256 0x239a5b2c67316c7)) (q (w 0xf3c032480d901a 0xd9c1688232879f 0x2216407888496cf 0xb442284b69860a) (w 0x2db630487b696d7 0x21ea5b7c807121d 0x25144a14b71961a 0x211c49f883896e7))))) (q (q (q (q (w 0x2dde2fc857c96eb 0x178a5bcc47f0b01 0x24b25bdc62109d6 0x2df63b5887b129e) (w 0x1e7a432c80b10c9 0xf0c1c74b7f8736 0x2e0e168844e9703 0x209c423c93f108d)) (q (w 0x1ed25c2c0690246 0x21125c3c7b70a42 0x253c4534845927a 0x12042c04887910e) (w 0x210e47f8842914f 0x240a5c4c6e700c9 0x2e2e4608903928a 0xed243ec94510f9))) (q (q (w 0x145c3d943b5913a 0x227643e88a88a2f 0x1e25c6c48b0cf5 0x21f441f4b8f854a) (w 0x9401180f70612 0x240c4304b91804e 0x196437c867c9727 0x2e5e32c867e972b)) (q (w 0x1be45ccc6590cf5 0x2e7657a88e29737 0x2e225cfcaf510fd 0x9c5a94b898dca) (w 0xf341874ba18052 0x2e965cf879e9747 0x1eca431c93b10c5 0x203c4334ba78e1a)))) (q (q (q (w 0x2ea61e687a890cf 0x226231bc637096d 0x2eae43f837f1012 0x12da5d6c77112dd) (w 0x2e844bc4b8b9716 0x2ebe1d0837e92f3 0x20160348805105d 0x20be1ac82d1088d)) (q (w 0x2dda5d8c3b7061d 0x2daa5bbc029004a 0xd645c14b6b86b2 0x145e28a85169767) (w 0x25845dac77f12dd 0x2ee6366879c976f 0x228e415891f1145 0x26121fcc06907f2))) (q (q (w 0x1a244bc4bad975a 0x2eee5a4890092f3 0x19ca5dec3e90f6d 0x202e472880b120e) (w 0x230a483c3e90f69 0x7e411848c39256 0x2f061538232977f 0x19325e1c6f30f65)) (q (w 0x1d945a34bc58c3a 0x2f261e68310978f 0x4525e5c5b70ca9 0x2b025e6c3650352) (w 0x16645534bcf8c12 0x11407b4bd1956e 0xf443d44bd38686 0x1b9c372806517ab)))))) (q (q (q (q (q (w 0x167c32a4bd78f4a 0x21404489e313d2 0x168c2da8aaa97b3 0x2a2c2cf8a888b47) (w 0x69c32845a38b46 0xf3e1e883ce9517 0x121a5ebc7e117ad 0x231a5edc4630a0a)) (q (w 0x23cc49048c7927a 0x1c460348711105a 0x11d43378b610aed 0x2bde57b89049243) (w 0x2f7e23a8bdd8cde 0x1e7a5f0c0af0605 0x1b143cd4be38752 0x1fde3fc87f697cb))) (q (q (w 0x15e23fcc4750cdd 0x206402d4be7815e 0x2fa630385dc9033 0xc0a5f5c3990855) (w 0x2c6c0344bed8156 0x1fee49f87fa9637 0x2fbe32d86c10cdd 0x1e725f8c7d90f49)) (q (w 0x15945884bf38d8a 0x7bc33f4bf58ac6 0x2fe62fc879a97ef 0x176a5fdc6c50f41) (w 0x11cc3374bfd8c0e 0x30061a4845097ff 0x276a601c7030cf9 0xf7c1f7844d077a)))) (q (q (q (w 0x30162a1873c93b7 0x2412603c5430e69 0x30265f98af595ea 0x202640489050ce1) (w 0x1c0c33d4c0b928e 0x303e4808670981b 0x10ac407c80f115d 0x30463b889e2915f)) (q (w 0x1fe63fc847516c5 0x2db2609c7cf0f49 0x196c3384c1587ca 0x306637b87b2982f) (w 0x19ea60dc35313ad 0x11d42bb4c1d8de6 0x308615a8736983f 0x2d4a611c1950c75))) (q (q (w 0x24b43b54c2583a6 0x7c433e492d9022 0xd4408a4c278cb2 0x2d645a3435181c2) (w 0x2442614c1d30602 0x24ec44549119276 0x19f45b7892e9117 0x27c25b7c1ef0ed6)) (q (w 0x18e2615c9e30ee2 0x7bc33e4c2d8a86 0x30c60578304985f 0x1eca619c6bf0cdd) (w 0x74c5a24c358df2 0x30e62348586986f 0xdbe1b780c506e5 0x30e261dc0bf0629))))) (q (q (q (q (w 0x122c60e4c398146 0x30f616d8300983b 0x45261fc1d30601 0x21404180e106ae) (w 0x31065b988f886af 0x248a621c72d0d69 0x250c3cd4923929e 0x25043cd4807900e)) (q (w 0x1e7a408c90d1022 0x2e9418049438742 0x2ce659c86ae974b 0x31162c384690cdd) (w 0x1eda47ec8ff11f9 0x1bcc3af48ff87de 0x20a64148068988f 0x1ed2624c6c1182d))) (q (q (w 0x2d6c1814c4b87ca 0x24ac49448e791ce 0x21c04289da9253 0x276c60d844e93b7) (w 0x276e043808507be 0x2d6e2a184750961 0x1cd260dc4750af9 0x22c44484c4d8d9a)) (q (w 0x251c44583229123 0x1b344088b9a989f 0x2f8c1998c4e9023 0x2102627c3e905b6) (w 0x24ec48248419276 0x1cd44038924920b 0x238e49d88e2900f 0xc02405c80b0aed)))) (q (q (q (w 0xc42c44c5185ba 0x56c5c44c53805a 0x2eec3374c55805a 0x118c2784c578cf6) (w 0x316e5ac830098b3 0x2092593cb271265 0x2e4c10a4825927a 0x31760aa85e09727)) (q (w 0x317e32c865b15a5 0x1db4630c7771565 0x31964e1807898c7 0x316e0e98c5b186d) (w 0x2c9e23a8b271685 0x29125a1c5990b09 0x202a633c2dd05b6 0x1045c74c6988ea))) (q (q (w 0x2cce3308b32971f 0xc82497c92f0ed5 0x31ae19c82e307c2 0x156a490c6591241) (w 0x56c0654c6d8a16 0x1cd2637c313061e 0x31c62a186f50d86 0x31ce030806307ad)) (q (w 0x299415a83e50851 0x31d65108acb15a2 0x105620b80730829 0x9fc0aa8b3500c9) (w 0x1ea420bc5dd0bb6 0x18402f86ec98ef 0x31ee1f28a4698f3 0xdfa63ecb030f6a))))))) (q (q (q (q (q (q (w 0x11e263fc2e307de 0x320633886770cba 0x1baa45cc93d1171 0x2c72374c6e900c6) (w 0x1bae1ca838d02aa 0x320e3ce8b731249 0x196433e4c858e6e 0x1fac2ac8760990f)) (q (w 0x322e3668aa09913 0x3212486c9231219 0x4cc0c249238d9a 0x5440d64c8d8342) (w 0x1dc454b4c8f82e2 0x324e1db844a9923 0x2a8a64ac3970891 0x181c3d94c979922))) (q (q (w 0x326e129838c9933 0x182464ec7030f65 0x1a445183fa993f 0x1e6a1fdc6fb0dfa) (w 0x16ec08a48a38bd2 0x70c1c64ca1809a 0x32960e081e49947 0x329e04e81530199)) (q (w 0x32a634d85bb0f29 0x22da45ac93f1169 0x1fec00548b79272 0x320e64187348ff7) (w 0x1d82655c177089d 0x1d8a656c75b0a16 0x23cc4104caf8c96 0x1dec34e482180b6)))) (q (q (q (w 0x32ce3668c049963 0xc0a65ac14b0605 0x1eda65bc0ab0762 0x32ee1fb8cb98c1a) (w 0x32f614a82930641 0xec41d785fd00b5 0x1e7a65fc79d0f36 0x330e2ff8cc18762)) (q (w 0x1ad2662c27304ad 0x20940344cc789be 0x3326125838c904b 0x192665cb0b0f4d) (w 0x3ca666c6dd0dbe 0x90c1554ccf814a 0x1b2c364805a99a3 0x209c49f881b197e))) (q (q (w 0x1b2e661870900d2 0x246240dc1510895 0x24ec43f4827928a 0x246635885e090ff) (w 0x193a65fc04d022d 0x24ac48e4cd38c0e 0x33562758534923b 0x1c8627587210d69)) (q (w 0x335e29985250ec1 0x1ea266cc1a308a1 0x152c2634cdb877a 0x337e27585da99bb) (w 0x336a670c04d0229 0xd042154ce38fc2 0x77c12b4ce5832a 0xc45ed4ce783b6))))) (q (q (q (q (w 0x31662828c5897b7 0x323a653c02d194d 0xbc0f14c8f810a 0x78601781e083c7) (w 0x12220f2c02f03c9 0xc424144898062 0x121e01884868907 0x832103c041040d)) (q (w 0x104104420d8082 0x6be04281ae8413 0xb520f3c02f03cd 0xfc07542d5810e) (w 0x82e020820a81d7 0x39a074c03f01d1 0xfc07240e7807e 0x6b604281ac81cb))) (q (q (w 0x13a028c03d00a1 0x2140d5404f807a 0x6ae04382d8810b 0xb4a16bc08705ad) (w 0xb40664087810e 0x32e01680ca819b 0x1572016c02d0191 0x2242af40c98112)) (q (w 0xb66044855a85a7 0x1212029c03d00a5 0x10c25040318062 0x128602184a4890b) (w 0x127a251c0430945 0x10c253449f8086 0xd5e2d38356894b 0x2ec2044c08918d9)))) (q (q (q (w 0x9bc65244a786ba 0x12e011804a8ab7 0x15222a3c0810a8d 0x8c02345498102) (w 0x1260118048808f 0x11e22a2c0810a89 0xec24944798052 0x124601d84908927)) (q (w 0x7d20fbc03903ed 0xdc06b41f58072 0x75e01381d681af 0x2ca15bc07f056d) (w 0x1f40cc40b3804a 0x65e03e81968333 0xae215ec07f0579 0x1fc15d42b980fe))) (q (q (w 0x35601b80d48577 0x32822aec7e31515 0xdac654455f86d6 0x2a2e01c8afc8b4f) (w 0xfea57ec65918ad 0x196c59343fb8df2 0x1ffe3ff800a98af 0x2a400c8010015)) (q (w 0x207c02d400b9006 0x207640e805a9007 0x1a202dc82300b5 0x20b4034481f9056) (w 0x266418809880d3 0x6f20a7c84d029d 0x215c0de482390a6 0x20b642a81bc9057)))))) (q (q (q (q (q (w 0xbb20dec8590379 0x22cc22f42ed90f2 0x20c646d856a88bf 0x15aa426c8d90ad5) (w 0x24cc3b5456b91ba 0x2156498876a90a7 0x1daa42bc9350ed5 0x24ac0de476b926e)) (q (w 0x2166458889a837b 0x23aa0a7c8b1029d 0x253c4114879929e 0x117e4a7845e9047) (w 0x23b244bc945112d 0x2514416489b928a 0x22c64a2892e905b 0x2152415c93b1055))) (q (q (w 0x24f443448559276 0x213649e884c90d3 0x21aa419c93f1065 0x24fc464486b927e) (w 0x205e49c88169167 0x20ea41ac9391069 0x24e442e483b9272 0x1ffe49c87fe90bb)) (q (w 0x20c2176c93905d9 0x247c40048319272 0x200e48f88029003 0x233240fc91f103d) (w 0x23cc03448c991e6 0x2e452800a80d3 0x7a02dc8a500b5 0x1c400f403f807e)))) (q (q (q (w 0x22964a8801e80e3 0x7a019c033003d 0x10400f403d807a 0x10e021801e8083) (w 0x7a036c06d003d 0x263c00f406f80de 0x23664c8801e919b 0x7a46dc9a1003d)) (q (w 0x26dc00f48dd932e 0x23b64c9801e91d7 0x7a479c999003d 0x26ec00f491f934e) (w 0x24be4e5801e9257 0x7a498c9c3003d 0x271c00f49339366 0x24de4ce801e926b))) (q (q (w 0x7a49cc9a5003d 0x26fc00f493b935a 0x4e0098078803f 0x1e200ac01500f1) (w 0xd40254017802e 0x11e01a80468097 0x12a01ac0350091 0x1ec023404980f6)) (q (w 0xd603d8034808f 0x13a025c02b00a1 0xac029404f8056 0xbe017855a80a3) (w 0xca010c0211149 0xac01e403392a6 0xf64aa88cc8057 0x236a029c95711b1))))) (q (q (q (q (w 0x256c46e407992ca 0x22964bd88ea8ab7 0x23ca466c95911d9 0x25ac48f48d992be) (w 0x23764bf892a91b7 0x24c2475c98d125d 0x25dc49948ed930e 0x247e4c4893491e7)) (q (w 0x24e2495c963126d 0x25c449d492f92d2 0x7e4c1801e9263 0x1af2499c1d11689) (w 0x119a49ac6b504e6 0xce4214493789da 0xcfc61f493987c2 0x120c2c0493b85ba))) (q (q (w 0x78249ec4ed09ca 0x24fe189831104f6 0x74c5a54945817e 0x1ad449a86f0929f) (w 0x254e030813692a3 0x253c4aacb9f0f39 0x25124abc3a10d9a 0x255c51f49458032)) (q (w 0x27ea4acca2914da 0x27da4adc3450672 0x256e4ad8a150676 0x39a028c08300a1) (w 0x1b431640838302 0x1cc316495f80e2 0x25a6299872d12cb 0x25ae36686c515b9)))) (q (q (q (w 0x23744bbc65b0cdd 0x297c5de8a4492f7 0x317c362866e92ff 0x26264bb8ae29307) (w 0x1ab24c6c17d026d 0x1b14571498f8dea 0x31ea4c4c9891323 0x291a4c9c7b711fe)) (q (w 0x25fa4cbc3e507de 0x1984601497f9326 0x1af449a82549327 0x1ad24ccc0770a56) (w 0x333435b499d999a 0x23fc57649a184a6 0x7124d2ca5914da 0x6b24d3c2a3054e))) (q (q (w 0x17a456249ad82ee 0x1b1452a49b395a2 0x31c1e58310936f 0x150429d8b1a9377) (w 0x150612986ea8a77 0x26fe292852f0999 0x270e56685e91581 0x2aa24e3c2e30641)) (q (w 0x272e55b8aab0c12 0x2bea49dc3991275 0xf943db4ac58cbe 0x15e447188ee9807) (w 0x65c09e81450ba2 0x18ec28b881f10a2 0x30fe2b085e50c72 0x2b12636c84f032d)))))))) (q (q (q (q (q (q (q (w 0x19645564ac58cba 0x328623b857698f7 0xe743fb88190bee 0x197432f80b10152) (w 0x21f4458830518a2 0x293a652c2dd11c2 0x1dbc5564a4f8ee6 0x65c40188509953)) (q (w 0x33ae3b98a5099d3 0x20a2676c76f1445 0x1dcc5254cef9076 0x1ea41e88b0a99e3) (w 0x1edc55b4cf38f4a 0x22c267bc9cb19eb 0x1f431f4cf985ba 0x20d440e4cfb8102))) (q (q (w 0x33fe08f8b1099fb 0x2932680c7730829 0x2adc47f8d038ee6 0x2b7a683c9cb1a0b) (w 0x34264c389f119e6 0x342e1f983f11635 0xc8a683cd071565 0x20d44244d0d87de)) (q (w 0x1e52687c1230166 0xcfc2144d1186d2 0x17942bc4d13856a 0x47457d4d15815e) (w 0x264a68bc5690ace 0x73c1804d1983de 0x2a0a68ec39d1a37 0xad42144d1f9a12)))) (q (q (q (w 0x28a46898ae49a43 0x179c29e86389a27 0x348e2cd85808a7b 0x22c2692c1970c81) (w 0x30e41824d278ace 0x30e6481887d0ce6 0x34a6683877115d9 0x2b92695c1d31871)) (q (w 0x261c4f88a8317ae 0x34b660c8c030ee2 0x34be2a186f70e69 0x34c630487711581) (w 0x1dc45754d2d9a5a 0x34a46838d2d1a67 0x34d63b88a289a5b 0x34cc60187711a3d))) (q (q (w 0x34a46838d2d1a62 0x34a62b487fe9a3f 0x341c68f87711599 0x15842f28c1e9a0f) (w 0x158c2b287f6983f 0x2bc5af8be69a3f 0xde41814b5f8686 0x23a443c88850ba2)) (q (w 0xd0c0578be711be 0xde62f2856105ba 0x24ea696cb590609 0x1be45814b7196e2) (w 0x1d942b986729a63 0x3472699c3050ae7 0x17dc58c4d1d85ba 0x74c6524d378bf6))))) (q (q (q (q (w 0x34e637b8b02994b 0x28d22f6c5ed1941 0x118c62e4d3b88ea 0x16bc286848300ca) (w 0x9fc62985850b12 0x178404e898c98bb 0x31740ad8065166a 0x1e9413f8c5318ee)) (q (w 0x14ac62c4c5d8f52 0x34fe6088c5c9a7b 0x2346874d4186ea 0x1ea420b87a49a1f) (w 0x350e1478b84882f 0x296a6a0cd411921 0x1dc455a4d458ee6 0x35066838d411a8f))) (q (q (w 0x2b926a4c1d30ced 0x34245eb8d4b9832 0xf945418c5313e2 0x27c463b4d4d8f6e) (w 0x1e946298d4d0c0e 0x35360cb863c98ef 0x31de5768c771545 0x48a6a7c045096d)) (q (w 0x21ac11f8383011a 0x4fc1bf4d51908e 0x4c0204d538606 0x31dc5754d55802e) (w 0xc0a63bcd071a82 0x350616e839f0162 0x1ada6abc7711439 0x356e5858d598492)))) (q (q (q (w 0x33946aec89d0605 0x199c42a4d5f815e 0x1dc44b84d618ac6 0x31441cb87a89ac7) (w 0x1dcc63e4d6590fe 0x105c3b989629acf 0x1ed45818d6713b6 0x2ac24edc7b30c0e)) (q (w 0x2d3411f4d678ee2 0x1dcc4bf4b4d8246 0x11d433b4d6986ea 0x35b63b78a7c9ad7) (w 0xdfc6b7c1190bb9 0x22643d483971ae3 0x35a430387b11aca 0x355c4ed81d305ba))) (q (q (w 0x35ce3b88aae9acb 0x35d65858d670dee 0x30446b18bd517ae 0x276e4ed8d650f4a) (w 0x278a608c773148d 0xd5e4eb89cf06ae 0x181c1ab8d63082d 0x273e1a183350f66)) (q (w 0x1e924f1c0a90af5 0xd5c6b18bd71aea 0xd0c6088bd5139e 0x355c4ed8335067e) (w 0x273e6b0823e86af 0x2a0a4edc5170c71 0x350c1be4bd587ca 0x352608c89706fe)))))) (q (q (q (q (q (w 0x32f61918cbd19de 0x27bc65e8c111111 0x350418180a91382 0x2441bf4c1185ba) (w 0x2c3444a8323197a 0x27044f78c1110f6 0x74c5144c1185ba 0x35963bf8a5899df)) (q (w 0x11b62b1846d0aed 0x15f26bac77f18f9 0x2be440c8d3708ee 0x15cc6524d77904a) (w 0x27bc4e089851206 0xa2414982108ae7 0x222465e8d648527 0xc1405480af0ae6))) (q (q (w 0x2acc4f789c105ba 0x11d45e385768ae7 0x32963bd8ad6978f 0x2acc3d286bf186e) (w 0x18342b98881164a 0x74c3db87b50c16 0x35e63bf8ab28ae7 0x196c56f4d7b94b2)) (q (w 0x35fe11c83829afb 0x15cc6c0c3ef1af5 0x2b5a2b9c3571452 0xcd46bd4d838efa) (w 0x28a42b983571b0b 0x24b4607435786ae 0x303e3b98a5c8ae7 0x2bb46c3c771156d)))) (q (q (q (w 0x2a1c1f08a5c9b13 0x357e1cc8d5e9b17 0x31dc68383571b11 0x31de1f78d4486af) (w 0x2f4a683cd4715d5 0x11423a8bc70c6e 0x22044618b25015e 0x18de4418843101a)) (q (w 0x1fea06bc09101ad 0x2f9c5e9c5630aca 0xd5c6834d8d9a6e 0x2b343b88aaa86af) (w 0x201447a86129b1f 0x5a414785210c27 0xdfc1be87b50f6e 0xf9416e887b112a))) (q (q (w 0x363a47ac93b0732 0x197c3fe435786ae 0x206423687fa8ffb 0x364605680f688db) (w 0x28ea6c9c771146d 0x364c51f4d958cb6 0x2be21abc3571b2f 0x276a236c82508da)) (q (w 0x366623689db8c16 0x72405489c113de 0x350468e8b4f0606 0xfcc16e83a118a2) (w 0x251c43f88e307e2 0x17e44a1894b11fa 0x26ac4f08d989b37 0x36763b88d029b33))))) (q (q (q (q (w 0x251c6cfc87f129d 0x36726d1c9431b43 0x19646144da587de 0x36966d28d809b4f) (w 0x36a62b280a90af1 0xc1c2bc81c917a5 0x211c6d481230162 0x2ddc4e089ef15f2)) (q (w 0x21fc47182dd0742 0x36ae2fc8943128e 0x350418180a90245 0x170c6d54dad85ba) (w 0x36ae305860d1452 0x34740e487711b31 0xa3c43f8c511a82 0x36a43db860d0f6a))) (q (q (w 0x1dc44d54d9991c6 0x36c605883069b5f 0x212c0918db383a6 0x1dcc4cd89d5103e) (w 0x366419a8da90b86 0x1ed4147887f05ba 0x238c3db860b0c1a 0x15e40da8bd29b33)) (q (w 0x212c09180b1060e 0x27444ca881f15f2 0x170c5bb8da91b32 0x23f44a3887f11c6) (w 0xdf4147837f1296 0x1ed41d082dd112a 0x25043db860b0c1a 0xa3c6d585f91286)))) (q (q (q (w 0xdfc1be87b50f6e 0x17e44a18941112a 0xdfa4cac2dd0742 0x250443f88951b5a) (w 0x21ea5bbc2dd128e 0x2d4668e826116a2 0x1e7430086031032 0x20944258b771286)) (q (w 0x2dde16e83a1103e 0x48c6ccc0a9060d 0x1aac11f8055039e 0x22541bf837d0376) (w 0x251c4a0887f10aa 0x1b6440c4dad85ba 0xdf46cf88989b6b 0x367e16e83a1051e))) (q (q (w 0x363a675c33519d5 0x36241ab8da5132a 0x36de1f78d64932b 0xe0a6dcc84b0245) (w 0x23c04688550d56 0x2be441b8d510166 0x1dcc4cd4dbb903e 0x48c06b8cce9b7b)) (q (w 0x20f458c82610706 0x207c57c8b911096 0xfcc16e860b0c6a 0x294a06bc3f107de) (w 0x8fa31ac7730ede 0x33a431f46a98d52 0x182c4ed85170bfa 0x16642d98a048c7f))))))) (q (q (q (q (q (q (w 0x1b2433386ac907b 0x1ffc58c8d5109a6 0x182c3d8882915f2 0xfc41f982dd0742) (w 0x199e3b989d489a7 0x2b5a364c1cf060d 0x1c0594b918e06 0x333e40f8dbb106e)) (q (w 0x2be2674c1d3060d 0x1e726ddcb190c7e 0x1dcc5144dbf95ea 0x33f40594dc1942a) (w 0x2d4616e8b5099fb 0x2c6457c8d9f0f69 0x250c3ce85fd16a2 0x370e305860d0742))) (q (q (w 0xdf43da80a51a85 0x21fc44a830306fe 0xe846e189471282 0x350e305860d05ba) (w 0x37166618b9f196d 0x250443f88951aa5 0x370a6a9ccc3128e 0x27bc3db89851382)) (q (w 0x144f78d429b8f 0x8fc35588551062 0x212c41a886f0166 0xa3c30681231092) (w 0x1ed43db81c9011a 0x3474181837f06fa 0x21fc44a8b4f18a2 0xe846e389471282)))) (q (q (q (w 0x354a002c5c305ba 0x26aa355c2dd0742 0x20c63558dc30efe 0x20c4437c77113c1) (w 0x225c1bf4831976a 0x212c19181231112 0x200c00180371336 0x17f435582dd1b86)) (q (w 0xe843ce8b511286 0x20c45d6886f0c1a 0x3684418c7b70007 0x2ed62e186ab000a) (w 0x23b26a9cd9d1af5 0xcd46a94dc7802a 0x28725dacbb51aa7 0x542ad4d359a6a))) (q (q (w 0x36945da8d349b93 0x23c25dac99506ae 0x2b326d2c6051006 0xfbc6e5ca510ee6) (w 0xc0c43f88989b9b 0x50c0a5837f1b9f 0x1e742808b511b4a 0x374616e83a11286)) (q (w 0x2346cf81691709 0x1ed43db8b87027e 0x21fc44a830306fe 0xe846e889471282) (w 0x279c4ba89b105ba 0x2e1419a8dca970b 0xd5c5da8a211b9a 0x2ada5dac9950b86))))) (q (q (q (q (w 0xb7418180a31686 0x1dbc6128ada9b97 0x2a9c5e8858108d2 0xe846e58881164a) (w 0xd5c5538a2d15da 0x48a4cac995176a 0x2bb20b2c1650122 0x309619a8a5d0ee6)) (q (w 0x26565da8a2d132a 0x368a5dacd9b1545 0x2f3c3db4d9b8bd2 0x366e6cd8ac09b97) (w 0x18ec412814518d9 0x293a636ccfb13b6 0x22144a689430bd2 0x33ee1f78d9b129e))) (q (q (w 0x22144a68dc30f6d 0x25cc4d789e5129e 0xd5c67d86ab16da 0x171c4a14cfb932a) (w 0x22544a6837f0f6e 0x37344a7887b110a 0xd5c1d08cfb1572 0x370267dc99505ba)) (q (w 0x287c5b68d9b87de 0x265467d8dc19442 0x33ee4ca8dc11aa6 0x309451689b31b45) (w 0xd5c4ca8cfb145a 0x5c00a88d886af 0x10aa46cc9d30026 0x26ce1cd8995832a)))) (q (q (q (w 0x21524e9c50305b1 0x47c1bd851b158a 0x250443c85d10b9e 0x1b643ce437b928e) (w 0x2c6a612c3a3158b 0x18e44ed83a309fa 0xfc41f9879f0f36 0xd5c51f4cfb8f6e)) (q (w 0x37061f289b29aa7 0x24ca686c2e31a19 0x364c6a94dc38db2 0xfc457c435786ae) (w 0x1ec46ba4d5387e6 0x349629d8d249aeb 0x1ada6e6c77d1369 0x1be46c14dd3846e))) (q (q (w 0x2a0c3f08ae51b07 0x2f4c08c8d7e9bab 0xe740e78b5f0bba 0x210447d41cf85ba) (w 0x1f403d864101ee 0x20346bb407b8102 0xb740e983051106 0xd0c057807b130a)) (q (w 0x374c1be48419382 0x210409d839f1616 0x1bcc16e86f715be 0x18343058af9039e) (w 0x261c4f889c11132 0xd0c057807b130a 0xb746af41cf8c0e 0xc140e4846c9083)))))) (q (q (q (q (q (w 0x21fc6d48d1d1a82 0x2b9438081cf11c6 0x73e4208a830fc2 0x11b616e839f17d9) (w 0x238c4458da91979 0x213c0cb864111f6 0x2b9438088250a76 0xe7c1ce8a830fc2)) (q (w 0xcd45818c110732 0x26144e08a5907de 0x18342e182dd15d6 0x213e55189ef0c16) (w 0x29641f781cf1605 0x1ec57589851382 0x182c30682dd015e 0x28a44278aa30686))) (q (q (w 0xd5c1ba8d79134a 0x213e3bf89e0839f 0x1f8457c870115c9 0xe641ce8a831a6e) (w 0xfbc19a8b031822 0x2bac4c289c114b2 0x35e44f7860b0c1a 0x21ac11f4b5f8b86)) (q (w 0x2d7e5af8aa297db 0x225442180d70e71 0x21ec44182b11252 0xe7468e8ae51102) (w 0x354c6ba8d370fc2 0xd0c319860b0f62 0x27044c285f70bf6 0x2eac68e40d79566)))) (q (q (q (w 0x1c0457c8d37073a 0x210454187e115ca 0x177408c80d70f6a 0xb7457589851382) (w 0x182c30686070b86 0x2c6206bc9ef0686 0x35c55148418a02 0x296206bca2916be)) (q (w 0xf9447f8aeb1baa 0x32d25afc7b30f6e 0x35c5af4bab873e 0x136206bc357039e) (w 0x15dc2e7845909ee 0x23e447188551136 0x22cc2b08c3f11f6 0x306437f8d53039f))) (q (q (w 0x27bc54187e115ca 0xb745758ac11382 0xf941f883f30f66 0x179456048fb8f6e) (w 0x23ee55188fb16bf 0x2a8c3db83791581 0x35c5e78a2911f6 0x2ac206bcacd06ae)) (q (w 0x29da47dca570efe 0x30465238bcf8efe 0x2eaa61fc77f1335 0x1dfc4cb4bab85ba) (w 0x2c2c3d64cb594ee 0x1d4035839709e2 0x4dc23185050606 0x176c0518153013a))))) (q (q (q (q (w 0x314c2c085850bba 0x1dec0f78ad680d7 0x1ac43d8b0d0642 0x35ec50683350b36) (w 0x18245608ab30c0e 0xdfc44b88a880d7 0x339616e839919ca 0x1f8457286f91949)) (q (w 0x1ed40358ce51506 0x2acc2ee81191b02 0x18245148aeb1582 0xb741ab83750c0e) (w 0x274016406b81ae 0x74c10a40d782a6 0x34de40f8850994b 0x14ec6a64d5f832e))) (q (q (w 0x35360be85e08a77 0x269226cc4d90bad 0x1ecc1f28aeb1baa 0xd5c1ba806b0f6e) (w 0x1dec559406b959a 0x15b46c080049aeb 0x36aa002cd810d56 0x270c6d14d77851e)) (q (w 0x165668a29000a 0xdf43da8d770f6d 0x250c4a0889506fe 0x2ed45518dcb0bf2) (w 0x28a41d082dd000a 0x36043db4005959a 0x28a46c28004976b 0x35342ed400580d6)))) (q (q (q (w 0x1be43be8a7c80d7 0x35de3b989969a9b 0xd5c0028c770fba 0xb741ce86c898ef) (w 0x1edc08c8be8873b 0x1be46b646c999ca 0x1f643ee86c91502 0x1782364c357000a)) (q (w 0x356c62c4be9931a 0x4dc02e807500da 0x35c06180b915e2 0x16142c0850508c6) (w 0x181c41e85db0bba 0x1bcc3648c530f6e 0x31dc3da800506ea 0x25fa02ec0051a8e))) (q (q (w 0xdd453c8609179e 0x1b261ab80050fba 0xf943db87711395 0x2c62364c0050d92) (w 0x11b61a1846d1a3a 0x1824578c8ff1a89 0x1402e86c91586 0x1b263b88aac80bb)) (q (w 0x1ecc4bf83e51a99 0x29da561c3750f6e 0x7245a64bcf8ee2 0xdfc1be808d027e) (w 0x225c68e830318a2 0x1bdc45588a910fe 0xad43da84290e02 0x2f3c1f28399067e))))))))) (q (q (q (q (q (q (q (q (w 0xb746b38ac30c1a 0x22ec2484ac38b86 0x2afc60a8a809177 0x1bfc0e78af8957f) (w 0x30641f983f106f2 0x277416e87b70f66 0x29e42f286091346 0x354457c41cf94ea)) (q (w 0x1c0437b89af13ca 0x4fc0e481690c12 0xdfc3db87b5170e 0x225c1818c511a3a) (w 0x10a445588a910fe 0xf941cc833f056a 0x1f645618abf039e 0x1746a382dd0fba))) (q (q (w 0x146ab800506ae 0x73e3b98a5680bb 0xd0c4ab837991fe 0x1402e83570fce) (w 0x1e742fe8db4935f 0x29d61d089431986 0x2c6255fc3a11771 0x16145db80a3073a)) (q (w 0x357c31d8ac38bfa 0xe0c0e4823e969b 0xb740a2813d060e 0x17fc31d814580aa) (w 0xe846a9886b169a 0x27aa5a6c3f107e6 0x23f45a689d50efa 0x25044a5887f112a)))) (q (q (q (w 0x1be441e8abf128e 0x107c1bc8c190dfe 0x23fc3db87b30fce 0x1744d788ff1b7a) (w 0x18f24d7c00506ae 0x26aa5a6c08100fa 0x7242694bb9987e 0x24a439c44d3814a)) (q (w 0x1ce615886d51102 0x11b66a98d0b08da 0x1f9c6b3834312ad 0x213e42789d4987f) (w 0x354c68587391585 0x17f442787b10c16 0xfbc5db86330bfe 0x9401383068e73))) (q (q (w 0x1dbc61b8aac9587 0x1dbc61b8a52976f 0x24143668bb70efe 0x2ee439c8943128e) (w 0x1ce641e83ef11f6 0x23f4561839d1b75 0x1e744a3894b10fe 0xe8416e87010d9a)) (q (w 0x17fc2c280a30f6a 0x2ee4427860d0bfa 0xe7411f483d907a 0xc1a47dc007011a) (w 0x15409f823f0392 0x21c442588fb0246 0x1c0437b8069103e 0x22541bf837d0f6a))))) (q (q (q (q (w 0x250c4a3894110fe 0xb744278bb9107a 0x1834304841f0742 0x2dd40b2483d8c16) (w 0xc8c1bf808d01aa 0x21fc44588950606 0xc35589471282 0x1ce46b3883d066a)) (q (w 0x1f9c1d082dd187e 0xd5c4d7860d0c12 0x32d2001c00500ba 0x268c6a1473987ca) (w 0x203c56189b313ba 0xe844a3894d10fe 0xb741a18dc50c12 0x20f630483431062))) (q (q (w 0x213e19f83351821 0x22541818d0f06fd 0x20c44a3894110fe 0x1ce441e884f0d56) (w 0xc6b486090c1a 0xe8400282dd0ada 0x1bfc3d9400380ba 0x26a455086d51a16)) (q (w 0x17f42fc896d13be 0x37141d089430f3a 0xd0c6d082dd0686 0x1e742fc8c8a8d57) (w 0x2a8239cc3a11286 0x17f42fc8d0b0dfe 0x277c2fc8b4c9063 0x20c62ff8830907b)))) (q (q (q (w 0x18f439981d31901 0x14ec6168057028a 0x207c43588b510a2 0x2a8460c86ff1aa6) (w 0x2b0c1f283f107e6 0x18ea0a2c7b305ba 0xfc41f9863f1abe 0xe8443f8ac307ca)) (q (w 0x20c40a28db305ba 0x21fc5618895120a 0x1ecc16e83a1128e 0x252c47e883d1282) (w 0x1df454e41458e72 0x17e45258aa10df2 0x5141ce8c6d07de 0x21fc1f283f107e6))) (q (q (w 0x252c47e87b3128e 0x2e6c6e641458e72 0x51401d89bd1336 0x1ce44a3891107de) (w 0x11b455041458d56 0x17f42fc863312da 0xd0c6e287b10c16 0x3474269439d85ba)) (q (w 0x22545618b4b0606 0x25244a0887f123a 0xe841ce8943128e 0xb741a18dc50c12) (w 0x17e4057807a873b 0x2e7c181407b93be 0x17e4057894308db 0xd0c03d839d1352)))))) (q (q (q (q (q (w 0x33c203dc3a105ba 0xf94692439d8bf2 0x21fc561894b11fa 0xfc440f8851128e) (w 0xe841f980b10c16 0x15da269c2dd1286 0x2f4c3ff885508b2 0x48c1c184d30472)) (q (w 0x211c67480a90162 0xfc41f98d531052 0x250444a88e30c16 0x250c4a3887f1586) (w 0x18240e782dd0742 0x33c43338dbd07de 0x1f9c0a2807b073a 0xd0c5f0407b87de))) (q (q (w 0x1ee03d8d76828b 0x36c211ccb9f1285 0x15945e981230392 0x2be4438884b1b5a) (w 0x21fc5618069103e 0xdf4147837f128e 0xe7616e8941112a 0xdc01c83271b79)) (q (w 0xdc437839c806f 0x250c4a3888b0f6a 0x18343058c910bf2 0x2db41d082dd0f6e) (w 0x141ab800300f6 0x14142f0400380ba 0xc6ab8004806f 0x2be437b8bec8007)))) (q (q (q (w 0x1ed40e48169051e 0xdf43db805d970e 0x225c68e8c5106fe 0x31d445588a910fe) (w 0x2b2c1f28399067e 0xdd43ee87d914f6 0x28844f389b105ba 0x74c6cc87fc80f7)) (q (w 0x116643f8302873b 0x2d0c1bf80a31b9d 0x255a269c2dd0b8e 0x6ec354453b99d6) (w 0x5a42f78b768377 0x22544a6837f1286 0xd0c0a2887b110a 0x2b2a31fc3a105ba))) (q (q (w 0x1ec5678a210a76 0x14ee0018357000a 0x250c4a3887f1275 0x2e142e189cb09a6) (w 0xf941d0856d1806 0x17bc47a46a9867e 0x1aae4f389b11286 0x10ac0b48d370331)) (q (w 0x22544078d4106fe 0x251c4a0894d10fe 0x1ed46cf863f0d56 0x1aa454d87b7170e) (w 0x1f9c53d83e5067e 0x1ec56783a10a76 0x26c44ba89e71442 0xb741ab80050006))))) (q (q (q (q (w 0x162cd85848007 0x18ea03dc5970b01 0x15da0ccc1930296 0xc576453b8ac2) (w 0x1aa640b881c8c7f 0x21f44548939181d 0x2ba415a83991276 0x28b43ee8a870fb2)) (q (w 0xc1ab8aef0c7e 0x19cc0dd83828c7f 0x28c23480f302ca 0x1b642f485850b02) (w 0x2f4456885f9154e 0x17e40ca89b307c6 0x1dbc56d40f395a2 0x16cc2c0846916a6))) (q (q (w 0x59656885f9154e 0x21a40b280f31421 0x330c3ce8a75108a 0x25344548a871286) (w 0x1f9c59288951086 0x21ec441888510fa 0x74c4a78ae91102 0x262c56882dd12ae)) (q (w 0x28b457683a113ea 0x596620863c81e7 0x2bb40798335181d 0xd5c0018a2d0c7e) (w 0xd5e1f2899481e7 0x120a1f1c0d70b11 0x1aae231863f8a0a 0x7ac33e47338b02)))) (q (q (q (w 0x7bc4e346658cca 0x20c60798a3e8e73 0x6561a28195085d 0x3ce0798d931061) (w 0x20c631c8c410f35 0x1e7a41ec6d50f39 0x213e2ff8847874a 0x2baa437c3451b81)) (q (w 0xe6468948838fc6 0xe6469048f59506 0xdfc02e837c91f7 0x21fc44b8d1d18a2) (w 0x2a0a02ec8ab1152 0xcfc54149399276 0x21f445488f492db 0x220c47acbd51272))) (q (q (w 0x360c52c488381e6 0x11a45f7493987de 0x1eca4c5c07b1a12 0x235a49cc7b71272) (w 0x1854328499580b6 0x24e649c8ae49347 0xaea4d7c6611161 0x86610c8215050a)) (q (w 0x1cd2142c6f70f69 0x1b044818537124a 0x34244c5864d0dee 0x1b042b9498b8b3a) (w 0x15846798adf0cb6 0x105c560898b1546 0x27c45758ab303a6 0x24e43038ae5130e))))))) (q (q (q (q (q (q (w 0x23d444182dd01e6 0x6a42d083509273 0xd0c19a8a0d14b2 0x262e60c8d0886a3) (w 0x1ed24d8c47517dd 0x292e1f889e78e02 0x29d6040807f0e75 0xb4284801b0905)) (q (w 0x19342c285810352 0x2a6e2ca855d0ca2 0x33ca567cb2510a5 0x1ed24f8c9f1130e) (w 0x240448b8b3f06ee 0x1bdc32d8b471852 0x2a8c0e989f115be 0x2a4455983511536))) (q (q (w 0xb74079898b0c0e 0x220c5728aeb00a2 0x17447d43519272 0x28a41a888f480bb) (w 0x306437c8ad286a3 0x23fc4b148838f66 0x23d4679888291eb 0x1fa43b78c2b0ee6)) (q (w 0x24e65ae857a91eb 0x2bc24c5c1d31891 0xd440798d6711ea 0x195c29280c891eb) (w 0x23d46b449f18ca2 0x142c1e748f586a2 0x258c3d287a90c9a 0x33ca4b1c6071856)))) (q (q (q (w 0x1fa46158d731ac6 0x1dcc4b18b030dee 0x2c944c549638fd2 0x33cc1828aaf1102) (w 0x25c40e98343015e 0x167c5ec8a05152e 0x359c4b185b90b56 0x1fa430382dd0c62)) (q (w 0x9fc1eb49639a8e 0x1e943d4815912e3 0x1f6c30383750ca2 0x2a6c2cf8ab09537) (w 0x23ee1f288fa95e3 0xcfc47d889d0289 0x29dc54b8a050732 0x2a6c2dc85ab0b3e))) (q (q (w 0x1720a2c2dd15e2 0x2a141f28399067e 0x5144e289f315ce 0xb7407988f512c6) (w 0xd045f0405d86a2 0x22760d48650828b 0x15ec47ac80d10ad 0xd4402e8d5691f7)) (q (w 0x47c08d80b280bb 0x25661ba895886a3 0x173a4b1c8591299 0x2aca54dc94110f2) (w 0x25645724af18b42 0x73a4acc05d1b0a 0xcd40e74b4d87de 0x1cf42578212839f))))) (q (q (q (q (w 0x333c02c82b108f2 0x1ff442f80a703ee 0x218c57c8829116a 0x21fc16e83071586) (w 0x19c432e865f1a92 0x13620fbc90503a6 0x22cc1bd835109fe 0x24a457c81f71066)) (q (w 0x250443c88951292 0x21fc16e83071586 0x19c432e87651a92 0x7de4a3890503a6) (w 0x7dc040807f0e79 0xfcc1d086cd1b7a 0x255c1a183f107de 0x1be460c89491252))) (q (q (w 0x19c20fbc7b30dfe 0x2be40e986cd073a 0x2b0c48283f107e6 0xb741d0894710fe) (w 0x2afc0fb87b30dfe 0x1cf20fbc3791b5e 0x7dc040807f0d9a 0xde455f89491252)) (q (w 0x134c55841f78f6e 0x26041d089431ba2 0x18c46d08aa113da 0xa3c57c4213839e) (w 0xdfc3da8b8702d2 0x253c43d889506fa 0x18043018b511632 0xe8416e89430f3a)))) (q (q (q (w 0x1ffc43889ce86a3 0x5a4147882900d2 0x1ed45c381c90152 0xc0c68e837d06fe) (w 0x250443f88951696 0xe8416e8351128e 0x26044de8213039e 0x7260fb8b4d13da)) (q (w 0x1ff20e7c7e90c99 0x13e46a98b19014e 0x2b0c18387350a2e 0x21fc49486711a92) (w 0x251c4a482b1120a 0x74c366879d190a 0x36f43d883a105ba 0x7240fb866707de))) (q (q (w 0x1be43da41f787de 0x255c19a86350427 0x3cc4ac81c903ee 0x97411f405d80ba) (w 0x1be467641c9836a 0x289c6cd8a290f6a 0x1f7c3d441f780ba 0xd46167875e8563)) (q (w 0x195a1bcc5610ba1 0x15445e2437b8aae 0xfc63078ba6873b 0x12be00a8017007d) (w 0x2c5a269c48100f5 0xb8418144d98cc2 0x5bc57c44f9814a 0x392419c51d0e7b)))))) (q (q (q (q (q (w 0xd6c5d840e582f2 0xc0c5ae857890c7 0x2e54486873692af 0x1be43668291050e) (w 0x5341328b18921b 0x1e6c3ce890d1066 0x19bc59289490f6a 0x1cd439b853f0956)) (q (w 0xec37c86590d9a 0x25662ca85808957 0x24344c0cb191065 0x1ed41348473029a) (w 0x19bc5d0879b0f3a 0x24944828b73168a 0x1be432c86cd124e 0x167c0e749bd8076))) (q (q (w 0x1e74210898512ce 0x25bc59289490f6a 0x14dc2a18ba112ea 0x26f439a87370956) (w 0x73e30386f90d9a 0x12ae4f0877113dd 0x73e37c87b3039e 0x259e28e84550921)) (q (w 0x1e6c27d86330a89 0x259c3378b251292 0x209440288d1117e 0x19643668a750e6a) (w 0xec3da890d02de 0x1be43d9851d039e 0x151601d898089f7 0x21544f7831f0ccd)))) (q (q (q (w 0x22d43fd84790aca 0x151445d84ff0366 0x115427f814d04d2 0x2e845ca879b0f3a) (w 0x24445b98b450cde 0x13ec4938925120a 0x1b3401d81cf0a3a 0x1ed448687b30cb2)) (q (w 0xfbc6de41cf8df2 0xadc61b83b31382 0x108443b88a1104a 0x9a441088190a2e) (w 0x29d439a8737029a 0x2dcc4938b450f3a 0x244401484ff1206 0x19ec57e8811121e))) (q (q (w 0x1ecc0b7890d039e 0x1b3432c86f90f6a 0x197c16f88b0839f 0x11561d78ac4863f) (w 0x23ca27dc1cd161d 0x15164f480150026 0x11e2408cacf0cdd 0x5dc04248a189ee)) (q (w 0x35c49e85e082ef 0x1d9c18048b58b0a 0x241443f8671121b 0x196c567898a927b) (w 0x25d6481892492cf 0x1bdc33789819842 0x74c49e49bd8cb6 0x33124e7c3a9067e))))) (q (q (q (q (w 0x27a61c783930542 0x6de14581b70479 0xfea513c1710c9d 0x19f4192832102d6) (w 0x24041d48b49161a 0x196461b8c5b03de 0x9c41ca43fb85b6 0x9c41ee4a75871e)) (q (w 0xe4a561c38f072a 0x22c44444ac584e6 0x251c482866e959f 0x2c5e2ac8656961f) (w 0x13325a6c4610949 0x4b42f04b518ab2 0x2dd62b08d1496bb 0xf141e3850d00c9))) (q (q (w 0x31743d48b778f4a 0xf4c1ea8064970b 0x2e7e34a84ce9737 0x2e86030805f0ddd) (w 0x305a5dbc0c50621 0x16542c24bb983aa 0x2f4629585e0978b 0x2c425eac92d1281)) (q (w 0x1e725ecc47708e2 0x25541814be1928e 0x2fb64948c0492ab 0x24e2473c8e70af9) (w 0x11d45a383050eca 0x18dc182493983a6 0x197c3fb463783a6 0x14dc6234bef8cba)))) (q (q (q (w 0x12dc33e86bf055a 0x230c489866f042e 0x2224446890310ca 0x301632c81ef138e) (w 0x216e68f885b03ad 0xc82607c5750609 0x94435b4c1187d2 0xe463588390982f)) (q (w 0x30b60ff8405065d 0x32e261fc7e30f51 0xedc1c64c4187e6 0x31261de838c988f) (w 0x176a629c1330bb9 0x227c1d94c5d8c52 0x115c26b43b39006 0x24c43b88986913f))) (q (q (w 0x36008800f001a 0xe3a007c6010f35 0x1edc2e883df0232 0x34c19140118c12) (w 0xebc41e40d387ee 0xc8c0b687b68ba3 0x1a543ca416d87ee 0x2bc31b483d8fce)) (q (w 0x21fc4a38be28c6f 0xea405785f90606 0x31b623887fe930f 0x2faa0b9c17301d5) (w 0x10a25f5c33307c2 0xaa420d4c758752 0x24c43b888ec98ef 0x322e28e867a9903)))))))) (q (q (q (q (q (q (q (w 0x161a65ac58f098d 0x17e44a14cb98b36 0xe9e1d38d1a999f 0x33962b085ef0af1) (w 0x15da674c5ef0f3d 0xf0c18a4ced88e2 0x190428a854699e3 0x344e28985489a1f)) (q (w 0x345617385651161 0x22a268dc16f07f1 0x58c3db4d1d96e6 0x14cc35a416382c2) (w 0x1c5c35a4d218bb6 0xfb458d4d2589d6 0x261c3b48be69a6f 0x123425949878bf2))) (q (q (w 0x11ac32e86729a83 0x351638187b49a87 0x74c49c8767168d 0x111c3a987ec9273) (w 0x73c00f47538896 0xec405583089a9b 0x356e30887b69aa3 0x24e26a0c0451a81)) (q (w 0x1e7249cc47516c6 0x12ca1d5c6d90756 0x2d8e0228d4f1a26 0x2d2a689c723182d) (w 0x1a5c3ca42398472 0x358e2da883c9a9f 0xc126b4c0af1271 0x2c426b6c1cd05be)))) (q (q (q (w 0x7460e88d738396 0x19f26bbc7e319e5 0x35ca149c1ed0526 0x13ea499cb451266) (w 0x35da27dc47708e2 0x1f743d44d73801a 0x22b26bbc3d511da 0x131c0ca88db17da)) (q (w 0x1f6c3c888f305a6 0xc5406384870f52 0x23342ad81e1056a 0xac038836306c2) (w 0x341ea801f0086 0x1a4469888a48f23 0x7845c0823300f2 0x1e44188830f02a6))) (q (q (w 0x106c49782d507d2 0x1bc01588eb1aee 0x1b8437186bf00da 0x2c2c1ea86db003e) (w 0x1043b9892b00a6 0x1f343d4402b801a 0x14c58583d50056 0x654466402b801a)) (q (w 0xac4764041856a 0x14e28a873c8057 0x23b203cc26f04a9 0x4da0cacba90fba) (w 0x141427742d582aa 0x1e4628684828e7b 0x2c7a1fdc33507f5 0x3458548ad801a))))) (q (q (q (q (w 0x23ce0068b1c919b 0x2cda032c00d00c9 0x345eb4b0b801a 0xf3e00683ce963b) (w 0x31ba58fc00d1711 0x346664b37801a 0x1bae00686ea9713 0x1c2021c00d0085)) (q (w 0x3401f4071801a 0x1b6006806c807f 0x257a4cec00d1339 0x34037495f801a) (w 0x1506006854080df 0x33ca4d0c00d1341 0x346aa4bd7801a 0x105e006841697db))) (q (q (w 0x12ba637c00d1995 0x345cd44af801a 0x2dde0068b769737 0x2c6a006c00d1709) (w 0x1ce453142b38566 0x56c0164739955a 0xb6c1998320970b 0x2f465e885dc9997)) (q (w 0x333601480270ced 0x33ce2ac87eb0cad 0x2e1c0b1828915f1 0x5c4954d558f6a) (w 0x24ae4eb80150026 0x19324ebc6d717fd 0x19ca5ffc5590b52 0x2436482887f121a)))) (q (q (q (w 0x35de46683d50f51 0x1ea43d283c7163d 0x34a62b38d289aff 0x13a6c0c6691161) (w 0x279a6c1c36106c6 0xf040324287850e 0x279e18783c1877e 0x29a26c2c2530d75)) (q (w 0x364e5228a711a32 0x1ab231fcaf30c7d 0xf0c1c64d998d82 0x367e1e888cc9b37) (w 0x133a6d0c2d10eb5 0xc126d1c4cd169a 0x16126d5c6730ece 0x26c0754dad818a))) (q (q (w 0x316a6d8c117022a 0x2f7a6d9c2dd0686 0x25d43374db58bf2 0x36f62a184750e6a) (w 0x10aa6e2c1350bc1 0x25245804dcb9a3a 0x17bc3cd4dcd964a 0x37463668bdc9b9f)) (q (w 0x151a6e9c8d30a8d 0x1b5c3cd4995932a 0x375e36286709bab 0x176a6ecc1350725) (w 0x148439a4ddb89da 0x32c18a45158a2a 0x377e1cd879c9bbb 0x1ed26f0c70f0f69)))))) (q (q (q (q (q (w 0x251a6f1c70107ea 0xaca4e7caff139e 0x180c3cf42af855e 0x4da6f2c3ad0567) (w 0xb6c1814de78032 0x37ae36d87a49bd3 0x2ef2232c4650909 0x6fc0f24ded8c12)) (q (w 0x20626f7c2350466 0x71c18746d18da2 0x196c5f98671072e 0xd044c34df18d8a) (w 0x37ce0f381c4930f 0x18346fac3ed0f6d 0x37e623084869bef 0x2eda6fdc01b0059))) (q (q (w 0x28c2c24bb786b6 0x1ed41488c869bfb 0x3742700c70f1bff 0x381623a8e038bf2) (w 0xfea703c2db0649 0x31465f43fb8d9a 0x1ada704c35f0b62 0x2e342634e0b84a6)) (q (w 0x38361e187ac971b 0x3142707c1c103c1 0xcd40e98d4916b2 0x36d632c8db49a93) (w 0x1e72708c7e71a21 0xd7c1894e138742 0x385e3058ba69c2b 0x386605783370605)))) (q (q (q (w 0xb24aac3a112a9 0x17a431c4e1b8032 0xccc61e4e1d8c12 0x2fb600a8bec987b) (w 0x2825c7cc2b171d 0x5c4974e1f8172 0x24be61580150026 0x5400980171149)) (q (w 0x27c0724e219856 0x1e60e0807881cb 0x6ea232c52908c9 0x1db46c341bb84c2) (w 0x115e22b88a084c3 0x20ca294c34f1859 0x20402948338076 0x22863308c0c80a7))) (q (q (w 0xe9a4ccc5331331 0x196c6cc43a7867e 0x30b603e8d5e981b 0x7da001c7af0005) (w 0x9c27d41f785de 0x74601381d089f7 0x2f7a02ec7af00b9 0x1dc3954bdf8cb2)) (q (w 0x54c03247298e52 0x1b1c5dc472b9856 0x260e35389828d8f 0x7da001c2ef0005) (w 0x1b044de41f78f5e 0x18de1a18636937b 0x2fb202ec20f00b9 0x2fb61538bb99856))))) (q (q (q (q (w 0x8d26afc04d0465 0x14242434d99809a 0x1294711c4cb099a 0x5c009891e9c4b) (w 0xf72713cc2b002a 0x2f6c2ed4e2982b6 0x148c28182d29c57 0x158c0e68b129c5b)) (q (w 0x36c06681169627 0x374632c8dd0819b 0x12ba717c6590cdd 0x26ca257cc2b0026) (w 0x4da4d9c33b07c2 0x267c1fd4e31813e 0x285c53389d9148a 0x2f543cd499f94d6))) (q (q (w 0x28c41718a2e93b3 0x15642da864c9c67 0xa5428d87109c6b 0x21e43db87b30b9e) (w 0x1c4638189068a37 0xe320dcc1b9047d 0x134459e4e3784f6 0x38ee1f787ba9c73)) (q (w 0x8c257ec47515f9 0x17e45ee4e3d83fa 0x48271fc6c50cb6 0x2e243af4e41812a) (w 0x390e6158647034e 0xc9a722c26d010d 0x1cd2723c3ef05c6 0x148c4e94e498a6e)))) (q (q (q (w 0x392e1b58cbe93a7 0x39366158229009d 0x1d6c29b86bf1061 0x1a643b148318ec2) (w 0x39460d486549c9f 0x357a729c17b0bb9 0x1c0c51d4e558d32 0x396609683929caf)) (q (w 0x2be430686110c09 0x9a44018b1911e2 0x1c2c33889d7029a 0x196c5f986c517ca) (w 0x18160c18e5284d3 0x1d3e328874f0c9d 0x1772478c1791c61 0x13a412b4e31824e))) (q (q (w 0x1f9c6a744e9803a 0x1f745eb4d4f86ce 0x35dc3d24e539856 0xa8c12a4d779856) (w 0xaa72dc6bb0d6a 0xae6158013002e 0x16142c485a90905 0x52441283b49cbb)) (q (w 0x147c0b582650842 0xa4c1088301060a 0x321c33f8321064a 0x2d245868867110a) (w 0x74c33989011216 0xc9619a81ef0cb2 0x37221dacb9316a5 0x176a210cc2b002e))))))) (q (q (q (q (q (q (w 0x2e4e615806509c2 0x372661588cd0d6d 0x265272fc5f917c9 0x377a0ccc6390332) (w 0xf024cacdc11a3a 0xfa454043c19856 0x18a46324e6195d2 0x371a632cc2b0c4e)) (q (w 0x7926e3cc2b002e 0x196c6eb4e6384f6 0x399636d86b89baf 0x399e2b185651515) (w 0x2332456cc2b1159 0x30ac47948cd9856 0x196615806491e7 0x13a025cc2b0095))) (q (q (w 0x30ac585404f9856 0x2c766158b1c9617 0x2c7a1e7cc2b079d 0x30ac62a4b1f9856) (w 0x2e266158b8898ab 0x5a375cc2b0dd5 0x30ac00940179856 0x5661580148027)) (q (w 0x15024cecc2b1339 0x30ac4d045419856 0x2f5e6158bd69343 0x31ba20bcc2b082d) (w 0x30ac5cd4c6f9856 0x2dde6158b769737 0x35ca006cc2b0019 0x30ac6bf4d739856)))) (q (q (q (w 0x279e61589e69aff 0x367a6c1cc2b1b05 0x2d7c5664c2b9856 0x1c5c38c801296bf) (w 0x39a6123838c9b3f 0x196c5f986c51671 0x39ae3ef8d7e9673 0x192736c7cf1afd)) (q (w 0x39c61e38e6f878a 0x39ce1dd83b900c9 0x5273ac7510ca1 0x1b945cd4e77849e) (w 0xc3a372c7a90f4a 0xe8c5884e7983b6 0xe0417482eb074a 0x2d644a743a3870a))) (q (q (w 0x195c0bb864c929f 0x2c461e28cc882ef 0x99c6aa81471081 0x31d42158aff17c6) (w 0x21061d488ab128e 0x176c09684e500c9 0xf240324b598bba 0x9cc1c64d558796)) (q (w 0x39f624d85929cf7 0x228a73fc5ad0b09 0x544984e8196e6 0x396a741c0170026) (w 0x217440e4e8589da 0x1d6413c80869d0f 0x63c6c842798ec2 0x4c00b88ea9b23))))) (q (q (q (q (w 0x3a2e14d875e9d13 0x1ad2746c3fd071d 0xb141154e8f89da 0x3a4e4b1837e9d23) (w 0x260274ac3a11c26 0x1b924c0c98b0d82 0x31465c47cf8f9e 0x33fe08d8cfe9d2f)) (q (w 0x36b274cc1df062d 0xbac4964e9b8b36 0x2f2e2ac8bca9d3b 0x119a71ec1db1c79) (w 0x132623d84c90a06 0x18fa74fc5611551 0x1782750c99d1712 0x15da751cbd118b2))) (q (q (w 0x2d1c6d4857d1626 0xb4434682329627 0x3a9e202844e9d4b 0x1fac1bd4ea9858a) (w 0x3a2600a8e8886f7 0x1c1e0f687070cf9 0x852728c7eb1ca1 0xf6a755c1d3067e)) (q (w 0x106a756c06100c6 0xf0472c4eaf854a 0x1adc36e8b891cb3 0x194272899c9d63) (w 0x4b40ad83929d67 0x5341328da49d6b 0x1cd43ce879b0a7e 0x1c46e342658e6e)))) (q (q (q (w 0x3ae61e380649d6f 0x76414082210389 0x12041c5812d00ca 0x1a7c34e8e2b17a2) (w 0x2f4275dc6270eea 0x1eb275dcebb070e 0x1db475d4ebd9ce2 0x2bbc60c8ae09d77)) (q (w 0xd7c0654ebf95ce 0x2aca760c30f062a 0xef43fa4ec38c42 0x2bb2762c7ad0f4a) (w 0x2b94763cadf050a 0x3b1e1ef8ec69d93 0x3aec1ef8d851d91 0x13ac7638ae49d93))) (q (q (w 0x14d2763cebb1d92 0x2ada764cd850e52 0xf7c67a4ecb9106 0x1a3c76486210c0e) (w 0x2f6c01885090972 0x3b1c75d801d090e 0x3b3610581c49d93 0x36c40164ecf8ee6)) (q (w 0x10d421c83fd094e 0x1dc03a828105ae 0x290c1fd8a5c85af 0x27d44e48a2d15b6) (w 0x3b460e78aac9393 0x3b4e5588ab51392 0x2b7476ac7030f71 0x272276bcae915aa)))))) (q (q (q (q (q (w 0xb6c19249c99106 0x28ac52d8a41064b 0x27164e289f315b2 0x3b4a4e4c9c91dad) (w 0x161416b81dd0ee6 0x1dc425e84bf0d36 0x176c26e848300ca 0x3aec1ba801d0032)) (q (w 0xe1c3d6812d0716 0x3b1c764876f17a2 0x26244ba8c7093e7 0x2b4454a8ae315b6) (w 0x220e55888831483 0x2ad2638c3611cf1 0x27244e248839106 0x19416b81dd0ee6))) (q (q (w 0x12fc34d84810b0a 0x185c6c28883097a 0x27cc30386210a56 0xdd400c83df08d2) (w 0x1eb4096838b1d76 0x3b243b78bd1070e 0x1fc43af42d79d8e 0xff43c049c9810e)) (q (w 0x14cc03b87ad1392 0xe1c31086170c4e 0x1a2c34c85e10bb6 0x2f6c01880630a12) (w 0x27ce16b801d090e 0x744f986950061 0x7744f349f385ae 0x16141b78db101ae)))) (q (q (q (w 0x10440328403035e 0x1f563ea864c86df 0x12fc34c877706de 0x13742918483097a) (w 0x1d400e8627160e 0x2b7a1b7cbd1025a 0x351456b4b919722 0x3b1e5768ebb95be)) (q (w 0x120c3458ec987be 0x742ed84dd09d6 0x3b4e16b89f306de 0x10d621b84350ebd) (w 0x181c76bc3df0f6d 0xb5c1b78ed995da 0x28921b7c9f31da6 0x19cc4c18a3b03a6))) (q (q (w 0x289648289f398be 0x176c303862119e9 0x120c2828b071da7 0x741ef836f0d2a) (w 0x2f6c2f042d785ae 0x3b6e09b85e086df 0x6400e848700c2 0x3b7616b807517b6)) (q (w 0x1eb276fc349061d 0x198433e4ee1879e 0x35261d08d489dc7 0x1612772c2dd175d) (w 0x4dc5e84ee7897a 0x7400c848300c2 0x29ba774c07505ae 0x54c09b4eeb81e6))))) (q (q (q (q (w 0x299c0e78a6a9ddb 0x3bac777c0f314e2 0x2f4477685849dd7 0x3ba425e80750032) (w 0x3b6a16bc2d71dba 0x5ec2ef4edb8032 0x3b6e76d8edd8306 0x181c774c7b715d9)) (q (w 0x3bce3f5875e9de3 0xad437a839b1245 0x29c45718a8715d2 0xad65168aef15b6) (w 0x121c5ed80611db5 0x17451f4923803a 0x3b6e15086b680bb 0x1be45564ef58552))) (q (q (w 0x136277bc7b51562 0x26240f789011692 0x2b6c5718ae914ba 0x29f277cca2d15de) (w 0x3bee56a8ad3137a 0x3bf60e78d4515b9 0x3bf477dcefb1445 0x2b846a28ad89dfb)) (q (w 0x26f45414efd9dfa 0x2bb45728a2915be 0x1a2c3478693137b 0x104c6c28ec89dff) (w 0x2b9a764c183002a 0x3c064b58ae10d82 0x181c781c7b71df1 0x3c147068df29e0b)))) (q (q (q (w 0x3bfc764869b0d2a 0x9341ff8413081a 0x176c0c18015171e 0x2f6c01880631b0a) (w 0x741ef8469090e 0x712491c92305ae 0x3b261528df3849a 0x3ba277fc7c70bb5)) (q (w 0x1145c54f0787be 0x4dc7514b8b8a86 0x7400c848300c2 0x3bb47514f0980e6) (w 0x6478484bd0b0a 0x5477a80731246 0x176a784c2d70c0a 0x542098c591db2))) (q (q (w 0x3c2e78482d70c0a 0x1a543af85090905 0x3c3e0ee82809e1b 0x31c4350848100ca) (w 0x1dbc00e87831e1a 0xcd41d48c5a9e23 0x2b6c543899105b6 0x1edc5218a5d145a)) (q (w 0x37344c44f13938a 0x1edc5218ae9150e 0x37343db8aee9b9b 0x1dbc7888f130d2e) (w 0xaa41ef84691e16 0x10341ff829b0542 0x176c303812d06ea 0x3a8c1c387ad18b2)))))))))) (q (q (q (q (q (w 0x248c30280150826 0x5477a8f0905ae 0xc216bc2d70c0a 0xf62230c4b908c2) (w 0x1d7a1ecc06100c6 0x142424449238a12 0x6c4a94f098976 0x2bba785c0310912)) (q (w 0x73c5724f119312 0x26446da8ad09e27 0x2a9c54a8aef15b6 0x25ae4b5879c9323) (w 0x45a78ac7b71321 0x27e04f80e51dda 0x1f0c34586951d8d 0xaa478483df0ebe))) (q (q (w 0x3c5e0398f0b0536 0x2c9453189491bbd 0x21643b54f198cde 0xca40894859975e) (w 0x21409b88f1013a 0x1dfc316865702a2 0x12f42ed8f090fde 0x2f6c2f08f0b097e)) (q (w 0x1cc03b8d01082a 0xca65ed85db0f8e 0x3c0a25fc09d1dd9 0x340634787ef8d36) (w 0x1f1c19484051db2 0x181c1ef84691e2e 0x2f6c2f08f0b0bb6 0x1f0c3d2432980e6)))) (q (q (q (w 0x3c0e3bf862c9ddb 0xca42ed8eed1db1 0x3bb420a877317b6 0x3bb65ed85db0652) (w 0x3bb43d284330f59 0x196c70243298652 0x2a545778ae915a2 0x121a702caa715c6)) (q (w 0x254e00b801312a6 0x3c5e5838eed8bc2 0x24fc7774f1b97b6 0x1a54347869b156a) (w 0x188430b8ef106a6 0x3c2c25f89530bb6 0x3c6c20e841906de 0xdbe5ed8edd07be))) (q (q (w 0x254e5ed8edd1e2d 0x3c1c777c7dd0f49 0x254c20c85db0c0e 0x3b7416b832906de) (w 0x1a34763432997b6 0x18543bd8f1486df 0x254e3038cf50c0e 0x3c12783c6951de1)) (q (w 0x3c1c778868f0d36 0x2a0a4a9c46912a6 0x254a783ca590666 0x17842ed83870f5a) (w 0x2f6c1ef8413081a 0x7bc26c44138652 0x1a6c00f84211c42 0x2d246e386950d1e))))) (q (q (q (w 0x2374362897b1202 0x5c0098e270062 0x11a42088b071256 0x371a210cbdb1dba) (w 0x3bc471544d98026 0x5a4a9c42107be 0xf7c34a80311da6 0x254c2108bdb1dba)) (q (w 0x3b4e16b83290826 0xc278bc77312a5 0x340630384691a02 0x185c3b787ef1e29) (w 0x181c78b8d01002e 0x10844a98ed31c56 0x3b7416b83df08d2 0x104e209832917b6))) (w 0x104c2f083870f59 0x194c32917b6 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1008898684031033397),(2,118211795427476),(5,15089733908562725355524),(6,9445872513348911407301),(7,1711436585125978189),(8,856711333598659331853942218834),(9,113261375897747),(10,113261375938718),(11,113262785314974),(15,1080970574069645424),(16,106663500726277),(21,626469297404112141561766363294),(22,810733705035423890),(23,12080996517),(24,116561655931074),(25,106663500726279),(26,145140366901257),(27,120410282172570),(30,106663500726289),(31,106663500767378),(32,53173055019998260636781322765676822569),(33,109414427410578),(35,145138219417609),(36,145140367032329),(37,13423018121),(39,11275534473),(40,13423149193),(41,14462675240287337824262),(45,15089778950057228369924),(46,9150666023435076329513),(50,13691617436),(52,14942214005766452543494),(53,14698496159),(54,106663500832914),(55,106664373272722),(56,113812473921682),(60,102266259726501),(61,118211795820740),(65,1004420374849577106),(66,864779649745649816),(67,864788446912544936),(68,1067476271016558792),(76,128149162370373057381564435),(79,4381461043700678010813453266247816),(89,10182981046451145187346),(100,1080978823360118984),(101,954848893111279762),(102,35893517129199707563795977033854673032),(105,93696436745360302324047897),(106,1252017190694215698),(107,98966449619093),(114,100065961246871),(115,963857191877664914),(116,963870386017198226),(117,963870386419851410),(121,1144037462735388731),(162,93090424349585941761245209),(167,130869614444426742494085140),(177,8523096095),(178,14056855885013754445856),(182,11437553313642615029791),(185,963870386621178002),(187,77379554463061318086918296),(202,9334926305739763105938),(203,10625612834976808796184),(204,32154284995056160575826414059606857065925531795460),(213,1080969475564863656),(214,1008894837821505688),(215,1008911880453079196),(219,1342104577746755623),(220,10994736877532027912235),(221,1342132618984276011),(222,128451984121095870547787811),(228,1342130966160039973),(231,69827377897575),(232,188186834760201105790816354310),(235,10773132750418941878306),(240,94569275629730),(241,98967322140834),(242,98967590576290),(243,98967590600869),(250,10846928735012546469922),(251,1080956278068961333),(259,1035923583082487970),(260,1035927981128999074),(261,1035927981531660455),(262,1035927981531652258),(265,69826572509246),(268,6166585413865649138679527527186440),(284,4612100382032457539620),(304,2039934),(306,4237642504136405637113980894198707373828341764),(308,34714633592138496593140000773602784295535186591748),(316,633898146676441610717519790248),(322,69826572542014),(323,69826572066863),(329,886454532439454422123831173156),(343,18776927656597554358921924727409786884),(344,139104395993276),(345,1711436583582269469),(346,5152356033651507408378877432889470),(347,11215908654132681343016),(348,11216124826914795126824),(349,11216124835161333678124),(350,11216124835161333661736),(361,1080987069898670284),(362,851282594758877330),(363,8707912661913830940835),(364,1008921229322191048),(374,119988027662287466500734994),(399,229253677752355),(402,2515273827054778924394453972156422),(404,71335257482948741307080895),(424,77380144857966262831554733),(427,792320012116377257676477235225),(439,76775940216085681225932862),(444,12765570287955625025562),(445,8892344072205176938656),(456,71637525696216612669448346),(462,9445818456959042117839),(465,427415423581759406123752360328824545656836),(467,11363487112521276825641),(469,208915598417965),(473,1541621604640814286542195166150660),(474,31132348864494847419252744),(480,112162871140533),(487,139101912703165),(492,1135019818925662394),(497,959374484850303128),(504,69825901322319),(508,1582186424452580546205703156662278),(509,2535581006037317224051904484605958),(522,1144019871287689398),(523,140754468716763),(538,72846562344924367744917689),(554,208915598319661),(555,1459212463790161989),(556,15532428756830967447572),(559,124825206806384765433315395),(560,128107333345477),(562,126457461932231),(566,14056689230934203318292),(572,11953868503918762827842),(577,112163609419970),(578,1035941177416278210),(579,116561924366530),(580,116561924391109),(584,1468216364308684866),(585,1468229558850871362),(591,963883583378350274),(592,1035945575865450695),(593,1035945575462789314),(594,1035945575865442498),(595,1121502422638174372),(597,17),(599,113261375897751),(607,102265185853589),(612,8560212598639050645640),(617,118211795853513),(620,136353267695774),(627,986402131136774339),(628,7637866384454172639403),(636,11363464596172608577555),(637,210470662604424519479910858758),(650,1657386792527847503),(651,8523489359),(653,4605276765550311644441555680910001317462802438),(660,869295345141883030),(669,1531274456948449348),(670,12986944728738533318729),(672,1071985916682657955),(674,8265069193209423577184),(675,12396716465226540220488),(676,12396716473473078771788),(685,873790697559441448),(686,9335065933273479258269),(687,9187383865151929393302),(693,14757800629119163580434),(697,486442641329111076),(721,136903761068104),(723,1153058407294771353),(744,1711436585461260333),(758,1531273906789957709),(770,14698406047),(777,237713202851774099552966148102),(794,16710942774),(795,29319587400939201322360857),(799,8781713157804047007941),(818,1612349146650714147),(819,16710549521),(852,9777116656828877504516),(853,13624737989),(867,195720250826797),(868,16711991398),(869,4237314471934653280185028529401894961879760900),(872,117269973957713831009583108),(882,140754468872373),(884,138554573168874),(885,1071985916682657962),(899,13208350698567593484329),(904,572015983460884535),(912,1062978720179642575),(916,1144046262788374758),(917,112161730027669),(921,118761551651016),(924,767592345487607778782000635945),(926,981897982089142466),(935,8892398120349648748704),(937,42208100647479886865194521586801508512),(949,237501088940082),(968,130305551278274),(999,140204713058485),(1002,9408924968812025675984),(1019,14351864145614343290884),(1020,3984938119419493163028),(1021,14499438098204019703812),(1022,1769969080590188548),(1023,14647012050793696116740),(1024,14794586003383372529668),(1025,14794631044877875544068),(1026,15089787958356128956422),(1027,4612194985665668808784),(1028,231454446207012),(1029,3615976216347537866788),(1030,3514709),(1031,3547457),(1032,486442641329258546),(1035,3252489),(1036,14315015698961427202052),(1037,77378373754336014710841499),(1038,14610163604140780027908),(1039,14794640053176776130566),(1040,14942204997467551956996),(1041,124825206662251983023669283),(1042,14351918195407746891782),(1043,3416427),(1044,14610172612439680614406),(1045,127243058301481241373081635),(1046,126034132481866612198375459),(1047,72844901930781155104465056),(1048,5192893617573409530845895238336604),(1049,14462675234789779685392),(1050,3252501),(1053,3252503),(1054,9187564034978299257016),(1056,69787045954232404243156014271750520836),(1057,3514649),(1058,3186971),(1059,1711436584052023325),(1062,14351972259497553444882),(1063,1711436584387567645),(1065,233103042428978),(1066,231453774987314),(1067,235302065684530),(1068,309514631529470910843974991898),(1069,1724210330074572507794143667339268),(1070,3252517),(1071,3252519),(1073,869297544567750809),(1074,3481897),(1075,3547433),(1076,3186987),(1077,3219755),(1079,792320013149539043741066928153),(1084,3383643),(1086,3416373),(1087,3449141),(1089,42208100627673148689583894513616404548),(1090,3547445),(1091,2629943),(1093,3449143),(1096,3547447),(1098,3383611),(1099,3416379),(1101,3416411),(1102,9445746397715736567961),(1103,12175256455500821782597),(1104,1612358492768493638),(1105,1711436585126076507),(1106,1035934577795940454),(1107,118761551667401),(1110,1139541013624758459),(1111,15975173135897138233376),(1112,229254751731762),(1113,3219787),(1114,71032472549158379721228440),(1115,3252549),(1116,3187015),(1117,1765453939715137602),(1118,3252551),(1121,3481929),(1122,3514697),(1123,3187019),(1124,3318091),(1126,139104127639708),(1132,927840490963058740),(1133,900826588974825544),(1134,1053948976305422442),(1136,3416405),(1137,3449173),(1139,227806659411204222243425370132),(1141,1144020968852832382),(1142,136352462291090),(1144,102265051635863),(1145,1071985916615409820),(1146,187473309876274),(1149,3615944689499939160084),(1150,3514721),(1151,69825297080375),(1153,3416421),(1154,3449189),(1155,69826370871351),(1158,15532464787827211018276),(1160,3449191),(1161,3481959),(1163,3383659),(1164,1067482319001313434),(1166,3481963),(1167,1135013769598091388),(1168,3984960641266122113097),(1169,77380144857966262630260912),(1172,3481969),(1173,927841590474686518),(1174,227055728476210),(1175,927847088032825408),(1176,117660764618898),(1177,484580037162635844347011856612615077806084),(1178,130857655943341),(1179,1058466322244468931),(1180,25692699261632521009700884),(1181,1387144423317872681),(1182,15532644931812305838116),(1183,828761848514101396),(1185,1711436584052023349),(1186,959367887847751827),(1191,13171538251021392715817),(1192,9298240007917838893258),(1194,37782916625420250870333460),(1195,227806659927713056307292815380),(1196,123709488275652),(1197,819747501359243321),(1199,76775054691294352141205650),(1201,3121467),(1202,9371954918370892693679),(1203,4169446090902021226537),(1204,76775645059171102991573206),(1205,1711499815500619836),(1206,1116998264529788969),(1208,8744621485983115149468),(1210,3023205),(1211,195720318378052),(1212,1603418372716699653),(1213,107603031895715890569510980),(1215,864793395251372126),(1216,4169459615445604016169),(1217,1603407919570575428),(1219,102763306790157804699557913),(1220,13135225823437870047300),(1221,1603343596931948585),(1222,1004404981955256466),(1223,109411956125732189210689610),(1224,628949710917721078856657993854),(1225,1612358492768493606),(1226,314474552895283151809292992537),(1227,864791192536604731),(1228,1058468521871622306),(1230,1085498367852232860),(1231,594280738954618916048625680437),(1232,8892402629444485013660),(1233,9445746396066469306528),(1234,1144050657277689950),(1235,131403384914083),(1238,1008928922883293336),(1239,1878059875398467634),(1240,1603343596932210761),(1241,96718677692073663307112473),(1243,1053942376752324662),(1245,959372835851509917),(1246,76775940211582078847090756),(1247,8560293671679284551816),(1249,1117015867520950365),(1250,623991299749885082857206480954),(1251,11437260581316170539046),(1252,2832537686050201964323873003097296572324872360),(1253,1144037465285902431),(1255,563009331411722281),(1257,123159329726664),(1259,1603350193397932105),(1260,4612172461069388365874),(1261,1585336894333091919),(1265,12544168821175362166803),(1267,918837140670292132),(1268,8744810636617775857818),(1272,77380107905920324871979168),(1273,107603032057855374236033092),(1298,127248076626593098325008452),(1299,8302034751047790223515),(1312,5152311464787409515626657137696836),(1317,69826572148783),(1319,136903828127798),(1338,104466155413658),(1349,2089281327771555914135819929124868),(1357,14056842373115293614154),(1375,1711436585461309493),(1377,76169411041232688092774554),(1378,1067456478330593434),(1383,170980635459634),(1400,136354543116441),(1401,1071986469458452675),(1402,3121509),(1403,196271215050844),(1404,14462598659850004201478),(1405,1582191371073917402547305542893572),(1406,4058770141606411051078),(1407,1711436585125814325),(1408,1711436585461358645),(1409,69826370822199),(1410,869299194237984922),(1411,140202431078602),(1412,140203504918735),(1413,130305752391836),(1414,3383607),(1415,209464213651524),(1416,1139539911093215405),(1417,32522202690702315815118458071993455016525422444548),(1418,1062978719374139562),(1419,9445818456959042003104),(1420,14499483139698522718212),(1421,1582216129875072045039775274549252),(1422,16980517057),(1423,139104396091548),(1424,1878051627853299732),(1425,93695551328666912121307177),(1426,3481957),(1427,3984938122718229372978),(1428,122060489056403),(1429,120409342337178),(1430,986391685037809818),(1431,1531305793096949842),(1432,2941239),(1433,272379151208766884959312298022),(1434,140754468577483),(1435,7822248249101095469202),(1436,563010433741979690),(1437,4612181473215237333045),(1438,1630371791967707210),(1439,1630365194897940522),(1440,1071985917487964323),(1441,136903627808916),(1442,195720318345252),(1443,1603335349118509092),(1444,3383655),(1445,11363757331797856657444),(1446,1035945575865442501),(1447,1387139475112869893),(1448,72846340934460285912662152),(1449,195719982514212),(1450,13208364209366475857993),(1451,1711436584387829820),(1452,1058467972921122988),(1453,12101573072443377524806),(1454,120410080764061),(1455,1117015867520688213),(1456,2924885),(1457,6815701749346197538292087801585689),(1458,3615944689499939045396),(1459,75264524646595421894131848),(1460,15975132598552018321428),(1461,77380144655277889508679840),(1462,69825498669118),(1463,33249260510079333622497321),(1464,1400655222199984169),(1465,3416445),(1466,12544222869319833788441),(1467,1153060606049755323),(1468,118761551667395),(1469,1058466323385409690),(1470,169881123831858),(1471,1711436584052072507),(1472,1139515171880214682),(1473,77380144655278989221634208),(1474,851279295821291666),(1475,8523472958),(1476,132507057873052),(1477,107900798801655612794282009),(1478,7261637491075828389910521844654178),(1479,113262516822174),(1480,1117021365884412015),(1481,999919526887129244),(1482,1612358493171146790),(1483,196819494158374),(1484,196819964190790),(1485,139101912670389),(1486,3121493),(1487,75264524574546076341141640),(1488,138554371817629),(1489,1139516820946329764),(1490,37782326334113491792052260),(1491,69825901346895),(1492,140754468479157),(1493,11363613216609780801565),(1494,5),(1495,94905288805022433649508378),(1496,869297544769216676),(1497,77380144655278989020307616),(1498,136347965440059),(1499,959372836119945369),(1500,113261375971486),(1501,2941285),(1502,69825297129527),(1503,70124486727690471777525896),(1504,72241877839983394625495176),(1505,16040058974),(1506,123709488275604),(1507,13135613054937746448420),(1508,1139516820946329748),(1509,77380144799411770624311449),(1510,68010047216050380687458440),(1511,16711680064),(1512,14698537114),(1513,14499523693536048365572),(1514,209463542431794),(1515,140754468823233),(1516,1724175665335251888982071854546948),(1517,14228742341),(1518,563009333626634308),(1519,4612172463818167459913),(1520,230905831325756),(1521,1711436584052072501),(1522,208915598762076),(1523,12544200348022960726041),(1524,8228234256256012091538),(1525,11806208973589176557600),(1526,131405465313438),(1527,1751954682080706564),(1528,139104932995308),(1529,208915598762044),(1530,1724210337328127398455371941068804),(1531,13208332681418425950249),(1532,1711436585126076501),(1533,1711436585058926652),(1534,14698496095),(1535,9445818456959444754633),(1536,77378373745326066475860128),(1537,69825297129531),(1538,348489188809682956153051139841527734673416),(1539,13577312605488510935113),(1540,196271215042620),(1541,209464213651492),(1542,1630365194897940554),(1543,762599174861357561160967536676),(1544,93696436785893249061896230),(1545,140204713058540),(1546,572010485097439291),(1547,1071986469458370735),(1548,69826572542046),(1549,1531274456545697812),(1550,1612420071593664610),(1551,1531277205727518793),(1552,13577312605488510672937),(1553,12986944728738600329241),(1554,208915598368813),(1555,1612349146650828835),(1556,242661940067096226279310377001),(1557,1139541013624791229),(1558,193137990638882247014594314246),(1559,13208364209366475661353),(1560,93090424309049696622772249),(1561,195728975347780),(1562,69826572509278),(1563,1603340847884443689),(1564,1032507282617020698194937790500),(1565,959370086870974611),(1566,11363487116369903132708),(1567,139103321989308),(1568,69825498406943),(1569,628946084214071732560241180846),(1570,13135054675108634132578),(1571,869299194237984938),(1572,1139516821349032106),(1573,69826370871355),(1574,1657393389933281360),(1575,38388006873149807222235158),(1576,11363464597822077575204),(1577,122060489056415),(1578,1139543212782231701),(1579,3984978655114875707442),(1580,128656686538949),(1581,32644797429120939409686569),(1582,140202431037599),(1583,15705358435),(1584,2089208),(1585,255),(1586,1148554259388391598),(1587,102266795630643),(1588,3615976216347537907748),(1589,11437274092114985426982),(1590,119989023854011543407607812),(1591,1153060608599883932),(1592,1121499673456353443),(1593,923343489412317364),(1594,96718677547956825762471984),(1595,9372022455321329320094),(1596,131957302050973),(1597,15436791907),(1598,864791192536989755),(1599,11585127268431583174682),(1600,13020446866),(1601,4612194985665668710460),(1602,4612194985665668546608),(1603,196819964190758),(1604,72846562326919315621159088),(1605,13208364209366475989071),(1606,557140121141952939102823506070),(1607,123156108107928),(1608,16711843924),(1609,77378373754335464955224224),(1610,9445602264933327044669),(1611,1736788),(1612,14966317166),(1613,1058450378654703779),(1614,69826169856094),(1615,572015983461146715),(1616,1531274456545771597),(1617,855787295844130979),(1618,10920724722354997215240),(1619,116560313409685),(1620,16711860326),(1621,77379480572492335677833375),(1622,9445818464106941358256),(1623,633898146602654643770208157857),(1624,1117024664621342920),(1625,13577366650332568428592),(1626,552186547448575603512116961416),(1627,93091900048575593386844185),(1628,968391031027605652),(1629,69825498374175),(1630,3456766604104390090580079209756419800803966982),(1631,65289410679062857581273236),(1632,1711436584051974173),(1633,1711436584387518493),(1634,1067481766225600674),(1635,1071986469458534605),(1636,1058450378654703789),(1637,11437274093764252966950),(1638,23891640325),(1639,14020088499304699224117),(1640,71938096872088344611627174),(1641,1013428677374115935),(1642,71939757236704607144108230),(1643,9445818460807802511536),(1644,77378373745326615895974041),(1645,140754468479163),(1646,65289632134584929007206536),(1647,129207516225743),(1648,65289410679062857581273238),(1649,139104395731131),(1650,1531292598890307604),(1651,8633891473697612832933),(1652,1711436583985127484),(1653,9187487407804271468585),(1654,1531274456545771587),(1655,136350716567589),(1656,1139513522209980564),(1657,8892344072204908503200),(1658,139652338794558),(1659,1144037465285902398),(1660,1878054926186668085),(1661,4237620726397473052723119616992737554983862276),(1662,1703910586891928834940339568640004),(1663,15121510078609214046209153087049875460),(1665,16711860278),(1666,1144051208911831099),(1667,2064508),(1668,1153060609472340074),(1669,21103076649220553042591711637287256068),(1670,11437553315291949621270),(1671,7140240110045289810226628444880928),(1672,9445854489604351598745),(1673,1062978720179380399),(1674,1878054926387961875),(1675,15121652085187000624538223610226065412),(1676,13208440772759499759657),(1677,1927022050338174874423695622930438),(1678,3121473),(1679,14351949740946371952644),(1680,1062978719374237898),(1681,118211795779737),(1682,1085497268340744399),(1683,1878054926790713394),(1684,14647124667723489001476),(1685,1032507282617020698194937790505),(1686,13171227499348166475796),(1687,111225861386506745001287753),(1688,572019281995718711),(1689,881506398395621404264207106084),(1690,1376296),(1691,172876403910419723494068121908872589918212),(1692,572019282264154167),(1693,900818887225417780),(1694,128657827389637),(1695,9445872513348911407290),(1696,99135717566478937183559705),(1697,195717969240100),(1698,69826169856062),(1699,16913473660),(1700,37782916665954296918351913),(1701,1117024657506918494),(1702,72542707243241762295095399),(1703,1121528812863496361),(1704,93091900048575592447320089),(1705,118479416146543790858043398),(1706,112163139592373),(1707,16711483432),(1708,1071986469458256035),(1709,69825095778335),(1710,11843079942089057124372),(1711,70125113957525223174881433),(1712,1896074272699867186),(1713,9187564039926101582008),(1714,16644759606),(1715,16712073328),(1716,25692699261632521009700889),(1717,1603340846676647972),(1718,1387139475112747028),(1719,14899961883),(1720,94908868180439524536967218),(1721,139103993340097),(1722,2031847),(1723,140754468823221),(1724,2031799),(1725,2031670),(1726,16644915299),(1727,140754468872379),(1728,1878060973500547109),(1729,136901614280841),(1730,1062978718233223331),(1731,17047691390),(1732,2080894),(1733,9371810780636921716795),(1734,534980374957140320869804416960873074049028),(1735,1835104),(1736,84627943612281336904228872),(1737,886441843551791801869598670889),(1738,128654940856372),(1739,1474612),(1740,70125113957525223174865049),(1741,1139515171880214698),(1742,2039862),(1743,1085498917607686291),(1744,77380144857966264442167465),(1745,574473699433001613256558190728),(1746,1947341606001797778061369811271684),(1747,255041340459950029028301619241),(1748,1531274456545533971),(1749,107605761446326966176481300),(1750,118761551470745),(1751,2039815),(1752,534854781291855223646099546248),(1753,32644797429122588677054489),(1754,4612172463818503004233),(1755,1117010913611210811),(1756,14757800599428658323474),(1757,263409273149499578667747555584742662513949741519257604),(1758,34156213174252132622835785),(1759,196271215050812),(1760,792320013149539043741067051033),(1761,1603350193733214249),(1762,120410080764051),(1763,1117005968963780754),(1764,1139541563380416668),(1765,14056711752231344865312),(1766,5152326321275626078111323306623038),(1767,1711436585126027349),(1768,563012082741248068),(1769,14462751801482010001480),(1770,208915598639181),(1771,195721459228708),(1772,986391685037899923),(1773,129207516225731),(1774,64080005230588764028600466),(1775,1711436585125814331),(1776,69825901084719),(1777,69826572116015),(1778,1711436583582310429),(1779,837759151493054619),(1780,11363464596172743024660),(1781,140754468872427),(1782,572010485097439287),(1783,70124486750212318741995656),(1784,14021128878653820608619),(1785,842269348727128227),(1786,69825297129503),(1787,69825498456095),(1788,116561924382917),(1789,878300893853974677),(1790,14497259541),(1791,1612358492969820207),(1792,196821105041455),(1793,4612194979067860787268),(1794,628949711139100022139682095230),(1795,11437233557519181594646),(1796,7859218298442515480729),(1797,1071986469458370723),(1798,139104060137653),(1799,94569476980901),(1800,9187564043775398912153),(1801,1711436585125765173),(1802,815244452293714068),(1803,69825901371471),(1804,93090424327065194845323289),(1805,810737553594581141),(1806,12987079853770187432016),(1807,959351393294139539),(1808,1035941175671111782),(1809,70125667485961969869537416),(1810,4706088545755149233812123208401032),(1811,1135020367473262716),(1812,9298023808193998979221),(1813,122060489261253),(1814,131956429430987),(1815,195720318345284),(1816,122060488827037),(1817,837769598329061427),(1818,9445854494552758141129),(1819,855786745148817573),(1820,1630414673927848043),(1821,572017632124297271),(1822,70126220762172394527023240),(1823,563008783803654212),(1824,10404224894390134603803),(1825,5192893617573520432040601749684385),(1826,864788446912536744),(1827,11437553315291882373142),(1828,1657439569421647980),(1829,75263602169766953224446100),(1830,101716705083529),(1831,77380144848943669944123561),(1832,72846082666532455566549145),(1833,139104932946113),(1834,72845197051658138817970329),(1835,8633886944255435137076),(1836,8080592741425252483229),(1837,8707921659766498492578),(1838,1013427027838517396),(1839,1711436585058967637),(1840,9372026958915654115383),(1841,103915929772194),(1842,9335137999664885350570),(1843,2089298664070889265111775794298884),(1844,855787295844180131),(1845,139104395993275),(1846,140204713058491),(1847,1139522868595875996),(1848,139101912670395),(1849,112163139592379),(1850,72846377827951732873371808),(1851,1058459173606678686),(1852,846777897163497635),(1853,1067457577909444781),(1854,8191327264457946112150),(1855,123709353566356),(1856,1878069771338784859),(1857,117661570023582),(1858,71335294313373298058428578),(1859,10810134324956612395012),(1860,1144027566728003710),(1861,77380144857966262831538351),(1862,869298094726373530),(1863,1071986469458632899),(1864,58337459986447837458366600),(1865,14056698240332883968026),(1866,37782916638932699019886618),(1867,968391031027835033),(1868,6936804533563641110676),(1869,118211795656857),(1870,1860040527677186067),(1871,119861129420883),(1872,8892402629445357707420),(1873,128657558904986),(1874,72846303896839356083912840),(1875,77378373727311667630825632),(1876,77378373727311667563667616),(1877,10920765254751643549704),(1878,1135019818724311220),(1879,9371810785588482990238),(1880,72846562340426815028764842),(1881,8892402629446632571036),(1882,986391134141128853),(1883,9150458854556032024722),(1884,1139522868595876012),(1885,1117021365884411966),(1886,139104060276923),(1887,9372081028507649409118),(1888,64080005230591513344573586),(1889,136354408915151),(1890,76776124715054914449703099),(1891,1144050660499308606),(1892,860290344910356643),(1893,9371999958215456333918),(1894,69519950026403812748853411),(1895,75264118557004377445662883),(1896,1035945570563235953),(1898,572015983461122110),(1899,12818833502),(1900,139654621552831),(1901,1071986469458403503),(1902,120410080796831),(1903,869298094457921700),(1904,139104060276929),(1905,1612349146919657510),(1906,11585118262331840045082),(1907,1049455824656179348),(1908,139654620495934),(1909,628949711139082007739427618984),(1910,542281817876404529559518953630),(1911,139104932954305),(1912,139654621552702),(1913,72846562344933714600403120),(1914,129758144225455),(1915,1080990368768450622),(1916,5152356033651507408373378666446916),(1917,594281949503797045160649211972),(1918,5111761502069724743879867973009470),(1919,140202431037631),(1920,138554573144173),(1921,9371954918370355634334),(1922,42208100627673148689579373319655292990),(1923,1116998272918429749),(1924,128107333427397),(1925,7822320315492702863515),(1926,5192913425520954092845508001808560),(1927,71333560148283137287602339),(1928,13135225833340722462788),(1929,1117024657507065959),(1932,64684394101187414426419265)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2466517,get4 s2466517 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2466517 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14142318ee70905 0x3a8c0bd84bf0bb6 0xb62210c3290827 0x10823f7c4bb0a12) (w 0x1c0c56c44218f8e 0x34060798a6c92a7 0x1e3c219831106de 0xf7c3f7875f086a)) (q (w 0x25246ef8a8286df 0x1dc62c85da886b 0x2d0c25f8ea29da7 0x18b43af87f11e2b) (w 0x19143af4f178fde 0x12fc2c24f1b8c86 0x3c6e78d8f1d9d46 0xa6c76980771e2e))) (q (q (w 0x181421084190552 0x1dc7814f178652 0x161405f806e9e07 0x1a746e684bd08fa) (w 0x37362348ebf0efa 0x373475fc5ab1e39 0x3b4c3038f171e06 0xb5c1ef8419082a)) (q (w 0x373621083290c0a 0x3c5e30386891dd1 0x104c78b87731d8d 0x104e210832907be) (w 0xdba78bc6051e39 0xaa414d8f170afe 0x1814209841d00ee 0xdbe6e684210652)))) (q (q (q (w 0x2ebe16e8895175d 0x3b4c1b7829b1e35 0x1084209841d0552 0x28e21b7c3290c0a) (w 0xd2468044139cae 0x1dcc77b8aec9b9b 0x395e1ef877d0efe 0x2ba45168b8b1e21)) (q (w 0x28465688a951422 0x29065778a4115d1 0x1dc3168f151db1 0x2e2e3028e57083a) (w 0x3b4c5c58ebf1de1 0x10841b78e57083a 0xdbe194860507be 0x191420c8f030829))) (q (q (w 0x12f435585db0f86 0x1e9425f84330b0a 0x18141b787ad1d46 0x118c038436f8652) (w 0x1dcc76c441598b2 0x10863db8e888833 0x1a7220cc4110831 0x1dc4219c7f10ebe)) (q (w 0x33d430a877b0fde 0x1dc14d806f08fa 0x106477f841b18ee 0xe1c3d6860507be) (w 0x4d420a85db0c0e 0xca41b782d71d46 0x181c31084208833 0x1e0c1a888828843))))) (q (q (q (q (w 0x11f423f80650ede 0x18b44af85330a4a 0x38823f7c60708d2 0x5c46e876f1daa) (w 0x3bc43f786171d12 0x10641ff84030842 0x1eb420a85db0c0e 0x3a8c09a8387025a)) (q (w 0xf7c194860506de 0xb741bf432985ae 0x28721b7ca6d147e 0x28a220cca4d0e72) (w 0x1765368aed00ba 0x10865338d93142d 0x30ea39cc2dd1d29 0x14ac6e247ef9aaa))) (q (q (w 0x10542ed48838026 0xaa435a44159652 0x2e2e5ed8eec94cf 0x299c5c589990bb5) (w 0x2b5a533cbdb1dba 0x2e2e5768aeb1e26 0x2bb461dcc031505 0x3bd41944cf594da)) (q (w 0x1aac25f8ee69b27 0x1ad272bc5db0bba 0x1f1c72b463f8c7e 0xb5c1948a670c0a) (w 0x4dc02f8e5a8f8f 0x371a75fc6ab0bc2 0x3afc23e80710ee6 0x299c30287c7083a)))) (q (q (q (w 0x1f1e6c982d70652 0x14cc25f8ee70c7d 0x395c3e3801317a2 0xb5c1948a670c0a) (w 0x337c009463f9b26 0x299e00988ec8f8f 0x337e1548af300dd 0x3afe34a868f0e59)) (q (w 0x5c018807111da 0x337c35a87c90a66 0x2f6c76e8dc50bb6 0x337e31f832905ae) (w 0x2d6412587c50d6d 0x371a3e2c3290c7e 0x1adc03780711d7e 0x176c12586ab0f8a))) (q (q (w 0xb5c6ed8b2916b2 0x1f16302863f0652 0x242c6d6880f0081 0x1b341fd866f11b2) (w 0x1a5434d801f0ab6 0x15141ef8e2711da 0x1e9432c8033007a 0x1aac3ba84bd1c42)) (q (w 0x24ac4978af30d6a 0x1f0c3e486270c32 0xb5c23484110806 0x364c44183750652) (w 0x337c302863f0f8a 0x17841c586ba8067 0x73c71040418d56 0x3adc34a868f003e)))))) (q (q (q (q (q (w 0x11f403888eb123e 0x220c19482d70082 0x181431f87c51b26 0x192019c03319be) (w 0xf141e38387006e 0xce31f80330f5a 0x107201bcf0117b9 0x1f9c1a8404180ee)) (q (w 0xca66aa831085af 0x28ca1c3c2a91d15 0x299a1fdc3a10736 0x7140374403802a) (w 0x15161a583128823 0x2bb2020c0750081 0x250c51f455b8f6a 0x5fc257463f94da))) (q (q (w 0xe2e1c585e28f87 0x1adc35d84eb0e59 0x1a7a3e2cef50496 0x1c9466a47c98eea) (w 0x4d447647258c4e 0x396072859291b3 0x120a495c6990905 0x185c29a492f8d2a)) (q (w 0x2b543818adc94cf 0x1be437b8ad295ab 0x1efc3af4ad395aa 0x4dc009871f058e) (w 0x17845838c5d0bb6 0x120c35180610a12 0x29b256ac7750d56 0x1b144c18b25086a)))) (q (q (q (w 0x1d462c4add95be 0x2b72579c5db1cae 0x2b763ba8aeb08d2 0x4da3eac6190fa9) (w 0x2bcc7154b078026 0x3176164875e97bb 0x1f5c5ee8c650e3e 0x304c56a84bb15ba)) (q (w 0x29641f78ec68e3f 0xf947634add94da 0x176a609ca6d1506 0x304c5764cd58d56) (w 0x29544db897699bf 0x296c3818b02936f 0x364e5378ad915c2 0x3a2e25e84bb0c99))) (q (q (w 0x45c4a281730225 0x3ade56e8aec82e7 0x3b1e4d2877d0d45 0x2b76559877f15b9) (w 0x181c5768ec70d1a 0x27246e6832e9d8f 0x18b403b8533040e 0x23c40be80190efe)) (q (w 0x17840308063131a 0x3a8a103c48717b6 0x6fc18980c7131a 0x25144af8083065e) (w 0x3ca041c77f1a02 0x25165368c130692 0x25140418dad1a01 0x1a6475b820715da))))) (q (q (q (q (w 0x3b1c25e84bb0d16 0x20e5ee871f0066 0x2c1c2948c13156d 0x1df435185e111e2) (w 0x185430b8c590c36 0x251647f8a58840f 0xb247794c1394da 0x181c4d24dcd8e3a)) (q (w 0x20c2418061040e 0x2b5a041c71f17ba 0x181c103cadf193a 0x20c3458ec795da) (w 0xcba041c71f17ba 0x1a8c1a58545043e 0x5f425f432f8efa 0x3b6675185851da7))) (q (q (w 0x30ee58e8c3b14d9 0x2f7438f860715da 0x319c71940838106 0x2f766ac806c8e3f) (w 0x177472b872b013a 0x1d7c14b8e4498cf 0x2f6c2c28c670f7e 0x1c5435a86b709ca)) (q (w 0x1a6425d84bd0106 0x5412a4e3395aa 0x1d7c31482c90d6e 0x38cc3eb87cb06a2) (w 0xcc5848ad50976 0x396a3e5c0830e2a 0x17844c68ad58032 0x18403185db1613)))) (q (q (q (w 0x1ad2719c48717b6 0x391635586a30e26 0x3b762ed8ed30bc1 0x2fc0328d5911d9) (w 0x2f40374eed818e 0x1362778c06504aa 0x1adc73b8ef1048a 0x1c646cf8dc69dff)) (q (w 0x3b7427584811dfe 0x391425e8e330b0a 0x3bb46804eff8106 0x3c0e6338eed8c36) (w 0x29b45768c4b1505 0x3bfc78186f31e23 0x12f471984810b0a 0x3c0e3e580831c8a))) (q (q (w 0x49c0988bdd00c9 0x14145848cd497bb 0x24ac34c806100c6 0x3c0e0418f031e27) (w 0x1ada050c1810141 0xe841c14f159cee 0x20c7898efe9e2f 0x177477685849dff)) (q (w 0x24ac5ed87cb17ba 0x1ac35584bd09ca 0x1b2776c0831dfe 0x2fc6aa80651e1e) (w 0x6846794f0f818e 0x340478785849e27 0x3bb43a386b31e26 0x2f6c355892b097a))))))) (q (q (q (q (q (q (w 0x20c77f806b09ca 0x2912041cf030f96 0x1f223a3ca5f07d2 0x1df44d247c98106) (w 0x176c495c6070f97 0x2bca776c69f17b6 0x1f247768ed99db2 0x1f2604186a5097a)) (q (w 0x3ada776cad30f65 0x318401886931af2 0x3c0e7838a3e9dff 0xc3a787c1cf14ad) (w 0x1f2c34e4f1383be 0x2bcc76c8607097a 0x20c3e48c611dfe 0x193c0b881368f93))) (q (q (w 0x39dc72d47cb8bbe 0x2f6c03186bb00d6 0x319a579c721090e 0x2bcc24085850d06) (w 0x20c352869f097a 0x35640324e5b8f92 0x2fc063868312be 0x396c3ba805d0b0a)) (q (w 0x12f4579877b0902 0x1f2404186a50d3e 0x1c8c0be8b0680bb 0x335435a85e100c2) (w 0x1a4c39086ab0906 0x1b344898434960f 0x2bac56b8ae5190e 0x88c110844f14da)))) (q (q (q (w 0x7643de81c503d2 0x5c437986b300da 0x395c633872b013a 0x38ac24080330b0a) (w 0x2c1c041869d097a 0x1f242ee85db00ba 0x88e12286b68443 0x319c21ac0730e59)) (q (w 0x176c27585851cae 0x2c1c1108b8a9cb7 0x88604187c900ba 0x2f6c03080631611) (w 0x384c51f4b09890e 0x23b459280bf1292 0x1b3478a866f0b0a 0x2b5c57287270cb2))) (q (q (w 0x18a45368c6515d6 0x12ec39284691612 0x1a7425e84b90442 0x1f2402e8b070106) (w 0x546a68e888443 0x12e60098e271c42 0x17458382211715 0x395a02ec0830f92)) (q (w 0x12ec5ed864f02e2 0x33542ed85dd097a 0x395c5ed42218c32 0x3bc42c247258bb6) (w 0x1c8c78a86b7048a 0x1a9425e84810806 0x185c0418af3160e 0x100e3e4805d0e4a))))) (q (q (q (q (w 0x1c8e35a82a30d75 0x17411084031715 0x12ec51344038106 0x186c66a85dd097a) (w 0xc4a02ec05d0806 0x186c3e5440386b2 0x1dec3ba862c8e4b 0x1f243908af31cae)) (q (w 0x26e04d803e8e4f 0x395c77087bf0fe9 0x1a7471984810f4a 0x1f2402e80830e4e) (w 0x178456a81368e4f 0x121c5ed806100c6 0x181c67a41378f92 0x88409b8e571ae6))) (q (q (w 0x4de02e87c90e4e 0x139431487bd18cd 0x16143d2807518b2 0x1ac5ed86ab097a) (w 0x1772110c05d026e 0x8843fa861b144e 0xf3c25e84bb0f4a 0x316427286ab0f5a)) (q (w 0x20c09b807500d6 0xb8c52c405d80ba 0x4de74381d68107 0x11242268365191d) (w 0x2aac2fc8a968443 0x1c9e0aa881a8c53 0x297a3decb4f12b9 0xa3411f47bf8752)))) (q (q (q (w 0x1cd21c1c38306fe 0x8aa133c73b04ce 0x1cb23e4c04b06e2 0x104635b8bed0822) (w 0x206e27586170bb5 0xf6a4aec9690bb5 0xd2c1874a2784ee 0x104673b841095ab)) (q (w 0x914579c2c10501 0x2c262758d20960f 0x194a5a7c0c30b09 0x2f740b887430e8a) (w 0x177a632c61b0bba 0x2982633c18102f2 0x29965378a650bf2 0x28ea67acd8b14e1))) (q (q (w 0x28f2534ca6903ee 0xc3a690ca6b03ee 0x36b26a6cd5506b2 0x1d542274d8b8b5a) (w 0x389e30a85da9c43 0x1efe1fd87bf1461 0x32a635c1ef18d5 0x38ce18a830f06c6)) (q (w 0x2b2e57385f91595 0x3522314c6291569 0x267c5184d498d9a 0x395e3b6805c933f) (w 0x310a743cedd0629 0x12fa621c7231612 0x3a8c62c8ef180ea 0x34c45174eff9dba)))))) (q (q (q (q (q (w 0x7de0fb8a3d1472 0x2b645738d3114b5 0x389c55b4a3d94de 0x185c15584b894df) (w 0x1aec39287cb0e52 0x7840e081bf0032 0x1841ec81ab1d0e 0x6ae5ed848700c6)) (q (w 0x178449f80191319 0xd743f48e8b1dba 0x395c01981ab0d36 0x121c0308bdb1e12) (w 0x1a3c34d8695097a 0x29920d5c05d0062 0x364c77e8037132e 0x70435d8c5f056a))) (q (q (w 0xf643b98e8703c2 0x1964701403780c6 0x2b6c5748aa715a2 0x2c0c21042b595de) (w 0x251c4828911136e 0x3c046c98ad30f3a 0xc42210c3971886 0xd7415a84211dba)) (q (w 0x11a45ed80370ee6 0x1a542438e570356 0x174018868f0d36 0x28f40fb899e806f) (w 0x395c3b98a6f0357 0x1a3c34d869517b6 0x3bac01b805d0062 0x1a5434d868f006e)))) (q (q (q (w 0xde72b805d0062 0x12ec0fbc78302ed 0x16ac2c280c71b5a 0xc3a15ac05d006e) (w 0x35543f4844904ea 0x31c03282b506ba 0x1742d585850066 0x297215ac0370902)) (q (w 0x2ba45168a431a92 0x1dcc0d58a7115de 0x395c234869b056a 0x1aac76e41ab80ba) (w 0x16ac2c281ab056b 0xad20d5c05d006e 0x16ac2c281ab0d2a 0xad20d5c05d006e))) (q (q (w 0x16ac2c281ab0d1e 0x35620d5c05d006e 0x396c3b8895f12d2 0x19405f81ab1cae) (w 0x17425e8585018e 0x161477f80370902 0x241a15ac4bd006e 0x2a1452d84218df2)) (q (w 0x3baa25dcad915ce 0x1a6c72b81ab056a 0x1b425c41ab80ba 0x161215ac06f00e2) (w 0x1f2e3c487259dba 0x267e55a8ed11561 0x1aac3e549b79482 0x17401b81ab0f97))))) (q (q (q (q (w 0x28f63818aac8357 0x1dc4b24a65955e 0x29be0798a6292cb 0xdc0d586950f95) (w 0x319c073403780ba 0x297c37b898081cf 0x29a46908a171462 0x1dbc01b41ab81e6)) (q (w 0x1e0c3d2403780ba 0xde02e80370f97 0x377202ec7151d65 0x5238ac3b710c6) (w 0x1bdc52b4a179be6 0x29c630c85da94d3 0x12e650b81f90971 0x2b46099861b0bbd))) (q (q (w 0x76c3948a670971 0x1a7c53882b51b0a 0x38342308f091b8a 0x118601b8bdb15a2) (w 0x2962394cd8511d9 0x319e5418ebb07d2 0x29dc55787111499 0x80c6334711955a)) (q (w 0x185c4768015142e 0x2b446e28aed0bb6 0xa8c39742038faa 0x185c18b84431de6) (w 0x6a4745838d0196 0x80c67987eb076e 0x3c243ea872900c2 0x371424384610062)))) (q (q (q (w 0x80e01b803317b6 0x2b7c3818bf315b1 0x25242ed86070f66 0xe5c5768673164a) (w 0x71c0f081c1071a 0x1ca41018d2198be 0x11a423086990faa 0xc40198bdb1b8a)) (q (w 0x18c01b8e0d1e12 0x188425c4203890e 0x318455985db00d6 0x371434f88ed03b6) (w 0x118601b8e0d17b6 0x1d4039872f1391 0x269c14c875e8973 0x38aa3eac015142e))) (q (q (w 0x1f5403b89c90a66 0x38346c284b90fe2 0x18c0308d210e2a 0x371424388ed1b0a) (w 0x260a25cce0d08d2 0x318425c4c099812 0x2f6c10184610d32 0xdc78480310066)) (q (w 0x118634186b48407 0x38ca101cd750405 0x308225cc38d0382 0x2b9c5708a850dea) (w 0x24944b58a2b15b2 0x19bc59289031292 0xe5c1db8c5f1e02 0x24c225ccd850972)))))))) (q (q (q (q (q (q (q (w 0x1a3c25c82b50eee 0x18410186950d36 0x383423484870062 0xdc0198bdb1b8a) (w 0xc54084830e8407 0x12e62c585da8213 0x80e10184bd0061 0x1941c6824711d9)) (q (w 0x28ae240858b8782 0xb1c1c6830b0455 0x76c00a824d03f2 0x76c0fe8a168617) (w 0x28ac34e4a8591da 0x28ac761830a9457 0x120402586a300d6 0x2fc2c585050bb6))) (q (q (w 0xcc6d68585018e 0x2fc47680370406 0x2a0a2c5c2030b0a 0x35d42c54a2b87d2) (w 0xcbc53887808b17 0x362c3558dc501ce 0x162c25e857f0b2a 0x29c60198203006e)) (q (w 0x3ba2542ca850d49 0x37345418a5907d2 0x186430b8607002a 0xc541db837295c3) (w 0x2bb457081e1127e 0x29c430c8a850d1a 0x16540738617065e 0x1ac6e280331b16)))) (q (q (q (w 0x120c28480630d56 0x12f401b857f19aa 0x2bb2073c2030b16 0x38542df862318ce) (w 0xcbe35184030a8a 0x1ca419781db11d9 0xedc5db432f8d46 0x15164e486a48807)) (q (w 0x100c2a281db1c29 0x16fc341862d00ee 0x1ac70684b90eea 0x1424073832f11da) (w 0x120c66a8dc500c6 0x162c25e857f0d56 0xad2073c0370406 0x1a541e080651cd2))) (q (q (w 0xedc0fb432f8902 0x7de00a824d071a 0x1f940f084a702ed 0x185c0fb82b50d2e) (w 0x335403580630a12 0x383419786ab0906 0xcc3b68d8b006e 0x16ac2c280bf018e)) (q (w 0x39c3b7820301ce 0x31c3b6832e83ef 0x3bb4520432f817e 0x3c3464980868973) (w 0x14cc34b87830f16 0x18c035862d00ee 0x12e406389ad0906 0x181c355876d1b0a))))) (q (q (q (q (w 0xcc2c2832f19aa 0x80c70681f71b5a 0x257c0738469006e 0xcbc66a876d0ee2) (w 0xdc0738e0d0066 0x80c2c280bf03ee 0x39c3c480e70ede 0x7de129839481cf)) (q (w 0x294a101cacb1541 0x295a197ca7d07d2 0x87c15544b99cc2 0x15163478030843f) (w 0x23aa0e2c2470389 0x15fe00f88dd1832 0x81650b82050029 0x1dd42bf858b9d86))) (q (q (w 0x1ac2ed81e70c0e 0x2f6c03186931b8a 0xdc07384870062 0x1054303857e890f) (w 0xe341dc89bc8aff 0x1a942408065048e 0x1866751812d08d2 0x2bb4394cd4b15bd)) (q (w 0x1a4c66a893f8c0e 0x4d43ba857f0c32 0xdc01984871d46 0x18c0f3858a890f) (w 0x1a346e288ed0906 0x3354355806b01ce 0x121e01b84870d16 0x23b22bfcdc511d9)))) (q (q (q (w 0x56c1c7458b9652 0x176412580650b0a 0x15fc35b850517b6 0x1a9425e858b0d06) (w 0x162e24380370066 0x162c34986ab08c1 0xf143d64461890e 0x1a2c3468e448b17)) (q (w 0x5409983948c33 0x344c30c846104a6 0xdc01984870e42 0x29541f48a7e88c3) (w 0x14140968064890f 0x15fa30cc5db0bba 0x1a0e01b84151a7a 0x1a9656f8c0915d5))) (q (q (w 0x251c4828eed1311 0x26264f98ad892bf 0x2a0c56b87031675 0x2bb451f8adf15d6) (w 0x91c1c683c50772 0xcc2ed861909a2 0x318401b868301ce 0xe5c352468388c2)) (q (w 0x2b8c6048aee935b 0x11846308ec6937b 0x7e415544618d06 0x15044d380148d07) (w 0xe34594827b11da 0x4cc2ed84eb0066 0xdc5ac824b0bba 0xe2435d4a1788c2)))))) (q (q (q (q (q (w 0x2844414a418bc2 0x944032815b11da 0x17640fb83950496 0x17641c740a19482) (w 0xdc019857f14e3 0x2f0c744457f942e 0x15fa02ec05d1d66 0x118401b80331936)) (q (w 0x290428280a08aff 0xdc0198a170afe 0x18402e40a188c2 0x181c035892f00c6) (w 0x3714038806f19aa 0x28401b86950d56 0x17601980371936 0x29c46e2876f0569))) (q (q (w 0xcc01b8c9b0142 0x176050876d00ba 0x2d62038cebf0d55 0xcc3d6805d1992) (w 0x56c561405d806e 0x1aac73984bd0b0a 0x39c28285d917b6 0xdc5208033006e)) (q (w 0x118605087cb00ba 0x13ac03780710d6d 0x1c4102841080e3 0x141449784eb006e) (w 0x4cc1c4827b0eda 0x2ca42ed85dd16b2 0x28401b805d08c2 0x23ac64e88a480bb)))) (q (q (q (w 0x1c63448dc511ba 0x1ecc102c703155d 0x2da2230cab70823 0x74c48582db066a) (w 0x288c51c898914a6 0x1e242c280a308c2 0x93400a87730c42 0x1a240188071071a)) (q (w 0x181c23486950d2e 0x992018cd3d00d6 0x15b44a489251a5e 0x1514592890311b6) (w 0x1b0c15a897b0d1e 0x247c00f88eb0dee 0x170c46e8021007a 0x7e69e8dc508d2))) (q (q (w 0x257c3cd8ecb0405 0x3c044db8481156a 0x5431086170ede 0xe34123824d00ca) (w 0x181c2348031003e 0x34f42f0812d00d6 0x39a430c40218eda 0xcc3d68021082a)) (q (w 0x174050803701ce 0x181c038801e8043 0x1f5200fc76d1a7a 0x1dc76740318fce) (w 0x14241ee81e70062 0x1a5c344892f00c6 0x17841c4812d00d6 0x284010801f1a7a))))) (q (q (q (q (w 0x7e02e803701ce 0x7c018ceed1379 0xe5c3b7860708d2 0x1db4050802100ba) (w 0x7e05087cb0142 0x1dc66a869b1d9d 0x31641c4876f04f6 0x176c2ee84150c32)) (q (w 0xdc02e8021003e 0x1c8c00b401f8142 0x192010c06b1612 0xde12182a31246) (w 0xf653f8bbd14a9 0x17629285330ebd 0xe32038c2430719 0xda050c05d04da))) (q (q (w 0x21c02e4037852e 0x87c14040e7802e 0x30244a941e78486 0x2b641d48a7c8407) (w 0x1aba10fc4130e06 0x1b143818901122e 0x2bac56f8ad71306 0xe3411b8c5f08d2)) (q (w 0x11a44d6803315da 0xad63bd862c84cb 0x29621c4cec3002d 0x35d413244619456) (w 0x99600f84630042 0x2aca25ec24315e5 0x99613285458c46 0x7c23180211d8d)))) (q (q (q (w 0x1eb423f8e6e8aff 0xe2403b82b48bb3 0x994035857f1cd6 0x2aca15ac01f08c6) (w 0xad476283898c2a 0x1f040f342b584ca 0x1941e282bf0f56 0x39b434e869f08f6)) (q (w 0xad431380170eea 0x4b4132806b0066 0x79e00f84630bc2 0xb44223834f1349) (w 0xb2400b42658d46 0xad63f58617089a 0xd244bb894f147d 0x2b7c5148c130d8a))) (q (q (w 0x1a345768a6d15d6 0x9963a9833104ca 0x1a6468083491d6d 0xad43a982650d16) (w 0x24ac66f42658c0e 0xb544c6815104ca 0x1ac01085e10036 0xcc00f81e708c6)) (q (w 0x118c010893f08d2 0x1eb2132c545003e 0x9942f0806b05aa 0x7c231801b03ce) (w 0x99673a864e83cf 0x7c23181e70bb5 0x1d543a28cd083cf 0x1dcc32b80650412))))))) (q (q (q (q (q (q (w 0x1a5c00e85ab08fe 0xf215ac7e50d12 0x195a15fc7b30e06 0x1f9415a8f090f12) (w 0x4b430d8617002e 0xe3215ac4630bc2 0x1ecc55b45459ce6 0x1f94164875f0de6)) (q (w 0xe5c38889bc8aff 0x191c2bf8773071a 0x18543038469056a 0xcc3b687230d12) (w 0x118c2f0812d006e 0x185c00b81e70fca 0x1c9201bc01f0c36 0x3c2c2f042b58b56))) (q (q (w 0x186c34a82b50aff 0x7c0f3803708c6 0xde0f387e50f4a 0x39cc167878b0891) (w 0x80a15ac0650fce 0xf63d9803d043e 0xf41e087830141 0x1ebc34486070c5a)) (q (w 0x11a43b882b5156e 0x1db401080370066 0x1940f3877300d6 0x118c2f0812d08fe) (w 0x397c563403d803e 0x1ecc54b8aaf0e06 0x2712050ca25128e 0xdd430380a10ee6)))) (q (q (q (w 0x11a425387711322 0x74244806303c2 0x8401e876d0d2e 0x1a2434a801f08c6) (w 0x39a050c03703ce 0x1a5c31680770f06 0x1db401b80a10ee2 0x18c00f846300d6)) (q (w 0x79c34a803d0912 0xf6647844a806f 0xde0f38bf1006d 0x2fa2050c7271319) (w 0x3b62073c48900c2 0x7c2318021006e 0x6c07381e70f12 0x118c01b81e70d2a))) (q (q (w 0xb242264037803e 0x1514121806481cf 0x12f4032420388fe 0x1a84018847b072e) (w 0x740f1876f08d2 0x9bc0f041e38c0e 0x78c1db8715071a 0x11220f1c01d0036)) (q (w 0x78a10fc38d052e 0x325401841e38406 0x78c3488367058a 0xc630384690fd2) (w 0x3c1425d81cf0971 0x1dbc0f1cef91df6 0x80e3b684690ee6 0x80c3488eed156d))))) (q (q (q (q (w 0x4b401b86070062 0x79c3b686150bc2 0x185c00b80210066 0xc600f846300d6) (w 0x80e1db835d043d 0x11a43b78eed1df1 0x1a444db42b58ee6 0x188415a869b0913)) (q (w 0x12ee3038469002e 0x1dc25ec7710c59 0xdc01081e70976 0xc400f846300d6) (w 0x5a018c1e70eda 0x6aa25dc6170c36 0x1c9c2448a110622 0x2d0c2d9878f0f26))) (q (q (w 0x3b7476c898d05aa 0x6ae23485e100d6 0x12ec231801b08fa 0x1a447768e0485ab) (w 0x12ec16a82b50d36 0x16ac76c42b58c0e 0x118c00d847d0356 0x5443c986568357)) (q (w 0x2863f4898d0142 0x78a16ac0730afd 0x1a3c2f080a10ee6 0x11a478482d50d36) (w 0x6ac15a84630036 0xad403b8073097a 0x118c01081e70066 0x1db40188037003e)))) (q (q (q (w 0x16ac132403183ce 0xde2d98dac8067 0x79c3e580310bb5 0x1a9200fc01f08c6) (w 0x28fc5758a6d0742 0x28657a8dd68063 0x164a0d5c32514b1 0x2ada0f1c043007e)) (q (w 0x154453341e78e22 0x29340f78ee2856b 0xb5650e8aad155e 0x28fa192c99719e9) (w 0x1a94244ca830752 0x6ac51444bd95d6 0x6ae4e089ef15ae 0x15fe00b81330bc5))) (q (q (w 0x188e56b88a115bd 0x192313c27b07b9 0x21cc15d464786a2 0x1c3c41242bb904a) (w 0x1a3e1d7879e8d17 0x3942073c3ff01cd 0x1c6460b46918b42 0x194c26086508d43)) (q (w 0x4b427080648983 0x119a352c5dd0bb6 0x60c26c46c3892e 0x220c59447159dea) (w 0x11862308aec8ea7 0x1ed23c5c3b91cf5 0x1be4197479395a6 0x12e63db87b30972)))))) (q (q (q (q (q (w 0x39cc2f086b10725 0x1f2e4598d528f83 0x10623eac4f500c9 0xdf2441ca4d07de) (w 0x1772452c3a105ba 0x31c2c448b38256 0xf8e1f185dc91b7 0x147449389111141)) (q (w 0x186c2ee45158a2a 0x29ac5818a5691bb 0x247e24b804291d7 0x160a491ce390bb5) (w 0x7c04284c70202 0x9943a4817102a2 0x17742ac85a917fe 0x248e41389228203))) (q (q (w 0x1932495c3fd0719 0x1fac2ac859d0c2a 0x15642ce864c925f 0x5c40a88084927f) (w 0x1fac0d48bca929f 0x147422e849092a7 0x240c5b98df088bb 0x25ee28c889e92bf)) (q (w 0x19ba4c4c12d0bb9 0x19fa4c6c4770dae 0x264600481eb0922 0x383a4d6cde51a6d) (w 0x30cc00f49b784de 0x16a42c049bd88d2 0x285e2fe8dd49423 0x143a159c3b10565)))) (q (q (q (w 0x1f7c6f54a2389ca 0xec01c867e9457 0x19fe36e8a228073 0x130251cc24b00c9) (w 0xd42520c065034e 0x15643f58a410dbe 0x299e280866e86a3 0x7b60f6870f190d)) (q (w 0x2c642ff83ad0f3d 0x29ae305860d15f2 0x29c636e801f0cfd 0xe3c1c6812d1471) (w 0x1132542c3c11473 0x1c6416483ff1c86 0x191e5c486469543 0x27243af82970d71))) (q (q (w 0x211e30188469393 0x342a565c8d10a8d 0x2e6c3d64ad9909e 0x28e45888eb895c3) (w 0x2bbe2aa850e95cf 0x151c23b84fd0cdd 0x18e40b1882511a2 0x139457744fd8c76)) (q (w 0x19ea577c6db11a3 0x2e402145138a26 0x4040428f150b06 0x1fac0a88171003e) (w 0x206c6ed87490e86 0x16a42ee8bff04ca 0x1f403f842e8203 0x28e67398a38885f))))) (q (q (q (q (w 0x3b9a579c8db00c9 0x1f02584c8db018e 0x13b436147c1825a 0xe4c0998dc696d3) (w 0x23b427582530d42 0xf045948ddb0bb6 0x2fa66358d7a9797 0xe6c3cf89471116)) (q (w 0x6e41bf4c0994da 0x21c457c81690702 0x225c6e188211632 0x2bd41d541b99206) (w 0x22245f443ab9b86 0x2e1c3da870f0372 0x1a9c4f789c1130a 0x6e6300839b07ca))) (q (q (w 0x2f2c5368c090c06 0x2bd45fc4be98c0e 0x305e36b898d1827 0x2fa65758be91545) (w 0x2fa246ccd8511b1 0x1c52468c01f11a2 0x29c45428bcb0c2e 0x1fc44e447158ab2)) (q (w 0x18c27285551786 0x272638a8ed7150a 0x27245e1cc0314d9 0x23465148a8311a2) (w 0x30044e4cb0314b1 0x1c5c38c84d90342 0x29041a882cf0de6 0x15645388d550fd6)))) (q (q (q (w 0x136438c8c5c9483 0x29b4520861b0c2e 0x1c562ac87150fd6 0x29061ff840109b1) (w 0x349400b4bcb9a4a 0x139446c813304a2 0x2f2c5428b05071a 0x8fc1c048d9876e)) (q (w 0x244444a81191322 0xe944a389410bba 0x21ac3538b19109e 0x370c36c8c12847f) (w 0x20a445e823e9323 0x8fe32c8de115f2 0x2acc305860d1b6e 0x27044c284a90c0e))) (q (q (w 0x23645368c1713de 0x234438a8acd1322 0x2bac55186a30cb2 0x13f25f4cad71452) (w 0x251c4a5890511fa 0x1ecc3db870f15b2 0x17e44f789c1130a 0x264432c8acd182e)) (q (w 0x12a43988ba7159a 0x304e47f8d6489fb 0x23645368be909f9 0x1a8c55188d10e2a) (w 0x13f65758ad71452 0x13f438ac07b1565 0x210227ec01f0d46 0x29642308c3d10fe))))))))) (q (q (q (q (q (q (q (q (w 0x2a0c4f789c1130a 0x23661f589ac91a3 0x23424d6c9471082 0x2bac244896d1af2) (w 0x39ca468ca3f03a6 0x2fa66c28c9b09ca 0x2aca468c8d11451 0x13f435188d1125e)) (q (w 0x151c0b1863c925f 0x9440094c2195f2 0x2ca45bd83950c4a 0x2da44768c33826a) (w 0x29b45e58be91566 0x1a8c468892f01e6 0x1ae227ec4fd003e 0x136427587170716))) (q (q (w 0x23b21c5c40f081a 0x1362468c5411d1e 0x234438b871918a6 0x188a497c38b1652) (w 0x241c6bd448b8916 0x2b5c56f87031797 0x30f657a8afe97d3 0x2f9423886031265)) (q (w 0x2dcc68a8983131a 0x196468c890f1206 0x147468d49338d8a 0x243c31187071a8a) (w 0x2b7c56b89ef1382 0x2b7c4998d7a8e0f 0x26144e089ef15ae 0x24ce5518aeb1452)))) (q (q (q (w 0x2f2e3818bcb1505 0x1c1a62ecadf15ae 0xdd4491890f1a32 0x2b5c56f87030cb2) (w 0x24ca383c2070c0e 0x7c35184fd0e2a 0xe4c0998c7689fb 0x23b464d8d590716)) (q (w 0x2d641e2824b1bb2 0x2e5c45e84908e2b 0x22c448988290ac6 0xb8c444888d0e1e) (w 0x19640f78c6b120e 0x2a0c38a8a6d1aca 0x28a44f789c10952 0x2da4566860d0c16))) (q (q (w 0x181c5158ab3003e 0x2acc03d8aa3163a 0x15d40cc4715803e 0x21f447e8305074e) (w 0x11dc3868889111e 0x7bc16d89071996 0x261452c84610356 0x2a0c5518ad713de)) (q (w 0x666514896d03a6 0x2b340cc838b15cd 0x1e5c25487311456 0x28fc1ba8ad70e2a) (w 0x1a8c00f8aef15c2 0x349426c41ab89fa 0x6645738183081a 0x28fc0d58e6b159a))))) (q (q (q (q (w 0x12a4398837515c2 0x1c5400f8aef0f2e 0x2f0c3518ad709fa 0x2b5c27e87151506) (w 0x66627e8b1d0d46 0x300c03283c514d9 0x1eb4541858902b6 0x2bbc38a8199163a)) (q (w 0x13f400f8ad70d46 0x6645e58ade8333 0x66627e8b1d15ae 0x6ae5f48b1d1505) (w 0x2d621c5c60716b1 0x58431e43898712 0x7b45d38c2082c3 0x2c6448888fd11a6))) (q (q (w 0x305c4c889471296 0xe245668bf90bf2 0x27044c284a91546 0x4ec35f865913de) (w 0x2b5c5148aeb0716 0x30f454143898d46 0x2c2451f87c1186e 0x1b7c5c486dd0712)) (q (w 0x28a456b86a30e62 0xe2657581990d7e 0xe2462e841f0e0d 0x30221c4caeb1452) (w 0x29b41a88a830372 0x342c11f41b98c0e 0x182c3068c171322 0x12a455181b9159a)))) (q (q (q (w 0x19644f789c1130a 0x6e63038a6d15d6 0x6e4584810101e5 0x4ec5368a290c0e) (w 0xf2c60089448203 0xe846d941b994da 0x16dc50681b9147e 0x28a456b81a719e6)) (q (w 0x8fe5368c031506 0x234c31e8ba70a8d 0x26444a58b1911fa 0x19645fc85f9182e) (w 0xd445848aa286a3 0x2b3407981b9030e 0x4046018a83047e 0x1cc45c486dd0276))) (q (q (w 0x27bc4c286a30952 0x1d2435f8a2915ae 0x2bac0cc873f0e9a 0xe2456e838914da) (w 0x66436d81aa8203 0x77c14041018202 0x6661df82cd0496 0x1920d5c5570cfd)) (q (w 0x139435d41b99cb2 0x4b42f1423f8372 0x3494350857e86a3 0x13946c2438989da) (w 0xe9e0ac86528717 0xf2e3f581a116d5 0x11de1b281a908a1 0x88a27ec047096d)))))) (q (q (q (q (q (w 0x206c09880131b3e 0x1f1c06540138bba 0xf2c23b8b07062e 0x18c1ac87eb1aaa) (w 0x4c60ef82cd00be 0x7660ec82490501 0x376c63284bf1cb9 0x267218bc0630bba)) (q (w 0xf2e2768467183a 0x3a122a3c7191e29 0x151c00a4575803a 0x19fe71885479a4a) (w 0x36e2383c4551031 0xe141be881f0282 0x6d464387b10e1e 0x1da42b2885b0366))) (q (q (w 0x194c0a885dc8283 0xe16355858882a3 0x2a3238ac1df1d81 0x1c244f589b504d2) (w 0x1b144918ccd0e06 0x2dcc481856d0c0e 0x1c2628385da84d3 0x123422f851909b5)) (q (w 0x231c49682e10fee 0xacc0e688191a3e 0x23b222fc4750cb2 0x6ac032867f1166) (w 0x37640ec88ec8357 0x1a2c3da41d98496 0x18344278ad91032 0x1b7c0cc44db8c16)))) (q (q (q (w 0x181c33fcb590333 0x5d453a468b8202 0x1d0c3a281330ca6 0x2b344768d590a8e) (w 0x1d361c485f91652 0x15f42bb80b117e9 0x238c4eb8b128f83 0x1d345f18947120a)) (q (w 0xb340ec83b91506 0x27bc4e0898504b2 0x2a4423a8ad70cb2 0xe2451f81010d32) (w 0x240c4708b128e9b 0x243c6ff47c788ea 0x2064412870f0f8e 0x1f1e32c84550566))) (q (q (w 0x251c48288e31625 0x17e46da87c70db2 0x1964305860d182e 0x1d345ac47c788ea) (w 0x1d2c0a88b888e9b 0x2b343a681518e92 0x181c3458a3f0f8e 0x2b5c4f789c1130a)) (q (w 0x2bac08086991522 0x1bcc625468b9546 0x2a0c00988ed1ab2 0x4e5368ddb0262) (w 0x14841d181690281 0x6cc0da8c870f62 0x4a098c85b0ac6 0x2c0a009c1010c0e))))) (q (q (q (q (w 0x296413888f30de6 0x164c2e0877f0212 0x17742ed88f108ca 0x17c0ef80131566) (w 0x29b430381010d32 0x7c0d540138d16 0x2d1c09885768213 0x24144718911112a)) (q (w 0x1b6426d89471282 0x196460b85f91b6a 0x15d4084413188ea 0x4c456686070026) (w 0x2a8c3458a6d05de 0x2b5c34c8a9115d6 0x83c4c289c113de 0x2b340a885c30202))) (q (q (w 0x83c2e182ef0262 0x27bc4e089850c0e 0x40434c8a9115ae 0x1a2c5368aa315d6) (w 0x5a44f181228027 0x347c42a88990706 0x170c22f81cd11be 0x11d435386591382)) (q (w 0x21a442282dd0742 0x27bc15989851032 0x22142b883068213 0x19cc480890b125a) (w 0x19643cf86010212 0x29b416e83a108ea 0x180c0588c1a8213 0x158c0e687ff103a)))) (q (q (q (w 0x21544eb8b470aca 0x4244a3890511c6 0x27bc53682dd0cb2 0x2c3a084c9851382) (w 0x28fc08484550db2 0x2a8c23a868b0026 0x196408086991522 0x136a009caeb15ae)) (q (w 0x285c4f789c1130a 0x2094387855a8213 0x23b2098c8191a16 0x18c6ac84330fde) (w 0x6ae6db855a8283 0x190437985370281 0x4c40c881ab0bfe 0x244447e89d70796))) (q (q (w 0x4244a3894b120a 0x182c3068e97141a 0x77c00f8acd1566 0x17c36f82cd062e) (w 0x27bc4e0898504b2 0x2b5c32c86991522 0x4c33f8a6d15d6 0x2bca084c1010c0e)) (q (w 0x4242ed8cd509ca 0x4c30381010d32 0x7a465c87c88213 0xc0c6658ab30146) (w 0x3c1c420887f1116 0x9ec16d8a8308c2 0x76452c83970772 0xb3400f892f0712))))))) (q (q (q (q (q (q (w 0x181c34c8b590dbe 0x2bac4f789c1130a 0x17f426d4141947e 0x27bc4e089850c7e) (w 0x21c40e4419194da 0x1c3c09f8069060e 0xfbc5818c7f114a 0x4c46bd82dd0742)) (q (w 0x2b5c4f789c1130a 0x183430582590d4e 0x22544a3887f159a 0x251c48289d71282) (w 0x1b7c18b8acd0322 0x1a64548860704b2 0x28fc56b86590202 0x1afc74a419194da))) (q (q (w 0x93c341854707be 0x13644768719058e 0x13ac03281270256 0x376c2ed811909ca) (w 0x29b416e81910bba 0x4c0848a3f0282 0x4e57586070202 0x184c5a482911325)) (q (w 0x260c28e816f1202 0x11d46da8afd1d76 0x2bac36289ef1382 0x42656b8adf0e06) (w 0x77c6a68ad508c1 0xc2a0a0c063077e 0x3a5c395804b09ba 0x176c2c4813311da)))) (q (q (q (w 0x5042ee86a50c32 0x1ed455983df1652 0x50656b87030c0e 0x29b40c8cb031af5) (w 0x50656b87030282 0x246c40c890513ad 0x6dc59c86af0762 0x2bd422a41ab8d8a)) (q (w 0x21c40d541b38d8e 0xa440b78069104a 0x188c4c987b50a3a 0x26141ba8269121e) (w 0x196454889ef1382 0x2b7c0d98ad70e06 0x14743e584d68357 0x247431186ad0f6a))) (q (q (w 0x11ac4a389491222 0x29b40188e1308e6 0x2a8c0a08a3f0356 0x2b7c36287030212) (w 0x2a4457586590026 0x170c4e089ef15ae 0x29c2009c1010d32 0x355422440318aae)) (q (w 0x42616883590fd6 0xe0a0a0c2f90af5 0x30cc55941ab839a 0x2a1436e81d991a2) (w 0x1ecc3db86f307be 0x93c5da8a6c849f 0x18540a888d0849f 0x5461ef8ab31866))))) (q (q (q (q (w 0x2b346da86bf03b1 0x2a8c5758a9102a2 0x7fc5dc415187be 0x12c13d85510456) (w 0x6840d480650c8e 0x1fac2278449034e 0xd3c16886990062 0x238c058857c83b3)) (q (w 0x250c36c89470262 0x2b3460b85f91b6a 0xfcc5418a5903b2 0x5445368c0311fe) (w 0x1ecc3db86f307be 0x11d45d3824f147e 0x2a445758aa30cb2 0x26144e089ef15ae))) (q (q (w 0x4c600981010d32 0x7c3558b5d1711 0x389c355895882a3 0x40434c81311566) (w 0x2e242768b5c83b3 0x93e2a088d111da 0x60470f85bf0b01 0x30cc4b2875302a2)) (q (w 0xf7c12781351652 0x1a643d987b70de6 0x76409880130202 0x29b40098c128263) (w 0x4c1038ab30262 0x4ac11180648027 0x2f742a384d911da 0x13942758deb0e86)))) (q (q (q (w 0x1b6c6ed85dd0bb6 0x3af2098c0130c0e 0x1d443d241518db6 0x1b6c00f81511446) (w 0x4c600981311876 0x8820a8ce6b0025 0x11843f083bd05a2 0x17746a283df0efe)) (q (w 0x54456f8ad71566 0x4e08080130262 0x4c53687030321 0x4e0988adf15ae) (w 0x2b5c00986071939 0x8aa009c13115be 0x32a080c35903be 0x34cc45841318032))) (q (q (w 0x11320a8c90310fa 0x24020c8ce7307fe 0x3a8c2c441d9922e 0x1e9458f8c5502aa) (w 0x14d2103c7a91bd6 0x1c6472142218e7e 0x88428742238592 0xb74496422189ba)) (q (w 0x966150838e849f 0xcd468c8151121d 0x9a616d865903a6 0xc2e3a583a7163d) (w 0x8fa009c01315d9 0xe2a11fc1e10382 0x3a743fb43178dba 0x36b21c4c8191a3e)))))) (q (q (q (q (q (w 0x23c059438b8b62 0xe9e62a87a48747 0xefe55881cf1569 0xf2e0ab81590621) (w 0x3a42017c02f0455 0x3c4c03243f383f2 0x117e0098b8a8867 0x288a29ac1df00c9)) (q (w 0x2e6c3d1855b8aa6 0x69465f45759aee 0x16fe2db835f0182 0x233400f85750f59) (w 0x185c30d802a8aeb 0x6e45ac82a104a6 0x184570805f15ce 0x4b448c81b88057))) (q (q (w 0x3b7427681948373 0x233437181b90176 0x2f241e687ad0dc2 0x2ee1ac8ba303b6) (w 0x14345a4848b098d 0x19c403289010aa6 0x2b5c32c81c703be 0x17066258a6c8917)) (q (w 0x2ff477646198786 0x188e0ef80650a0e 0x1702320cc79061e 0x35dc3fa85750056) (w 0x2b9437c845f0d3a 0xae5418ad70026 0x122c03286450e11 0x1a7434f81df044e)))) (q (q (q (w 0x1ea45728adf0d82 0x4c22f87ad18f2 0x2b5c2308d44844f 0x89c56a448b95be) (w 0xc4a113c0130d3e 0x186411345759dba 0x117c5418ad70df2 0x4c572802b0916)) (q (w 0x141c3118574844f 0x1e941e18b9b07aa 0xd2c11387f50f52 0x117c34f802b0916) (w 0x2ec320402b8026 0xac1e683590f5a 0xae22f80130d3e 0x291205dc8cd0f59))) (q (q (w 0x89e63e8a5f120e 0x196437c89bd1719 0x122e3d6845e8697 0x186c26c82510725) (w 0x17040968b590c2e 0x117c24588cd0dc6 0x4c5728ad70df2 0x15d43fa87a88aeb)) (q (w 0x15d60098a8308be 0x7c2ad8e710b81 0xd544e446198df2 0x6940ad8a6d022e) (w 0x16dc30c88cd115a 0x17021aac6f9009a 0x22b43d246198df2 0x15d41aa87f50c32))))) (q (q (q (q (w 0x1a7456b8ae51506 0xd5622f80130d3e 0x11822bac9111325 0x2b5c6a28ab30efe) (w 0x2aca1aac35515be 0x3aa425746238b4a 0x268c30b861b1b62 0x6a42db8bcd0982)) (q (w 0x19061b2804d0fc6 0x17842ee8bdb1969 0x23c4089464585a6 0xf4427285e11dba) (w 0x191e3d683bd079e 0x30c0a98b7b0c89 0x23340d18117022a 0x13432346458dc2))) (q (q (w 0x1a7c22f835506ca 0x1914009869d0b4a 0x19041b2804d0b4a 0x1a7c34e845f06aa) (w 0x832322cab30026 0xd2a14fc29f0386 0x303448d89051222 0x16942ed84d11c5a)) (q (w 0x2b7c77686071566 0x2b5c57286f90c8a 0x1a7c02683550c82 0xd2e22f80130d3a) (w 0x3a8a1aac4e51885 0x1864541464181ae 0x1eb46b98e710c8b 0x2b9434e801f0ab6)))) (q (q (q (w 0x156e22f8ad70026 0x16745ac855d0c89 0x23343718ab30c2a 0x2b9422f869d0ab6) (w 0x1e922adcad70026 0x156c009845f0fea 0x122c1aa83ce8abb 0xd562ae845f0026)) (q (w 0x1864245c8ad0f51 0x157657287f51506 0x2dec2f08a410721 0x2f9a1c8c12d1566) (w 0x249446f87350c66 0xb743d98cf9125a 0xa0c0d88afa8c33 0x49c09584d911da))) (q (q (w 0x18342ed85dd09d6 0x27044c286070c16 0x1ecc3038ddb13de 0x29b430c85630aca) (w 0x1afc37c86590722 0x35c64c85dc8363 0x2acc37c85970b0a 0x30ac0d883919546)) (q (w 0x2b341aa88cd0aba 0x28fc22f869d0ab6 0x2b941a58a0d0056 0x193a0d8cad70026) (w 0x209c04289251c92 0x13442ee8c0d0266 0x1b0471386150b3a 0x2acc30a898906ab)))))))) (q (q (q (q (q (q (w 0x170456f8ad70df2 0x156e56b86f91506 0x1cd40e687fb00a5 0x159452587b30f6a) (w 0x21546b08925168a 0x303448d8827120a 0x143c53684d105ba 0x1eac1e783bd0aa6)) (q (w 0x2844551855b0fc6 0x1be432c89c1130a 0x143e56f86c115ae 0x7341488d8d00a5) (w 0x1b1c5ca87b50e6a 0x238c4888925168a 0x303448d8827120a 0x261430385db09a2))) (q (q (w 0x1b0437c89ef1382 0xe461c88c9d159a 0x117c34e801f0a1e 0x28340158a3f15ae) (w 0x2b940d88adf0696 0xd542e0450f8026 0x1be434e8ab31506 0x31e45728adf15ae)) (q (w 0xd2c00981b10a1e 0x1f8c303841686ab 0x6c4394845f06aa 0xe4456b43558026) (w 0x28340d8835515be 0x2b940158a3f0696 0x1622009c0130d3a 0x1434283802b9dba)))) (q (q (q (w 0x1ea43d283c31736 0x4e0098aec8363 0x194a010c4ed0041 0x1ddc009434b834e) (w 0xe460e989d086ab 0x29621aac3551565 0x6d41c4445f98d6 0x158c1bf837d027e)) (q (w 0x15dc2be86d90ed2 0x238c23a8b471b6a 0x24144c68941112a 0x19642fc879f128e) (w 0x143e5c48d248713 0x2fda0b8c171097d 0x2b5a2adcc6b1662 0xb2c223445f88be))) (q (q (w 0xca61ac83288abb 0x17060ba817f0229 0x263a30cc4eb12a1 0x191626886338cc2) (w 0x299a323cbaf1281 0x55403244ff89fe 0x1eb2341c27b0cff 0xf84749468b98f2)) (q (w 0x1a7e171839b1bbe 0xd52384c335147d 0x1c0c54a47298eda 0x104c521473f951e) (w 0x8161028ab68827 0x16ac01981710b09 0x1dcc16a40338bba 0x11d44c189011692))))) (q (q (q (q (w 0x2ad45578a97040a 0x1dc40198aad1512 0x1ca41aa86970d2a 0x1d0e23a89f282e3) (w 0x1141f7833d1809 0x1dcc48782d48e93 0x1c0c079835d12be 0x1ca40b8877114c6)) (q (w 0x29da0b8c3550d2e 0x1c0c53181711896 0x1dc455783550ee2 0x1ca41aa8d8706aa) (w 0xd5436483551a8e 0x1ca626d8cfa82e3 0x12cc04084751352 0x2064278c25096a))) (q (q (w 0x19ec4ea870d1635 0xd52259c03917ee 0x26ac26d44b58ee2 0x200c42881970c76) (w 0x245447e89e11882 0x278458d4197909e 0xe40f684b3091e 0x12ce6208a1d0cb2)) (q (w 0x18a44278c25032e 0x1a5c481897913ae 0x25bc25941978cb2 0x213c612879b0dae) (w 0x65c48784db8c52 0xe941c441978d2e 0x7b46e183ef1b76 0x310450e8a97149a)))) (q (q (q (w 0x25e44eb89e10072 0x252c482891111fa 0x196434b8197128e 0x20401d87288073) (w 0x114314884f184a 0x25e44eb8a1d13c2 0x240c5b988c511fa 0x1964555890f122a)) (q (w 0x136c555403b8d2e 0xcf444140818d2e 0x251c4458a1d149a 0x2aac01c803b0102) (w 0x1dcc34a8a890d2e 0xd5425a8a63083e 0x26ac1c48a968073 0xe6c1f2896f13c2))) (q (q (w 0xe45448aab14ee 0xd5434a84b514c6 0x36c40bf844a8073 0xee0d485b9022a) (w 0x2814040c4750e91 0x2a2450e8a97149a 0xd746aa87730076 0x9920cbc7e500a2)) (q (w 0x30a2132c1a90b72 0x28dc16e83a10686 0x99450e8a97140a 0x3882132c6590d2e) (w 0x45432a8db102fe 0x1441b481a90b72 0x136e3f286950d2e 0x1a5c0cb82651511)))))) (q (q (q (q (w 0xd5434a87710062 0x65e1aa877114c6 0x34545a38de503a1 0x222436b890316e6) (w 0x156c6358f19091a 0x2a5c53b8a4d08ea 0x196450e89e11356 0x1dc43b981971512)) (q (w 0x1a5c0b880390d2a 0xd543b88a6306aa 0xcfc16e8c288073 0x5c650e8a77146e) (w 0x244c6e1884f0965 0x2224446890316e6 0x1d2419e84730832 0x25bc5268a0507de))) (q (q (w 0x1dcc01b8aab143a 0xcc3b6869701e6 0x298c1aa87e70072 0xd5434a87711512) (w 0xd8c2d98172806f 0x221c6354173818a 0x29dc5268a0510de 0x1dcc0b98aab143a)) (q (w 0x1a54531805101e6 0xcc3b880370d2e 0xce1aa876d0072 0x361c0198d4706a9) (w 0xd52019c3550eda 0xefc01980378d92 0xe63b68ab68067 0x201a019c3550066)))) (q (q (q (w 0x1dcc1aa41738d9a 0xd543b88032832f 0x7462d585808067 0x99656986f515c5) (w 0x10d219fc3bf156d 0xa94106441980ea 0xcd41a189fa886b 0xce01980368967)) (q (w 0x29322adc7d90dc9 0x1bd653b8ab70842 0x12d47298ab10ee6 0x12d61aa80330ab6) (w 0x1ca65748ad311d5 0x1bd23a6c7dd1751 0x65c394874d0ee2 0xd54019855b096a))) (q (w 0x12d637c8c7c832f 0x29bc01bc197006d 0x1bd647a8576832f 0x19645448dbd1555) (w 0x2f5c35f8265152e 0x1ca63988eef0fba 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1008898684031033397),(2,118211795427476),(5,15089733908562725355524),(6,9445872513348911407301),(7,1711436585125978189),(8,856711333598659331853942218834),(9,1144050660432199899),(10,113261375938718),(11,113262785314974),(15,129758010237125),(16,129758144454851),(21,986405429940093114),(22,810733705035423890),(23,55617229322867031479206024),(24,8892389117548641870029),(25,9298208478321528496314),(26,145140366901257),(27,76775386764217276029157557),(28,16711860350),(29,42540346742246319529917885509111324808),(30,633893007081312119729664778392),(31,106663500767378),(32,1144028117624897718),(33,109414427410578),(35,145138219417609),(36,145140367032329),(37,13423018121),(39,11275534473),(40,13423149193),(41,14462675240287337824262),(45,15089778950057228369924),(46,9445818463006825767088),(50,13691617436),(52,14942214005766452543494),(53,14698496159),(54,106663500832914),(55,106664373272722),(56,855787295844196525),(60,102266259726501),(61,118211795820740),(64,42540184240299690940110951484863356953),(65,136351656140851),(66,864779649745649816),(67,864788446912544936),(68,1067476271016558792),(76,128149162370373057381564435),(77,106663500767381),(79,4381461043700678010813453266247816),(80,209465354575908),(89,10182981046451145187346),(93,139103993036956),(100,1080978823360118984),(101,954848893111279762),(102,35893517129199707563795977033854673032),(105,93696436745360302324047897),(106,1252017190694215698),(107,98966449619093),(114,67103352950434545473380504),(115,77380144655277889911382176),(116,963870386017198226),(117,963870386419851410),(121,1144037462735388731),(128,58337349310489194053025928),(132,72846082585455016682102953),(152,954852741670437013),(155,1541591888941272553707278082113540),(160,102761830983068566870712357),(162,93090424349585941761245209),(167,130869614444426742494085140),(168,126034132639500296744484900),(176,106389051217826614904086559),(177,8523096095),(178,14056855885013754445856),(182,11437553313642615029791),(184,4340911078564403486816849935958075),(185,563012083211010128),(187,77379554463061318086918296),(200,77378779596215884910551200),(202,9334926305739763105938),(203,5152308988907331043996432405577896),(204,8892389092256921264297),(213,52178243255081260602010120081843200026),(214,1008894837821505688),(215,1008911880453079196),(216,1153060607526346933),(217,68726657818669),(219,1342104577746755623),(220,586854611093765351191451369629),(221,1342132618984276011),(222,128451984121095870547787811),(226,842268249215500451),(228,1342130966160039973),(231,69827377897575),(232,136904298897604),(235,10773132750418941878306),(236,2974053),(240,94569275629730),(241,8191327264457073377426),(242,98967590576290),(243,9371999958215456981174),(246,1612358492499599401),(250,10846928735012546469922),(251,1058450378587398298),(257,77380439803184168775884975),(258,1144042962574762087),(259,1153060609002791125),(260,1035927981128999074),(261,1035927981531660455),(262,1035927981531652258),(265,69826572509246),(268,6166585413865649138679527527186440),(271,77378373754336014912389295),(272,4888637661641823158758130237096132),(273,633898146565729629324275212449),(275,864793395251372142),(284,4612100382032457539620),(287,584378731015118026148848926885),(295,1860040527677186101),(300,846779546028302490),(304,2039934),(306,76775645036653097404719207),(307,1657386792661942317),(308,38387342839913744695730217),(316,633898146676441610717519790248),(322,69826572542014),(323,69826572066863),(329,886454532439454422123831173156),(335,126456052408487),(343,18776927656597554358921924727409786884),(344,139104395993276),(345,1711436583582212125),(346,72846562295390820097409222),(347,11215908654132681343016),(348,11216124826914795126824),(349,2271823013599736708748040867020806),(350,11216124835161333661736),(351,8633941017688607088734),(361,1080987069898670284),(362,108207494967681381460934766),(363,75264524673640661775818925),(364,1008921229322191048),(374,119988027662287466500734994),(389,633901773564603450791548403901),(395,8892389109850718036131),(399,229253677752355),(402,9371810782839703068731),(404,918840439003750548),(407,8486367065098930667583),(415,1144052859925086311),(421,9445746397715199697053),(424,999919527357014173),(426,136355080093915),(427,792320012116377257676477235225),(439,94909827262577441050689562),(444,12765570287955625025562),(445,8892344072205176938656),(449,6369414459848786694579663816376346),(450,117111613096084),(451,9445818463005819003055),(452,170158299238519165949625360481938172854276),(453,117111478722713),(456,92362533806097),(462,9445818456959042117839),(465,10182981076687983411221),(467,1153060609002545301),(469,563006582632587305),(473,1541621604640814286542195166150660),(474,31132348864494847419252744),(479,1135039061855035495),(480,112162871140533),(485,101167217778845),(487,139101912703165),(492,1135019818925662394),(497,8191340774156578226328),(504,69825901322319),(505,58337459986447837324140680),(508,1582186424452580546205703156662278),(509,864790092890742843),(513,959372836052836505),(520,1053959969072537694),(521,9371999958213174616116),(522,8634076146023091626146),(523,140754468716763),(524,1144046262788341919),(528,572019281995767863),(535,1441187619047669777),(537,7527118359970660556956),(538,1035932929870848162),(554,208915598319661),(555,1459212463790161989),(556,15532428756830967447572),(558,1468225710895726663),(559,93700901641122295193231401),(560,1144050657680343103),(562,126457461932231),(566,14056689230934203318292),(571,77379554359467530467483801),(572,11953868503918762827842),(577,112163609419970),(578,1035941177416278210),(579,8633941017688607113279),(580,1116998272784769085),(581,1153060608734486715),(584,1468216364308684866),(585,1468229558850871362),(591,963883583378350274),(592,1035945575865450695),(593,1035945575462789314),(594,1035945575865442498),(595,1121502422638174372),(597,17),(599,113261375897751),(601,819738698890780713),(602,7084369449263221760059),(604,76775645018617812804952158),(605,1013432526403297454),(606,76171477274750967472357444),(607,102265185853589),(608,9445782428162425692320),(612,8560212598639050645640),(617,118211795853513),(620,136353267695774),(621,5050916748836432516157463646879897),(627,986402131136774339),(628,7637866384454172639403),(636,11363464596172608577555),(637,210470662604424519479910858758),(638,99141657449598617896943640),(639,195719647174733),(647,1085496717511090332),(649,13208364209366475874383),(650,38387564223372725196677199),(651,8523489359),(653,4605276765550311644441555680910001317462802438),(660,869295345141883030),(666,918833841128644764),(669,1531274456948449348),(670,12986944728738533318729),(672,1071985916682657955),(674,918840439607877802),(675,8892393622247377756318),(676,12396716473473078771788),(685,139104932995253),(686,58337681405931763935813792),(687,9187383865151929393302),(693,14757800629119163580434),(697,486442641329111076),(698,1896085269292834854),(703,67103463590368790980288686),(709,139104060137645),(721,136903761068104),(723,1153058407294771353),(735,8301940156211544694937),(736,7969853728537095381128),(744,1711436585461260333),(748,76473265913203121821540508),(758,1531273906789957709),(770,14698406047),(777,237713202851774099552966148102),(780,76171182144862937220243660),(785,136354006114457),(787,9298023808193998921884),(788,1135030265762709597),(793,13355951675504417628234),(794,16710942774),(795,29319587400939201322360857),(799,14020642490993509113948),(800,8634062623128440471701),(802,13356357002219727183975),(803,14056981968208919961626),(818,1612349146650714147),(819,16710549521),(831,112162871017627),(833,112162870960283),(837,1139542662825083037),(839,1711436584051974189),(840,72846082666531905810735257),(847,4612172442925231693850),(848,1085497268340482223),(850,999919526887252140),(852,9777116656828877504516),(853,13624737989),(865,968384984049549507),(867,195720250826797),(868,16711991398),(869,4237314471934653280185028529401894961879760900),(872,117269973957713831009583108),(882,140754468872373),(884,138554573168874),(885,1071985916682657962),(890,3615976216347537866802),(899,960756323050346804231322861572),(900,1116991667460038697),(904,8634112172070995935359),(906,64080005230593712703373458),(911,102266796671027),(912,1062978720179642575),(913,129758144315567),(914,986407079945781434),(915,9445602264933326889115),(916,345768926677929688278348454294143625994343),(917,112161730027669),(921,118761551651016),(924,4612172441275964235802),(926,981897982089142466),(927,9371999941715869622344),(929,881484038617951225741583229001),(931,7084387493899240202298),(932,42540184240299690497366575717697265689),(934,139104932602037),(935,8892398120349648748704),(949,237501088940082),(965,1067459227311104173),(968,130305551278274),(969,1080992568865447998),(990,1387207645035118597),(991,864793395117137981),(992,462799306858620840592785710223284575977476),(993,113262516879511),(994,5152326321881675633140641840980141),(999,140204713058485),(1002,11544002637),(1019,14351864145614343290884),(1020,3984938119419493163028),(1021,14499438098204019703812),(1022,1769969080590188548),(1023,14647012050793696116740),(1024,14794586003383372529668),(1025,14794631044877875544068),(1026,15089787958356128956422),(1027,4612194985665668808784),(1028,231454446207012),(1029,3615976216347537866788),(1030,3514709),(1031,3547457),(1032,486442641329258546),(1035,3252489),(1036,14315015698961427202052),(1037,129207717552335),(1038,14610163604140780027908),(1039,14794640053176776130566),(1040,14942204997467551956996),(1041,124825206662251983023669283),(1042,14351918195407746891782),(1043,3416427),(1044,14610172612439680614406),(1045,127243058301481241373081635),(1046,126034132481866612198375459),(1047,72844901930781155104465056),(1048,5192893617573409530845895238336604),(1049,14462675234789779685392),(1050,3252501),(1053,3252503),(1054,9187564034978299257016),(1056,69787045954232404243156014271750520836),(1057,3514649),(1059,1711436583582261277),(1062,14351972259497553444882),(1063,1711436584387567645),(1065,233103042428978),(1066,231453774987314),(1067,235302065684530),(1068,309514631529470910843974991898),(1070,3252517),(1071,3252519),(1073,869297544567750809),(1074,3481897),(1075,3547433),(1076,3186987),(1077,3219755),(1084,3383643),(1086,3416373),(1087,3449141),(1090,3547445),(1093,3449143),(1096,3547447),(1098,3383611),(1099,3416379),(1101,3416411),(1102,9445746397715736567961),(1103,12175256455500821782597),(1104,1612358492768493638),(1105,1711436585126076507),(1106,11585118262331840045098),(1107,118761551667401),(1111,15975173135897138233376),(1112,229254751731762),(1114,71032472549158379721228440),(1115,3252549),(1116,3187015),(1117,1765453939715137602),(1118,3252551),(1121,3481929),(1122,3514697),(1124,3318091),(1126,139104127639708),(1132,4237314471934125865728464889664266245305843716),(1133,117111143178397),(1134,123709756268698),(1136,3416405),(1137,3449173),(1139,227806659411204222243425370132),(1142,136352462291090),(1146,187473309876274),(1149,3615944689499939160084),(1150,3514721),(1151,69825297080375),(1153,3416421),(1154,3449189),(1155,69826370871351),(1158,15532464787827211018276),(1160,3449191),(1161,3481959),(1163,3383659),(1166,3481963),(1167,968384434159239314),(1168,3984960641266122113097),(1169,15385584476995955048555),(1172,3481969),(1173,869298094726373546),(1174,227055728476210),(1176,117660764618898),(1178,130857655943341),(1179,1058466322244468931),(1180,25692699261632521009700884),(1181,1387144423317872681),(1182,15532644931812305838116),(1183,9445818456959444771017),(1185,1711436584052023349),(1191,105563922063512),(1193,8892344075503443386521),(1194,37782916625420250870333460),(1195,227806659927713056307292815380),(1196,123709488275652),(1197,819747501359243321),(1198,628946084324729675706699268298),(1201,3121467),(1202,1144037465621446831),(1203,4169446090902021226537),(1204,76775645059171102991573206),(1205,1711499815500619836),(1208,8744621485983115149468),(1210,3023205),(1211,195720318378052),(1213,12175278980096028401733),(1215,864793395251372126),(1216,4169459615445604016169),(1217,1603407919570575428),(1219,102763306790157804699557913),(1221,1603343596931948585),(1222,1603350193397997645),(1224,4612149942521025634345),(1225,1612358492768493606),(1226,314474552895283151809292992537),(1227,864791192536604731),(1228,1058468521871622306),(1230,1085498367852232860),(1231,1135039062929490047),(1232,8892402629444485013660),(1234,1144050657277689950),(1235,131403384914083),(1238,38365834247411616387556796457662162761443849584644),(1239,1878059875398467634),(1240,1603343596932210761),(1241,96718677692073663307112473),(1243,11476992165),(1245,959372835851509917),(1247,8560293671679284551816),(1249,1117015867520950365),(1250,623991299749885082857206480954),(1251,11437260581316170539046),(1253,1144037465285902431),(1255,563009331411722281),(1257,123159329726664),(1259,1603350193397932105),(1260,4612172461069388365874),(1261,1585336894333091919),(1267,918837140670292132),(1268,8744810636617775857818),(1272,77380107905920324871979168),(1291,208915598680141),(1298,127248076626593098325008452),(1299,9298010295745849467036),(1301,139104396075233),(1308,8670956115125022998715),(1310,1035945570563121259),(1319,136903828127798),(1330,1053968771004227695),(1332,8855256880339204530230),(1333,4237314471934369296733670045335721765226201092),(1338,104466155413658),(1349,2089281327771555914135819929124868),(1357,14056842373115293614154),(1360,5192893616666457123424463413010607),(1375,1711436585461309493),(1377,76169411041232688092774554),(1378,1067456478330593434),(1381,14315177848892333588552),(1383,170980635459634),(1384,1013430326239125663),(1385,1080992568865448047),(1392,139104060276917),(1400,136354543116441),(1402,3121509),(1403,196271215050844),(1404,14462598659850004201478),(1405,1582191371073917402547305542893572),(1406,4058770141606411051078),(1407,1711436585125814325),(1408,1711436585461358645),(1409,69826370822199),(1410,869299194237984922),(1413,130305752391836),(1414,3383607),(1415,209464213651524),(1416,1139539911093215405),(1418,1062978719374139562),(1419,9445818456959042003104),(1420,14499483139698522718212),(1421,1582216129875072045039775274549252),(1422,16980517057),(1423,139104396091548),(1424,1878051627853299732),(1425,93695551328666912121307177),(1426,3481957),(1427,3984938122718229372978),(1428,122060489056403),(1429,120409342337178),(1430,986391685037809818),(1431,1531305793096949842),(1433,272379151208766884959312298022),(1434,140754468577483),(1435,7822248249101095469202),(1436,563010433741979690),(1437,4612181473215237333045),(1438,1630371791967707210),(1439,1630365194897940522),(1440,1071985917487964323),(1441,136903627808916),(1443,1603335349118509092),(1444,3383655),(1445,11363757331797856657444),(1446,1035945575865442501),(1447,118761551274137),(1448,72846340934460285912662152),(1449,195719982514212),(1450,13208364209366475857993),(1451,1711436584387829820),(1452,1058467972921122988),(1453,12101573072443377524806),(1455,1117015867520688213),(1456,2924885),(1457,6815701749346197538292087801585689),(1458,3615944689499939045396),(1459,75264524646595421894131848),(1461,77380144655277889508679840),(1462,69825498669118),(1463,33249260510079333622497321),(1464,1400655222199984169),(1465,3416445),(1466,12544222869319833788441),(1467,1153060606049755323),(1468,118761551667395),(1470,169881123831858),(1471,1711436584052072507),(1472,1139515171880214682),(1473,77380144655278989221634208),(1474,851279295821291666),(1475,8523472958),(1476,132507057873052),(1477,1144052860462170342),(1479,113262516822174),(1480,1117021365884412015),(1481,999919526887129244),(1482,1612358493171146790),(1483,196819494158374),(1484,196819964190790),(1485,139101912670389),(1486,3121493),(1487,75264524574546076341141640),(1488,138554371817629),(1490,37782326334113491792052260),(1491,69825901346895),(1492,140754468479157),(1493,11363613216609780801565),(1494,5),(1496,869297544769216676),(1497,77380144655278989020307616),(1499,959372836119945369),(1500,113261375971486),(1501,2941285),(1502,69825297129527),(1503,70124486727690471777525896),(1504,72241877839983394625495176),(1506,123709488275604),(1507,13135613054937746448420),(1508,1139516820946329748),(1510,68010047216050380687458440),(1511,16711680064),(1512,14698537114),(1513,14499523693536048365572),(1514,209463542431794),(1515,140754468823233),(1516,1724175665335251888982071854546948),(1517,14228742341),(1519,4612172463818167459913),(1520,230905831325756),(1521,1711436584052072501),(1522,208915598762076),(1523,12544200348022960726041),(1525,11806208973589176557600),(1526,131405465313438),(1527,1751954682080706564),(1528,139104932995308),(1529,208915598762044),(1531,13208332681418425950249),(1532,1711436585126076501),(1533,1711436585058926652),(1535,9445818456959444754633),(1537,69825297129531),(1539,13577312605488510935113),(1541,209464213651492),(1542,1630365194897940554),(1543,762599174861357561160967536676),(1544,93696436785893249061896230),(1546,572010485097439291),(1547,563003836001329229),(1548,69826572542046),(1549,1531274456545697812),(1551,1531277205727518793),(1553,12986944728738600329241),(1554,208915598368813),(1555,1612349146650828835),(1556,242661940067096226279310377001),(1557,1139541013624791229),(1558,193137990638882247014594314246),(1559,13208364209366475661353),(1560,93090424309049696622772249),(1562,69826572509278),(1564,1032507282617020698194937790500),(1567,139103321989308),(1568,69825498406943),(1569,76775645045663053291151562),(1570,13135054675108634132578),(1571,869299194237984938),(1572,1139516821349032106),(1573,69826370871355),(1574,1657393389933281360),(1575,38388006873149807222235158),(1576,11363464597822077575204),(1577,122060489056415),(1578,1139543212782231701),(1579,3984978655114875707442),(1580,128656686538949),(1581,32644797429120939409686569),(1583,15705358435),(1584,2089208),(1585,255),(1588,3615976216347537907748),(1589,11437445232199628939305),(1590,119989023854011543407607812),(1591,1153060608599883932),(1592,1121499673456353443),(1593,923343489412317364),(1594,96718677547956825762471984),(1595,9372022455321329320094),(1596,131957302050973),(1597,15436791907),(1598,864791192536989755),(1599,11585127268431583174682),(1600,13020446866),(1601,4612194985665668710460),(1602,4612194985665668546608),(1603,196819964190758),(1604,72846562326919315621159088),(1605,13208364209366475989071),(1606,557140121141952939102823506070),(1607,123156108107928),(1608,16711843924),(1611,1736788),(1613,1058450378654703779),(1614,69826169856094),(1615,572015983461146715),(1616,1531274456545771597),(1617,855787295844130979),(1618,10920724722354997215240),(1619,116560313409685),(1620,16711860326),(1621,77379480572492335677833375),(1622,9445818464106941358256),(1623,633898146602654643770208157857),(1624,1117024664621342920),(1625,13577366650332568428592),(1627,93091900048575593386844185),(1629,69825498374175),(1630,3456766604104390090580079209756419800803966982),(1631,65289410679062857581273236),(1632,1711436584051974173),(1633,1711436584387518493),(1634,1067481766225600674),(1635,1071986469458534605),(1638,23891640325),(1639,14020088499304699224117),(1641,1013428677374115935),(1642,122060489162949),(1643,9445818460807802511536),(1644,77378373745326615895974041),(1645,140754468479163),(1646,65289632134584929007206536),(1648,65289410679062857581273238),(1649,139104395731131),(1650,1531292598890307604),(1651,8633891473697612832933),(1652,1711436583985127484),(1653,9187487407804271468585),(1654,1531274456545771587),(1655,136350716567589),(1656,1139513522209980564),(1657,8892344072204908503200),(1658,9371810782839703584831),(1659,1144037465285902398),(1662,1703910586891928834940339568640004),(1663,15121510078609214046209153087049875460),(1665,16711860278),(1666,1144051208911831099),(1667,2064508),(1668,1153060609472340074),(1669,21103076649220553042591711637287256068),(1670,11437553315291949621270),(1671,7140240110045289810226628444880928),(1672,9445854489604351598745),(1673,1062978720179380399),(1674,1878054926387961875),(1675,15121652085187000624538223610226065412),(1676,13208440772759499759657),(1678,3121473),(1679,14351949740946371952644),(1681,118211795779737),(1683,1878054926790713394),(1684,14647124667723489001476),(1685,1032507282617020698194937790505),(1686,13171227499348166475796),(1688,572019281995718711),(1690,1376296),(1692,572019282264154167),(1693,900818887225417780),(1694,128657827389637),(1695,9445872513348911407290),(1696,99135717566478937183559705),(1697,195717969240100),(1698,69826169856062),(1699,16913473660),(1703,1121528812863496361),(1704,93091900048575592447320089),(1706,112163139592373),(1707,16711483432),(1708,1071986469458256035),(1709,69825095778335),(1710,11843079942089057124372),(1711,70125113957525223174881433),(1713,9187564039926101582008),(1714,16644759606),(1715,16712073328),(1716,25692699261632521009700889),(1717,1603340846676647972),(1718,1387139475112747028),(1719,14899961883),(1720,94908868180439524536967218),(1721,139103993340097),(1722,2031847),(1723,140754468823221),(1726,16644915299),(1727,140754468872379),(1728,1878060973500547109),(1729,136901614280841),(1730,1062978718233223331),(1731,17047691390),(1732,2080894),(1733,123709353795737),(1735,1835104),(1736,84627943612281336904228872),(1738,128654940856372),(1739,1474612),(1740,70125113957525223174865049),(1741,1139515171880214698),(1742,2039862),(1744,77380144857966264442167465),(1745,574473699433001613256558190728),(1746,1947341606001797778061369811271684),(1747,255041340459950029028301619241),(1748,1531274456545533971),(1749,107605761446326966176481300),(1751,2039815),(1752,534854781291855223646099546248),(1754,4612172463818503004233),(1757,263409273149499578667747555584742662513949741519257604),(1758,34156213174252132622835785),(1759,196271215050812),(1760,792320013149539043741067051033),(1761,1603350193733214249),(1762,120410080764051),(1764,1139541563380416668),(1765,14056711752231344865312),(1767,1711436585126027349),(1768,563012082741248068),(1769,14462751801482010001480),(1771,195721459228708),(1772,986391685037899923),(1773,129207516225731),(1775,1711436585125814331),(1776,69825901084719),(1777,69826572116015),(1778,1711436583582310429),(1779,837759151493054619),(1780,11363464596172743024660),(1782,572010485097439287),(1783,70124486750212318741995656),(1786,69825297129503),(1787,69825498456095),(1788,116561924382917),(1789,878300893853974677),(1790,14497259541),(1792,196821105041455),(1795,11437233557519181594646),(1796,7859218298442515480729),(1797,1071986469458370723),(1798,139104060137653),(1800,9187564043775398912153),(1801,1711436585125765173),(1803,69825901371471),(1804,93090424327065194845323289),(1805,810737553594581141),(1806,12987079853770187432016),(1809,70125667485961969869537416),(1810,4706088545755149233812123208401032),(1812,9298023808193998979221),(1814,131956429430987),(1815,195720318345284),(1817,75263454537274165730443410),(1818,9445854494552758141129),(1819,855786745148817573),(1821,572017632124297271),(1822,70126220762172394527023240),(1823,563008783803654212),(1824,10404224894390134603803),(1827,11437553315291882373142),(1829,75263602169766953224446100),(1830,101716705083529),(1831,77380144848943669944123561),(1833,139104932946113),(1834,72845197051658138817970329),(1838,1013427027838517396),(1839,1711436585058967637),(1841,103915929772194),(1842,9335137999664885350570),(1843,2089298664070889265111775794298884),(1845,139104395993275),(1848,139101912670395),(1849,112163139592379),(1851,1058459173606678686),(1852,846777897163497635),(1854,8191327264457946112150),(1855,123709353566356),(1856,1878069771338784859),(1857,117661570023582),(1862,869298094726373530),(1868,6936804533563641110676),(1869,118211795656857),(1871,119861129420883),(1872,8892402629445357707420),(1873,128657558904986),(1874,72846303896839356083912840),(1875,77378373727311667630825632),(1877,10920765254751643549704),(1878,1135019818724311220),(1879,9371810785588482990238),(1880,72846562340426815028764842),(1881,8892402629446632571036),(1882,986391134141128853),(1886,139104060276923),(1888,64080005230591513344573586),(1890,76776124715054914449703099),(1892,860290344910356643),(1894,69519950026403812748853411),(1897,122608030015637),(1898,572015983461122110),(1899,12818833502),(1901,1071986469458403503),(1903,869298094457921700),(1904,139104060276929),(1905,1612349146919657510),(1906,11585118262331840045082),(1908,139654620495934),(1912,113811936993429),(1913,72846562344933714600403120),(1915,1080990368768450622),(1919,1053962722549907605),(1921,1116998272919437369),(1924,128107333427397),(1927,8855256880340144021558),(1928,1144050657680375918),(1931,94905288791508336031121434)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2466517 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1be453b8c4b14c5 0x2ab45588729156e 0xd540cb869b0d2e 0x65e1aa87710066) (w 0x1ea41e78b350bb5 0x13ac26080c88e53 0x5540ac85df0ca6 0x1ca463983d70dda)) (q (w 0x1ea43d2830b04fe 0xcc01b81970fb6 0xde1aa876d06aa 0x3bfa064c4750de9) (w 0x16040a9801f119a 0x34fc3c785850bba 0xce1aa8033006e 0x32201bc3a11851))) (q (q (w 0x5ec22540c98cb2 0x5561888105097e 0x32e04e81530195 0x1d643b1829d0e5d) (w 0x141c2aa815389ba 0x32c1888d5509ca 0x140c0a941978b7a 0x5546aa84e50a0e)) (q (w 0x1e542ee85db032e 0x1f9c019835d0ee2 0xfbc323894282a7 0x293455b8a3714c6) (w 0x17743148119156a 0x54e3b881530ee6 0xe6c5bf896318fd 0x2adc5318a4d14ee)))) (q (q (q (w 0x54c3b985dd0232 0x1a0a0a9cab50c52 0x32c188831307b2 0x54e3b8815282ab) (w 0x2bc0cbc4591081 0x2154420430b8682 0x1dc40a9833e87b3 0x21020a9c76d0d92)) (q (w 0x27844d58a77132e 0x2bc181887f156e 0xcfe1fd8bad140a 0x1166199833713fd) (w 0x27544cd89970615 0x29744fd8a4712c2 0x28dc1fd833f08b2 0x16e42cf871f0eda))) (q (q (w 0x177219fc7e50f2a 0x1e542dc833f02aa 0x1e542cf8a970fca 0x1dcc0a980330fca) (w 0x1d84325844e82ab 0x6fc10682a7054a 0xcfe1688233046a 0x168c52680811439)) (q (w 0x2adc54b8a050103 0xcfc2cf876d0c62 0x1e542dc85b50096 0x2ab401981530fca) (w 0xcc3f287950b3e 0x9f465743fb82a6 0x6fc73181e508a2 0x13061688233046a))))) (q (q (q (q (w 0x5560aa877307f5 0x298a1fdc3431ad1 0xcc3ca859f02aa 0x28da019c1530fca) (w 0x2adc040830b06c2 0xe6c17183e10eda 0x27844d58a77149a 0x18c42dc8a0512de)) (q (w 0x54c0198c910fca 0x1f942ac864c8103 0x28dc1b08a1c82ab 0x1db455b830b0e92) (w 0x28140aa8a8908ea 0x26ac4f0896f0fca 0xb8c53b83e10736 0x5c454443e1949a))) (q (q (w 0xf841b1836b02aa 0x19640408a770736 0x2060a980331922 0x2ab20b8c76d15b5) (w 0x1dc43b98a630102 0x28dc01b8a1c8103 0x2ab453186591512 0xd741b387710e3e)) (q (w 0x324404083531c6a 0x54c3f280330662 0xcc1df80388067 0x16e46884033955a) (w 0x1dc401940378fd2 0x2062da81548067 0xce3b880331569 0x1e639180790d75)))) (q (q (q (w 0x54e22c833b13f1 0x1e521a9c36b0f29 0xd4a1f0c5b906c6 0x16ec72543538b72) (w 0x2dfc68e8dc088b3 0xcc3ec84168b3f 0x177e3608dbc8b47 0x31f220bc4170065)) (q (w 0x141c376464795a6 0x1f743238ab68a0f 0x168c3b68033082e 0x105e3b8877314c6) (w 0x1dcc53184b51559 0xe472985a31562 0xce3b88033082e 0x2aca01cc08d0705))) (q (q (w 0xae421640338066 0xfac38787b8882f 0x12d61b28d98885b 0x227a231c4630e79) (w 0x1dc27445a389ee 0x191e27b897a89d3 0xc920a9c41f02a5 0xb7478b432586ea)) (q (w 0x99633c82648c97 0x2552080c2cb0201 0xffc101468385ba 0x88e32482228407) (w 0x27a324c7e71c69 0xffc10f409f82f2 0x1fe03f82ba82f3 0x2d6210fc4db006d)))))) (q (q (q (q (q (w 0x6e403242bb80be 0x13063f584c08373 0x1b2a132c73104c9 0xea418544db8e16) (w 0x1b2648e88528617 0xb4a365c6970eb5 0xd044fd470b8a16 0x3412394c3330e47)) (q (w 0x20f239ec6070eda 0x298a3a8c3690b76 0x1d6a019c0330e7a 0x32aa044c7610112) (w 0xb4466b862d0306 0x1b2a39ec7e706ce 0x13046a746cb858e 0x13c6d144c186ce))) (q (q (w 0x16d42ac8d4f0ea7 0x1e8e2da8b168f1f 0xdb63ca877306d9 0x1f1e1b3869b0f29) (w 0x8323e4c0331565 0xa6611a82310532 0x15643ca8d831b45 0x36c23e5c7e50b6a)) (q (w 0x3c3c52d47ef8b72 0x13ac1a8850e908b 0xfa419983d886a3 0x1bcc2a043d985b6) (w 0x143e3db87b307be 0x1ed45c380931979 0xccc1ec8cbb0646 0x261c68182db07d2)))) (q (q (q (w 0x19644a388e31116 0x2ab45558a7717c6 0x27844d58629152e 0x2ad43b68ab712de) (w 0x1f646bf4093946e 0x24e3e4809310a3 0x15fa42dc99f156d 0x1db442d457f89da)) (q (w 0x220e4838d0290df 0x2ab43b68ab70df2 0x24e53b80931562 0x95a443c12d0729) (w 0x1b840dc488f94ea 0x2c420dcc1df1c1a 0x6e40f0827d0f8a 0x6e43c3830e8373))) (q (q (w 0x8fa0dcc3c31aee 0x4b44668e330f8a 0xf0c6cd8c710726 0x376211fc2530032) (w 0x1f164db81e104f6 0x227e38c82511d61 0x4cc1c983170781 0x227c7588717002a)) (q (w 0x2b4c3dc431784a6 0x22b617387fe8f73 0x156c0dc855b047d 0x64c1d684168373) (w 0x253458c8877101e 0x1c3c5358af900d2 0x1ed45c38cbb177a 0x73c36b86d907d2))))) (q (q (q (q (w 0xb9c1728c6c847f 0x105e47188550aee 0xc9c608833b01a9 0xfa43b485651cce) (w 0x1c3c414883b082e 0x1834305888b0f6a 0x8fc5fc8bbd128e 0x26ac4f0896f041e)) (q (w 0x2ab432c8a971556 0x22ba11fca4d07d2 0x2c644a68193075a 0x32ec5de8af914d6) (w 0x305c386870f07d2 0x28741d589070672 0x19643b98a4d047e 0x1f240dc8629156a))) (q (q (w 0x26ac4f0896f0126 0x29dc5558aad152e 0x8144414093956e 0x29dc5568ab70126) (w 0x39540d640938eda 0x1d8c2288bb905b2 0x1b7c1dc81330d42 0x2d642ee806300be)) (q (w 0x1a5c1b3873d06a2 0x26da0dcc7e705a2 0x23d45f3423f99ce 0xd46236879e864f) (w 0xefc1dcc7dd19b5 0x2adc55680930f92 0x32ec386807e877f 0x243c1088c8703da)))) (q (q (q (w 0xcd40f7815110c2 0x6e450e81d31322 0x1f243b98a4d05b6 0x196454b89ab083e) (w 0x2c7455a8731155a 0x2aac55b8093077e 0x2be46b68bd288db 0xa34057833717ce)) (q (w 0x1abc3da8a05149a 0x21fc48e87510ee6 0x18343058a8911c6 0x1ecc6da89471292) (w 0x2abc10286c51cbe 0x26ac4f0896f08da 0x18a45568659152e 0x24c1df8b1d156a))) (q (q (w 0x2c52236caab156e 0x24c44db81e10dbe 0x129c18b81b90f8a 0x32c3a88a888373) (w 0x8fc36283931b6a 0x80c18881b9155e 0x28dc25383b706ba 0x1f9c58e8ab508da)) (q (w 0x2a5c04987c9077e 0x24e3b68aab155a 0xf720dcc48b0f49 0x3274243420384fe) (w 0x8fe3dc832f0f72 0x291c52b89811429 0x29fa1dfca2f14aa 0x29f45198a1904d2))))))) (q (q (q (q (q (q (w 0xccc19c8a1287bb 0x132c28482d28673 0xb6c18542d3899a 0xafc19787b68617) (w 0xcbe5dd8992857f 0x2712236c1e50531 0x121e5528a9308ea 0x369a245c76907f5)) (q (w 0x241c524455b85b6 0x21a314ca8d0e7e 0xa763b18759053a 0x8ca12cc2590725) (w 0x1cf616386a183fe 0x8ca049c7710125 0xcdc618473f841a 0x2b442dc80848f73))) (q (q (w 0x142c59a86530c9a 0x1e9466d83c71ce2 0x15fa3e2c7db0f52 0x1b22bfc07300ea) (w 0x15fc0998b2903ee 0x29744228a5283ef 0x1f2609988dc8aff 0x3862422cad3120d)) (q (w 0x12c11a488385b6 0x6a42dc8650915f 0x1f1442d48b38fd2 0x1f6c0dc47c58126) (w 0x8fa463c09310b6 0x181c4638ab70ee6 0xda401d423f8f8a 0x6a43f7403b8fd2)))) (q (q (q (w 0x336c42d47c586d2 0x1fbe049823f0fd2 0xca0c8c2c10321 0x1a9403742c18fde) (w 0x2ca41268243118f 0x194c4a785dc8487 0x234614d8760849b 0x3a40c2819b1585)) (q (w 0xd4c3b98e6b1652 0x66e09987e50d2e 0x29dc51b830b1409 0x2a5c4b789e11356) (w 0x984185ca4d156a 0x1a5c1a987731cd6 0xb040cd83df0fca 0x80c1c6419b8126))) (q (q (w 0x3a0c2a8824c91bb 0x1f9434b83530336 0x24c20cdc0930582 0x2cdc0ef81db0d4a) (w 0xd4c0cd83611652 0x24c16087e50d2e 0x8bc09686268337 0xa8c5f68395071a)) (q (w 0x1c2313c07300ee 0x1c609680650406 0x189c3658cad0bba 0x12c73582c70d2e) (w 0x24c3f2869706a6 0x1bba475c2c10336 0x32b4117827d16b2 0x23ac63b8eaf0d96))))) (q (q (q (q (w 0xd4c02587731cd6 0x1cc04987e50d2e 0x23ae160819b058e 0x7e40ef8b29118d) (w 0x23ac1b08233046a 0xd4c025819b058e 0x24c16087e50d2e 0xe541288ba08337)) (q (w 0x1b2c65680711586 0x1c616386970c4e 0x1c2313c27d03c9 0x2ada038ce6b0fca) (w 0x12c03883df0616 0x66c30b861b1d06 0x1f943b9869706a6 0x1c616080931cd6))) (q (q (w 0x8cc32182a70ec1 0xb1c03883610f2a 0x66c30b861b1d06 0x1f9434b83530096) (w 0x1cba038c2c10126 0xe320cdc07503ee 0x21e043826d04ee 0xb1e30b861b1d05)) (q (w 0x2e22185c62914e5 0x128c15a42bb8576 0x2c2c00e8015056b 0x16e43264629998a) (w 0xce42ad424d849a 0x29745218a2d0752 0x2b6c5538a95150e 0x24045a482d48ab7)))) (q (q (q (w 0x1f9412646438e86 0x15443e48e82849b 0x24c16082c7049a 0x150449b806e8d97) (w 0x80c651820880df 0x194161875b0556 0x1f9412185dd025a 0x9342ab87731cd6)) (q (w 0x104c3da42038126 0x28941ee894715fe 0xc2c54b82c388ea 0xf7635f8a4d0576) (w 0x80c1ef829b0eb6 0x1f943b984870ab6 0xb040498e6b06ea 0x1d0a101c6cb00e2))) (q (q (w 0x9a4523429b920a 0x29f450c8a3314fe 0x7427885da8827 0x1dc12182ab0412) (w 0x155c784806f0ee6 0x24c594824d0eaa 0x1dc25080710582 0xe1a037c2030d96)) (q (w 0x10342ad83df07ba 0x26e44d68a3a8413 0xce42178b8712fa 0x22ac36c86c50dae) (w 0x2a5c14d82c30826 0x1d2c52686b70616 0xa84243855b0412 0x80c03783df081a)))))) (q (q (q (q (q (w 0x24c73583750fca 0x1be36580710582 0x2372101c8871711 0x80c35b42099742) (w 0xafc2ad420384a2 0xdd41018773090e 0x1c416080931cd6 0x90e03786070d96)) (q (w 0x1eda126c2510dd5 0x121c2ad82c38c0e 0x1bc12183df081a 0xb040498e6b06ea) (w 0x156a037c6cb00e2 0x1c643b984870e22 0x24c735837500de 0x1be36580710582))) (q (q (w 0x1dcc365889f03cd 0x353a037c2c100de 0x1c63f28367067e 0x1a5c26083530095) (w 0xaec3ac41e78fca 0xb1c0fb8e830aa2 0x1a9426e82b48487 0x1d6416786ef056b)) (q (w 0x323474185510ec2 0xb1c594824301d2 0x39ac3f280370ee6 0xc451c42438126) (w 0x87c30d87c48063 0x69c1108064843f 0x7c35286530946 0x8862a887e505ae)))) (q (q (q (w 0x286a15ac0630569 0x2a345248a8f04d2 0x18a415a854485af 0x323474182211742) (w 0x87c1638b2901d2 0x14412187730062 0x24c735806f03ce 0xb5c51a40318582)) (q (w 0x176a10fc29b01d3 0xb1c0cd8e830a5a 0x1aba018c0930062 0x317c10f891b0d8a) (w 0x2ab419787428337 0xaaa10fc0e9155e 0x87c0cd81e9046e 0x80c55b8aaf147a))) (q (q (w 0x1dcc54b8ab50592 0xc404981e71cd6 0x3a20cdc2c100de 0x1c6455b80e98c86) (w 0x1dcc54b819b0de6 0x1bc01881e7156a 0xc616080931cd6 0x185c3b084390ca5)) (q (w 0x2994074419b8aa2 0x8840cd40e9956e 0x2a5c07487170576 0x79c2438e83058e) (w 0xc420083fd07fe 0x24c73583750fca 0x32a018c06f0582 0xedc582844b0352))))) (q (q (q (q (w 0xec34b805081d3 0x1a5c038403b806e 0x12c0658393136e 0xc4407483fd0076) (w 0xc425383b706ba 0x24c16087e500de 0x186c0fb40318066 0x1be33086ae8077)) (q (w 0x1d82038c3c30f51 0x1a541148e830e32 0xdb408587a281d3 0x185c6d180e90337) (w 0x1e542ac803b0102 0x16d411f86950fca 0x106a01dc0930062 0x186c074cc7711a2))) (q (q (w 0x1dcc2ac803b0102 0xc411f86950fca 0xa8c104403b8126 0x8a474187610ec6) (w 0x186c6d1819b0d2a 0x39ac2ac80810c2e 0x8fc34a87e50f2a 0xec04980310b6a)) (q (w 0x186c0ba86548077 0x185c0aa408181d2 0x1dcc040803b0f96 0x8fc3f286950ab2) (w 0xee04980310b6a 0x16d43e380370ea5 0x153432640818fd2 0x185c32440e98c2e)))) (q (q (q (w 0x1fbc3a886950f1e 0xcc04980310076 0xd4a019c7710063 0x357a01dc7e50d2e) (w 0x1c8a0aac69b06d6 0x1db4019415382a6 0x66e53483be8067 0x1ada0fbc2470725)) (q (w 0xca101c24b0dbe 0x223c1ca42098ede 0x88659a8dc4843f 0x1cd2114c65b0bbd) (w 0x8fe2a1898b12ea 0x1ea40068b850b11 0x342c041b18362 0x90e35586bc801b))) (q (q (w 0x36c40d781570b09 0x2b7c3628aea8537 0x111c10e82808547 0x2ddc3d4421d8596) (w 0xaae63c89708503 0xad62258a27089d 0x8d215dc04b045d 0x160a160c2cd03be)) (q (w 0x16b444e42c78d56 0x142414b875c85af 0xa5e35584830d72 0x162a185c7d317ad) (w 0x80c5ac432f8dc6 0x10ec2208db08673 0xdb61b28ce0867f 0x40e22681030891)))))))) (q (q (q (q (q (q (q (w 0xaae3d482ab0f49 0x355413f815907b5 0xe1e224844f1ce6 0x2a421dfc39b1ae1) (w 0x7cc64343db88ea 0x95e137825687bb 0x12d4209c1bf0419 0xf7637e83dc885f)) (q (w 0x28c2007c6d3001d 0x1ba21cc9fd1106 0xcec5064487846e 0xf6e1ed8aa28677) (w 0x28fa250c6f71819 0x192251ca6d0d06 0xc444f380c704fa 0x13763ed87a48983))) (q (q (w 0x22c440e8d291b49 0x2fcc27f82f50762 0x1b1c5b9865b17ca 0x15064818dd7039a) (w 0x43465f858d1565 0x10fc21e85a7021b 0x11640864545809a 0x3aa086c365009a)) (q (w 0xb4c2c884a50036 0x83403b82a7195a 0x152c266401b865a 0x6c10086851772) (w 0x2aca00dc04d01fe 0x6c08985a50b4e 0x6a40ce83110882 0xca418981db0436)))) (q (q (q (w 0x6e086804d06ca 0x13400d85450465 0x8c200dc3650622 0xfc07581db03f6) (w 0x355474c806481ff 0x132c0d18509021b 0xd940268cbf099a 0x8cc5c784468437)) (q (w 0x8c603b8073058a 0x8cc223832b0419 0x16ec31142318462 0x80416282328653) (w 0x35542ae80648657 0x30426684cb0a12 0x6740368cbf0932 0x38f419480d902fe))) (q (q (w 0x1b63498365009a 0x2dc3be877b01d5 0x1b4257849d0436 0xd9402686930656) (w 0xb2c118406d8652 0x26c23d8d5500ca 0x3fc24d8e2281b3 0x740ed8bbf002a)) (q (w 0x3ac16286a081ff 0x132c24a8497095e 0x3e407f809b01b2 0x13406280b70182) (w 0x6c036832906ca 0x26e4378ab28037 0x194417850b0f5a 0x5fc14c81df061a))))) (q (q (q (q (w 0x37402680751b46 0x32fc06080df00da 0xca41b2801b033a 0x36400e8e2481b3) (w 0x1d406f819d1c12 0x1b4194804d0036 0x76c1e68ec08037 0x37634d8ab281b3)) (q (w 0x1ddc5c5417f8036 0x6c34d806d0d32 0x404032421b82fe 0x140c29184f28463) (w 0x32fa196cf0908ce 0xd9406084598346 0xfc23d8cdc8183 0xe4c125825300ca))) (q (q (w 0x12bc20e849b076e 0x11ec27186c288cf 0x4040ed8065007e 0x119c16282a50456) (w 0x3841b2804d0eee 0xd5419480c10272 0x36c036801b0d36 0x131a070c17f01be)) (q (w 0x111c23d80e1065a 0x3e40ef822500ca 0xfc24b8bc9061e 0x30410d83cd01b2) (w 0xd540bf838b01b6 0xca4036801b0d36 0x1eb200dc365009a 0x131c34c854b0e16)))) (q (q (q (w 0x19201fc47b0996 0x2f3401fc03f0e2a 0x30406c8195079a 0x6c08980b7018a) (w 0x1e02036c04d06ca 0xf3408187d30fba 0x14a416284970932 0x6540ce8495002e)) (q (w 0x2dc06280c101b2 0xdb402683650226 0x55477440e18036 0xf7c2048b8f1396) (w 0xb1424b8bcd01c2 0xdb40ce8495002e 0x31406080d9032a 0x1341b28113016e))) (q (q (w 0x77c14c40e18036 0x318c0498b930026 0x125400b852901c2 0x6745e6806d0932) (w 0x30406c819506da 0x6c08980b7018a 0x18b2036c04d06ca 0x125c24a809398c6)) (q (w 0x3640ca806d007e 0x3140608bcd079a 0x1341b28113016e 0xfe00d836d033a) (w 0x4c14c84c90a69 0x1dec3bb87710c56 0x24c00e80170a52 0x388c34d88ec8027)))))) (q (q (q (q (q (w 0x6c08980b7018a 0x52036c04d06ca 0x1b200ac1db07e6 0x545e680c10026) (w 0xd9400d836d033a 0x24c00a891f009a 0xd9408980b7179a 0x6c1b6819d009a)) (q (w 0x2bac5af8dd08027 0x11a456b8ae51546 0x1a4c34d8355098e 0x26fc29785250d32) (w 0x44c0628bcd0026 0xfc00d804d06ca 0x1114638873e8027 0x1a6c3b985a7067e))) (q (q (w 0x6741b2804d1566 0x1b603b801b06da 0x1940ef82cb0969 0x1a4c24e84cd0a96) (w 0x39f403680c1009a 0x78a036c0130036 0x26a06cc593092e 0xa640ef80650aaa)) (q (w 0x126400b85291b46 0x67400a80d90086 0x30401f801300da 0x1341b28113016e) (w 0x36406e801b06da 0xdb40ce806d002a 0xd9408980b70026 0x19201fc01b009a)))) (q (q (q (w 0x132c16985090582 0x388a06ec0dd1b46 0x314349832b002e 0x67402683650226) (w 0xfc036801b06da 0x5406c803f01ba 0x2dc0ce801300da 0x44c5e680c106da)) (q (w 0xca400d8365009a 0x13421782328027 0x7f40f2401586ca 0xb441b28ea5096a) (w 0x33da00bc04d0026 0x1fac2d283df0c0a 0x87422885c10816 0x5c13e826f04f6))) (q (q (w 0x3a9425a8bb9033a 0x1341b2832b05a2 0x6e1d48196802f 0x381c10a80f10609) (w 0x242c5868867110a 0x2bea01fc2db1202 0x1b42036c48d091e 0x35745f540c18d9e)) (q (w 0x38a41c740c58732 0xb6c06240d994ea 0x37619289c6818b 0x38667a83250e8d) (w 0x2aa2078ce9f152d 0x3e65558ab50bd2 0x2f82081c5ab0b09 0x60408a4155927a))))) (q (q (q (q (w 0x65628683ce82ff 0x65e3f485b50f8d 0x78e26a87050d59 0x19320f2c5310999) (w 0x10a10dcda3137e 0xd7c06f80db01fe 0x8d2021c5a5009a 0x1d5c72a80db8826)) (q (w 0xa6c03a80731b46 0x16cc02685a706d6 0x35c1ae879481ff 0x2d4201bc0370fd2) (w 0xb6c00d421d8d2a 0x87200dc3e90666 0x1dc4741421d8b6a 0x9be34b8b66844b))) (q (q (w 0x3222112c22509b1 0x133214dc2d10d32 0x1a02160c5590d32 0xb165d3870d0a3a) (w 0x2f3a008c8790021 0x31c2c242d38fba 0x1614286872a860b 0x1e142c043258b02)) (q (w 0xf0c3c384c10a1a 0x2332194c0711c1a 0x14342c0432b860a 0x29346f68ab6865b) (w 0x8243b88aab1552 0x1f6c19482d30ee6 0x32a2038c0710f9a 0x1dc20d42d38ee2)))) (q (q (q (w 0xcfe23e85808653 0x287a1c5c77101e1 0x291a1f9ca791276 0x1e52204c1451106) (w 0x2e0a205c35d0fd2 0xa543db441386ca 0x52467e42958f66 0x7340038d6d0602)) (q (w 0x10e24b8042885f 0xb062db804d0581 0x111653182e31499 0x2a5a233c7b315d9) (w 0x281450e8a8907f6 0x1c7438d822487f7 0x12c06d823288f7 0x36e34b85b30ee6))) (q (q (w 0x12660d485b706d9 0x113673984010899 0x10ca24ec50d0b11 0x10ce1ac89bb1aaa) (w 0x2b92252c76f1ae9 0x100411244af8dee 0x1326200838c8983 0x349a265c4df0449)) (q (w 0x1fac1a544cd8cc6 0x17a454d88a28697 0x1366129839289ab 0x32021e5c3cb0359) (w 0x1ee2279cddb1652 0x39cc1c7450385b6 0x2f605e8c808a3b 0x1e9a291c6090f65))))))) (q (q (q (q (q (q (w 0x5ec20d452598f2 0x1aea0bdc393071a 0x271a20dc6b70a5a 0x2c62171c2e3159e) (w 0xca229ac7fb08de 0x144c39a432980ea 0x1c6411245138df6 0xd3418845458e2e)) (q (w 0xd4e3ed8352869b 0x118a292c3d50a49 0x1f8c3d5452d8a5a 0x6a42db86568a97) (w 0x155617f857a8a9b 0x1d622adc2c91d4d 0x11422c5c75d087e 0x249a2c6c1a90fd6))) (q (q (w 0x184432345919012 0x8f443888c900d2 0xec15d45198a32 0xc4e03c83128b4f) (w 0x2af22ddc3ef1da9 0x295453f8ac91bda 0x2b1c6f68aba8bbf 0x177c3818a7d0c6a)) (q (w 0x272c3b9876f0f76 0x2aba2efc76d0ee2 0x28745568a4d04d2 0x9a655b8a37152e) (w 0x2982311c5df04c1 0x34ea21cca450872 0x2a7a314c67518a2 0x196c53f8a0b028a)))) (q (q (q (w 0x2f64408462b9b2a 0x169c156842700fa 0xb8c19181e90122 0x1dac44888ab0d7e) (w 0x24642a889906fe 0x244517840913f5 0x18a40e381b504ba 0x2c941be8a971356)) (q (w 0x18ac42a88531132 0x1c7c35f87bd0872 0x11b2048c0e114ee 0x16cc0258791003a) (w 0x16142d785890f1a 0x10244ff43238ede 0x1c7c0488a3702a6 0x2adc54b85df01e2))) (q (q (w 0xf4407083970276 0x3c43b58885163e 0x1dbc62f87710062 0x1b9c3d48c550646) (w 0x1db437287730e3e 0x2fc436d87d91afe 0x2441a986228123 0xc458f83d101c2)) (q (w 0x3154191876f0ee2 0x1b943b986e70f52 0x1b6c3ec8d7f0eda 0x1e8c2ef409197e2) (w 0xc8c018809104c2 0x1db43b7877101c2 0x35fc37386db0ee6 0x56462a83d10dca))))) (q (q (q (q (w 0x2fc458f87d90f52 0x1db43b882688123 0x361a0a9c7730ede 0x81c2c285ab0bbe) (w 0x1db43b980e102a6 0xf443728d7f0db6 0x2c7c3ec87a918aa 0x2932048c09117e2)) (q (w 0x16120a9ca77177a 0x2d4a103c7a9074e 0x2fdc0e98eab095a 0x2224481865903de) (w 0x9a6446891310ca 0x31ac13486e5146d 0x293450e8aad14c6 0x2c743b88a771512))) (q (q (w 0x1a54344869710a2 0x2ab2048c7d90122 0x1dcc04842698822 0x281c5938a008123) (w 0x17c4590883e8647 0xfbc5b643539b22 0xa96152820a874f 0x16cc73882210361)) (q (w 0x6c6104800d0f52 0x25943168605043d 0x318c09a8b2917a2 0x1dcc3b88db0843f) (w 0x4cc1dc812d035e 0x3ec07e81b10fb6 0x1c42c08ea301ae 0x21140cd40fb8b0a)))) (q (q (q (w 0x66e3038c1881fb 0x157c110c6ab0bb6 0x1dbc07d877301fa 0x4b409980d7035e) (w 0x2442c085851d46 0x6c43ed83b900e2 0x88413040fb84c2 0x1a2a07ec0fb0b5e)) (q (w 0x87a016c02d170a 0x3f42c4802d0032 0x24407d85990b66 0xb60d887db00e2) (w 0x1dc401680911561 0xee45e78771155e 0x3bfc3c28584805b 0xf5a038c02d1a7e))) (q (q (w 0x3ee0ad827b061a 0x160401687851a7d 0x742016c20900e2 0x2942038c1030c82) (w 0x19da07eca09066e 0xb46a341af9b7e 0x1dbc3b8885a8363 0xb4110cc63043f)) (q (w 0x26e3b7809a8813 0x16bc06d80770111 0xd9c6a787e705a2 0xd8403840898d2e) (w 0x1f943ca820906d6 0x102434b82090b56 0x3a8c240872a80e3 0x15ca208c5810b0a)))))) (q (q (q (q (q (w 0x2ea213c2db03a6 0x16cc01685850186 0x11b63b68ae88873 0x3292256c11d1635) (w 0x1fa2afc1ef066a 0x8440b681ed058a 0x7bc4308889121e 0x196419a8d2a80ff)) (q (w 0x5fc45941ed85b6 0x1dc41b481a90f8a 0x8466b38ae482ff 0x1d943cd856f0cdd) (w 0x4ae0958c80858b 0x291a2b7c3e914ed 0x256c4ff8a19067a 0x16660d389f08ae7))) (q (q (w 0x280c5038ce9141d 0x3ae00c80ea8b4f 0x320200cc0190271 0x274640408b8116) (w 0x4d609a8c80813b 0x320205bc0b71901 0x2d464040b98172 0x38e0718c80816b)) (q (w 0x3202097c12f1901 0x2fc64041298252 0x4e6729802c817f 0x78a018cc630061) (w 0xc6406e41e38cc2 0x31619980c481bb 0xa5a18ccc631885 0x196428942978e32)))) (q (q (q (w 0x12e63d784b88667 0xd4a01fc33d007d 0x1d4407f4353815a 0x144e4b188a481ff) (w 0x5be0b4816f06dd 0x19c433781cd0a69 0x1da40a845358ffa 0xa2441245df8eca)) (q (w 0x56c46642898a42 0x7342ef831e8a43 0x8d402686aa8bbf 0x3ec1eb801f04ee) (w 0x16042c28725119a 0x2d3c1b5802d0872 0x6543d2436b8b66 0x16ac0cac5810f52))) (q (q (w 0x1dc453144398fb6 0x1d44028817e8be3 0x3842311c5ab1a9e 0x19ac60746298b66) (w 0x6f612081bc8c57 0x104e0d487eb0825 0x2d52316c6111be9 0x73433946358e1a)) (q (w 0x190e2f88a6c8c83 0x19265d3870d1915 0x206406081d50ced 0x69c16780648183) (w 0x1fac6aa844b0892 0x101420382248cb7 0x198e3628aae880b 0x198a23dc47b0eb9))))) (q (q (q (q (w 0x1c404446638ee2 0x187c112466b8412 0x4cc1c746818c3a 0x2df444146838802) (w 0x17d4660468585b6 0xb442ac8e4e8d13 0x198c151468b8fd6 0x7b403f46638f2e)) (q (w 0x2222350c2db03a6 0x7c0e841ed83da 0x1fdc4618d408d4b 0x15dc17282e711ca) (w 0x372c3cf46bd8dea 0x10c4156875e8d87 0x1b3e726821a8d97 0x1b463f285ab0f29))) (q (q (w 0x136e4a38cbb09b5 0x28ba289c5131285 0x12ce25989f9067a 0x1602372c2a90f85) (w 0x1426032864d0a12 0xe2326c5e90d1d 0x2cb2003c0b3000e 0x14ac11240398266)) (q (w 0xe412c85dd0bc2 0x14ae38986b68073 0x11b2347c47512ed 0x1db4132446d95a6) (w 0x994569817084cb 0x2e6a0b8c76f08da 0x7443d484dd0a1a 0xa0415542658fb6)))) (q (q (q (w 0xa063ed843903a2 0x13c3b787710435 0x15643f286950b6a 0x1dc29882788437) (w 0x41c73f4279969a 0x1e542ac8279043a 0x1dc43b7821b0b6a 0x2e7a13cc7e50d2a)) (q (w 0x156413c8587020e 0x16d434a87e50f2a 0x42c32b41078436 0x1a543ca821b173e) (w 0x9e63f285590b6a 0x1e8c0858df90439 0x16d434a87e50f2a 0x41e13c81070436))) (q (q (w 0x41c031850d0539 0x1a543f2855904f2 0x1dbc3b88da2820f 0x1034112410b8b6a) (w 0xca10dc38d081e 0x269c396400d801a 0xa760d0844c84f3 0x1762155c48b0c6d)) (q (w 0x16142c080c3119a 0x1d343b7885a881b 0xeb4361440f8ee2 0x2bdc4c64439831e) (w 0xfac3da444d8dae 0x91475943eb8e1e 0x192236c7190d6e 0x176a13dc27b02b6))))))))) (q (q (q (q (q (q (q (q (w 0xe0a245c06b0126 0x1a341aa439f873e 0x279410489ee8b0f 0x2dcc4a1856d0bde) (w 0x18de2e488b08bb3 0x2732373c86d0705 0x275431186f5866e 0x16cc37a46fb8ee6)) (q (w 0xc3b98d4f13aa 0xe3b689f50df6 0x27b437acb73157d 0x16cc2d788ae8df7) (w 0x353c34b836705a2 0x2d2c0e383910dfb 0x27bc43e86fb0006 0x2782001c5d913be))) (q (q (w 0x31433343919686 0x27bc03e83910146 0xc4ee85d913be 0x2dcc5808d668007) (w 0x2ae401d85a680fb 0x2dcc1d0879707e6 0x14ac01940c590fa 0x333c0a28ce9018a)) (q (w 0x2dcc1d082dd0ada 0xc0a062c41f10fa 0x16242d980a30e52 0x1aec38b84630b02) (w 0x21f41d087730d6e 0x229411b807d0cc6 0x2bfc35f889707ca 0x54a0a2c2dd16e6)))) (q (q (q (w 0x181c20f87730ee2 0x225c0a282dd077e 0x18dc54c414587ca 0x51454e80330cb2) (w 0x1f433180c50a56 0x1afc4528ee5046e 0xb7457f83e517c6 0x22c203ec89716e6)) (q (w 0x31616e86590716 0x31454e8ce91575 0x8243b78b730742 0x5160338122818b) (w 0x8265b98abf1acd 0x1dcc52386fd1429 0x4642ee860711fe 0x73441088710706))) (q (q (w 0xb740e3802703a6 0x330c03e8003112e 0x31422a86a70a02 0x2dcc70983a10f3e) (w 0x379c12a82428717 0x122c2f0806b0a66 0xa5c66a806100c6 0x7c2d784830d56)) (q (w 0x28c2c48b430b0a 0xdd4010838b060e 0x824062887d05ba 0x384c33183a10d7e) (w 0xcdc527401f96e6 0xb746288307000e 0x15b444b887d0742 0x74c37e8a1e84ab))))) (q (q (q (q (w 0x21c441b8255038e 0x25cc53c88211006 0x1f40018455003e 0x330c5ab8209018a) (w 0x1a9c1d0879f0a02 0x7e5b98e130cc6 0x71c0e986fd1441 0x1dcc31480fc84ab)) (q (w 0x31446758a210d2e 0x82400f8a7b04aa 0x31403e887d0742 0x285419b89f6803f) (w 0xc0a07ec2ef0966 0x188c07e82099bfa 0xe8416e87731a9e 0x7c06285ab10fa))) (q (q (w 0x2a0207ec07d179e 0x3f403e8b73157e 0x744352852c80fb 0x25ac35f86bb0d6e) (w 0xfbc45282371c26 0xcc43ca876f0afe 0x225c5b983a10f2e 0x1dcc07e85ab0f5e)) (q (w 0x7c03e87e9018a 0x21f41d082dd0412 0x98400f80c50b56 0x34a40da864a803f) (w 0x46c256407d8b92 0x225c4528ee50476 0x7c4c289c10006 0x27044c28afa818b)))) (q (q (q (w 0x1124756838681fb 0x8ee00f8c608413 0x360212ac1c91149 0x384c44b82dd00fa) (w 0x1f65b983a10f3e 0x229477281450375 0x2a4458812302ce 0x384c44b82dd0ae2)) (q (w 0x2dcc15983a10f3e 0x1bd400f8ae4828b 0xe0c2f781448377 0x212c41b8871000e) (w 0x115418f88031042 0x94001889705ba 0x1e7c0a58e130a02 0xe841838b730742))) (q (q (w 0x384c33186a710fa 0x1c1a003c2dd16e6 0x1c05289c117de 0x9400f80031162) (w 0x1e7c0a58e130a02 0xb741d0830716e6 0x1154401400790fa 0x384c2808003106e)) (q (w 0x5165b983a10f3e 0x24c11280e30a51 0x842ee8bd10a8e 0x48c560863102be) (w 0x212c08c85c91b4a 0x213440c40939006 0x270c5e28ab281c7 0xe0c00480e30b86)))))) (q (q (q (q (q (w 0x115441088710126 0x2a8c52c8a831452 0x2cc19b83410686 0x1c2b8808f028a) (w 0xc44b86630d4e 0x28c0128c51003e 0x384c28086bf0376 0xc1c5b9879f0296)) (q (w 0x1e43e82dd0742 0x1a2c112804b0e79 0x101422782090342 0x1c5c331408f85a2) (w 0x2dcc70986bf0eb2 0x198a059c5510fd6 0x38e35f83550e42 0x74c3af82d11451))) (q (q (w 0x342c0628adf0a8a 0x9ac0718ac10bea 0x384c3cf86bf0a02 0x9c0018b730742) (w 0x27042888075000e 0x1fac2a880b3003e 0x3162c38cee8167 0x2fea071c1d3000d)) (q (w 0x21b440e83830bea 0x22c44eb8d2919fe 0x7540e684cd0cb2 0x1a643468a9115ae) (w 0x31456080e31452 0x240c1d082dd1382 0x7c001889716e6 0x48a071c007004e)))) (q (q (q (w 0x212c3ff88b10ace 0x9c401881d0cd2 0x8bc5f6815f0dae 0x1afc6d0868b0096) (w 0xb444e087eb038e 0x114c72e41459452 0x52e4e080270ffe 0x2b5c64482010575)) (q (w 0x7243dd85bb0de6 0x57c033816f044a 0x52c424886d0246 0xbbc1ba84f50be6) (w 0x28c51482d1038e 0x6d412e81450f42 0x296463f83ef114a 0xc0c0578aa3112e))) (q (q (w 0x21f45068cb709f2 0x7c00380b301c6 0x2dcc1d082dd0006 0x172432e88b08297) (w 0x52c40e8da50ffe 0x6d412e81450f42 0x296463f83ef114a 0x9c001889716e6)) (q (w 0x38c0598631000e 0x2bc27c8cb71382 0x21f41d082dd0606 0x23a0a2c01f141a) (w 0x512047c7eb069e 0x28a40478a59066e 0x2cc3cb82ef06ea 0x74c00f8a0d01c6))))) (q (q (q (q (w 0x5bc47f408f800e 0xdd463f80970246 0x212c00f889705de 0x140413580031006) (w 0x2dcc70983a10f3e 0x24a059c007004e 0x2fcc01083830116 0x8b40fd82a3039a)) (q (w 0x22c40598a59069e 0x74c514866905a2 0x333c661882110e2 0x270c56685c3018a) (w 0x71c001889705ba 0x1c13586bf004e 0x384c1d0879f0a02 0x2dcc00f8797011e))) (q (q (w 0x8637a801f15ca 0x48c033816704a9 0xb745f98383012e 0x21c4401884b112e) (w 0x140400180271042 0x384c13583a10f3e 0xad2045c00716e6 0xcc43f581a907be)) (q (w 0x50c5d58acd06fe 0xbbc1ba813b0bfe 0x21f41d0879705ba 0x7c37a8ae5112e) (w 0x22c42b883a2811f 0x74c33483470606 0x107c43e82dd07de 0x200c449883701da)))) (q (q (q (w 0x9ac0018021011e 0x384c1d0879f0a02 0x24e003802716e6 0x19a403e808b1161) (w 0x207400f89c105ba 0x1c13580270006 0x384c1d0879f0a02 0x24c45281b516e6)) (q (w 0x2dcc1d0879f011e 0xe0108007112e 0x19a445885c90115 0x229477281b50286) (w 0x225c16e8a8307ca 0x384c1d0879f000e 0x2bb45b9801f0006 0xe2001c01f0476))) (q (q (w 0x6e469f400781ae 0x860968038803f 0x2ec2013c8a700c9 0x343c31d407d86b2) (w 0x2e5c28f84908117 0xada047c66503d6 0x4a40324093850e 0xb441b28e54812f)) (q (w 0x3162a882248167 0x12ac01186a90091 0x38e3008ca08047 0x8cc11a81fd1cc5) (w 0x2c0c5264123887e 0x1a646d041298be2 0x5163f08bd68287 0x1cc03a821b02f5))))))) (q (q (q (q (q (q (w 0x49427180648297 0x496129824b025e 0x5da097c2e51159 0x1e8c07481570102) (w 0xcc08185ab0ab2 0x1f6c00640e98fca 0x1d82006c0330b56 0x2702019c7950d9e)) (q (w 0x26dc67841579b5e 0x30e4430416f9b36 0x67406f8110836b 0x6a42d28cf28377) (w 0x296437c8e3a83d7 0x7ee5728ad715da 0x1952041c08314d9 0xf8408a87450302))) (q (q (w 0x67c3f285b906c6 0x36407087ba83fb 0x60c0c0817d021e 0x5fc0cf8d870c0e) (w 0x43e3c085b900a2 0x7f408787e50ca1 0x2443b686f3033e 0x43e2dc80510ee2)) (q (w 0x5f601d8751020d 0x1dcc0bd8ec90719 0x3a840e8417b8eda 0x1dbc0878544833f) (w 0x743c8410f8ee6 0x16142d786aa83fb 0x16bc06d42018b12 0x353c1b382d10e32)))) (q (q (q (w 0xcbc03240898112 0x861e380208413 0xc642f086e30649 0x7c3c285810d56) (w 0x1dbc0188091005a 0x13ac4ae401f8ee2 0xffc20082250c32 0x1db43b8876f1472)) (q (w 0x1624273809c805b 0x25a4297850d1682 0x17845ac83190916 0x1db4016806309ca) (w 0xb63b8876f0062 0x2f0210dc01f0441 0xb4431480db0096 0x1a5c6a7866b06ce))) (q (q (w 0x1db41348d8681b7 0x15ba117c76f0ee2 0x243c16a87b501b6 0x81411786071246) (w 0x1dcc5568aaf156a 0xc46ce876d1b0e 0x86c00f87710ede 0xe40ad8200803f)) (q (w 0x80c759812d0bc2 0x36e3b8876f0062 0x9b43af87830eb9 0x1b7c49a86b713a6) (w 0x30c16183e2840b 0xfbc355820111b6 0x1db46c380db0be2 0x1dc43b780311b3a))))) (q (q (q (q (w 0x7c10d82051d66 0xac0fe8998840b 0x81424585db0d6a 0x1dc43b7803101b6) (w 0x4a2015c01f0436 0x1acc10080651d6a 0x361c3b9806b09ca 0x1dc43b780310eda)) (q (w 0x7c01585450de6 0xc3c07941298436 0x1d8c166827504ee 0x1db43c287890f1a) (w 0x1dbc01885f10b02 0x18c16c86df0ee2 0x1aac10d87170252 0xe52094c01f0056))) (q (q (w 0x1acc09481331656 0x86c00f802b0a8a 0x7c01587170916 0x122a00fc7710436) (w 0xd7441e402b98b2 0x1efc00385848253 0x1772003c79d072e 0xafc3038c4501ae)) (q (w 0x1dcc0038947120a 0x317c2d7876d1b0e 0xc400f81b10cc6 0x1d82003c7710ede) (w 0x644112854f03ca 0x17c47398683035a 0x1f9c6a7804f01e6 0x18c3b68007059e)))) (q (q (q (w 0xc42d7841100be 0x102434a87710ede 0x9f40e24007803e 0x125429881350eba) (w 0x38dc0e241918a9e 0x131423e8135048e 0x82c0438a750322 0x1dcc03b854f0652)) (q (w 0x1dbc01885af0eda 0x1602043c6950ee2 0x3cc32180870056 0x1dcc00380ff0ea2) (w 0x1a542d784110eda 0x1dbc018801f0812 0x7740bd40078ee2 0x3bfc04e83c1048e))) (q (q (w 0x16042c28ea308fa 0xc42d7841100c6 0x7c00387710ede 0x16bc20480070252) (w 0x1dc43b78031003e 0xd7441e885a800f 0x1dc4018801f0b5e 0xae3b681390ede)) (q (w 0x1c3b6808910b5 0x4e43b8876f0062 0x35c34a8628810f 0x39cc2c2802d0072) (w 0xac04380f30be2 0x229c003876d0272 0x1dbc018801f0b5e 0x181406c402b8ee2)))))) (q (q (q (q (q (w 0x17c406d85450266 0x1c3b6809101e6 0x7c2d785850056 0xb63b8876f0062) (w 0x3bda010c0210411 0xb442d802101c2 0x1c3b68d870ee6 0xc400f85af114e)) (q (w 0xb601587710ede 0x1dc44b78dfd0035 0x36743b68d870b5e 0x2ad453b84ab02ae) (w 0xc400f802b146e 0x54a01cc76f0ee2 0xdac06b85dd0c0e 0xb401c85850042))) (q (q (w 0x1c3b68d870ee6 0xc400f85af114e 0x8601587710ede 0x1ed2016c32b15c1) (w 0xc5c6ac80e10de6 0x31c05f80651712 0x1dcc2c0858508fa 0x229c01687f31b0e)) (q (w 0x1e543b6802b000e 0x16bc34d802106c2 0x1dc43b78031003e 0x7742368ecc8057) (w 0x2fc0328b890492 0x16042c2847d018e 0x84016802b10b6 0x7c2d78007114e)))) (q (q (q (w 0x1dbc018876d0ee6 0x15144ce40078ee2 0x22d4355830500d6 0x2d342d5804f043a) (w 0x1dbc01881d11036 0x43c750401f8ee2 0x74400f8b4f02fa 0x1dc43b780310b56)) (q (w 0x3a41b088b4803f 0x7c01d86970da2 0x1dc43b780310b56 0x1dbc0068220803f) (w 0x21ba00fc007003e 0x1dc43b78007001a 0x176c30382be801b 0x1c400681070d56))) (q (q (w 0x361c3b986a5006e 0x3a8c2d581030eda 0xc400381d1003e 0xafa006c7710ede) (w 0x105425d860707fe 0x1c415281c5026a 0x9cc1c681d11b0e 0x34192827f04fa)) (q (w 0x16ac00f8ea31dfe 0x1dcc003810303a2 0x1dc43b780310eda 0x362558a8a800f) (w 0x2c6200fc4ab1031 0x12ac40e40218956 0xb6255805a8057 0x200a018c4ab1041))))) (q (q (q (q (w 0x12ac03440378956 0x12ac40f403982ae 0x12ac402405b82ae 0x55c412406982ae) (w 0x12ac414406b8956 0x12ac57c407182ae 0x55c3fb408782ae 0x36e0ab87fe81b3)) (q (w 0x3a60ab84ab1a2d 0x200207fc1570ff5 0x55c005410382ae 0x43e0ab8c2c8017) (w 0x4a60ab84ab1b75 0x342a09cc4ab1b49 0x347a0a9c4ab02ae 0x12ac419417b82ae))) (q (q (w 0x14e0ab80528323 0x6b60ab84ab09f5 0x146a0d8c1571a51 0x399a0e2c1570956) (w 0x55c5f741dd8956 0x12ac0ab884083cb 0x55c2558cfe83fb 0x12ac0ab87c08403)) (q (w 0x55c25588d8840b 0x12ac0ab86128413 0x55c25589ac8417 0x12ac0ab83888437) (w 0x8be25583b28443 0x8ce0ab84ab055d 0x8ee255815707b1 0x4da12ac157082d)))) (q (q (q (w 0x55c2a041378956 0x12ac00d425d8956 0x12ac5ec401b82ae 0x12ac036426182ae) (w 0x12ac217406d82ae 0x55c255851884d3 0x55c25583f884d7 0x1fe0ab807e84db)) (q (w 0x9ce25581570511 0x9d625581570a69 0x9de0ab84ab09b5 0x1a82144c1570d79) (w 0x12ac060429782ae 0x3f625580fc8183 0xa02097c157025d 0x9943d287a90a42))) (q (q (w 0x55e2d585850fb6 0x216a132c32d00c9 0x1db43b8876f02ae 0x2ad400d8a3682af) (w 0xa96048828192de 0x7bc0e9803f16a5 0x188c6a78a05143a 0xa945568a77146e)) (q (w 0x16042c284690146 0x361c3b887730ede 0x55c3b685ab1b3a 0x353c14b8a1c807f) (w 0x1db43988d87083e 0xa5e6ce83370ee2 0x313c1d480ef0d85 0xa5c53b83e90502)))))))) (q (q (q (q (q (q (w 0x2ad451b8a05066e 0x1db46ce8d870ee2 0x14c408540ef8122 0x1a542ac821d1912) (w 0x1c44379819e8217 0x361c3b88a77120e 0x16ac1828d9d0eda 0x55c0838773007e)) (q (w 0xd8436841078ede 0xfc6ab819f8d2e 0x174317428182ae 0x142413281a1087a) (w 0x1dc46aa83c906f6 0x55c3f280070eda 0x74202ec5ab060a 0x11419e83b508d2))) (q (q (w 0x7bc6c58771140a 0xc3c0e38d9d0502 0x67c083835d00ba 0x1a545448157007e) (w 0x16ac3b881070816 0x2ab40ab803f033e 0x29da01fc7710ede 0x359c556805d8842)) (q (w 0x55e035801e820f 0x243c5b98de50c5a 0x21544a38de4833f 0x1c4043812f0042) (w 0x67c5cb848d0c5a 0x17bc32c83ab089a 0x25bc5548a971512 0x3c4483870f0e1a)))) (q (q (q (w 0x361c0038a1d03de 0x29dc6ce87710eda 0x2ab43b88091156a 0x361c3b8876f020e) (w 0x41e01f8d9d0eda 0xec6b3805d05a5 0x36743b68d87020e 0x84c558403b8ee2)) (q (w 0x4da02eca7707d2 0x238c17289471bca 0x1134064880b0db2 0x17bc11d8bdf0aee) (w 0x196402e8091156a 0x2a5c4b780f108ea 0x361c5448aa914ee 0x1c01f8d9d0eda))) (q (q (w 0x7a02ec20f0ee2 0x11d41d58289089a 0x24455a85ef0cb2 0x1141a984211562) (w 0x25bc5548a0514ee 0x1dcc2b9876d1b0e 0x3c401d805d152e 0x1dc46ce803f000e)) (q (w 0x1dc402e8d571512 0xee3b8876f155a 0xb4a02ec2db146d 0x2ac43b68d870426) (w 0x7a083c7710122 0x1ed46c3413781b2 0x15640be8032833f 0x1be46b387e50d2a))))) (q (q (q (q (w 0x1dc43b7819f0de6 0xec2da876d1b0e 0x361c3b8856f05a6 0x87a019cd9d0eda) (w 0x5fa01dc35d1ac6 0xfc648417d8b72 0x4241538cac82ff 0x8d40df8435041a)) (q (w 0xd743f482d104de 0x1e242dc804b10b6 0xec3b887730ede 0x216a0cfc76d0066) (w 0x1dc43b7819f1a9e 0x5f20cfc76d0066 0x3220bec0330ee6 0x3c43b984a7088a))) (q (q (w 0xcc3b88007007e 0x240c4708bc6837f 0x6fc0e3821510c2 0x17bc19e804503de) (w 0x2a245028ab5143a 0x36743b78aa9155a 0x5f40bf80070ee2 0xcc01d819f00a2)) (q (w 0x79c42d403b8eda 0x1db43b8876f143a 0x28720bfc03b0066 0xcc3b8817f032e) (w 0x14bc221865482ff 0x358c10e810b0102 0x16d43f486950ab2 0x1dc43b7804f10b6)))) (q (q (q (w 0x5fc10780330eda 0x2043a8885a8103 0x1db401987710ede 0x1c07883fa8103) (w 0x5f401f820f0ee2 0x5fc040820f00a2 0xee3b8803b146e 0x28dc45988830645)) (q (w 0x1eec4428607152e 0x17c438f83ef0ed6 0xee45d483970d7e 0x361c3b98c3f09ba) (w 0xfc0788d9d0eda 0x5c43f48771000e 0xec6b98c5f0122 0x172040c76f0066))) (q (q (w 0x1db42078d9d0ee2 0x17601d80910066 0x174429891305a9 0x5c462f8081032e) (w 0xcc01d80911ae6 0x1dcc3b7803f01e2 0x17c2019c0070ee2 0x1db46c383ef19b6)) (q (w 0xee08387dd1b3a 0x12e201fc1031095 0x361c3b9876f0076 0x1dc400380331396) (w 0x6c201dc0910eda 0x218445881d3105a 0x7bc022821718f6 0x2244188a1d055a)))))) (q (q (q (q (w 0xb6c3c287890b7a 0xa545d38071066e 0x8dc61a8ab11976 0xf7c64e8aaf0dd6) (w 0x2a243d986f30f6e 0x1dbc55680f9140a 0xe9c2f889cb12de 0x2aac01d8ab51b3a)) (q (w 0x1dc40038aa90066 0x2a5a02ec76d1b0e 0xaac0e9855f036a 0x353c50e804518f6) (w 0x2a2461a8ab100ba 0xb6c3b78aad1396 0x2aac6ce8a05066e 0x361c3b880070066))) (q (q (w 0xebc03f405d8eda 0x107c50e81d3174a 0x1be46ce82db01f2 0x2ad401989cb0f66) (w 0x1db46c380070076 0x2063b8876f155a 0x9bc16884c30ec1 0x1f9c34a80811a9e)) (q (w 0x143c1268ab1041a 0xf7c55786f30df2 0x1dcc3db8c9d0f66 0x17c43b78aad1396) (w 0xcc5558d9d074e 0x361c3b880071552 0x3bc42d40818eda 0x2dd43268a970b5e)))) (q (q (q (w 0x17404088e116e6 0x2aa46ce82ef066e 0x1c07c876f155a 0x2ad43b680331556) (w 0x1763b88a050076 0x2063b8803b0135 0xf7c1db803d071d 0x1f9c47f87b70be2)) (q (w 0x17451b835d0102 0xcc00389cb1b3a 0xf63b8876d1b0e 0x6744ce84cb00c9) (w 0x9341c7844b0e4e 0x3c202ec6eb0496 0x162c2e787890b02 0x13444e9850510f2))) (q (q (w 0x1e7c36e899d1282 0x1741cb8e730776 0x1be46b387e70ea2 0x17c41ef8aaf0de6) (w 0x23fc3db8c9d0f66 0x2ab455489cb1b3a 0xcc00380f90ede 0xec55a876d1b0e)) (w 0xee01e83690ee2 0x36746c38bbd14ed 0xec00387711396 0x3c0330eda)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,229256563482677),(2,118211795427476),(3,249),(5,1842008533760098308),(6,255039224581488759049782706180),(7,1711436585461522509),(8,1022595298862900288690424864850),(9,905329640121639065),(10,4706088541220902511881684694409369),(11,596757225156414555084433989785),(12,981874339568910491),(13,38388006751547119590604804),(15,1747438439814627332),(16,1769956437951479812),(17,2804229382568962916361),(19,972894630990676124),(21,1783467236833591300),(22,1842014031989407748),(23,55617229322867031479206024),(24,1823999633479925764),(26,145140366901257),(27,1805985234970443780),(28,222656339492894),(31,1274554980711415812),(32,1144028117624897718),(33,4706051406344565178882789412642967),(35,145138219417609),(36,145140367032329),(37,13423018121),(39,11275534473),(40,13423149193),(41,1765463286167887918),(45,220457316237342),(50,13691617436),(52,224855362748446),(53,213860246470686),(54,255037713608641146354984435716),(55,13355938164705535516714),(56,217708537167902),(60,1062978718233215141),(61,118211795820740),(62,869297544567791780),(63,566250962322759599344496967418058132234276),(65,136351925583923),(66,864779649745649816),(67,215509513912350),(69,871611341558262914637089013792),(71,108210888596555718231138339),(73,91883048272648485057429544),(75,7527145383217088184475),(76,128149162370373057381564435),(78,106663500800149),(79,534846318811117921241675260040),(80,209465354575908),(89,8892235973167320187033),(90,873787398689071253),(91,873797844385079445),(92,959373384130699413),(93,139103993036956),(94,959373384130732181),(95,959373385405841557),(96,960749069052707266935260413956),(98,1085491219281592478),(100,3800443657084633423922),(101,116558635663509),(102,35893517129199707563795977033854673032),(105,93696436745360302324047897),(106,1252017190694215698),(107,98966449619093),(108,1751936541212688388),(109,1787965338231652356),(110,93701122830846773298651174),(112,1144019870952112191),(113,1531292598487629901),(114,67103352950434545473380504),(115,77380144655277889911382176),(116,225330175238654026754770034692),(117,963870386755453079),(121,1144037462735388731),(125,864795044787560597),(126,74956278805445373977673746),(127,1769950939722170372),(128,7121258459103539544200),(132,72846082585455016682102953),(134,61662338072320388378099860),(135,23576414872910430543773720),(145,5213153742139295092640780224110728),(146,8670884048183659585691),(148,3925104039154940525706821018230060674457993220),(149,986394981894955163),(151,1787965339641208836),(152,954852741670437013),(154,986394983572717723),(155,22972025741072761161400324),(156,237712598388891330329757057028),(160,102761830983068566870712357),(161,77380144857966262361792681),(162,139104396075201),(165,9371810783939551117471),(167,130869614444426742494085140),(168,126034132639500296744484900),(169,314460346836157933512206548996),(170,4612172440176251281444),(171,23576857594774246886965252),(176,106389051217826614904086559),(177,8523096095),(178,14056855885013754445856),(182,11437553313642615029791),(183,9334908288042718789780),(184,136905305702511),(185,563012083211010128),(187,77379554463061318086918296),(188,9445602263834016809135),(189,1751946989861617668),(200,1765463285496799278),(202,1153060607325020353),(204,8892389092256921264297),(205,122604070248555),(213,52178243255081260602010120081843200026),(214,3136257270044453732370),(215,563009331613106212),(216,1787979085415464964),(217,68726657818669),(219,1342104577746755623),(220,140754468823227),(221,65289927228437564365152404),(222,578529539658616447770048764928558920663075),(226,68623971425746554798507030023783464990),(228,1342130966160039973),(231,69827377897575),(235,10773132750418941878306),(236,2974053),(238,255041340828965974745089818628),(240,94569275629730),(241,13355929156956256428111),(242,213861655527428),(245,8892344071655152689305),(246,94001952427800610029871145),(250,10846928735012546469922),(251,846779545894019226),(253,76775940211579879152140347),(254,1039908021006470981883347247108),(256,225328059175747842285173432324),(257,1085498367852109997),(258,6896247071901274332296635362852868),(259,1153060609002766549),(260,63140905975313870098120941067699585028),(261,3542202753600092225566),(262,1035927981531652258),(264,1966192),(265,69826572509246),(268,6166585413865649138679527527186440),(269,571695480457121377997946686411830227992580),(272,2535556245424138992274185426264068),(273,72846451614928575923609761),(274,13825851550),(275,864793395251372142),(276,4169459615447751761993),(279,188186231035255650212670308356),(280,61662338058802992224895112),(281,279798025736176287515788148740),(284,4612100382032457539620),(287,279807698323514002842111615017),(289,1071985917353828522),(295,1860040527677186101),(298,1042465502581863159758189944836),(299,1053937981793280162),(300,103366643802266),(302,126035128862781461175377924),(304,25692219515670119061798916),(306,1067471873238204572),(307,1657386792661942317),(308,51176981748309780735544665969199874052),(309,2576101250941131395784070798860322),(310,23576414949485369715179550),(313,1751961284318208030),(314,973128469260990032959909281796),(315,8518926508086707586727685281718276),(316,76775645059171101783130275),(317,112162870960277),(322,69826572542014),(323,69826572066863),(329,886454532439454422123831173156),(330,8523595823),(332,574473698252265855907775398024),(333,8892402623947866644649),(334,77379554409009875885883551),(335,126456052408487),(337,138555110015085),(344,139104395993276),(345,1711436583582212125),(347,11215908654132681343016),(348,11216124826914795126824),(350,11216124835161333661736),(352,8892344063958369771673),(353,14966317118),(354,14021128846213328314451),(355,972894631125123220),(363,9445746397715535241369),(369,29621708125842119395303462),(374,119988027662287466500734994),(386,118761551470749),(389,140204713009345),(393,71335294236807156456661140),(395,8892389109849510027427),(399,229253677752355),(403,29622077164319029198209049),(404,1144028117692047542),(406,130306625151181),(409,13578415989046484197455),(412,8892402629446834282683),(413,1116976274834137143),(415,118761551634627),(421,8892344075503913148573),(422,846777347407552660),(424,37782326334113491792052244),(427,792320012116377257676477235225),(438,65289410719595254227607702),(439,94909827262577441050689562),(444,12765570287955625025562),(445,8892344072205176938656),(450,117111613096084),(462,9445818456959042117839),(463,52178243255080958149180773441946755098),(465,10182981076687983411221),(467,572010485097390135),(469,563006582632587305),(480,112162871140533),(485,8264970106869923430552),(487,139101912703165),(493,136353670561861),(494,1612350795918270511),(501,69825901109295),(504,69825901322319),(513,959372836052836505),(514,113262651236535),(518,76473229033234569377570969),(521,8892344059559786389657),(524,1144046262788341919),(525,129758144356522),(531,3984938117768413618217),(534,572013783833649199),(537,959378883769442473),(538,1035932929870848162),(540,37782326356634788664942617),(550,563003835665784909),(554,208915598319661),(555,1459212463790161989),(556,534850852614991881575043637396),(558,1468225710895726663),(559,93700901641122295193231401),(560,1144050657680343103),(562,126457461932231),(563,139654620627038),(571,77379554359467530467483801),(572,11953868503918762827842),(573,72846488539946319787458718),(577,112163609419970),(578,1035941177416278210),(579,13356212885382383886439),(580,1116998272784769085),(584,1468216364308684866),(585,1468229558850871362),(588,8301940162808614428822),(590,130306423758996),(591,963883583378350274),(592,1630372891680661578),(593,74960263815619088436625428),(594,231),(599,1117024657506951275),(602,70125113998057619821199513),(606,76171477274750967472357444),(607,102265185853589),(608,927847638929727662),(612,869298094726267039),(614,1878057675569782834),(617,118211795853513),(618,37782916796577929981739082),(620,1058449279075770522),(628,932356736383549611),(633,1058467972921122978),(638,99141657449598617896943640),(639,195719647174733),(641,11363577185613537116185),(643,1080994218401947820),(647,1058448727709048926),(649,4612100383681926307882),(650,38387564223372725196677199),(651,8523489359),(654,918840439607877786),(657,69826371133531),(658,9445872508402115453085),(669,1531274456948449348),(670,12986944728738533318729),(674,132507192090782),(676,12396716473473078771788),(677,1139540463197888700),(678,9445746390018148540569),(682,102761830983068567139164197),(685,77380144655275690619691168),(686,58337681405931763935813792),(693,14757800629119163580434),(698,1896085269292834854),(710,72846082535912671599263897),(712,202867143884836),(716,633897843965299301351253614749),(719,314474552489432264189546004505),(721,1486237360290619461),(733,4685954936513512300599),(735,8301940156211544694937),(736,7969853728537095381128),(744,1711436585461260333),(751,1878047777616207907),(758,1531273906789957709),(787,130304208838818),(789,762600988545306953025147281458),(790,69825095802911),(793,13355951675504417628234),(794,13208440770560141156425),(799,14020642490993509113948),(800,1603335347977494563),(801,1523770),(802,13356357002219727183975),(803,1486240109874995269),(804,1612358492500017231),(805,11585118260682169860122),(806,14020088499305101828141),(813,72846082585455016682127541),(817,15704498285),(831,112162871017627),(832,123710025162926),(834,29621818896379103888711705),(836,1711436583984865309),(839,1603340848153141321),(840,72846082666531905810735257),(847,4612172442925231693850),(853,13624737989),(865,37782326356634788933599264),(867,195720250826797),(868,199567937781810),(869,53174312725014208473401163096372215840),(882,131405465510039),(883,8032611661429480801512135193804826),(884,138554573168874),(900,1116991667460038697),(917,112161730027669),(921,118761551651016),(924,4612172441275964235802),(932,42540184240299690497366575717697265689),(935,8892398120349648748704),(949,237501088940082),(965,1067459227311104173),(968,130305551278274),(969,1080992568865447998),(999,140204713058485),(1002,11544002637),(1020,3984938119419493163028),(1027,4612194985665668808784),(1029,3615976216347537866788),(1030,3514709),(1031,3547457),(1032,486442641329258546),(1035,3252489),(1041,124825206662251983023669283),(1043,3416427),(1045,127243058301481241373081635),(1046,126034132481866612198375459),(1047,72844901930781155104465056),(1050,3252501),(1053,3252503),(1057,3514649),(1059,1711436583582261277),(1063,1711436584387567645),(1065,233103042428978),(1066,231453774987314),(1067,235302065684530),(1068,309514631529470910843974991898),(1070,3252517),(1071,3252519),(1073,869297544567750809),(1074,3481897),(1076,3186987),(1077,3219755),(1084,3383643),(1086,3416373),(1087,3449141),(1090,3547445),(1093,3449143),(1096,3547447),(1098,3383611),(1099,3416379),(1101,3416411),(1104,1612358492768493638),(1105,1711436585126076507),(1106,11585118262331840045098),(1107,118761551667401),(1112,229254751731762),(1115,3252549),(1116,3187015),(1117,1765453939715137602),(1118,3252551),(1121,3481929),(1122,3514697),(1126,139104127639708),(1136,3416405),(1137,3449173),(1139,227806659411204222243425370132),(1149,3615944689499939160084),(1150,3514721),(1153,3416421),(1154,3449189),(1155,69826370871351),(1158,15532464787827211018276),(1160,3449191),(1161,3481959),(1163,3383659),(1166,3481963),(1168,3984960641266122113097),(1172,3481969),(1173,869298094726373546),(1174,227055728476210),(1180,25692699261632521009700884),(1182,15532644931812305838116),(1183,9445818456959444771017),(1191,105563922063512),(1193,8892344075503443386521),(1195,227806659927713056307292815380),(1196,123709488275652),(1203,4169446090902021226537),(1211,195720318378052),(1215,864793395251372126),(1217,1603407919570575428),(1221,1603343596931948585),(1222,1603350193397997645),(1224,4612149942521025634345),(1225,1612358492768493606),(1226,314474552895283151809292992537),(1232,8892402629444485013660),(1234,1144050657277689950),(1239,1878059875398467634),(1240,1603343596932210761),(1241,96718677692073663307112473),(1243,11476992165),(1245,959372835851509917),(1255,563009331411722281),(1259,1603350193397932105),(1260,4612172461069388365874),(1261,1585336894333091919),(1268,8744810636617775857818),(1291,208915598680141),(1301,139104396075233),(1360,5192893616666457123424463413010607),(1378,1067456478330593434),(1381,14315177848892333588552),(1392,139104060276917),(1400,136354543116441),(1402,3121509),(1406,4058770141606411051078),(1407,1711436585125814325),(1409,69826370822199),(1410,869299194237984922),(1415,209464213651524),(1416,1139539911093215405),(1422,16980517057),(1423,139104396091548),(1425,93695551328666912121307177),(1426,3481957),(1427,3984938122718229372978),(1431,1531305793096949842),(1433,272379151208766884959312298022),(1434,140754468577483),(1436,563010433741979690),(1437,4612181473215237333045),(1438,1630371791967707210),(1439,1630365194897940522),(1443,1603335349118509092),(1444,3383655),(1447,118761551274137),(1453,12101573072443377524806),(1456,2924885),(1457,6815701749346197538292087801585689),(1458,3615944689499939045396),(1461,77380144655277889508679840),(1463,33249260510079333622497321),(1464,1400655222199984169),(1465,3416445),(1468,118761551667395),(1471,1711436584052072507),(1472,1139515171880214682),(1475,8523472958),(1476,132507057873052),(1477,1144052860462170342),(1479,113262516822174),(1480,1117021365884412015),(1482,1612358493171146790),(1483,196819494158374),(1484,196819964190790),(1485,139101912670389),(1486,3121493),(1490,37782326334113491792052260),(1491,69825901346895),(1494,5),(1496,869297544769216676),(1497,77380144655278989020307616),(1499,959372836119945369),(1502,69825297129527),(1506,123709488275604),(1508,1139516820946329748),(1514,209463542431794),(1515,140754468823233),(1517,14228742341),(1519,4612172463818167459913),(1521,1711436584052072501),(1526,131405465313438),(1529,208915598762044),(1532,1711436585126076501),(1535,9445818456959444754633),(1537,69825297129531),(1539,13577312605488510935113),(1541,209464213651492),(1546,572010485097439291),(1547,563003836001329229),(1548,69826572542046),(1549,1531274456545697812),(1551,1531277205727518793),(1553,12986944728738600329241),(1554,208915598368813),(1555,1612349146650828835),(1557,1139541013624791229),(1559,13208364209366475661353),(1560,93090424309049696622772249),(1562,69826572509278),(1567,139103321989308),(1568,69825498406943),(1571,869299194237984938),(1572,1139516821349032106),(1573,69826370871355),(1574,1657393389933281360),(1577,122060489056415),(1579,3984978655114875707442),(1580,128656686538949),(1581,32644797429120939409686569),(1585,255),(1588,3615976216347537907748),(1591,1153060608599883932),(1593,923343489412317364),(1594,96718677547956825762471984),(1596,131957302050973),(1599,11585127268431583174682),(1601,4612194985665668710460),(1602,4612194985665668546608),(1607,123156108107928),(1611,1736788),(1613,1058450378654703779),(1614,69826169856094),(1615,572015983461146715),(1619,116560313409685),(1624,1117024664621342920),(1625,13577366650332568428592),(1629,69825498374175),(1633,1711436584387518493),(1635,1071986469458534605),(1638,23891640325),(1641,1013428677374115935),(1644,77378373745326615895974041),(1645,140754468479163),(1649,139104395731131),(1650,1531292598890307604),(1652,1711436583985127484),(1654,1531274456545771587),(1667,2064508),(1668,1153060609472340074),(1670,11437553315291949621270),(1673,1062978720179380399),(1674,1878054926387961875),(1676,13208440772759499759657),(1681,118211795779737),(1686,13171227499348166475796),(1688,572019281995718711),(1690,1376296),(1692,572019282264154167),(1694,128657827389637),(1696,99135717566478937183559705),(1697,195717969240100),(1698,69826169856062),(1704,93091900048575592447320089),(1706,112163139592373),(1709,69825095778335),(1714,16644759606),(1717,1603340846676647972),(1718,1387139475112747028),(1719,14899961883),(1721,139103993340097),(1723,140754468823221),(1726,16644915299),(1730,1062978718233223331),(1732,2080894),(1733,123709353795737),(1735,1835104),(1739,1474612),(1748,1531274456545533971),(1749,107605761446326966176481300),(1752,534854781291855223646099546248),(1754,4612172463818503004233),(1758,34156213174252132622835785),(1761,1603350193733214249),(1764,1139541563380416668),(1767,1711436585126027349),(1769,14462751801482010001480),(1771,195721459228708),(1775,1711436585125814331),(1776,69825901084719),(1777,69826572116015),(1778,1711436583582310429),(1780,11363464596172743024660),(1782,572010485097439287),(1783,70124486750212318741995656),(1787,69825498456095),(1789,878300893853974677),(1790,14497259541),(1792,196821105041455),(1795,11437233557519181594646),(1797,1071986469458370723),(1798,139104060137653),(1801,1711436585125765173),(1803,69825901371471),(1805,810737553594581141),(1806,12987079853770187432016),(1814,131956429430987),(1815,195720318345284),(1821,572017632124297271),(1823,563008783803654212),(1824,10404224894390134603803),(1827,11437553315291882373142),(1833,139104932946113),(1841,103915929772194),(1842,9335137999664885350570),(1845,139104395993275),(1848,139101912670395),(1849,112163139592379),(1851,1058459173606678686),(1852,846777897163497635),(1856,1878069771338784859),(1862,869298094726373530),(1869,118211795656857),(1878,1135019818724311220),(1886,139104060276923),(1890,76776124715054914449703099),(1897,122608030015637),(1899,12818833502),(1901,1071986469458403503),(1903,869298094457921700),(1904,139104060276929),(1905,1612349146919657510),(1912,113811936993429),(1913,72846562344933714600403120),(1921,1116998272919437369),(1928,1144050657680375918)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2466517 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xce514870914b1 0x174c0d885eb0055 0x2fcc575403b8bae 0x1762578ade807b) (w 0x4e2040c6630f35 0xf0412c4089829a 0x26e0ed807c8123 0x1eca02ec17100b9)) (q (w 0x2b02077c6f90a2a 0x2b3430386090bb6 0x3e61e68c3e81e3 0x1612081cb4f1199) (w 0x741064107817e 0x42e03a8073090a 0x2c8a09cc8bd00e1 0x217c0fa414d867a))) (q (q (w 0x1b0411f417180e2 0x5fe37f808682fb 0x15442ab829d0449 0x1b6403f41979de6) (w 0xcd41808c5b10fa 0x124203fc1d305b6 0xd9422c41398272 0x35cc079419f8186)) (q (w 0x134c1e741b58616 0x6d60da819f0176 0x1e40e18cb10459 0x11fc28280b90d76) (w 0x16042c2843f079e 0xd945eb8e530f5a 0x1e4079864280f3 0xc2c6b98e531d8a)))) (q (q (q (w 0x394c53640798206 0x394c762859b036a 0x166c081830b1ae6 0x30d203cc59b00f2) (w 0x10dc0b740f38c12 0x1b844dd80c70866 0x2c747628bd7119a 0x5be1858d731ca6)) (q (w 0x21520dac1fb14d9 0x377c34f89470b9a 0x2a40588136837f 0x70e4358086826f) (w 0x309c19980ff1175 0x3fe48789251732 0x74616d81ed1645 0x79e28b806b1595))) (q (q (w 0x236046813f0241 0x1aa090c0db1195 0x6a0f6c62d07e2 0xb4423b401b9bfa) (w 0x1544202865a83eb 0x33620fdc3490aae 0xc5c279420d86ca 0x87601c8876842b)) (q (w 0x8c210fc00715ad 0x2dac0ba81a7171e 0x155c3f581091aaa 0xf9c19041758aa2) (w 0x15844d7423183e6 0x2dc422f423b9546 0x9360038a58847f 0x161424080bd00c9))))) (q (q (q (q (w 0x21cc15c40bd8b02 0x5260a4822e84df 0x1e72140c2d10b19 0xa5e338828985f6) (w 0x16b41bd8d55176d 0xc342c2429d8352 0xaae5bc8106854b 0x9942c085050d75)) (q (w 0x1b5c010406380c6 0xb441ac844884cb 0xad63698156855f 0x25a15dc3ff0981) (w 0x49411284df09d2 0x25e35a82510496 0x343406980d10019 0x41e19f8106824b))) (q (q (w 0x78205ec33f0179 0xedc18a831106b2 0xafe1fa8de083c3 0x374a166c0071581) (w 0x64c00f42cf8042 0xe5c738843109ea 0xb56663806485a7 0xb6629985270c9d)) (q (w 0xf2a0e1c1c30479 0x70412b4105820a 0xec2f385d28383 0x95e2c88c068077) (w 0x12f204bc0970d6d 0x1c5594303800e 0x296419d8a828617 0x165c3c8430d800e)))) (q (q (q (w 0x390218bc5850b12 0x5a62e785d502d2 0xc666fb829500d5 0xc8e0038bbd1ac9) (w 0x190a192cc631b12 0x2f8c5bf8a3f042a 0x181c5758aa30bf2 0x318c6c48609059a)) (q (w 0x3f210ac007159a 0xba4147857708e2 0xdfc1c0876905d6 0xe6c6b7800714da) (w 0xce45368f1107ca 0x251c4a088e3112a 0x182c30385f9042a 0x362430482cd0c1a))) (q (q (w 0x2bac551830b064a 0x1c631841f159a 0x15146298f10842b 0x182416682150de6) (w 0x362420f83250c0e 0x1c1858acd18c6 0xc9600386a2842b 0x1e02195c0070d39)) (q (w 0x1c506432f800e 0xcd60038a908667 0x1fb219cc0070fe1 0x1c1b8433b800e) (w 0xd060038ade867f 0x2a0a1a1c0070fe9 0x1c1b94347800e 0xd560038d0886a7)))))) (q (q (q (q (q (w 0x18fa1aec0071d89 0x1c1b74361800e 0xd9e0038b8a86c7 0x11821b4c0070911) (w 0x1c151436b800e 0xdbe00383da8547 0x119a1b8c0070945 0x1c7884373800e)) (q (w 0xe0e0038d7c8703 0x2bc21c3c0071349 0x1c07e4389800e 0x20e003808281fb) (w 0xf20dac0070369 0x1c078403d800e 0xce003803281e3 0x8ea1c5c0071e05))) (q (q (w 0x1c11f423b800e 0x1e0038b90847f 0xb321c7c5e30599 0xd6408643918bb6) (w 0x67e2d8819e821b 0x5a014c02904c1 0x13240a540178d26 0x9601281368297)) (q (w 0x81a013c5a9004d 0x1842cc41378fbe 0x9866668274840f 0x9a2091c43b0245) (w 0x2404740018002 0x1fe0e7807e8013 0xb32047c4e50599 0x188416641cf89da)))) (q (q (q (w 0x9d627582cc84d3 0xb321cac6150599 0x186c16643a98c2e 0xed631282cc8767) (w 0xb321dcc4e10599 0x4b416641338266 0x49e09382cc825b 0xb32095c12b0599)) (q (w 0x17741664135826a 0xb362f082cc877f 0x621e3c5c309dd 0x382c04b40198b86) (w 0xf263b3862a812f 0x20b4c76902d1 0x24c15e400185be 0xaf62d681368127))) (q (q (w 0x6960d28b1f0f49 0xd94228815b0221 0x15845ea8ce88223 0xd0436082108797) (w 0xf6e3be836a87b3 0x6360c9818d02ad 0x64e1a38c231b1d 0x229a1f0c77f0615)) (q (w 0xe2c6f443e38b62 0xefa1f3cd97049a 0xfce69e8c591de2 0xfe61c88ed30599) (w 0xfee1a08d45043d 0x1f843d2440587ca 0xed413482248813 0x103e64f8d8e8817))))) (q (q (q (q (w 0xfea208cd450681 0x10566318d89094a 0x102420bc77f06d5 0xf6435f830b082a) (w 0x52a151c2a318c6 0x21a039c0730382 0x7021eccdf7170e 0x87a0e0c39304b2)) (q (w 0x1de41264393894a 0x32c0e0440985b6 0x70e14681c28383 0xefa146c237188d) (w 0x318c6c444158816 0xcde19b83328843 0xefa11ec2830479 0x85a141c1330766))) (q (q (w 0xc2a022c045067a 0xe3432142178b2a 0x10c606d88d4885f 0x195a21dc12d0599) (w 0x11ec00a443d8fc6 0x1a6416880770a9e 0x5438d8016887f 0x2cc34c82d1054e)) (q (w 0x2f6c71684c6854f 0x169408b8ca7059a 0x110e3798dc8822f 0xaa4343877b093d) (w 0x23c1c842a980ee 0xa1c10e8092888b 0x182c3d8873b04ce 0xea41c842678c1a)))) (q (q (q (w 0x4b41df444984ea 0x111c739864288a3 0x832223c3df07de 0x9fc23b420d87a2) (w 0x16941b643d18596 0x81c285806486db 0xb32103c7e3087a 0x13640ae80b5039e)) (q (w 0x142c21e40b5825a 0x5763f183d10dda 0x48c2a9855d0de1 0x60434986510c9e) (w 0x16dc24c8db10b82 0x48e3bd804d0352 0x6064818b73052d 0xefa14bc4a506cd))) (q (q (w 0xdb408b809f0b1e 0x13405a830b0b4a 0xe4a04fc19f0346 0x27c6c78609186a) (w 0x84419888cd1856 0xe2c0198d89052e 0x2d60e6826a813f 0x1b1c35784a1050e)) (q (w 0x1cdc60c8b030ce2 0x20444928901123a 0xb6c458892d10a6 0x73409085a2822f) (w 0x209c71786710942 0x87c07780ff1206 0x15942b1830b0ef6 0x87a077c4a9175a))))))) (q (q (q (q (q (q (w 0x1a4c0f48b49172a 0x25dc11a822b1202 0x19423482cb04fa 0x325c2d883e30b02) (w 0x3fe02686bf01de 0x45c07f86091831 0xd0402e8c790706 0xe2c1988d8f013e)) (q (w 0x365c35f824d0066 0x1ba204fcd890422 0xd9a090c1a902ba 0x16dc0908d730246) (w 0xcc1c58331013e 0x15546b5409f98c6 0xd9a091c90311c2 0x1b8c103415d8ef6))) (q (q (w 0x1684090815d033f 0xdbc09142078352 0x22c41c18079192e 0x9346cb82db0d7e) (w 0xe2c185809f066a 0x204c1b784fc8247 0x1bfc02e806b00f2 0x23044928c071976)) (q (w 0x1afc1078de30246 0x81c6c7854301da 0x9346318d890616 0xcd4108838b0066) (w 0xc2c631815d013e 0xc2c631815c8247 0x16840cf812082bb 0x9ac60c419f8352)))) (q (q (q (w 0x209c33786af0942 0x24940e681d5120a 0x34e46038257124e 0x365c35f834100ba) (w 0x36246f181230eca 0x67c6c7824d18c6 0xe2c019830b02ba 0x81e04f83350422)) (q (w 0x124c02388b91025 0x24244628b5b096e 0x36f433786f90dfe 0x1e464b836f0ac6) (w 0x67c6c78543040e 0xe2c091876502ba 0x3b435f8033041e 0x362404f83350422))) (q (q (w 0x19da023c30b18c6 0x1e64818b730512 0x27e12683371b2d 0x8d2091c77b043d) (w 0x13434c8def04fa 0x2c7c3f0820c82bb 0x11a4691419f85a2 0x11c168815d06de)) (q (w 0xcc41c58033013e 0xa8412142078616 0x30c631841d0b06 0x1bbc73981830e82) (w 0xdec16b865700ca 0x8360d487eb0b5a 0x87c2b086591021 0x7407582a9072a))))) (q (q (q (q (w 0x10745c7822d1cc6 0x15443a5811118c6 0x195c0328e730306 0x57435f837b0e9e) (w 0x1fac1e884130352 0x325c1c482d10b1a 0x16343f583d1041a 0xb440ae819f0826)) (q (w 0x9346cb82db040e 0xcc41c58033008e 0x166c18540eb813e 0xbfc33a4111992e) (w 0x238c2bb857d0eca 0x17e45fc8947120a 0x365c35f81110307 0x27c023819f1a0e))) (q (q (w 0x363c103838b0066 0xfdc094411181d6 0x285c66187b507ea 0x23f44a4827708aa) (w 0x25dc4848b25120a 0x3b4126841f0682 0x341c6cb8bad0d7e 0x3ac6c48d8f040e)) (q (w 0xcc04f8047033e 0xb1c1c841298716 0x111c3db86070c12 0x1b745c481a30186) (w 0xb440ae824d0252 0x36240888d8f0662 0xcc04f804701d6 0x60c64b41118716)))) (q (q (q (w 0x341c6cb86bf0222 0xcc04f8047033e 0x3ac6c782070716 0x23c032404798c6) (w 0x1ed2075c6b50406 0x10fa088cee30636 0x43a00bc01700ea 0x378c65d87b30dfe)) (q (w 0x363c10880ed083e 0x182c6f1810e80eb 0x3b420f80750c1a 0x32ca03acd8f0422) (w 0x182c01c88770126 0x43e1088de3066a 0x39cc26885d3011d 0x1741ef844b0d6a))) (q (q (w 0x43c1b987b70de6 0x225443c8c7f0c86 0x4f44a489411252 0xec46618189028e) (w 0x107c0c3807500aa 0xcec6c78d07041e 0x330c2ff816480eb 0x1e6c65d82b4821f)) (q (w 0x1c0437f8b730ba2 0x43c31e87b311f2 0x4f6380817e8253 0x87c68980970829) (w 0x190c1a086f30df2 0x1edc1f78c190f66 0x341c5d681290bd2 0x84419a8d8f0a86)))))) (q (q (q (q (q (w 0x1b5439c86428253 0xefc0108119012e 0x51e5d685ff0bfa 0x190c04b82bb0a39) (w 0x23c11b81470a26 0x4f435a86b704ea 0x844379805d0f62 0x51e30686090c0e)) (q (w 0x1ed44a4892904cd 0x1b4c36a80211986 0x150c5d6820f100e 0x4a40a38211066a) (w 0x107c185833100ea 0x363c019824d013e 0x11c6cb8d071b12 0x1b54641415d8716))) (q (q (w 0x17fc2fe8021075e 0xcd42a18bad02ba 0x1d409481470422 0x93404f830b0662) (w 0x341c6c48d8f0066 0x51e1c580471b2e 0x182c0a38de3010d 0xc2c03a81290c1a)) (q (w 0xe2c01983311b1e 0x9346cb8047013e 0x84203acd890422 0x160a094cd0702e6) (w 0x11a41b780a30b5a 0xebc13180c1060e 0x1cdc43b82b700aa 0x21fc494803900d6)))) (q (q (q (w 0x25241fa83f7120a 0x1b343cd87b5128e 0x107c09485390a7e 0x27c019820f0716) (w 0x9346cb82db175a 0x362468383350422 0x16b4669412980ea 0x7540d7836f0f66)) (q (w 0x51e68386cd075e 0x1ed404983f70439 0x1ed2049cc851bc6 0x846f187b300a6) (w 0x14fc0a380930762 0xcd45d685370a72 0x36a029cd070d9a 0xac2e3831d0132))) (q (q (w 0x197c3d987b50112 0x35ac6a184730eca 0x24a448280790302 0xebc1d88927124a) (w 0x320c39a82fd05f6 0x83c20f86cd00a6 0x365c16d8bad0066 0x341c19a8211049a)) (q (w 0x1d40d486311b12 0x14e094809f0716 0x14c03ac6f90725 0x14e63182111b12) (w 0x19f433d81f300d9 0x11c3d2406d984e 0x932044c05300f3 0x190a049c21f1a62))))) (q (q (q (q (w 0x2243f1809306ba 0x14c10880470716 0x14e2528c631b12 0x152c2a68553079d) (w 0x1ddc6c440898fc6 0x134066836c8133 0xa7c01740cd8b4a 0x33422087ac805f)) (q (w 0xcc4185806109a6 0x27c0198053008e 0xe2c770838b00f2 0x1ebc14b4053808e) (w 0x10ba029c42100a6 0x398c35b80071606 0x7e421a87d71b12 0x50c00a84b5053e))) (q (q (w 0x5c34c82a70166 0xb44023809f049a 0x5e019838b00a6 0x19840c0890f0221) (w 0xa8c1a08d97049a 0x1866c48007043e 0xe2c0308ce31a0d 0x2c0c321406180a6)) (q (w 0x3624126800700c2 0x181c1b940618ef6 0x4cc304837280f3 0x190c15d8079030a) (w 0x1c5c581819d01be 0x1e66c786f30a8a 0x33650b8af513ad 0x9040e681f11055)))) (q (q (q (w 0x148c43881b10e1e 0x21541d380310056 0x19c206fc2db0cb2 0x241406f86d903aa) (w 0x55a06fc659019a 0x251c3268cbb052a 0x19640668e1701be 0x21ac12040df8c12)) (q (w 0x21c00681cd1046 0x15a42b38cbb01fa 0x251c4a0870f10aa 0x37c02a868906e6) (w 0xb6c5d68609074e 0x15632c8e171a0e 0x3ac32183ef0a25 0x37e43586a70392))) (q (q (w 0xc1c5a380a70ad5 0x21c02d80df1a86 0x17fc1d8813b1c2e 0x251c42a887f120a) (w 0x330c65d82db0cb2 0x73c35a405b857e 0x1b640ea8c0a814f 0x32ec043802108aa)) (q (w 0x33402a805b057e 0x363c03c86591c2e 0xcd46cb8bad049a 0x51468386a71b12) (w 0x5c030877b043e 0xe2c04f804700a6 0x42c3a2822c80b7 0x164c3488ead04f6)))))))) (q (q (q (q (q (q (q (w 0x1b9430f84010376 0xa0416885450e2e 0x216203cc5a10826 0x391a06fc569023e) (w 0x114c41d800d01aa 0x1ae438783c700e2 0x229408e823700da 0x18d44448bad06c6)) (q (w 0x365c3218003121e 0x391c41d80d481d7 0x892006c00d00e2 0x3b4006815f1db6) (w 0x1c3c036400d8ace 0x226442a800d00ce 0x2eb407680df01d6 0x18d444483df05b6))) (q (q (w 0x365c3218003121e 0x1942006c3350cb2 0x1544739800d072a 0xe5c03c8ef30aae) (w 0xa043f584130b42 0x1dec10f805b0352 0x362403081451a0e 0x934023809f0662)) (q (w 0xcc1c5805305a2 0x361858777002e 0x4b405389a10269 0xce04b8b04802f) (w 0x12a023ce79017d 0x14e115822d0d32 0x363c1a080a117f1 0x116c09c405b8cc6)))) (q (q (q (w 0x1ab4037860d0516 0x198477188a10c92 0x362410f8007193a 0xe42030c2a30682) (w 0x2cd433f406784ea 0x1ea413f8391077e 0x1dec3c9406d8f4a 0x11a44ac836e80f3)) (q (w 0xa8c33088110616 0x248419a40978d4e 0x181c49f409f992e 0x25e3ef80970b76) (w 0x2861268e3b0c85 0x1942c2815b0f59 0x63c11940bf8dda 0x39c4214842b09ea))) (q (q (w 0x16b41bd40df872e 0x3a6c18540eb8352 0x42e1f0830d01db 0x3992088c3430f51) (w 0x3514091411f8a8a 0xd1c12683e90682 0x4a618580990616 0x37b408c808f0599)) (q (w 0xd5c454889706fe 0x1eb40418643072e 0xccc1268e0d15c2 0x363c36d83470216) (w 0xdac6c481291456 0xd0a076c0ed0f9e 0x3b40948d7718c6 0x4d65e2830a8217))))) (q (q (q (q (w 0x9e420c808505b1 0xaac35586b50ef6 0x3ec18585950b02 0x2ec46683c31736) (w 0x1f440768135018e 0x2160948d770216 0xc5418881db06a5 0x9a076c0bb018e)) (q (w 0x41c07683d307aa 0x4a408580850b52 0x192013c10b1b16 0xf8401340858556) (w 0xfe41f98580804f 0x44458f87ac81db 0x7dc0a5801881f7 0x34f41df4019848e))) (q (q (w 0x3b42c2410b859a 0xe5406b83be81db 0x35c1c24111978a 0x84414283408253) (w 0x74414c8d34826b 0x189c3bd821f0656 0x12c0068791003a 0x31ca00ecd97049a)) (q (w 0x21f424188a901be 0xf9c6fd862d170e 0x743d6839702b6 0xd1c5d6833f001a) (w 0x28c01382110666 0x2f142ca81110b02 0x9c1b58d890616 0xc2c2ca8136803b)))) (q (q (q (w 0x35c085401d803a 0x136402f80bc81bf 0x386c05e410b8176 0x35c085815b078a) (w 0x2fc56287ac817b 0x34c4091410b9ce2 0x1e405e86430223 0x3624108830b178a)) (q (w 0x16a4013824d06d6 0x5641584079803a 0x1f7c2ac81770cae 0x7600e85a900f2) (w 0xe42031c25300c5 0x4de1ca80798e66 0x9c409cc6ab0d75 0x18c241413b87ae))) (q (q (w 0x1469180c30172 0x18e2d6840d0616 0x30c05d88cd0275 0x18c18580051a46) (w 0x9c1b58d89026a 0xaf400e4063803a 0x40c75e406380c6 0x13c41c8410387c6)) (q (w 0x641c683950652 0x660328e71048e 0x1dec1df8419097d 0x1adc20d83c7072a) (w 0x40c46682490d76 0x30c26980650b5a 0x1403d847d0172 0x6407081348207)))))) (q (q (q (q (q (w 0x11f405c81031b12 0x14269807b0186 0x16031801d0616 0x1f7c2ac81a50cad) (w 0x742d68063000a 0x35c085400598c6 0x662c08481017a 0x1512002c3e10009)) (q (w 0xb3400bc0170266 0x166c094401d811e 0x18e03c83bf0722 0x47c36d808f1d79) (w 0x1e60dc82510686 0x1ecc3db83db000d 0xed420580790c0e 0x14185802700c6))) (q (q (w 0x37b412640799b12 0xc2c3bf83470173 0x362403c80051b1e 0xd1c601864280f3) (w 0xc2c031860700f2 0x18244bf40bd804e 0x146c780d78efe 0x40e3bf800c81c3)) (q (w 0x1e418580e10179 0x30c07d40799b12 0x16c41f185851ce2 0x1ec06f8584817b) (w 0x9e2cb8027017a 0xc8a05ec77f0499 0xd1c01380c38c12 0x1e418580051b1e)))) (q (q (q (w 0xd0c36d87ac804f 0x134c73880270372 0x362403c80050616 0x312c1248442804f) (w 0x12fc04e872b024e 0x161407684d3077e 0xb0c03d847d0b2e 0xd1c013864307ca)) (q (w 0xc2c06b80790616 0x362401380051b1e 0xe7c015400598c6 0xb740d8820110da) (w 0x4c406589e8804f 0x1ee1ca839080f3 0x8ec319809d89a2 0x15842f640d7904e))) (q (q (w 0x89409983be81bf 0x3ee09583be81c3 0x2d1a085c3b30449 0x240c47088b10282) (w 0x8441098d88823f 0xa12094c4a5043e 0xc2c1088341082e 0x1df4006412b9b12)) (q (w 0x1dfc1b581288263 0x4ce73581298616 0x1f7c036c39500d9 0x4d42b08096826b) (w 0x4cc32180830616 0x362409484a5043e 0xd041268005192e 0x19ca04bc1291456))))) (q (q (q (q (w 0x4a617080290282 0x1e9a04bc3e1012d 0xdac3da41338786 0x84403a8d88826b) (w 0x25c1a18c6e80eb 0x11142288e710256 0x181c3048c4b0c86 0x363c1a3812b1b12)) (q (w 0x6e203ac075012e 0x4ae09580970686 0x3624095877f12fd 0xde203ac0750616) (w 0x23644d8579011a 0xc2c3bf81351b11 0x4ae6c484a5000e 0x2362b088e10119))) (q (q (w 0x222c42a81dd01b9 0x4d636d8ae081bb 0x1edc09dc6070889 0x362403a812b026a) (w 0x5c1df413586d6 0x9cc13741418db6 0x10a4625828f04b6 0x37444c88ab06fa)) (q (w 0x504321823f0732 0x18343bd821f0cb2 0x1cc4303830b0c16 0xd1c5d6812b00ea) (w 0x325c6c480971b1e 0xb6c006836b000a 0x1edc12681351b2e 0x3761f08d8906d6)))) (q (q (q (w 0xd1c6c780b91b11 0xcca05cc0dd012e 0x15e40c980a3069a 0xf0c00888df11ee) (w 0x17946c486090172 0x325c2b080971b1e 0x190a05cc0dd000a 0xd1c05c8135982a)) (q (w 0x3746c480971b1e 0xc7c01f808c8173 0x23842b0857708e2 0x19640ea8b46807f) (w 0x18ec29e81c5031a 0x23e4316829513b6 0x237c47288e1164a 0x17942b08609183e))) (q (q (w 0x23846d4803e811b 0x4421182d2807f 0x79c02c80df11be 0x18ec31c8319084a) (w 0xfc45488f913b6 0x182431682950f6e 0x4d41ba85e50ac2 0x2eb43538731011a)) (q (w 0x325c6c48d971b1e 0x4ac06e80b9068e 0x318c002809700ea 0x7c4120882c800b) (w 0x16636486ae807f 0x141c1e783f90939 0x35cc3d287a904fe 0x1d600287e319b6))))))) (q (q (q (q (q (q (w 0x141a046c0f90009 0x181c1ef83910f16 0x79204bcc19050a 0x2e62bd80c10152) (w 0x30600287e30329 0x140448d730241 0x1426984328113 0x1ac415d8c4881bb)) (q (w 0x1eb405d843b04ea 0x39206fc005077a 0x3961c883bf08ca 0xf345d881c11791) (w 0x19c07040f9800a 0x2c4406581e080cf 0xef464d8005160a 0xa3459f40e1800a))) (q (q (w 0x48614286f707be 0x462b085e50021 0x3122033c40b00cd 0x2ea09ac00507fa) (w 0x2ee00283cd018e 0x640a0cd310c85 0x662cb82110b0a 0x363c07980df0281)) (q (w 0x1dec1088d89043e 0x18a0a0c77f049a 0x363c64f82110336 0xd04207821e80c7) (w 0x17c1b280fe8287 0x50c05f80190f5a 0x18c2cb84d3079e 0x9343bd821f022e)))) (q (q (q (w 0xa8c6cb8211000a 0xe0c6c4834100ba 0x45a00cc77f0282 0x1dec10f80f301de) (w 0xe0c1518d97049a 0x6464b8229066a 0x50402e83411b1e 0x1ddc3bf82111b12)) (q (w 0x642ca80c08033 0x1ec48b864480bf 0x18e4d88c571202 0x1b600287e300d9) (w 0x49413581c30f75 0x11c412f81e30c66 0x215440886851236 0x34c036856100b2))) (q (q (w 0xcd42ce80890666 0xf745ca8c2700c6 0xb6c06b8889121e 0x8445d6800d049a) (w 0xe0c02e82a31b2e 0x643bb8d890682 0x1dfc02f8c97043e 0x640028d730ef6)) (q (w 0x190a02fc08d0033 0x18e3bf8d890126 0x1b6631805f0281 0x4c07c877b00c5) (w 0x84464b8dbd066a 0xa8c02f8d8f06b2 0x646318d8900ba 0x4e0368383000a))))) (q (q (q (q (w 0x1282031cc190421 0x3c449284d1104e 0x84419a8063180e 0x4c06e80899b1e) (w 0x1b4151834100ba 0x64631805f1b12 0x8c06880f48027 0x15ec28181d5035a)) (q (w 0x210c44285f70bf6 0x215c3b58327101a 0x113a00cc0af05b6 0x12011c1a1080e) (w 0xc2c009805f963a 0x5140a0830a8027 0xc2c3bd806080db 0x5f44808b49122e))) (q (q (w 0x17c108805d1316 0x34d46c48d8f0682 0x140368d970026 0x764090406198c6) (w 0x1e4099406d8ce2 0x32c5c084370a4a 0x71c431830f062a 0x1b600283cd00da)) (q (w 0x8440368d390c85 0x9340308d8900be 0xe0c1a082a307c2 0x3b5c070406d98c6) (w 0x36243048bc906b6 0x237c597800518c6 0x363c2f285610022 0xf346318d89192e)))) (q (q (q (w 0x37c030800500da 0x444185407980da 0x318c6c48211049a 0x6d2049c005028a) (w 0x24c32140bf894a 0x1b61f0806d00f2 0x3624304805f00c5 0xc2a031c3411b1e)) (q (w 0x22404b80ed0b2e 0xa8c1a08d890dee 0x18c02f82110f5a 0x1b46318005079a) (w 0xf8405f406380c2 0x140318b1d02de 0x1e6030806d18c6 0x2ec57081cf062d))) (q (q (w 0xc2c304813b01e2 0x18c6c78d8900f2 0x186030806d18c6 0xaec11281a10895) (w 0x93409a864280c7 0x262c4808427049e 0xc2a036c0131a6a 0x8dc036856100f6)) (q (w 0x1742508b3f09a2 0x240448b82a300c2 0x4c69a83411316 0x365c1c184210422) (w 0x1846b9805f192e 0xddc3dd406d800a 0x28c59f85cb060e 0x2645e2805d0942)))))) (q (q (q (q (q (w 0x242c48b88850616 0x1d44c589671202 0x74c16e805f0422 0x34d46cb83550c86) (w 0x4c0368d7319b6 0x23400280610fc6 0x34b45a3400580c2 0x7fc0628ef28027)) (q (w 0xd3c01180530a8a 0x1a02011c7eb05a2 0x156449f86570446 0x1fac4a7405d8b3a) (w 0x156449f864f077e 0x5a02fc3950b3a 0x12c200bc12d1712 0x3642a4846b091a))) (q (q (w 0xb6016801f11ae 0x22c422a82b30251 0x240c4708b730bbe 0xc2433687a080c3) (w 0x23a44718885128e 0x180c058895680db 0x2e7410240758762 0x365c16d80bc80f3)) (q (w 0x7540aa407b8616 0x23636c8089875e 0xec4301806d0af1 0x3dc0e9804880db) (w 0x7ac19980af1862 0x8440a808702c6 0x21ec3248e01131a 0x24b441f890f1202)))) (q (q (q (w 0x19646838bad1162 0x24fa024c0050952 0x1fac0248561072a 0x180c05883508093) (w 0x263410440938762 0x24044a081fd0c92 0x22c44968855121e 0x180422640978cb2)) (q (w 0x192443f821a8133 0x177c0e6890f0602 0x15942b1802b01b6 0x1241a38369012e) (w 0x2646cb8093175a 0x2340028d070cb2 0x1260028d971a0e 0x7c2be8b611319))) (q (q (w 0x2362b2817b0052 0x87c185807b0091 0x1b403c40499b12 0x15c15986030162) (w 0x325a02bc2df0ed2 0x32024c4a50092 0x318c024800d87c2 0x251c22a802c8093)) (q (w 0xbdc634890d0c02 0x2eb431880b105f2 0x1da432c8c971a0e 0x1b600282e105be) (w 0xd1c1fe84130045 0x1b5c47181c70436 0x34d435f82a30db2 0x24e43fc857b16ca))))) (q (q (q (q (w 0x341c5d6873100da 0xb6c12682dd0c86 0x47c48786351182 0x1432c8c970ed2) (w 0xbc41798b648047 0x10246c4406d8ed2 0x196464b806d0046 0x2d1c0e6802c8047)) (q (w 0x240436c80a90c6a 0x23ec460890f0c02 0x32403a892d1022 0x352016c659023e) (w 0x2224703832102d6 0x9441c85df03e2 0x2c436c86d70042 0x9345ef8025815e))) (q (q (w 0x158c2b285710efe 0x341c6c4802d0616 0x143988631175a 0xec430188e680db) (w 0x234300802a80eb 0x73406d807503aa 0x15942b1806d0026 0x18c43988d89005a)) (q (w 0x87c32c8d07175a 0x8c631800d000a 0x365c024833506de 0x4e252821f192e) (w 0x38fc4ec85650359 0xa8c1a0838300b6 0x146838d8f0bf2 0x15c014880a8047)))) (q (q (q (w 0xa63b482df05c2 0x22c043818b0069 0x234c14989db0432 0x23e4487881710ea) (w 0x544015802110c2 0x74c60b80290126 0xa632c85f91322 0x7c443481bd1101)) (q (w 0x7c35381cd1ada 0x305c15f8023011a 0x24c6c48659175a 0xb6c1a883af0742) (w 0x146838d8f0bf2 0x363c05780190047 0x8e421740198cb2 0x7e421a81c71cc6))) (q (q (w 0xd9400a84b5005e 0x64199804d0166 0x1a6416883e1049a 0x1cc46c480291a6a) (w 0x363c2fc8d97175a 0x87c254841f1a0e 0x4c6318005094a 0x940114015992e)) (q (w 0xb6c06485650ac6 0x36d4185877f049a 0x365c5d684a5043e 0x5419a8d070bf2) (w 0x140098d8f192e 0x854095401598c6 0x318c00283470026 0x3f2006c00d002a))))))))) (q (q (q (q (q (q (q (q (w 0xf2405c4013839a 0xb1443e88e100c2 0x1b343cd82b31206 0x365c5d68b73001e) (w 0x341c0068211192e 0x145c6264015800a 0x8200cc087027a 0x24f2007c455001e)) (q (w 0x38a011c3af03aa 0x8c01082610aca 0x3c4a3890511c6 0x5b46f180930032) (w 0x2eb43be824d05b6 0x362468386cd1b2e 0x544448925000a 0x1dd464b800d0422))) (q (q (w 0x318c1b3400f8262 0x36002800d001e 0x8ba007c2c90449 0x5658186af04be) (w 0x663f58aa10d01 0x3a012c7eb00b9 0x15143ac875b0aa2 0x392007c3250fd6)) (q (w 0xe5416b8bff0efe 0x3ac73940298b2a 0x1d3a016c7eb03ea 0x2e240d383bb0032) (w 0x159c013402f8b2a 0xd613a838e804f 0x147400ec6dd0039 0x73401f4049802e)))) (q (q (q (w 0xac01881b110e2 0xa2018c2db0cb2 0x2ac1a840298fd6 0xfe1d082dd0bfe) (w 0x98202bc6d904c9 0x251c05281d5120a 0x15c3ce837102aa 0x190c1d08bad007e)) (q (w 0xfe0028d071b2e 0x2e9444a813f0355 0x330c2ff894106a2 0xe8416e86d900ae) (w 0x192c09f83a280b7 0x25040e48855112a 0x1e741b88155128e 0x20d4438803f00b6))) (q (q (w 0x31040388039010e 0xe8448786491c02 0x2eb432182dd0006 0x1432c8d971a0e) (w 0xaec13480348073 0x36aa01ac049002e 0x5a417b82f508ae 0xfe44d887d1206)) (q (w 0x22c423c86410361 0x1964481803f099a 0x584043403f916e 0x192470087b7059e) (w 0x196401f88f9121e 0xdc425802b0c12 0xac02a80bc8057 0x2eb4661879f00ae))))) (q (q (q (q (w 0xdd43538d890e62 0x1b5c36c8d8f0bd2 0x2f2015c0051a0e 0x79c70e40379976) (w 0x9b402a80051a0e 0x38043db8037806e 0x252c48888fd0c92 0x341c36b802b128e)) (q (w 0x1a9c32c8731083e 0x363c6c4860906ea 0x59c07e402b800a 0x11bc26a803b0ad2) (w 0x250443c8bad09ee 0xdc0028d071146 0x8c338866f039a 0x1c3438787b7120a))) (q (q (w 0x228c29188f9128e 0xd4304802b1d02 0x15b4353803906ea 0x107c6c78d971a0e) (w 0x146c486590e62 0x31040e681708047 0x55432489931c02 0xe845818c5b121e)) (q (w 0xae32c82dd0006 0x2cf414885751235 0xe4404384d10f6a 0x3274303860b0c1a) (w 0x6cc50b8cc30042 0x2d43d940378a46 0x19c459e806f1c02 0x2414488891d1306)))) (q (q (q (w 0xac01b89471292 0xa8c1a080070366 0x2eb433c86590046 0x36246c78d971a0e) (w 0x146834023800a 0xee0028338806f 0xf201fc00506cd 0x14181403d800a)) (q (w 0x1600282148093 0x8e00680230245 0x8c02ac77b007d 0x1b14381802a8047) (w 0x365c01b86430072 0x8e011830a8057 0x115450b8cc30041 0x14dc40786ca8073))) (q (q (w 0x7c01c810f129a 0xc640c680870de6 0x37dc70b842d0f66 0xe636b86d90d7e) (w 0x181c3048017077d 0x362401b8bad0072 0x105c63a4039868e 0x380403588730572)) (q (w 0x25340ea8911101e 0x273c57f8155128e 0xdc70b8df70072 0x365c39883471b12) (w 0x327201cc03706d2 0x7344888e0104d6 0x6cc59d8b39128e 0x1c0248aff02aa)))))) (q (q (q (q (q (w 0xdd401c82a30682 0x342b6821f0056 0xda41a38d891b2e 0x8c01d877b006e) (w 0xfa011c30b1b1e 0x8e6318023094a 0x27640d880e90dcd 0x1dec014402b85ba)) (q (w 0x54c6ad80868073 0xc48786491c02 0x1924035403b8cb2 0x2244489804981a6) (w 0x21a02dc76b10a6 0x17144448ba701a6 0xb4199805b0062 0xb6c15f807f1a6a))) (q (q (w 0xec321877f049a 0x1e642fa8057003e 0x1b64353841f175a 0xdc36682110dae) (w 0x9a016c21f0cb2 0x25040e68855112a 0xd8416e8239128e 0x365c01b8bad0c86)) (q (w 0x222448780488077 0xb6c32c805b0062 0xcca018c01f057e 0xe5c00c803105ae) (w 0xdc5d686890f3e 0x1fac1ba821f0d4e 0x2024c77f049a 0x3f400f81cd1aa2)))) (q (q (q (w 0x15a42b3816d00d6 0x222c48888550c92 0xafc024894710fe 0xec3bf824d05b6) (w 0x15b410f8659005a 0x1b643538d97175a 0x1b3410880390dae 0x1dec0068023006e)) (q (w 0xac27f80268003 0x7344828855112a 0x25043248e0103aa 0x384c4878155128e) (w 0x196416e80030742 0xb5c73980188007 0x48a013c7eb01d6 0x1a9c01b8bad0006))) (q (q (w 0x9c01883328007 0xdc5d685f30bea 0x4a013c6430d4e 0x2444338816d0c92) (w 0x15a42b389051116 0x9c3cd89d9128e 0x196412682db057e 0xdc044821f0efe)) (q (w 0x365c01c877b0006 0x154000800d0046 0x6c402c40019b12 0xb6c1f78c27036e) (w 0x1c4435877f049a 0x380464e86110322 0x35144c986491142 0xa8c10f8029000e))))) (q (q (q (q (w 0xdc1a0825d121e 0x15b46cb8bad0c62 0xa8c04483830ef6 0x346cb8023006e) (w 0xc2c6c4800100aa 0x1dc38b81968003 0x9342ca801a8007 0xd1c6c48037175a)) (q (w 0x4011800d0efe 0x80c16a40019b2e 0x318c000830a801b 0x187c2ce86548003) (w 0x4e0d087eb0ab2 0x254c0d480e70d01 0x1654328401b8fd6 0x8e30f81a10fd6))) (q (q (w 0x618581030001 0x9e14184490449 0x14a015c2ef0001 0x6841ce8ef317da) (w 0x2ecc2ab832d054a 0xd642ca8109055e 0xb600082d1053a 0x40ef81db0109)) (q (w 0x6a42d086508063 0x2d8a01cc3950fd6 0xee0e58d410862 0xac674814919c9) (w 0x23c1fc83128093 0x168408a40558002 0x16600081a906b6 0x39dc12280fb00c9)))) (q (q (q (w 0x23c13a815f044a 0x29c35b86b50416 0x25fc5c386f30e1e 0x16e1ca8631044e) (w 0x32c093808f0219 0x17600083bf0722 0x152030c4330001 0x44dd84331712)) (q (w 0x1b674d800080ab 0x6a4140837b1aa9 0x10ca037c0010b42 0x1045c781a106f6) (w 0xc14018802d00a6 0x1bc16887eb0b2a 0xea4085402d8002 0x6a42ad86530063))) (q (q (w 0x10600081fb0fd6 0x242029cd8b0001 0x5c1668027011e 0xd6c00040278002) (w 0x1de1af800080eb 0x203cc3590001 0xc44000407b876e 0x21601581d680ff)) (q (w 0x2044c0c70001 0x2dac000408b8692 0x23e4178000811b 0x2048c02b05d9) (w 0x355400040938782 0x28e2018000812f 0x2052c1990001 0x16fc00040a78202))))))) (q (q (q (q (q (q (w 0x10e02180008153 0x2055c3050001 0x3b7c00040af816e 0x1f603e80008163) (w 0x2059cc470001 0xa74000409b8136 0x2de0f08000816b 0x205cc1070001)) (q (w 0xabc00040bb82ea 0x2fe1558000817b 0x2060c1050001 0xcc0004047808e) (w 0x5601580148003 0x23a015cd85015d 0x9440594033991e 0x2e2400140af87fe))) (q (q (w 0x2341688063034e 0x19412581388007 0x2c2046c0bf0172 0x2c603d892b136e) (w 0xbc0118025001d 0x24c12c8066801f 0xcba00bc01d002e 0x17c09b40238162)) (q (w 0x2dc044800c805f 0x80c0008e0b0576 0x36065807e8003 0x17e04d80bf00c1) (w 0x2bc03d80790005 0xee41c840038fd6 0x104403c805480cf 0x190c12683ef043e)))) (q (q (q (w 0x55a02ac3e11b12 0x370c50b884f1882 0x2224386890316e6 0xafc1f7814d0f6a) (w 0xc2a049c037175a 0x24c19980b980da 0x362410f80551a6a 0x20c12686431b1e)) (q (w 0x309400f405587c2 0x24e01b8bad108e 0x21540ee845d172d 0x22fc04989471222) (w 0x385c3db806b00d2 0x26415f83ef1882 0x12a401b8bad0cb2 0x8465d808680d3))) (q (q (w 0x88415f86d9074a 0xcd46da8e17019a 0x2eb464b83ef0cb2 0x15464b8069006e) (w 0x190c1f0824d0106 0x1566c7821f1b12 0xff474680330161 0xc2a019c0a300f6)) (q (w 0x19c04782bb04d2 0x2fc02380730182 0x1f4030807f003a 0x15403d80790136) (w 0xf42ff8014803b 0xd0415180070102 0x285c48d821f0cb2 0x565d68037128e))))) (q (q (q (q (w 0x52011c0170045 0x8c1a08d191222 0xcc126801d1a6a 0x363c20f8d89043e) (w 0x121c1c6401580aa 0x35144a483df123a 0xd0415180070102 0xc2a00ec037043e)) (q (w 0x17e403d801d006a 0x363c02a8015192e 0xc2a00ac0371b12 0x1fa00ec0150052) (w 0x111402e84bf012e 0x1e40378395077e 0x8e00e80150616 0xe54014c7eb127d))) (q (q (w 0x135c1a587d48067 0x7a406d80a71196 0x245c4c98c270d5a 0x12342b289011692) (w 0x2ec4088983091e 0xcd41b7804b15fa 0x196403783950066 0x7464b8015043e)) (q (w 0x1e41f08083049a 0x8c00382a30682 0xc2c01b8bad1b12 0xcd41b787488047) (w 0x1fac01c8333004a 0x1a3c0f583348067 0x243c19e89030666 0xa8c0038d191666)))) (q (q (q (w 0xfbc64b80330682 0x34d4185821f03de 0xf8412680830046 0x7400a8d890c86) (w 0x3a34020800c8047 0x1ab2006c07b0116 0x260c4808917013a 0x87c32c802906de)) (q (w 0x5e4018830b006e 0xd0403d87eb00f2 0xc601380070546 0x233c1ef86470f75) (w 0x11c411b800b0166 0x260c35686af0396 0x240c4138d151bae 0xc469a8d19121e))) (q (q (w 0xa8c003800d049a 0x325c01180270682 0x19646c48015003a 0x2e01b8bad043e) (w 0x366c480070f65 0x362430483e1070d 0x2da00ac00b1b1e 0x2e2436f80890a1e)) (q (w 0x1ecc37980010c12 0x122000cd8f0c12 0x25045fc8a170db2 0x464b801111be) (w 0x3400a837500f6 0x107c6c48d8f0c12 0x601b8bad0016 0x363bf80790059)))))) (q (q (q (q (q (w 0xc9402282ad0eb5 0x1bcc5c48025066a 0x244c68c8c2f0682 0x7bc0a6888d10ca) (w 0x2ac1f7800d1a6a 0x1dfc2ca824d0106 0x1fac10f86591b12 0x405a83330c86)) (q (w 0x15c593400d8616 0x47414d8087066a 0x1bcc386870f0236 0x17bc32180a106f2) (w 0x1964041885511de 0x4601b8bad0ac2 0x5664b80c90669 0x20c0088607127e))) (q (q (w 0x17bc3f58d890efe 0xc2c01b8c970ac2 0x2c0068001043e 0x76461803a8023) (w 0x33c0f5805100b1 0x222419e8e470666 0xfbc0f788b105c6 0x36243bf824d0106)) (q (w 0x190c000821f0cb2 0x2c0068c970ac2 0x3618580111a6a 0xa2008c21700bd) (w 0x158404f830b0c3a 0xaec0088c970bde 0x87c00180bd0546 0xe01b807b0fd6)))) (q (q (q (w 0x240c4c184690b01 0xd041268d19121e 0x34d4007877f0b2a 0x36241858037043e) (w 0x2c000800d0006 0x21b411e8224801f 0x11c4263812f0936 0x370c4c186af08d2)) (q (w 0x243c1728903104e 0x1dfc1268d1916de 0x941a082a3000e 0x4c00d859d009e) (w 0x1ec1ba86590ab2 0x325c2b0821f1a6a 0x18a008c037175a 0x1fac03a86910aa2))) (q (q (w 0x4e03d8019015e 0x1b5c173801d11c9 0x27c00a8c690a76 0x1dfc12680130666) (w 0x34d431886590e62 0x325c2b085ef043e 0xdc5d6836f066a 0x4c151809e8027)) (q (w 0x340018d890022 0x15842f7821f0002 0xdc005800f192e 0x8c41ec40018616) (w 0x1b642ff888b0042 0x26542cf88ab0a02 0x934041830d1366 0xccc1a3864307ca))))) (q (q (q (q (w 0x2e41f08037175a 0x3622001cd891b1e 0xc002400b880a 0xd1c321800b043e) (w 0x165401740038002 0x3600180530616 0x1b0a007c97f1b11 0x21c02b85f5031e)) (q (w 0x3c0df86110c1e 0x934041830d057e 0xe6c10f86590efe 0x14c1998d8907ca) (w 0x41a386430006 0xc2c5d68037001a 0x238c67680fc801b 0x251c386870f0c22))) (q (q (w 0xbac17483811806 0xf2c2f7856119d2 0xd1c321839b0cb2 0x3e01b8c971b12) (w 0x46434f86bf00b5 0x36241f2821f077e 0x9341a386430016 0x3c0018037072a)) (q (w 0x41f0821f001a 0x141fd40038616 0x36243bf836b00da 0x1042002c001068e) (w 0x44a005c21f004e 0x125c5c48bdb0056 0x13405484cf0086 0x16842ac86990582)))) (q (q (q (w 0x2d1a006c07700a6 0xf2c48282e5010a 0x15c6f283ad128e 0x3e5d680370db2) (w 0x21740078b0f1b9d 0xdbc15f8071010e 0xdc64b8659066a 0x3c0068410801f)) (q (w 0x2c19186110c1e 0x14c3bf824d06d6 0xd1c10f8d89041e 0x3600280030002) (w 0x36243bf836b0015 0x1600280030002 0x3794005c255128d 0x184403880870042))) (q (q (w 0x158432c8099177a 0x1c3401b8bad0bde 0x143bf824d120e 0xeac1f5806d192e) (w 0x87c6c4800d1a6a 0x1601b8001068e 0xdac00b83fb1b11 0x3600080030efe)) (q (w 0xd1c6c78d890186 0x3614046400f8002 0x16045c480650a0a 0xda008c5950156) (w 0x2c6e740138872 0x1584038808700ae 0xdc5d685ef0026 0x2ef4308860f057e)))))))) (q (q (q (w 0x1dfc126830d06d6 0xd1c32c8d89192e 0x294008400b8666 0x2c3bf836b0822) (w 0xc000821f1b12 0x2e006800f000a 0x1bcc00382030021 0xc3bf824d120e)) (q (w 0x36240008347001e 0x2540048090800f 0x63c056814f1836 0x238c4888855075a) (w 0x251c4a68021117a 0xfb4104808700e2 0x2eb401b83ab0cb2 0x4c0f6801e8013))) (q (q (w 0xfac1d58009001f 0x17bc1f88099068a 0x2eb401b86590ac2 0x241f4800e8013) (w 0x1c64b85ef0132 0x34d41d583eb068a 0x14199800d0016 0xd1c10f86591b12)) (q (w 0x2eb400183750002 0xc2c3bb830b006e 0x1294631803f094a 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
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
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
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
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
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
  intro h43 h44 h50 h52 h58 h59 h61 h64 h110 h114 h123 h125 h188 h191
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466517 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3323,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z931,Z4020,Z931,Z931⟩,Z1563,Z2346⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3568,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1105,Z4098,Z1105,Z1105⟩,Z1730,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z564,Z3775,Z564,Z564⟩,(R Z1291 u58 58),(R u6 Z1925 6),Z2815⟩,⟨⟨(R u71 Z730 71),Z3931,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1452 u61 61),(R (R (R Z2164 u105 105) u110 110) u122 122),(R u123 Z3050 123)⟩⟩,⟨⟨⟨Z35,Z3378,Z35,Z35⟩,⟨Z984,Z4040,Z984,Z984⟩,Z1589,Z2419⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3603,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1150 71),Z4119,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1795,(R Z2696 u114 114)⟩,⟨⟨(R Z601 u5 5),Z3824,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1344 u59 59),(R u7 Z1978 7),Z2844⟩,⟨⟨Z775,Z3952,Z775,Z775⟩,Z1488,Z2256,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3434,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1028 u5 5),Z4061,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1629,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z459,Z3653,Z459,Z459⟩,⟨Z1191,(R Z4137 u60 60),Z1191,Z1191⟩,Z1842,(R u50 Z2754 50)⟩,⟨⟨(R u6 Z641 6),Z3873,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1387,Z2025,Z2888⟩,⟨⟨(R u65 Z824 65),(R Z3973 u60 60),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1513,Z2275,Z3245⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3509,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1067 6),Z4079,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1670 65),(R u57 Z2499 57)⟩,⟨⟨Z510,Z3708,Z510,Z510⟩,⟨(R u57 Z1226 57),Z4160,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1883,Z2787⟩,⟨⟨(R u7 Z694 7),Z3909,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1416,(R u57 Z2070 57),Z2910⟩,⟨⟨(R Z894 u114 114),(R Z3995 u43 43),(R Z894 u114 114),(R Z894 u114 114)⟩,Z1535,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3305⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3333,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z948,Z4024,Z948,Z948⟩,Z1569,Z2385⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3574,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1120 7),(R Z4103 u43 43),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1745 u114 114),Z2678⟩,⟨⟨Z569,Z3782,Z569,Z569⟩,(R Z1295 u58 58),(R u70 Z1944 70),Z2820⟩,⟨⟨Z743,Z3936,Z743,Z743⟩,Z1462,(R (R (R Z2168 u105 105) u110 110) u122 122),(R u123 Z3086 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3385,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z994,(R Z4045 u60 60),Z994,Z994⟩,(R Z1609 u64 64),Z2424⟩,⟨⟨Z431,Z3615,Z431,Z431⟩,⟨(R u71 Z1156 71),(R Z4123 u43 43),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1799,Z2707⟩,⟨⟨Z612,Z3829,Z612,Z612⟩,(R u123 Z1355 123),(R u71 Z1997 71),Z2853⟩,⟨⟨Z784,Z3957,Z784,Z784⟩,Z1494,Z2260,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨Z163,Z3445,Z163,Z163⟩,⟨Z1037,Z4065,Z1037,Z1037⟩,Z1635,Z2471⟩,⟨⟨Z468,Z3663,Z468,Z468⟩,⟨Z1198,Z4142,Z1198,Z1198⟩,Z1848,Z2761⟩,⟨⟨(R u6 Z650 6),Z3877,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1402,Z2035,Z2896⟩,⟨⟨Z847,Z3977,Z847,Z847⟩,Z1518,Z2283,Z3257⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3517,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1074 6),Z4085,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1693,(R u50 Z2548 50)⟩,⟨⟨Z524,Z3715,Z524,Z524⟩,⟨(R u57 Z1234 57),Z4164,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1890,(R Z2800 u114 114)⟩,⟨⟨(R u7 Z701 7),Z3914,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1420,(R u57 Z2083 57),(R u57 Z2928 57)⟩,⟨⟨Z898,Z4000,Z898,Z898⟩,Z1541,Z2332,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3341,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z973 u52 52),Z4031,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1573,Z2398⟩,⟨⟨(R u1 Z379 1),Z3579,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1127 7),(R Z4110 u60 60),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1768 u43 43),Z2682⟩,⟨⟨Z576,Z3787,Z576,Z576⟩,(R (R Z1318 u89 89) u122 122),Z1958,Z2829⟩,⟨⟨Z752,Z3942,Z752,Z752⟩,(R Z1478 u125 125),(R u123 Z2216 123),Z3097⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3407,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1001,Z4049,Z1001,Z1001⟩,(R Z1613 u64 64),Z2435⟩,⟨⟨Z440,Z3620,Z440,Z440⟩,⟨Z1176,(R Z4128 u43 43),Z1176,Z1176⟩,(R (R Z1820 u44 44) u52 52),Z2736⟩,⟨⟨Z619,Z3837,Z619,Z619⟩,Z1375,(R u71 Z2003 71),Z2859⟩,⟨⟨Z792,Z3963,Z792,Z792⟩,Z1500,Z2264,Z3231⟩⟩,⟨⟨⟨Z189,Z3472,Z189,Z189⟩,⟨Z1045,Z4069,Z1045,Z1045⟩,Z1639,(R Z2484 u110 110)⟩,⟨⟨Z477,Z3689,Z477,Z477⟩,⟨Z1207,Z4146,Z1207,Z1207⟩,Z1852,(R u50 Z2766 50)⟩,⟨⟨(R u70 Z661 70),Z3896,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1407,Z2045,Z2902⟩,⟨⟨(R u50 Z858 50),Z3981,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1523,(R Z2299 u61 61),Z3293⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3524,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1091 70),Z4089,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u50 Z1701 50),(R (R (R u50 Z2563 50) u52 52) u58 58)⟩,⟨⟨Z529,Z3746,Z529,Z529⟩,Z1271,(R Z1901 u69 69),(R Z2805 u114 114)⟩,⟨⟨(R u71 Z714 71),(R Z3920 u43 43),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1424,Z2124,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z913,(R Z4010 u60 60),Z913,Z913⟩,Z1549,Z2336,Z3313⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3372,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z977 u52 52),Z4035,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1584,Z2411⟩,⟨⟨Z391,Z3593,Z391,Z391⟩,⟨(R u71 Z1142 71),Z4114,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1775,Z2692⟩,⟨⟨Z580,Z3803,Z580,Z580⟩,Z1322,(R u7 Z1973 7),Z2836⟩,⟨⟨Z761,Z3948,Z761,Z761⟩,Z1482,Z2252,Z3178⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3424,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1009,Z4057,Z1009,Z1009⟩,Z1621,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z451,Z3642,Z451,Z451⟩,⟨Z1186,Z4132,Z1186,Z1186⟩,Z1828,(R Z2750 u125 125)⟩,⟨⟨(R Z628 u69 69),Z3854,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1380,Z2017,(R Z2883 u64 64)⟩,⟨⟨(R u1 Z809 1),Z3969,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1509,Z2268,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3483,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1057,(R Z4074 u60 60),Z1057,Z1057⟩,(R u1 Z1650 1),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z501,Z3697,Z501,Z501⟩,⟨Z1215,Z4156,Z1215,Z1215⟩,(R Z1875 u5 5),(R u50 Z2771 50)⟩,⟨⟨(R u70 Z673 70),Z3904,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1412,Z2054,Z2906⟩,⟨⟨Z872,Z3987,Z872,Z872⟩,Z1531,Z2317,Z3301⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3557,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1099 70),Z4093,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1715,Z2594⟩,⟨⟨Z554,Z3759,Z554,Z554⟩,Z1277,(R u6 Z1918 6),Z2811⟩,⟨⟨(R u71 Z723 71),Z3927,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1431,(R (R Z2140 u44 44) u58 58),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z925,Z4016,Z925,Z925⟩,Z1555,Z2341,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3327,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z935,Z4021,Z935,Z935⟩,Z1564,Z2348⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3569,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1110,(R Z4099 u60 60),Z1110,Z1110⟩,(R Z1742 u114 114),(R u123 Z2625 123)⟩,⟨⟨Z565,Z3776,Z565,Z565⟩,(R Z1292 u58 58),(R u70 Z1935 70),Z2817⟩,⟨⟨(R u71 Z732 71),Z3932,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1453 u61 61),(R (R Z2165 u105 105) u110 110),(R u123 Z3083 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3380,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z986,Z4042,Z986,Z986⟩,Z1593,Z2420⟩,⟨⟨Z421,Z3610,Z421,Z421⟩,⟨(R u71 Z1152 71),(R Z4120 u60 60),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1796,(R Z2697 u114 114)⟩,⟨⟨(R Z602 u5 5),Z3826,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1345 u59 59),(R u71 Z1988 71),Z2845⟩,⟨⟨Z777,Z3953,Z777,Z777⟩,Z1490,Z2257,Z3199⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3437,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,Z4062,Z1032,Z1032⟩,Z1630,Z2466⟩,⟨⟨Z460,Z3656,Z460,Z460⟩,⟨Z1193,Z4138,Z1193,Z1193⟩,Z1843,Z2755⟩,⟨⟨(R u6 Z642 6),Z3874,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1389,Z2028,Z2890⟩,⟨⟨(R u65 Z830 65),(R Z3974 u60 60),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1514,Z2276,Z3247⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3510,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1069 6),(R Z4080 u43 43),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1673 65),(R u57 Z2502 57)⟩,⟨⟨Z516,Z3710,Z516,Z516⟩,⟨(R u57 Z1229 57),Z4161,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1884,Z2788⟩,⟨⟨(R u7 Z695 7),Z3910,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1417,(R u57 Z2072 57),Z2911⟩,⟨⟨(R Z895 u114 114),(R Z3996 u43 43),(R Z895 u114 114),(R Z895 u114 114)⟩,Z1536,(R (R Z2328 u105 105) u125 125),Z3306⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3335,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z949,Z4027,Z949,Z949⟩,Z1570,Z2390⟩,⟨⟨Z368,Z3575,Z368,Z368⟩,⟨(R u7 Z1122 7),Z4105,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1746,Z2679⟩,⟨⟨Z570,Z3783,Z570,Z570⟩,Z1307,(R u70 Z1947 70),Z2821⟩,⟨⟨Z746,Z3937,Z746,Z746⟩,Z1468,(R u123 Z2202 123),(R u123 Z3087 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3386,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z998,Z4046,Z998,Z998⟩,(R Z1610 u64 64),Z2432⟩,⟨⟨Z433,Z3616,Z433,Z433⟩,⟨Z1158,(R Z4124 u43 43),Z1158,Z1158⟩,Z1800,Z2713⟩,⟨⟨Z613,Z3830,Z613,Z613⟩,Z1365,(R u71 Z1999 71),Z2854⟩,⟨⟨Z786,(R Z3959 u43 43),Z786,Z786⟩,Z1496,Z2261,(R (R Z3208 u110 110) u125 125)⟩⟩,⟨⟨⟨Z164,Z3446,Z164,Z164⟩,⟨Z1039,Z4066,Z1039,Z1039⟩,Z1636,Z2479⟩,⟨⟨Z469,Z3665,Z469,Z469⟩,⟨Z1200,Z4143,Z1200,Z1200⟩,Z1849,Z2762⟩,⟨⟨(R u6 Z651 6),Z3878,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1403,Z2038,Z2897⟩,⟨⟨(R u50 Z849 50),Z3978,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1519,Z2287,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3519,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1076 6),Z4086,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u50 Z1696 50),(R u50 Z2551 50)⟩,⟨⟨Z526,Z3733,Z526,Z526⟩,⟨(R u57 Z1235 57),(R Z4165 u60 60),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1892,(R Z2801 u114 114)⟩,⟨⟨(R u7 Z703 7),Z3916,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1421,(R Z2086 u43 43),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z902,Z4003,Z902,Z902⟩,Z1543,Z2333,Z3310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3351,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z974 u52 52),Z4032,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1575,(R Z2404 u43 43)⟩,⟨⟨(R u1 Z383 1),Z3585,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1129 7),Z4111,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1772 u43 43),Z2683⟩,⟨⟨Z577,Z3789,Z577,Z577⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1965 7),Z2833⟩,⟨⟨Z755,Z3944,Z755,Z755⟩,(R (R Z1479 u89 89) u125 125),(R Z2218 u105 105),Z3098⟩⟩,⟨⟨⟨Z88,Z3413,Z88,Z88⟩,⟨Z1002,Z4050,Z1002,Z1002⟩,Z1617,Z2437⟩,⟨⟨Z443,Z3621,Z443,Z443⟩,⟨Z1178,(R (R Z4129 u43 43) u60 60),Z1178,Z1178⟩,(R (R Z1823 u44 44) u52 52),Z2742⟩,⟨⟨Z622,Z3839,Z622,Z622⟩,Z1376,(R u71 Z2004 71),Z2862⟩,⟨⟨(R u1 Z795 1),Z3964,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1502,Z2265,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨Z190,Z3477,Z190,Z190⟩,⟨Z1048,Z4071,Z1048,Z1048⟩,Z1640,(R Z2485 u110 110)⟩,⟨⟨Z480,Z3690,Z480,Z480⟩,⟨Z1210,Z4153,Z1210,Z1210⟩,Z1858,Z2767⟩,⟨⟨(R u70 Z664 70),Z3897,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1408,Z2048,Z2903⟩,⟨⟨(R u50 Z860 50),Z3984,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1525,(R Z2300 u61 61),Z3294⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3545,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1093 70),Z4090,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u50 Z1705 50),(R (R (R u50 Z2565 50) u52 52) u58 58)⟩,⟨⟨(R Z550 u44 44),Z3756,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1272,(R Z1902 u69 69),Z2806⟩,⟨⟨(R u71 Z717 71),Z3921,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1426,Z2126,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z916,Z4011,Z916,Z916⟩,Z1550,Z2337,Z3314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3373,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z978,Z4036,Z978,Z978⟩,Z1585,Z2412⟩,⟨⟨(R u65 Z396 65),Z3596,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1144 71),Z4115,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1777,Z2693⟩,⟨⟨Z590,Z3805,Z590,Z590⟩,Z1327,(R u7 Z1974 7),Z2838⟩,⟨⟨Z769,Z3949,Z769,Z769⟩,Z1485,Z2253,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3425,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1019,Z4058,Z1019,Z1019⟩,Z1626,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z453,Z3644,Z453,Z453⟩,⟨Z1187,Z4134,Z1187,Z1187⟩,Z1837,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z633,Z3861,Z633,Z633⟩,Z1381,Z2019,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u1 Z811 1),Z3970,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1510,Z2269,(R (R (R Z3237 u59 59) u61 61) u191 191)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3488,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1060 6),Z4075,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1653 1),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z504,Z3701,Z504,Z504⟩,⟨(R u57 Z1220 57),Z4157,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1876 u5 5),Z2781⟩,⟨⟨(R u70 Z676 70),Z3906,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1413,Z2059,Z2907⟩,⟨⟨Z873,Z3988,Z873,Z873⟩,Z1532,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3302⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3563,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1100 70),Z4094,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1720,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z555,Z3760,Z555,Z555⟩,Z1280,(R u6 Z1920 6),Z2812⟩,⟨⟨(R u71 Z726 71),Z3928,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1440,(R (R Z2141 u44 44) u58 58),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z926,Z4017,Z926,Z926⟩,Z1558,Z2342,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3328,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z937,(R Z4022 u43 43),Z937,Z937⟩,Z1565,Z2351⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3570,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1116 7),Z4100,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1743 u114 114),(R u123 Z2640 123)⟩,⟨⟨Z566,Z3778,Z566,Z566⟩,(R Z1293 u58 58),(R u70 Z1938 70),Z2818⟩,⟨⟨Z735,(R Z3933 u60 60),Z735,Z735⟩,(R Z1454 u61 61),(R (R (R Z2166 u105 105) u110 110) u122 122),(R u123 Z3084 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3382,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z990,Z4043,Z990,Z990⟩,Z1595,Z2421⟩,⟨⟨Z424,Z3613,Z424,Z424⟩,⟨(R u71 Z1153 71),Z4121,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1797,(R Z2699 u114 114)⟩,⟨⟨Z609,Z3827,Z609,Z609⟩,(R Z1346 u59 59),(R u71 Z1993 71),Z2846⟩,⟨⟨Z778,Z3954,Z778,Z778⟩,Z1491,Z2258,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨Z161,Z3441,Z161,Z161⟩,⟨Z1034,Z4063,Z1034,Z1034⟩,Z1633,Z2467⟩,⟨⟨Z463,Z3658,Z463,Z463⟩,⟨Z1194,Z4139,Z1194,Z1194⟩,Z1846,(R u50 Z2758 50)⟩,⟨⟨(R u6 Z644 6),Z3875,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1392,Z2033,Z2891⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3975,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1516,Z2277,(R u123 Z3255 123)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3512,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1071 6),Z4082,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1679 65),(R u57 Z2503 57)⟩,⟨⟨Z521,Z3712,Z521,Z521⟩,⟨(R u57 Z1231 57),(R Z4162 u60 60),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1886,Z2793⟩,⟨⟨(R u7 Z697 7),Z3912,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1418,(R u57 Z2074 57),(R u57 Z2926 57)⟩,⟨⟨(R Z896 u114 114),Z3997,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1538,Z2330,Z3307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3337,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z950,(R Z4029 u60 60),Z950,Z950⟩,Z1571,Z2392⟩,⟨⟨(R u1 Z373 1),Z3577,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1124 7),Z4107,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1749,Z2680⟩,⟨⟨Z574,Z3784,Z574,Z574⟩,Z1312,(R u70 Z1950 70),Z2823⟩,⟨⟨Z749,Z3938,Z749,Z749⟩,(R (R Z1476 u89 89) u125 125),(R u123 Z2206 123),(R u123 Z3088 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3388,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z999,Z4047,Z999,Z999⟩,(R Z1611 u64 64),Z2433⟩,⟨⟨Z434,Z3617,Z434,Z434⟩,⟨Z1163,(R Z4126 u43 43),Z1163,Z1163⟩,Z1803,(R Z2721 u61 61)⟩,⟨⟨Z616,Z3833,Z616,Z616⟩,(R u123 Z1368 123),(R u71 Z2000 71),Z2857⟩,⟨⟨Z787,(R Z3960 u43 43),Z787,Z787⟩,Z1497,Z2262,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨Z187,Z3458,Z187,Z187⟩,⟨Z1041,(R Z4067 u43 43),Z1041,Z1041⟩,Z1637,(R Z2482 u110 110)⟩,⟨⟨Z472,Z3668,Z472,Z472⟩,⟨Z1202,(R Z4144 u60 60),Z1202,Z1202⟩,Z1850,(R u50 Z2764 50)⟩,⟨⟨(R u6 Z653 6),Z3879,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1404,Z2042,Z2898⟩,⟨⟨(R u50 Z854 50),Z3979,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1520,Z2289,Z3291⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3521,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1086 70),(R Z4087 u60 60),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1698,(R u50 Z2560 50)⟩,⟨⟨Z527,Z3735,Z527,Z527⟩,⟨Z1237,(R Z4166 u60 60),Z1237,Z1237⟩,Z1895,(R Z2802 u114 114)⟩,⟨⟨(R u7 Z704 7),Z3917,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1422,Z2117,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z905,Z4007,Z905,Z905⟩,Z1544,Z2334,Z3311⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3352,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z975 u52 52),Z4033,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1582,Z2409⟩,⟨⟨(R u1 Z385 1),Z3589,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1130 7),Z4112,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1773,Z2690⟩,⟨⟨Z578,Z3791,Z578,Z578⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1967 7),Z2834⟩,⟨⟨Z758,Z3945,Z758,Z758⟩,(R (R Z1480 u89 89) u125 125),Z2250,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3415,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1003,Z4051,Z1003,Z1003⟩,Z1618,Z2439⟩,⟨⟨Z448,Z3633,Z448,Z448⟩,⟨Z1181,(R Z4130 u43 43),Z1181,Z1181⟩,(R (R Z1824 u44 44) u52 52),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z625,Z3840,Z625,Z625⟩,Z1377,Z2005,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u1 Z798 1),Z3967,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1505,Z2266,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3479,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1051 u69 69),Z4072,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1644 1),Z2486⟩,⟨⟨(R Z496 u43 43),Z3691,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨Z1213,Z4154,Z1213,Z1213⟩,Z1866,Z2768⟩,⟨⟨(R u70 Z667 70),Z3901,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1409,Z2049,Z2904⟩,⟨⟨(R u50 Z863 50),Z3985,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1526,(R Z2301 u61 61),Z3298⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3546,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1095 70),Z4091,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u50 Z1707 50),(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R Z551 u44 44),Z3757,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1274,Z1905,Z2807⟩,⟨⟨(R u71 Z720 71),Z3923,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1428,Z2135,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z919,Z4013,Z919,Z919⟩,Z1552,Z2339,Z3315⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3375,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z979,(R Z4038 u43 43),Z979,Z979⟩,Z1586,Z2413⟩,⟨⟨(R u65 Z399 65),Z3598,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1146 71),Z4117,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1778,(R Z2694 u114 114)⟩,⟨⟨Z596,Z3806,Z596,Z596⟩,Z1328,(R u7 Z1976 7),Z2839⟩,⟨⟨Z771,Z3950,Z771,Z771⟩,Z1486,Z2254,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3427,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1025 u5 5),Z4059,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1627,(R Z2459 u64 64)⟩,⟨⟨Z454,Z3645,Z454,Z454⟩,⟨Z1189,Z4135,Z1189,Z1189⟩,Z1839,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u6 Z635 6),Z3866,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1383,Z2022,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z814,Z3971,Z814,Z814⟩,Z1511,Z2271,(R u123 Z3242 123)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3491,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1063 6),Z4076,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1655 1),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z506,Z3703,Z506,Z506⟩,⟨(R u57 Z1223 57),Z4158,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1880,Z2782⟩,⟨⟨(R Z682 u110 110),Z3907,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1414,Z2060,Z2908⟩,⟨⟨Z876,Z3989,Z876,Z876⟩,Z1533,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3303⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3564,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1102 70),Z4096,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1721,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z556,Z3762,Z556,Z556⟩,Z1281,(R u6 Z1921 6),Z2813⟩,⟨⟨(R u71 Z727 71),Z3929,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1450 u61 61),(R (R Z2143 u44 44) u58 58),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z928,Z4018,Z928,Z928⟩,Z1561,Z2343,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3331,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z947,Z4023,Z947,Z947⟩,Z1566,Z2382⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3572,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1118 7),Z4101,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1744 u114 114),(R Z2643 u113 113)⟩,⟨⟨Z567,Z3780,Z567,Z567⟩,(R Z1294 u58 58),(R u70 Z1941 70),Z2819⟩,⟨⟨Z739,(R Z3934 u60 60),Z739,Z739⟩,Z1457,(R (R Z2167 u105 105) u122 122),(R u123 Z3085 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3384,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z993,Z4044,Z993,Z993⟩,Z1608,Z2422⟩,⟨⟨Z427,Z3614,Z427,Z427⟩,⟨(R u71 Z1155 71),Z4122,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1798,Z2700⟩,⟨⟨Z610,Z3828,Z610,Z610⟩,(R Z1348 u59 59),(R u71 Z1994 71),Z2847⟩,⟨⟨Z781,Z3956,Z781,Z781⟩,Z1492,Z2259,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨Z162,Z3443,Z162,Z162⟩,⟨Z1035,Z4064,Z1035,Z1035⟩,Z1634,Z2470⟩,⟨⟨Z466,Z3661,Z466,Z466⟩,⟨Z1196,Z4141,Z1196,Z1196⟩,Z1847,(R u50 Z2760 50)⟩,⟨⟨(R u6 Z648 6),Z3876,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1400 u60 60),Z2034,Z2892⟩,⟨⟨Z845,Z3976,Z845,Z845⟩,Z1517,Z2280,(R u123 Z3256 123)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3515,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1073 6),Z4084,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R Z1687 u105 105) u113 113),(R u57 Z2505 57)⟩,⟨⟨Z522,Z3713,Z522,Z522⟩,⟨(R u57 Z1232 57),Z4163,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1889,Z2794⟩,⟨⟨(R u7 Z700 7),Z3913,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1419,(R u57 Z2081 57),(R u57 Z2927 57)⟩,⟨⟨(R Z897 u114 114),Z3999,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1539,Z2331,Z3308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3339,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z951,Z4030,Z951,Z951⟩,Z1572,Z2396⟩,⟨⟨(R u1 Z377 1),Z3578,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1126 7),Z4108,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1752,Z2681⟩,⟨⟨Z575,Z3786,Z575,Z575⟩,(R (R Z1317 u89 89) u122 122),(R Z1952 u110 110),Z2824⟩,⟨⟨Z751,Z3941,Z751,Z751⟩,(R (R Z1477 u89 89) u125 125),Z2214,Z3095⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3390,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1000,Z4048,Z1000,Z1000⟩,(R Z1612 u64 64),Z2434⟩,⟨⟨Z437,Z3619,Z437,Z437⟩,⟨Z1172,(R Z4127 u43 43),Z1172,Z1172⟩,Z1812,(R Z2722 u61 61)⟩,⟨⟨Z618,Z3835,Z618,Z618⟩,(R Z1369 u89 89),(R u71 Z2002 71),Z2858⟩,⟨⟨Z789,Z3961,Z789,Z789⟩,Z1499,Z2263,Z3211⟩⟩,⟨⟨⟨Z188,Z3469,Z188,Z188⟩,⟨Z1043,Z4068,Z1043,Z1043⟩,Z1638,(R Z2483 u110 110)⟩,⟨⟨Z474,Z3670,Z474,Z474⟩,⟨Z1204,Z4145,Z1204,Z1204⟩,Z1851,(R u50 Z2765 50)⟩,⟨⟨Z656,Z3881,Z656,Z656⟩,Z1406,Z2043,Z2899⟩,⟨⟨Z856,Z3980,Z856,Z856⟩,Z1522,(R Z2297 u61 61),Z3292⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3522,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1089 70),Z4088,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u50 Z1699 50),(R (R (R u50 Z2562 50) u52 52) u58 58)⟩,⟨⟨Z528,Z3737,Z528,Z528⟩,⟨Z1269,Z4167,Z1269,Z1269⟩,(R Z1900 u69 69),(R Z2804 u114 114)⟩,⟨⟨(R u7 Z706 7),(R Z3919 u43 43),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1423,Z2122,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z907,(R Z4009 u60 60),Z907,Z907⟩,Z1547,Z2335,Z3312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3353,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z976 u52 52),Z4034,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1583,Z2410⟩,⟨⟨(R u1 Z386 1),Z3591,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1139 71),(R Z4113 u43 43),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1774,Z2691⟩,⟨⟨Z579,Z3801,Z579,Z579⟩,(R Z1321 u122 122),(R u7 Z1968 7),Z2835⟩,⟨⟨Z760,Z3946,Z760,Z760⟩,Z1481,Z2251,Z3158⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3417,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1004,(R Z4053 u43 43),Z1004,Z1004⟩,Z1620,Z2450⟩,⟨⟨Z450,Z3635,Z450,Z450⟩,⟨Z1184,(R Z4131 u43 43),Z1184,Z1184⟩,(R (R Z1825 u44 44) u52 52),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z627 u69 69),Z3841,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1378,Z2011,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u1 Z804 1),Z3968,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1508,Z2267,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3481,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1053 u69 69),Z4073,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1647 1),(R Z2487 u110 110)⟩,⟨⟨(R Z500 u43 43),Z3696,(R Z500 u43 43),(R Z500 u43 43)⟩,⟨Z1214,(R Z4155 u60 60),Z1214,Z1214⟩,(R Z1874 u5 5),(R u50 Z2770 50)⟩,⟨⟨(R u70 Z670 70),Z3902,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1411,Z2051,Z2905⟩,⟨⟨Z866,Z3986,Z866,Z866⟩,Z1528,(R Z2302 u61 61),Z3299⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3550,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1097 70),(R Z4092 u43 43),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u50 Z1710 50),(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨(R Z553 u44 44),Z3758,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1275,(R u6 Z1912 6),Z2808⟩,⟨⟨(R u71 Z721 71),Z3924,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1430,(R (R Z2138 u44 44) u58 58),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z924,Z4015,Z924,Z924⟩,Z1553,Z2340,Z3317⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3376,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z981,Z4039,Z981,Z981⟩,Z1587,Z2415⟩,⟨⟨(R u65 Z405 65),Z3602,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1148 71),Z4118,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1794,(R Z2695 u114 114)⟩,⟨⟨Z599,Z3823,Z599,Z599⟩,Z1333,(R u7 Z1977 7),Z2841⟩,⟨⟨Z772,Z3951,Z772,Z772⟩,Z1487,Z2255,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3433,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1027 u5 5),(R Z4060 u60 60),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1628,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z457,Z3651,Z457,Z457⟩,⟨Z1190,Z4136,Z1190,Z1190⟩,Z1841,Z2753⟩,⟨⟨(R u6 Z638 6),Z3868,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1386,Z2023,Z2886⟩,⟨⟨(R u65 Z821 65),Z3972,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1512,Z2274,(R u123 Z3243 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3501,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1065 6),Z4077,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1661,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z507,Z3707,Z507,Z507⟩,⟨(R u57 Z1225 57),(R Z4159 u60 60),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1881,Z2783⟩,⟨⟨Z686,Z3908,Z686,Z686⟩,Z1415,Z2061,Z2909⟩,⟨⟨Z882,Z3993,Z882,Z882⟩,Z1534,(R (R Z2326 u110 110) u125 125),Z3304⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3566,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1103 70),Z4097,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1724,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z560,Z3763,Z560,Z560⟩,Z1283,(R u6 Z1923 6),Z2814⟩,⟨⟨(R u71 Z729 71),Z3930,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1451 u61 61),Z2158,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z929,Z4019,Z929,Z929⟩,Z1562,Z2345,Z3321⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
