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
private def s2466517 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3342661) (lf 286725) (lf 286725)) (lf 101716705222793) (lf 106115557171361) (lf 123709622460577)) (node (node (lf 1204243) (lf 14630469649) (lf 1204243) (lf 1204243)) (lf 16040452263) (lf 128106595131529) (lf 130857655943338)) (node (node (lf 7969822190145161560200) (lf 138550948364346) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1515577) (lf 53331750412361) (lf 132507057856689)) (node (lf 106113677893785) (lf 95507501207548606221221916) (lf 51133398278171) (lf 141304224686273))) (node (node (node (lf 303109) (lf 3285391) (lf 303109) (lf 303109)) (lf 102816082665643) (lf 5033746499) (lf 7181459491)) (node (node (lf 46732801155093) (lf 138548666662936) (lf 46732801155093) (lf 46732801155093)) (lf 106114751766697) (lf 129206509478091) (lf 139104396091627)) (node (node (lf 120409073901723) (lf 16644636744) (lf 120409073901723) (lf 120409073901723)) (lf 106115288719529) (lf 8855446076609906966672) (lf 2089209)) (node (lf 11208532131) (lf 139100905971869) (lf 68725987057755) (lf 3293443))) (node (node (node (lf 79791760533807327459983364) (lf 15704563818) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3288703013) (lf 117111478853827) (lf 15638257831)) (node (node (lf 1237015) (lf 100067638165556) (lf 1237015) (lf 1237015)) (lf 92484965266054652776169490) (lf 5436448837) (lf 62129856897071)) (node (node (lf 12684861595) (lf 16107880560) (lf 12684861595) (lf 12684861595)) (lf 33539064422427) (lf 14497259716) (lf 141303956185305)) (node (lf 774711505958748292) (lf 69823216672799) (lf 1826911) (lf 3227925))) (node (node (node (lf 9961593105864873607174) (lf 15436144742) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8707709976289488486564) (lf 127007486189767) (lf 1117020816129196200)) (node (node (lf 18143619768341) (lf 14362787894) (lf 18143619768341) (lf 18143619768341)) (lf 103915996881045) (lf 5436465223) (lf 131407411994831)) (node (node (lf 12819095707) (lf 138553901154406) (lf 12819095707) (lf 12819095707)) (lf 35738222026805) (lf 119311441666201) (lf 17249067247)) (node (lf 100617059377319) (lf 9371806279240076607646) (lf 140202699612319) (lf 3211559)))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 1204357) (lf 1204357)) (lf 8560118005452542083208) (lf 141300197728417) (lf 1153045214564909216)) (node (node (lf 5570207763) (lf 2031633) (lf 5570207763) (lf 5570207763)) (lf 35737416622121) (lf 8560226109437932765320) (lf 62129722712109)) (node (node (lf 50031738724379) (lf 14362869824) (lf 50031738724379) (lf 50031738724379)) (lf 35737953558569) (lf 101553310987325458780586000) (lf 132506789224625)) (node (lf 7084274890716363292816) (lf 139101174472891) (lf 423388948615282714) (lf 141303956119745))) (node (node (node (lf 1351813) (lf 11274616837) (lf 1351813) (lf 1351813)) (lf 129205167038635) (lf 13356277955) (lf 7248560196)) (node (node (lf 86321931657363) (lf 105564391079976) (lf 86321931657363) (lf 86321931657363)) (lf 7084346957107568115856) (lf 120410416439491) (lf 139104127639725)) (node (node (lf 1286173) (lf 119860995244116) (lf 1286173) (lf 1286173)) (lf 136902151184565) (lf 6107586627) (lf 2089191)) (node (lf 1351717) (lf 9298023808193998979228) (lf 51133398294557) (lf 3227913))) (node (node (node (lf 7379382255801213173892) (lf 2031749) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7315234853) (lf 954873085387358340) (lf 136905372803303)) (node (node (lf 87421443301523) (lf 14362771508) (lf 87421443301523) (lf 87421443301523)) (lf 33538661834789) (lf 7315497029) (lf 61030076833871)) (node (node (lf 846764701413228692) (lf 123159932829786) (lf 846764701413228692) (lf 846764701413228692)) (lf 279256166205571098) (lf 14967054551) (lf 8389492828)) (node (lf 30239321546787) (lf 140200686117051) (lf 69825498701855) (lf 3227927))) (node (node (node (lf 1433759) (lf 2031623) (lf 1433759) (lf 1433759)) (lf 4228259887) (lf 8486466154191170060422) (lf 61030211084331)) (node (node (lf 88520954929301) (lf 128655075131446) (lf 88520954929301) (lf 88520954929301)) (lf 103366241058964) (lf 7449862223) (lf 9372026984762097385646)) (node (node (lf 14966841503) (lf 138554169589866) (lf 14966841503) (lf 14966841503)) (lf 33539064504365) (lf 136903762026697) (lf 17114718399)) (node (lf 8486285992611741450374) (lf 292768064666533936) (lf 1843297) (lf 3195179)))) (node (node (node (node (lf 1335431) (lf 3342667) (lf 1335431) (lf 1335431)) (lf 58827026571307) (lf 9445602264933595545776) (lf 843875)) (node (node (lf 10134659219) (lf 98966247473176) (lf 10134659219) (lf 10134659219)) (lf 91880723694654925561987088) (lf 1663051) (lf 8389533805)) (node (node (lf 10404368998033204142098) (lf 128655746220096) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953542169) (lf 132505178595529) (lf 8892402629997261095088)) (node (lf 2617548835) (lf 139100906021037) (lf 122610245001371) (lf 9482770506746634698944))) (node (node (node (lf 319495) (lf 12885426181) (lf 319495) (lf 319495)) (lf 129205167022243) (lf 1613893) (lf 7248314404)) (node (node (lf 117110136283283) (lf 119858042454056) (lf 117110136283283) (lf 117110136283283)) (lf 3959857203) (lf 981897982156300482) (lf 1135039063399415980)) (node (node (lf 6241361947) (lf 131955623329876) (lf 6241361947) (lf 6241361947)) (lf 106115288604825) (lf 51132995624981) (lf 1761463)) (node (lf 3020234789) (lf 35738356211759) (lf 68725987057749) (lf 3260685))) (node (node (node (lf 630829) (lf 11274616839) (lf 630829) (lf 630829)) (lf 12684992683) (lf 43435608825923) (lf 128108608430249)) (node (node (lf 118208171548823) (lf 131953475846196) (lf 118208171548823) (lf 118208171548823)) (lf 33538930286613) (lf 13758980293) (lf 69826438291503)) (node (node (lf 2080595991) (lf 138553095848026) (lf 2080595991) (lf 2080595991)) (lf 103916399583387) (lf 999917878962077846) (lf 141304224653501)) (node (lf 56628003266595) (lf 140200686117023) (lf 123710025195727) (lf 3277083))) (node (node (node (lf 139273) (lf 10200743953) (lf 139273) (lf 139273)) (lf 11879702699) (lf 44535120437257) (lf 495455339820105770)) (node (node (lf 101715094446217) (lf 139650191573046) (lf 101715094446217) (lf 101715094446217)) (lf 252231819058266134) (lf 13893198023) (lf 62129789829168)) (node (node (lf 53330676293663) (lf 139654083887216) (lf 53330676293663) (lf 53330676293663)) (lf 68723570860061) (lf 123709622395033) (lf 141304359002353)) (node (lf 1384489) (lf 106115691421881) (lf 436900847076114464) (lf 3211569)))) (node (node (node (node (lf 1597603) (lf 3277139) (lf 1597603) (lf 1597603)) (lf 58827831861283) (lf 9445602263833815416992) (lf 7181492323)) (node (node (lf 1220629) (lf 14362542104) (lf 1220629) (lf 1220629)) (lf 132503030849709) (lf 12175256455500821782594) (lf 68727060930605)) (node (node (lf 120407060603027) (lf 139650862661696) (lf 120407060603027) (lf 120407060603027)) (lf 11511056563710483300376) (lf 132506252353741) (lf 811091)) (node (lf 3422871587) (lf 139101174472885) (lf 14698496154) (lf 3195139))) (node (node (node (lf 1368199) (lf 14630469637) (lf 1368199) (lf 1368199)) (lf 1417261) (lf 5704851525) (lf 60480052543526)) (node (node (lf 117110136348821) (lf 131952670539816) (lf 117110136348821) (lf 117110136348821)) (lf 3691405347) (lf 1679437) (lf 1957999)) (node (node (lf 6241624093) (lf 14631485530) (lf 6241624093) (lf 6241624093)) (lf 7084382990303170461848) (lf 46734747664404) (lf 17249018041)) (node (lf 95119098552483) (lf 69823216705591) (lf 68725718556749) (lf 3211535))) (node (node (node (lf 1679533) (lf 12885426183) (lf 1679533) (lf 1679533)) (lf 15906250925) (lf 113812943986883) (lf 136904835670185)) (node (node (lf 7895918115861830975622) (lf 102266795671606) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 252230719546621972) (lf 15906480325) (lf 132507192090799)) (node (node (lf 10805829783) (lf 139653010145376) (lf 10805829783) (lf 10805829783)) (lf 855787295844155546) (lf 119311441764505) (lf 140754468831420)) (node (lf 88859811084653856798556166) (lf 9371810785588751548590) (lf 123710025162911) (lf 3195173))) (node (node (node (lf 1187977) (lf 12885426193) (lf 1187977) (lf 1187977)) (lf 11745452199) (lf 119311039013063) (lf 130857723322570)) (node (node (lf 7969714099905612644488) (lf 126456320278586) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015642742935) (lf 16040714439) (lf 141303419363561)) (node (lf 123705863954589) (lf 68723839311917) (lf 9150593986187843141784) (lf 141304224751857)) (node (lf 101716168335525) (lf 106115691389105) (lf 141302345490649) (lf 3277113))))) (node (node (node (node (node (lf 286739) (lf 3162439) (lf 286739) (lf 286739)) (lf 6789194545579406164104) (lf 141300197728441) (lf 141302345375905)) (node (node (lf 1543675923) (lf 15033171985) (lf 1543675923) (lf 1543675923)) (lf 16040583343) (lf 128107668971721) (lf 1941613)) (node (node (lf 1269787) (lf 139650460008506) (lf 1269787) (lf 1269787)) (lf 35737953558581) (lf 53331750395977) (lf 141303419347153)) (node (lf 123705863938201) (lf 106115557187765) (lf 51133398212635) (lf 141304224555201))) (node (node (node (lf 565253) (lf 3252619) (lf 565253) (lf 565253)) (lf 129204361732267) (lf 5570617411) (lf 7315677253)) (node (node (lf 46732801187861) (lf 98967321215016) (lf 46732801187861) (lf 46732801187861)) (lf 132503030833321) (lf 120410282221763) (lf 132507057873101)) (node (node (lf 120409073868947) (lf 138551887888456) (lf 120409073868947) (lf 120409073868947)) (lf 136902151184567) (lf 6107603027) (lf 2040039)) (node (lf 11476967587) (lf 7084401006900703232156) (lf 53332555816989) (lf 3326211))) (node (node (node (lf 79791760605864921497911300) (lf 16107044869) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4094042157) (lf 117111747289283) (lf 131407143297191)) (node (node (lf 30238247673875) (lf 102266661453876) (lf 30238247673875) (lf 30238247673875)) (lf 1482805) (lf 6241787981) (lf 69826572574799)) (node (node (lf 10805813397) (lf 2031830) (lf 10805813397) (lf 10805813397)) (lf 32439015923739) (lf 14497259668) (lf 141303956185273)) (node (lf 810742502000967812) (lf 106115691405495) (lf 69825498701915) (lf 3277077))) (node (node (node (lf 1302663) (lf 15704580202) (lf 1302663) (lf 1302663)) (lf 1433647) (lf 127008023060679) (lf 1117024664621220008)) (node (node (lf 31338296188951) (lf 119858981978166) (lf 31338296188951) (lf 31338296188951)) (lf 103366442524836) (lf 6376005711) (lf 131407411994799)) (node (node (lf 14966579355) (lf 139653412798566) (lf 14966579355) (lf 14966579355)) (lf 35738222026797) (lf 123709622493385) (lf 17249067231)) (node (lf 127005338443943) (lf 1581121) (lf 9371954918371161129118) (lf 3227943)))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 1335429) (lf 1335429)) (lf 8560118009301034123400) (lf 106115288670369) (lf 1153045214564843680)) (node (node (lf 1812127763) (lf 2031761) (lf 1812127763) (lf 1812127763)) (lf 62126769446959) (lf 8560262138234951729288) (lf 8389501035)) (node (node (lf 50031738740763) (lf 119859653066816) (lf 50031738740763) (lf 50031738740763)) (lf 35737953558553) (lf 101553901283135817486237712) (lf 141303419117745)) (node (lf 8264866511433774596240) (lf 103916399665325) (lf 423388948615217178) (lf 141303419248833))) (node (node (node (lf 1613957) (lf 11275378728) (lf 1613957) (lf 1613957)) (lf 102816082649251) (lf 13624713411) (lf 7248560164)) (node (node (lf 99516071190675) (lf 109962437656616) (lf 99516071190675) (lf 99516071190675)) (lf 8855301943827497320592) (lf 129206509461699) (lf 139104396091597)) (node (node (lf 2214830107) (lf 123159530176596) (lf 2214830107) (lf 2214830107)) (lf 101716973658265) (lf 6107586579) (lf 2089175)) (node (lf 29139809902627) (lf 1564735) (lf 68725718605901) (lf 3178765))) (node (node (node (lf 7379454313395251101828) (lf 16912523388) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7315365933) (lf 954875284410613892) (lf 132506789404873)) (node (node (lf 100615582834835) (lf 123157382692916) (lf 100615582834835) (lf 100615582834835)) (lf 33538661834773) (lf 7315628109) (lf 69826438324303)) (node (node (lf 1302559) (lf 126458467762266) (lf 1302559) (lf 1302559)) (lf 270248416591036442) (lf 14564384919) (lf 8389492796)) (node (lf 56627600613411) (lf 106115691372719) (lf 69825364451407) (lf 3277079))) (node (node (node (lf 1695903) (lf 2031751) (lf 1695903) (lf 1695903)) (lf 3154468903) (lf 8486466157489772093574) (lf 59930565173291)) (node (node (lf 119307817394327) (lf 131953610063926) (lf 119307817394327) (lf 119307817394327)) (lf 846777897163456660) (lf 14027448523) (lf 9372022478413690945710)) (node (node (lf 8191210140627843104918) (lf 139653681234026) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504349) (lf 119311307448473) (lf 17114587327)) (node (lf 8486322021408760414342) (lf 292768064666533920) (lf 53332690051105) (lf 3244331)))) (node (node (node (node (lf 1597575) (lf 3211601) (lf 1597575) (lf 1597575)) (lf 58827831877675) (lf 9445602264933595545760) (lf 876643)) (node (node (lf 10403094675) (lf 100065759117336) (lf 10403094675) (lf 10403094675)) (lf 91882494582086001678942224) (lf 58829979623499) (lf 7584194637)) (node (node (lf 102815008792731) (lf 131954281152576) (lf 102815008792731) (lf 102815008792731)) (lf 31339638497305) (lf 132506252353743) (lf 9445818464107209818288)) (node (lf 2885984291) (lf 139100906021021) (lf 14899962058) (lf 9482770504547611443392))) (node (node (node (lf 581639) (lf 14227767301) (lf 581639) (lf 581639)) (lf 837765199746654370) (lf 4899512387) (lf 1892455)) (node (node (lf 99516339658901) (lf 123156577386536) (lf 99516339658901) (lf 99516339658901)) (lf 3557187619) (lf 1053955576194228418) (lf 1080994218401956012)) (node (node (lf 4093911069) (lf 16644735060) (lf 4093911069) (lf 4093911069)) (lf 136902151184553) (lf 46734814781461) (lf 1144050660230742198)) (node (lf 3557105701) (lf 69823350956087) (lf 53332555767837) (lf 3293453))) (node (node (node (lf 9887797121271134814212) (lf 11275395112) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906218155) (lf 56629748359235) (lf 136905372803273)) (node (node (lf 118209782161559) (lf 16644472884) (lf 118209782161559) (lf 118209782161559)) (lf 31339638464533) (lf 15906480331) (lf 132507192090855)) (node (node (lf 4228112411) (lf 131956428636256) (lf 4228112411) (lf 4228112411)) (lf 105015911211163) (lf 123709622509781) (lf 17181941996)) (node (lf 56628540137507) (lf 105015911309487) (lf 140202833862875) (lf 3211553))) (node (node (node (lf 270353) (lf 11274616849) (lf 270353) (lf 270353)) (lf 11879702695) (lf 43985364631620) (lf 495454789460115498)) (node (node (lf 119309428007061) (lf 105565599039546) (lf 119309428007061) (lf 119309428007061)) (lf 279253966913847318) (lf 14966972619) (lf 62129789599792)) (node (node (lf 53330676293661) (lf 16913465468) (lf 53330676293661) (lf 53330676293661)) (lf 35738221977645) (lf 136904298930329) (lf 141304359002337)) (node (lf 26940786663461) (lf 106115691421873) (lf 53332622835744) (lf 3309873)))) (node (node (node (node (lf 873787397950718084) (lf 3277149) (lf 873787397950718084) (lf 873787397950718084)) (lf 10994520702001000833058) (lf 1597507) (lf 6913024067)) (node (node (lf 29138736029715) (lf 119856968712216) (lf 29138736029715) (lf 29138736029715)) (lf 106114751783081) (lf 12175328513094859710530) (lf 8389501005)) (node (node (lf 120409073885339) (lf 14362935368) (lf 120409073885339) (lf 120409073885339)) (lf 106115288719541) (lf 132506252353737) (lf 811059)) (node (lf 3422904355) (lf 139101174472877) (lf 122060489179290) (lf 3219847))) (node (node (node (lf 1630343) (lf 15033171973) (lf 1630343) (lf 1630343)) (lf 3288703019) (lf 5704884293) (lf 56631426072614)) (node (node (lf 6641530511650192507012) (lf 16644374568) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3691405331) (lf 5436448843) (lf 62129856929895)) (node (node (lf 3394471143134332141588) (lf 15034138720) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 9150449853405433594008) (lf 414377900465750036) (lf 16712016089)) (node (lf 99517145063587) (lf 69823216705583) (lf 68725718556701) (lf 3260687))) (node (node (node (lf 918828892453732484) (lf 1753095) (lf 918828892453732484) (lf 918828892453732484)) (lf 12684992677) (lf 118210990497987) (lf 1117024664621465800)) (node (node (lf 7896026202252887867526) (lf 105565330604086) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 270245118056103956) (lf 1062963875027697860) (lf 132507192058063)) (node (node (lf 12819112095) (lf 128658296356966) (lf 12819112095) (lf 12819112095)) (lf 103366643761306) (lf 123709622509769) (lf 16980476092)) (node (lf 96218610196643) (lf 9371810785588751548574) (lf 122610245099727) (lf 3227941))) (node (node (node (lf 1319057) (lf 14227767313) (lf 1319057) (lf 1319057)) (lf 12819226795) (lf 119311039013061) (lf 130857723322538)) (node (node (lf 7969822190145161576596) (lf 128655343566906) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12819292327) (lf 16040845519) (lf 132507192074449)) (node (lf 106113677910169) (lf 68723839311901) (lf 9150593986187708924056) (lf 141304224751841)) (node (lf 128104447402149) (lf 106115691389089) (lf 123710025179297) (lf 3277117))))) (node (node (node (node (node (lf 548899) (lf 3211591) (lf 548899) (lf 548899)) (lf 8560118009301034123428) (lf 106115557105825) (lf 1153045214564909264)) (node (node (lf 1812111379) (lf 15435874321) (lf 1812111379) (lf 1812111379)) (lf 8781505959783715651750) (lf 8560262142083443769540) (lf 7584194667)) (node (node (lf 32437673631771) (lf 109964048269376) (lf 32437673631771) (lf 32437673631771)) (lf 31339772813353) (lf 62128917192781) (lf 141303419314385)) (node (lf 123708011454621) (lf 106115557187757) (lf 50033349713947) (lf 141303956250849))) (node (node (node (lf 1122437) (lf 3187075) (lf 1122437) (lf 1122437)) (lf 102815948431523) (lf 6644392003) (lf 7315677221)) (node (node (lf 83417800140907063963435012) (lf 100066832859176) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 132504104607917) (lf 129206375243971) (lf 132507057873069)) (node (node (lf 837756402579759250) (lf 139651399532616) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288703145) (lf 5704933443) (lf 2040023)) (node (lf 11476983971) (lf 9298023808194401632412) (lf 51133398294605) (lf 3350935))) (node (node (node (lf 110512261243017) (lf 16107217008) (lf 110512261243017) (lf 110512261243017)) (lf 7315267629) (lf 117111747322053) (lf 15503777959)) (node (node (lf 30238650343447) (lf 105565196386356) (lf 30238650343447) (lf 30238650343447)) (lf 31339638579237) (lf 7315529805) (lf 69826572574767)) (node (node (lf 12684894365) (lf 16913186940) (lf 12684894365) (lf 12684894365)) (lf 279256166205636650) (lf 118761551593620) (lf 1153058409375531192)) (node (lf 810742502202318980) (lf 106115691405487) (lf 53332690034719) (lf 3326229))) (node (node (node (lf 1433735) (lf 16107044871) (lf 1433735) (lf 1433735)) (lf 3288719403) (lf 7896134315035445444742) (lf 1925227)) (node (node (lf 252219172996694024) (lf 123157516910646) (lf 252219172996694024) (lf 252219172996694024)) (lf 103366442524820) (lf 5302214727) (lf 9372026984762366017742)) (node (node (lf 12819095703) (lf 131957099724906) (lf 12819095703) (lf 12819095703)) (lf 35738222026781) (lf 136904298930389) (lf 141304358887647)) (node (lf 100617059360931) (lf 35738222010401) (lf 9371954918370892693662) (lf 3309863)))) (node (node (node (node (lf 1597573) (lf 3244363) (lf 1597573) (lf 1597573)) (lf 8560118009301034107016) (lf 141300197630113) (lf 9445746397715736690848)) (node (node (lf 3422773267) (lf 17046683665) (lf 3422773267) (lf 3422773267)) (lf 62126769446957) (lf 8560262142083443769480) (lf 7315742797)) (node (node (lf 50031738707987) (lf 123158187999296) (lf 50031738707987) (lf 50031738707987)) (lf 31339772715033) (lf 114912858317001) (lf 9445818464107210014928)) (node (lf 8265006124671624773776) (lf 103916399665309) (lf 414381199000682522) (lf 9482770506747171700928))) (node (node (node (lf 73735) (lf 12080685108) (lf 73735) (lf 73735)) (lf 129204361715875) (lf 13624729795) (lf 6577225764)) (node (node (lf 117108257235091) (lf 116559507521576) (lf 117108257235091) (lf 117108257235091)) (lf 8855301943827497287824) (lf 129207314800843) (lf 139104396091565)) (node (node (lf 1946378261) (lf 126458065109076) (lf 1946378261) (lf 1946378261)) (lf 136901614280873) (lf 12470404363979179180050) (lf 1892567)) (node (lf 3557072931) (lf 35738356244535) (lf 68725718605853) (lf 3195149))) (node (node (node (lf 368645) (lf 17046741118) (lf 368645) (lf 368645)) (lf 11879686315) (lf 954875284611965060) (lf 132506789404841)) (node (node (lf 118207768879251) (lf 126455917625396) (lf 118207768879251) (lf 118207768879251)) (lf 29140480991253) (lf 3984911095072614334532) (lf 69826438324271)) (node (node (lf 2214846491) (lf 131956025983066) (lf 2214846491) (lf 2214846491)) (lf 279255615845777434) (lf 122609976533143) (lf 8389361724)) (node (lf 56628003282983) (lf 106115691372703) (lf 69825364451359) (lf 3162395))) (node (node (node (lf 1695919) (lf 16912539772) (lf 1695919) (lf 1695919)) (lf 4228243499) (lf 8486466157489704943750) (lf 59930564976683)) (node (node (lf 101715631349909) (lf 16644489270) (lf 101715631349909) (lf 101715631349909)) (lf 279253966913945638) (lf 14966989007) (lf 1974385)) (node (node (lf 1318945) (lf 16644964464) (lf 1318945) (lf 1318945)) (lf 68723570860085) (lf 136903762026649) (lf 140203773386943)) (node (lf 8486322024707362447494) (lf 292768064666468384) (lf 53332622934096) (lf 3260715)))) (node (node (node (node (lf 1335443) (lf 3342673) (lf 1335443) (lf 1335443)) (lf 58827026554915) (lf 9445602264933595480224) (lf 811075)) (node (node (lf 10403111059) (lf 105563317338136) (lf 10403111059) (lf 10403111059)) (lf 97318524526761) (lf 58829979639883) (lf 7584194605)) (node (node (lf 120407194837147) (lf 16644571200) (lf 120407194837147) (lf 120407194837147)) (lf 35737953443865) (lf 123709085556937) (lf 9445818464106941382832)) (node (lf 3422855203) (lf 106115557138605) (lf 14899962010) (lf 3162371))) (node (node (node (lf 1122439) (lf 1753093) (lf 1122439) (lf 1122439)) (lf 1053937981860438178) (lf 5704818755) (lf 56631493189671)) (node (node (lf 117108525703317) (lf 126455112319016) (lf 117108525703317) (lf 117108525703317)) (lf 3557187603) (lf 1053962173398221003) (lf 1135037413930401964)) (node (node (lf 4093878293) (lf 138552693194836) (lf 4093878293) (lf 4093878293)) (lf 136902151184537) (lf 50583239802948) (lf 17249018089)) (node (lf 3557138469) (lf 69823350956079) (lf 68725987057741) (lf 3326221))) (node (node (node (lf 1417373) (lf 12080701492) (lf 1417373) (lf 1417373)) (lf 11879686309) (lf 56630151028807) (lf 136905372803241)) (node (node (lf 118209782145171) (lf 138550545711156) (lf 118209782145171) (lf 118209782145171)) (lf 270246767524986916) (lf 14027432133) (lf 140203907735787)) (node (node (lf 6375596059) (lf 16644833376) (lf 6375596059) (lf 6375596059)) (lf 104466222637226) (lf 119311441764553) (lf 140754468831420)) (node (lf 56628540203047) (lf 105015911309471) (lf 123710025195679) (lf 3277089))) (node (node (node (lf 401425) (lf 12214255633) (lf 401425) (lf 401425)) (lf 12819243183) (lf 43985364615176) (lf 130307900137643)) (node (node (lf 101715631349897) (lf 14362820666) (lf 101715631349897) (lf 101715631349897)) (lf 279253416822489110) (lf 16040714443) (lf 62129655382064)) (node (node (lf 53330676293657) (lf 17047683198) (lf 53330676293657) (lf 53330676293657)) (lf 35738221977629) (lf 136903761928345) (lf 141304359002305)) (node (lf 252227970163572744) (lf 106115691421857) (lf 53332488618016) (lf 3227955)))) (node (node (node (node (lf 73733) (lf 3318163) (lf 73733) (lf 73733)) (lf 10994736874783114616866) (lf 4765294659) (lf 6913024035)) (node (node (lf 46732801122323) (lf 123155503644696) (lf 46732801122323) (lf 46732801122323)) (lf 132503030849705) (lf 12175328519692063703115) (lf 8389500973)) (node (node (lf 102815008776339) (lf 126457259802696) (lf 102815008776339) (lf 102815008776339)) (lf 101717107974313) (lf 8265082710607389065360) (lf 679987)) (node (lf 6644129827) (lf 139101174472861) (lf 53332555817045) (lf 3227907))) (node (node (node (lf 40134926082057) (lf 15435874309) (lf 40134926082057) (lf 40134926082057)) (lf 3020251173) (lf 97926090784102505085681668) (lf 60480052314150)) (node (node (lf 7822122132367603810436) (lf 138549740404776) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3959840803) (lf 5167996997) (lf 69826572574827)) (node (node (lf 10805813403) (lf 15436791910) (lf 10805813403) (lf 10805813403)) (lf 9150449853405433495704) (lf 50583239688212) (lf 16712016057)) (node (lf 99517413499043) (lf 69823216705567) (lf 105180088500219139439820828) (lf 3326223))) (node (node (node (lf 385055) (lf 1753223) (lf 385055) (lf 385055)) (lf 15906218149) (lf 127007083520195) (lf 1117024664621465768)) (node (node (lf 7896026205551422750854) (lf 109963377180726) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 270246767524872212) (lf 1695823) (lf 132507192058031)) (node (node (lf 14966595743) (lf 131956831289446) (lf 14966595743) (lf 14966595743)) (lf 104466155389082) (lf 136904298930391) (lf 2089087)) (node (lf 100616656707747) (lf 9371810785588751483038) (lf 122610245099679) (lf 3309861))) (node (node (node (lf 1450129) (lf 1753105) (lf 1450129) (lf 1450129)) (lf 16040452267) (lf 128107132035269) (lf 1071986469458493610)) (node (node (lf 7969822186296669536392) (lf 131953878499386) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12282290327) (lf 8781650092566125297862) (lf 141303419347177)) (node (lf 123705863954585) (lf 68723570810925) (lf 1794139) (lf 141304224751809)) (node (lf 128104984289447) (lf 141300197744825) (lf 123710025113761) (lf 3350935))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3342663) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560081976655523119240) (lf 141300197728433) (lf 1013431976446263456)) (node (node (lf 3422724115) (lf 16107044881) (lf 3422724115) (lf 3422724115)) (lf 1450033) (lf 7969930299079227113608) (lf 68727060930667)) (node (node (lf 50029859676187) (lf 116561118134336) (lf 50029859676187) (lf 50029859676187)) (lf 31339772813337) (lf 62128917192777) (lf 141303419314353)) (node (lf 123708011454617) (lf 106115557187741) (lf 423388948615282762) (lf 141303956250817))) (node (node (node (lf 1220741) (lf 3219847) (lf 1220741) (lf 1220741)) (lf 129204227498147) (lf 3615931174303144902723) (lf 7315431461)) (node (node (lf 83418980732527781374738436) (lf 102265856147496) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132504104607913) (lf 129207314784459) (lf 139104127639757)) (node (node (lf 981871590655615122) (lf 14363033684) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288703129) (lf 5704933395) (lf 2039991)) (node (lf 93469629776035) (lf 9298010295745849426076) (lf 68725718605909) (lf 3211529))) (node (node (node (lf 6198790635083801870468) (lf 2031621) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4094009381) (lf 918844288368394372) (lf 1071984270166769830)) (node (node (lf 10256524826167014998022) (lf 116560312827956) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 31339638579221) (lf 6241755205) (lf 69826438324327)) (node (node (lf 12684861589) (lf 17047404670) (lf 12684861589) (lf 12684861589)) (lf 279256166205636634) (lf 14295793812) (lf 2072701)) (node (lf 1368103) (lf 106115691405471) (lf 69825498701903) (lf 3211543))) (node (node (node (lf 1695879) (lf 16107233392) (lf 1695879) (lf 1695879)) (lf 3288719399) (lf 8486430125394151096454) (lf 61030211084363)) (node (node (lf 252219172996677640) (lf 126456051843126) (lf 252219172996677640) (lf 252219172996677640)) (lf 101167217803412) (lf 6375989319) (lf 9372026984762366017710)) (node (node (lf 14966579351) (lf 16644915306) (lf 14966579351) (lf 14966579351)) (lf 68723839311931) (lf 123709622493337) (lf 141304358756543)) (node (lf 127005338427555) (lf 35738221944865) (lf 9371950412022486253726) (lf 3162411)))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 7121298999747529801888) (lf 1153045214162190496)) (node (node (lf 5570256915) (lf 92369177608216) (lf 5570256915) (lf 5570256915)) (lf 62126769446953) (lf 8560262142083443753096) (lf 7315742765)) (node (node (lf 10404224882845128286226) (lf 126456722931776) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35737953542185) (lf 123709085573321) (lf 9445818464107210014896)) (node (lf 1335331) (lf 139100906021045) (lf 423388398255423514) (lf 9482770506747171569856))) (node (node (node (lf 188423) (lf 12214902838) (lf 188423) (lf 188423)) (lf 129205167055019) (lf 111063963566275) (lf 59380205125668)) (node (node (lf 117108525670547) (lf 14362673192) (lf 117108525670547) (lf 117108525670547)) (lf 3691421747) (lf 129207314768067) (lf 1135039063399416012)) (node (node (lf 4093878299) (lf 128657088397396) (lf 4093878299) (lf 4093878299)) (lf 136901614280857) (lf 1744981) (lf 1892535)) (node (lf 29140078370853) (lf 69823350956091) (lf 53332555767885) (lf 3244301))) (node (node (node (lf 368669) (lf 139271) (lf 368669) (lf 368669)) (lf 11611234469) (lf 1630279) (lf 136904835915977)) (node (node (lf 100615985504407) (lf 128654940913716) (lf 100615985504407) (lf 100615985504407)) (lf 33538930286629) (lf 14027432139) (lf 69826438291535)) (node (node (lf 2214846487) (lf 16644784218) (lf 2214846487) (lf 2214846487)) (lf 105016045559963) (lf 14430036119) (lf 68726725247036)) (node (lf 56628540153895) (lf 140200686117039) (lf 123710025195735) (lf 3244315))) (node (node (node (lf 927837191354318982) (lf 17046757502) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228243495) (lf 1646665) (lf 495455339820105802)) (node (node (lf 119307817394325) (lf 138550679928886) (lf 119307817394325) (lf 119307817394325)) (lf 279253966913945622) (lf 16040730831) (lf 62129789829200)) (node (node (lf 53328528793625) (lf 138554572243056) (lf 53328528793625) (lf 53328528793625)) (lf 68723570860077) (lf 136904298930377) (lf 1153061708313116862)) (node (lf 8486322024707295297670) (lf 292768064398032928) (lf 53332622934048) (lf 3309867)))) (node (node (node (node (lf 1597587) (lf 3162451) (lf 1597587) (lf 1597587)) (lf 58827831894059) (lf 9445602264933327044768) (lf 811043)) (node (node (lf 84672462880915) (lf 116558433779736) (lf 84672462880915) (lf 84672462880915)) (lf 106114751783085) (lf 58829979607107) (lf 68727060930637)) (node (node (lf 102814874558611) (lf 138551351017536) (lf 102814874558611) (lf 102814874558611)) (lf 11511056563710617518104) (lf 132505178579145) (lf 9445818463007429755056)) (node (lf 2886000675) (lf 106115557138589) (lf 122060489179290) (lf 3187075))) (node (node (node (lf 1237127) (lf 1753221) (lf 1237127) (lf 1237127)) (lf 1053944578930204834) (lf 5167980613) (lf 60480052543558)) (node (node (lf 117110136316053) (lf 128654135607336) (lf 117110136316053) (lf 117110136316053)) (lf 3959873587) (lf 1053962173398212802) (lf 1135039063399170220)) (node (node (lf 6241361941) (lf 139652204838996) (lf 6241361941) (lf 6241361941)) (lf 136901614182553) (lf 50583239802900) (lf 17249018073)) (node (lf 88253503491431971867082756) (lf 69823350956063) (lf 68725987057693) (lf 3162383))) (node (node (node (lf 1679517) (lf 12214919222) (lf 1679517) (lf 1679517)) (lf 12685025453) (lf 12027628456416746422278) (lf 132506789159081)) (node (node (lf 6715326495144419672198) (lf 139650057355316) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 270246767524986900) (lf 15906513101) (lf 132507192090831)) (node (node (lf 10805829787) (lf 138553498501216) (lf 10805829787) (lf 10805829787)) (lf 104466222637210) (lf 136903762043093) (lf 17181941948)) (node (lf 88858040197222780681601030) (lf 140200551866543) (lf 123710025162959) (lf 3178789))) (node (node (node (lf 663569) (lf 12215001142) (lf 663569) (lf 663569)) (lf 16040468655) (lf 128106595147973) (lf 131407411765419)) (node (node (lf 6789122479188201341064) (lf 123157785346106) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12819308727) (lf 14966972615) (lf 132507192107241)) (node (node (lf 87045020344130017658339344) (lf 139654889193596) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723839311925) (lf 8265118743802991411352) (lf 141304358904001)) (node (lf 97318121824421) (lf 141300197744829) (lf 123710025179345) (lf 3211577)))) (node (node (node (node (lf 172037) (lf 3178861) (lf 172037) (lf 172037)) (lf 10994736881380318609451) (lf 5033730115) (lf 7181459523)) (node (node (lf 29139004497941) (lf 16644243480) (lf 29139004497941) (lf 29139004497941)) (lf 132504104607919) (lf 120410416455883) (lf 110016824881924623630434348)) (node (node (lf 120407194820755) (lf 128656283091016) (lf 120407194820755) (lf 120407194820755)) (lf 136901614297269) (lf 8855378520966094717072) (lf 6577340466)) (node (lf 3615787041520735256611) (lf 139100905971885) (lf 53332555817037) (lf 3260675))) (node (node (node (lf 79790579942186610048679940) (lf 15436128358) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7315234859) (lf 112713432342723) (lf 16040927463)) (node (node (lf 7822230220957683957892) (lf 139649252048936) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3959840787) (lf 7315497035) (lf 69826572574823)) (node (node (lf 10537361557) (lf 15705227370) (lf 10537361557) (lf 10537361557)) (lf 1531963) (lf 119311307415701) (lf 16711884985)) (node (lf 99517413531813) (lf 69823216672815) (lf 105181121517887267174711324) (lf 3178773))) (node (node (node (lf 647199) (lf 15435874311) (lf 647199) (lf 647199)) (lf 15906349229) (lf 118211393167559) (lf 1080992019110232232)) (node (node (lf 1253401) (lf 116560447045686) (lf 1253401) (lf 1253401)) (lf 103916265447573) (lf 5436465227) (lf 140203907735727)) (node (node (lf 10671579287) (lf 16644882534) (lf 10671579287) (lf 10671579287)) (lf 1548349) (lf 123709622509721) (lf 69826438225983)) (node (lf 127004935774371) (lf 9371810785588483047582) (lf 140202699612367) (lf 3326245))) (node (node (node (lf 1712273) (lf 1753233) (lf 1712273) (lf 1712273)) (lf 12819226791) (lf 128107668906181) (lf 129758144315562)) (node (node (lf 7969822190145161576584) (lf 16644522042) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855785096552431766) (lf 1712209) (lf 132507057856721)) (node (lf 123708011454623) (lf 68723570810909) (lf 51133398278219) (lf 141304224686305)) (node (lf 128104984289445) (lf 106115691323553) (lf 141302345490593) (lf 3178821))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1824bcc42b0cf1 0x209c3dc497b8f72 0x25f600380610f32 0x10ba4bfc1d303aa) (w 0xddc3a544a98952 0xd5a4c1c6911303 0x177c2c949858706 0x16a4c4c4ad130f)) (q (w 0x1eaa4c5c6a90d4e 0x26360298795104a 0x2646051898f800e 0x1a4c9c4af0cfd) (w 0x1aec31c47958f2a 0x1e6e3cd87ac932b 0x1ee63dc87ad80a6 0x1a0412f84d300b5))) (q (q (w 0xe4c4c549978cf6 0x1c0da898c9333 0x266e0e782ec931b 0x16524cec1230b29) (w 0x26861ab899f82d2 0x1d4a4d1c0990a6d 0x134c2cc49a589a6 0x134c129805a934f)) (q (w 0x26ae30986729353 0x19ba4d6c68b1301 0x19c24d7c6130d16 0x1a024d8c6130d0a) (w 0x99410d49b38462 0xfac07082ee936b 0x18aa4dbc2af05ae 0x10e431649b98c22)))) (q (q (q (w 0xac41b682d49377 0x1fb641087ec937b 0xe643aa49bf8fa2 0x8400f82d89383) (w 0x1f8e41187e29387 0x1d324e2c6110c59 0xe6c02d49c78b42 0x272e15384189393)) (q (w 0x15024e6c5b10a79 0x12b42cd49cf8886 0xd9c3a649d18bb6 0x27561c7835693a7) (w 0xf7a4ebc2a7082d 0x20943e649d982d2 0x276e22285408f9b 0x18da4eec6ad00b5))) (q (q (w 0x9fc03749df889e 0x184435f863893c3 0x2796308863693c7 0x1aac4ee49e78d7e) (w 0x8c01089c493bb 0x27ae1cc875693d3 0x20f24f6c7251069 0xdb41a3483d93d2)) (q (w 0x1843d287bc93df 0xc94153840e8f4b 0x27c61c182e28f7b 0x27ce011801f1399) (w 0x275a4e5c3251395 0x1a443a549f5864a 0x27b64f6884693ef 0x82241ec6491079))))) (q (q (q (q (w 0x9dc38649f983b6 0xa0410549fb8e2e 0x27fe153841093fb 0x26ea500c5d70c09) (w 0xe641724a038e32 0xcc40c380fe940b 0x28261ce8756940f 0x1d4c35686ab00b6)) (q (w 0x28360c286089417 0x259a4e4c39d1391 0x1844309895f0da6 0x282e3c08a0a941f) (w 0x284621584d10895 0x263a404c8251011 0x42408684970926 0x84c10c85890b0e))) (q (q (w 0x285621c86289427 0x1d3250bc0a105ad 0x1a2c3a44a1986ee 0x1e563cb87949437) (w 0x26ea3cbc0a10a6d 0x1eac0294a1d8366 0x287e1b083ea8f57 0x19cc33884bf0931)) (q (w 0x288615782ee897f 0x5cc3dcc7b900c1 0x1e6641387989447 0x184c512c6850c51) (w 0x28a61d982ec944f 0x1d2a515c7790ea5 0x10ec3144a2d8d16 0x263a517c6130d1a)))) (q (q (q (w 0x16cc518c5250a4e 0x28d60e7863a9467 0x1d2251bc6830eb5 0x1dfc3a94a398b62) (w 0x28f6345874e9477 0x106251fc4370c51 0x1b1c31c4a418636 0x1bd628386f49487)) (q (w 0x1bc2522c5070ddd 0xadc1774a4783e6 0x292e36386369493 0x1d4a526c72510fd) (w 0x184c3154a4f8ee2 0x294e1af875a94a3 0x295630986850c55 0x14d252bc6b90c6d))) (q (q (w 0xa3c3784a598872 0x29760ba85ee94b7 0x1d3252fc1b305b1 0xd841a34a6186be) (w 0x18440e9863894c7 0x299e0d982d494cb 0x29a643f87251115 0x18e2535c5070bd9)) (q (w 0x28416c4a6d839e 0x29c6341862894df 0x26e2539c6830cf1 0x10c42a24a758366) (w 0x113c52b4a778132 0x29e615782d494af 0x29ee35d86190c6d 0xd5a53ec6e90cf1)))))) (q (q (q (q (q (w 0xdb43a64a7f94c2 0x2a0e1dc8a489503 0x1c7a542c6bd0ddd 0x10e42394a878c22) (w 0x1ae433d44738a0e 0x2a2e34886ee9513 0xb52546c1a91371 0xac2a34a8f8562)) (q (w 0x51c4ee4a91804e 0x10ac2594a93804e 0x1ede41287b6952b 0x256a54bc1410b31) (w 0x250a54cc6110c26 0x2a763908a9b8e56 0x236254fc5570a85 0xe8a550c2b1055e))) (q (q (w 0xe44f04aa384ae 0x28563088a1493c3 0x2f2552c4d70a39 0x2a9e17382e3028e) (w 0x2aa602b80590745 0x23dc14783af07d1 0x254e459895312b2 0xf661ed806907b1)) (q (w 0x97c0a089a500b5 0x1d5c1edc5950b26 0x15c02a86b292b3 0xadc1dc83469557) (w 0x200e4128802955b 0x1abe35780590d61 0xd741aa8141132d 0x265e30886388d63)))) (q (q (q (w 0x2abe3c5851b0e29 0x5aa558c6910de1 0x62a559c17f0242 0x249a55ac157027a) (w 0x71c1014ab78e4a 0x1bc431c81a9050e 0xe0c2094ab98c56 0x2af655b89329577)) (q (w 0x81255fc23106a9 0x16843a44ac1838e 0x1142ba80fe9587 0x2b1e0d28354958b) (w 0x2b2627f844f0919 0x2b2e049813f017d 0x2b3632c85750e89 0xbb2567c09905ad))) (q (q (w 0x1fc2134c26904ce 0x1e6e14880530f36 0x105a3ccc799000d 0x135c38a4ad182ba) (w 0x180438b4ad38e1e 0x2b5e2d0892895ab 0x1eca56cc7190c51 0x196a3d9c053103a)) (q (w 0x1a4437a4adb8e5a 0x2b7609b82d68deb 0x27e04f837f05ad 0x16dc56fc37f0e99) (w 0x2b8e129823495c3 0x182572c4a10cf1 0x8a41aa47b78f6e 0x1d564c5875495cf))))) (q (q (q (q (w 0x2ba635186a500b5 0x1662575c13d0825 0x1140804aed8cea 0x12b4370867895df) (w 0x13ec27687148dc3 0x2bce0c0841895e3 0x121a57ac3890ead 0x12b42c94af78a1a)) (q (w 0x2bee02280fe95f3 0xfaa57ec78115e9 0x8d257fc1750622 0x2842580c1bb037e) (w 0x134454a4a118056 0x2b2e0138aca952b 0x70255ac07b1569 0xa40e141c18052))) (q (q (w 0x1136015844c8387 0x112a223c02b088d 0xe40f4444b8056 0x7be01c81ee83d3) (w 0x6320f5c03903d5 0xa40e2418d80f6 0x71603e82aa8053 0x7b206ec03701b9)) (q (w 0xdc06d41ed8072 0x36601b80d881b7 0x62a06bc03701ad 0x8ec4da418b80f6) (w 0x12601a80488557 0x622023c035008d 0x1f4156407b80f6 0x1f603e82a88313)))) (q (q (q (w 0x2f205fc027017d 0x9c05d40bd804e 0x2ee03f851e804f 0x1472154c07f0a41) (w 0xd402542ad80fe 0xae0158448806b 0x11aa025c03b08cd 0xec23444498076)) (q (w 0x119601d846488cf 0x2a92234c03b08d9 0xca44f8407f80fe 0x29600f80a488d7) (w 0x142a021c01d0085 0x7401f446d80ee 0x10600e8040807f 0x10f2284c0770a11))) (q (q (w 0xcc22b443d8046 0x75e01881d688af 0x6da0ecc03103b1 0x1d414841b78042) (w 0x29e00f80a68523 0xa4a0bbc07302ed 0xbc063429380ea 0x31e3c18a0c805f)) (q (w 0x2b32285c3371589 0xc44bf451d866e 0x148618389b68a3f 0x1a3cec79d000d) (w 0x1e84003479f8f3e 0x1e3d180068f43 0x14a3d1c7b100a5 0x1ed402947af8f5e))))))) (q (q (q (q (q (q (w 0x1863dd806080a7 0x14b2160c7f50581 0x206429647b1902e 0x1ed641287e68a5b) (w 0x1f623d8c8250f61 0x209c3f447bb904e 0x1f9e413880a8fb3 0x1f023d4c8230f51)) (q (w 0x208c3e447c19046 0x1f6e41187da8f93 0xb023cec8230f39 0x20843cf42c19046) (w 0x1e8e41087a28f3f 0x203a030c82100c1 0x20743d047e9903a 0x1f163fe87c48f43))) (q (q (w 0x1a3efc7fd0fbd 0x1ff402940078ffa 0xde01b801a80a7 0x6a033c0670035) (w 0xec00d40398072 0x18e031801a8077 0x6a032c0650035 0x218400d47f590a6)) (q (w 0x202e42a801a8ffb 0x6a407c8630035 0x21ac00d481790de 0x2076436801a9033) (w 0x6a410c8570035 0x219c00d482390ba 0x3e007806e8037 0x1ba008c01100dd)))) (q (q (q (w 0xb402140138026 0xfe016803e8087 0x10a016c02d0081 0x1c401f404180e2) (w 0xb6038802c807f 0x11a021c0250091 0x9401a4047804a 0xd641587f4804b)) (q (w 0x202a024c83f0ff9 0x2104407406f905a 0x1fd6426881680e3 0x20723fec8491031) (w 0x20bc410480b9096 0x205e41b8822901f 0x26e200dc8450035 0xc244cd41b18362))) (q (q (w 0x1a0240cc2b7075a 0x10ba40ec67904a6 0xc3c5334821895e 0x111c2a048238562) (w 0x702412c4af094e 0x209e17382e504b6 0x6cc4de482b8162 0x19e440e86b6905b)) (q (w 0x211602b81249083 0x234a415c0151055 0x212e45d88ff105a 0x372012c0790049) (w 0x18c2f2407982ce 0x1a42f2484d80ce 0x215627d86e910a7 0x215e348868b12c9))))) (q (q (q (q (w 0x1c442ec6130c51 0x218e345862890c3 0x21744b548679532 0x21b60b1812490d7) (w 0x25aa437c6bb0cdd 0x236a435c86b0d16 0x290a4bfc3af0772 0x5d42f849b58c32)) (q (w 0x1a0440e8232936f 0x19e2506c06d09e6 0x2ba433d4a4395d2 0xa040d34aa58462) (w 0x5740c54ac584fa 0x2e41cb82e4959b 0x11ec23f87109607 0x1ac611886b088f7))) (q (q (w 0x2c1627684f70919 0x2c1e4aa85a1129d 0x24e2584c2b705d9 0x2c2e4a3893b0b86) (w 0x24f2586c3611045 0x10ec29a4b0f8c22 0x1e543d58b118b5e 0x185c051809d06d2)) (q (w 0x1c7c16c8a8f0c2a 0x1c9c4714b138562 0x2c56391893c91c7 0xac438f8b178c22) (w 0x1c4034b198a46 0x5dc3d187d49637 0x2c7639388e48fab 0x262a58ccb191271)))) (q (q (q (w 0x2c7e3a98757073a 0x23d44648b19124d 0xac438f4b199286 0x1dc03985f29643) (w 0x2c963e087ae9647 0xf62593c10d131d 0x1c9c4704b298e4e 0x29c07085ee9657)) (q (w 0x1e543d787bf0b3e 0x7241b583690f3a 0xbb41778a8f05b2 0x1c9c47083b9060a) (w 0x184c38f852b0a52 0xac44848b1f127e 0x232449d8b0d0366 0x21fc43e885b1272))) (q (q (w 0x251c4a288af106a 0x3862978b0b106e 0x21244458b1f12cd 0xef41dd87b8906f) (w 0x2c64070894290ff 0x186438f40e1867e 0x2cb63e087ce9633 0x2140a68111014e)) (q (w 0xd1c57f83eb0256 0xcd43a2412b85ae 0xa3c18783e8965f 0x2cce0e78b089663) (w 0x14da59ac3b9060a 0x1eaa59bc0a10b3a 0x73c4da4b399012 0xda40d782d49677)))))) (q (q (q (q (q (w 0xda641b8914835f 0x150259ec5030bd9 0x14a438f4b3f8ab2 0xb625a1c61f1683) (w 0x6cc53bc62d14ee 0x2454505896c968b 0x2c3439288491116 0x25ca5a3c1b314aa)) (q (w 0x3845a38b498e4a 0x1a142838a84968f 0x2d2e39288ba950b 0x3825a3c0e1168e) (w 0x1c941b44b4d9696 0x2d1c5a68b49161a 0x14ac3ce436981c2 0xda439288d2968f))) (q (q (w 0x16bc59e40e181c2 0x1494293879486d3 0x12ec26f849a9693 0x1f4c40881770be2) (w 0x184c30b8799000e 0x4340858425161a 0x1e5c2c485870212 0x14cc31641778e3e)) (q (w 0x6ba212c2d90e32 0x16bc3d641af8562 0x6cc58944bb8b66 0x16c2158a968a67) (w 0x151c2b484d9088e 0x1f4e12f8a910a86 0x26942cc809310d9 0x25643e9814700b6)))) (q (q (q (w 0x1d5c3a9825f1522 0x25662798a948fa7 0xcfc526ca4d0fa5 0x1d5c1ed8752952f) (w 0x2a5e54b8ab687b7 0x2512589c72711dd 0xd840954b4d8e4a 0x2d32095c2b1075e)) (q (w 0x2a3a070c0e1152e 0x2a5e3ab835f0366 0x22ea5a7c1b30c61 0x6cc52a4b51952e) (w 0x20dc505896d16a7 0x2d44187888b122a 0x1bba41bca911176 0x24ca548c6930a0a))) (q (q (w 0xf423a4837906e 0x4c007803896a3 0x38441b89728073 0x20de05182d681c3) (w 0x22ba5aac2b106d6 0x5c41f54b578e4a 0x89c33d4b5986c2 0x149430f871e96b7)) (q (w 0x2a5e54b8b568c3f 0x2d76547835f0ead 0x25025afc727105d 0x26fc10e4b618e4a) (w 0x10e431849bf8222 0x2d96391890e96c7 0x2d9e1a381030b29 0x1c9c46d4b6986be))))) (q (q (q (q (w 0x262c39388e896d7 0x2824315861316be 0x1d4c53481b30d06 0xc141878b6b060a) (w 0x872504cb57152e 0x1f443ce87ed0c3e 0x6cc45d47ed8f9e 0x2d7e39888ec952f)) (q (w 0x14ca5b4cb690eb1 0x21a442382b1084a 0x280c29a45339112 0x6cc2994a038872) (w 0x2dae39889428a67 0x184c4b34b6d91da 0x2dc61dc8b6c96df 0x14ce50485331175))) (q (q (w 0x2db25b9c6bd12cd 0x14cc5048b75860a 0x23c2299ca091176 0x1c944a34a098e4e) (w 0x23c25bcc97516ef 0x2bfa5bdc919075a 0x14cc0704b7d86c2 0x14ce5a6897281c3)) (q (w 0x2dfe29285270f31 0x14ca5c0c4bb0f2e 0x1c9449d40e181c2 0x3860708b8392aa) (w 0x23325c2c7251191 0x1e525c3c8d10d7e 0x2e144694b89857e 0x2a02070c0e11717)))) (q (q (q (w 0x1c945954b8d8b62 0x2dfa5c7c3b91657 0x2e3c5b84b91835a 0x149c04e853696e3) (w 0xb5c04e8110971f 0x216a5c9c2b116aa 0x28c16d4b958e4a 0x2c761828b1c972f)) (q (w 0x2e660708b8d1705 0x2e6e00180050a59 0x2145cec7d10221 0xac40d782d70f46) (w 0x19ae335821c973f 0x2e862ab856d1131 0x17ca5d1c72710e9 0x1b1c4af4ba58a02))) (q (q (w 0x2ea60d982da974f 0x29a59ec5b51679 0x2e7c1a34b25964a 0xac41b68a810b6a) (w 0xf42364bab8b92 0x2eaa01ec5f301ca 0x1a1c01e40e5908e 0x5440a680a7043a)) (q (w 0x1f043f7805d00be 0x21401ecb9f1026 0x1eb43d787b30356 0x2a3c16b8347068a) (w 0x6bc44480e51386 0xdb4540874b0b6a 0x2eaa072c57d0562 0x1c9443e4b9f95c2)))))))) (q (q (q (q (q (q (q (w 0xf25cfc9ed173e 0x2c8c3d687af0f66 0xd1c1a281ab010a 0x2e7c4e18a8f05ae) (w 0x2a043a585b5035e 0xf657082b106da 0x3962be8ae101ca 0x1ff24e1cb2b16d9)) (q (w 0xc144e14b9f8022 0x22ba072c0e51757 0x4401a4b4b9696 0x2dc40728b4a975b) (w 0x206a072cb9901c2 0x25525b8c5bd0f46 0xee45d7c8e50e4e 0x2dc409883469763))) (q (q (w 0x1d2c26581af1767 0x20ec158836d1502 0xc145d7483b9106 0x3944598bb11076) (w 0x3965cc857d01c2 0xb5c04c8a9f128d 0x24dc4ba836d0562 0x20ee5cc80e501c2)) (q (w 0x5460a8808b0221 0xc14478872712e9 0x39607288bf1076 0x2044029884f000d) (w 0x1684540483b8936 0x220e41680e0909f 0x2e66459884f1161 0x220e07280e11106)))) (q (q (q (w 0x220a56bc5b115ad 0x3940708b991756 0x3960ba83ea81c3 0x133c156488386ce) (w 0x2eae34e874a9733 0x3844694baf86de 0x6c634e81b09763 0x3860708b851761)) (q (w 0xeee1de83bb12f5 0xd121dec6cf14c9 0x2ec61b7874b047e 0x2b725dac09914bd) (w 0x1cc44844add86d6 0xac456e4bb791b6 0x2ee65da854295bb 0x1bbc37982450521))) (q (q (w 0x4fc04980269777 0x2efe2488678977b 0x130e2f984c30bdd 0x16225e0c1630b31) (w 0xd7c51b4bc38212 0xc3c0954bc5969e 0x2f1e39689428257 0x2dac4768b3512be)) (q (w 0xebc5be4bc99176 0x10c45da85469797 0x2d46189850716a2 0x164a5dac5a31785) (w 0x1c9c4bf4bc19782 0x2f3643685989787 0x24225dcc3131771 0x2ee61588bb90aae))))) (q (q (q (q (w 0x10c40d98bc505b5 0x15b42a185410132 0x1df40958bb9112a 0x2f2429782b101c2) (w 0x2ee65e48b4d0afa 0x2f165e5872d1211 0x243c0d9861114ed 0x2f2c18982b1178a)) (q (w 0x2d444824bc58ad2 0x2f2c48982b1178a 0x3845e487790efa 0x1e545a1821c920b) (w 0x6ac05387bf0f6a 0x6bc0b98289010a 0xb5c5478347068a 0xd8418783eb07d2))) (q (q (w 0x21944218913075e 0x2d923dfc2b1129a 0x1df439388db166a 0xebc1b08b30929b) (w 0x24143df894d1663 0x2f24070877d0ef2 0x2cd458947bf8a5e 0x1efc482c72312c2)) (q (w 0x24f23dfcbc91772 0x1c94484494d8e4a 0x6ac3f68b929627 0xd140d78289010a) (w 0xfa416b8a8f068e 0xebc1b0830f16b2 0x24c443288431226 0x2cc458941ab8562)))) (q (q (q (w 0x244a0d5c57d0356 0x16740bb41af961a 0x20c442c85c30a46 0x2cc415889071216) (w 0x1df43bc81ab035e 0x2f2407087bf169a 0x23aa0bbcbc916ae 0xdb44fb41ab8e4e)) (q (w 0x150c04c8ba88513 0xc4c41647bf8ada 0x20c61448b608fdb 0x2f240bb80e10f0e) (w 0x2f0c427803c9087 0x18da01ec52f0626 0x225242cc6cf08aa 0xf4427812b0f7e))) (q (q (w 0xf6297836d0562 0x4ae1878305176d 0x5dc5e488430079 0xf45c68ab6807b) (w 0x166201ec1771792 0x2d5c5e4417789a2 0xc3c4a9403d807a 0x1df43bc890d06c2)) (q (w 0x20b23dfc8b3067e 0x6743354843963a 0x255c42188b2833b 0xf40708bc90f7e) (w 0x19ae2ac8542807b 0x17ba3dfc5550a81 0x14d2421c173026e 0x132437748658a46)))))) (q (q (q (q (q (w 0xf44ba49538a0a 0x1ea63d487ae93ef 0x22fc3be8b0d1231 0xf4070897713ee) (w 0x27de41688be81c3 0x25d44fb83051411 0x38601e88bf01c2 0x111a072c3af01c9)) (q (w 0x282621589f789a2 0x72c31c4b438a82 0x38446941cb8c3a 0x26e2070c0e1170a) (w 0x291e4f18691148e 0x1d325a8c6990e95 0x2d962db8b5986e2 0x24525c2c78312e5))) (q (q (w 0xc3c48a4b93961a 0x3845c28b929753 0x2ede2188a26970b 0x2ee621d8693169d) (w 0x2e5e158836b172d 0x259a5e1c5cf0c11 0x25cc0d98b1f14aa 0x222e4b688491116)) (q (w 0x1bca52ac439144d 0x222a03bc07700ea 0x222e45d8b93170a 0x20be41f8b35105d) (w 0x1a144ad8b3511d1 0x20bc58f8a990c56 0x1c8c53487270366 0x3845b089050f12)))) (q (q (q (w 0x13b405d482f9116 0x2d7241fc6090c1e 0x6cc39388db060a 0x6be0d78b310ef6) (w 0x6bc4b78b31122d 0x6be44580e1105e 0x285a417c25f0745 0x61c30449058622)) (q (w 0x222c0d78b569663 0x212e19f884a835f 0x212a445c55f1285 0x6aa425c1af16ea) (w 0x6ae144882d060a 0x212a09dc1090275 0x8720d5c1af0356 0x22e2416c193047a))) (q (q (w 0x6be0d781ab0512 0x1c4a425c77f0ead 0x148c2c44b35854a 0x2d7628c860e96af) (w 0xda500c5131401 0x1efa5bac0110026 0x18644ca4b85888a 0x26c15a82d6932b)) (q (w 0x35e0af80d69727 0x22225e2c5530a81 0x6da5e4c87d0e4a 0x1fc43ee82911302) (w 0x99c09c87ad0f66 0x1bc41238191098e 0x291c3a4874b00ee 0x26e431489e913c6))))) (q (q (q (q (w 0x291e35f86110d22 0x1c7a20ec41d08ad 0x2eaa5e7c6170566 0x6b44c64bab86fa) (w 0x10f625e843c931b 0x16625e8c15d00f5 0x2f4e2a18bbd104a 0x18ac5eac71b05a9)) (q (w 0x9ac0cb821a97af 0x2f6e0ab860697b3 0x2f761ab825106b9 0xd5c1ae82510751) (w 0x94e129835a97bf 0x11a25f0c51b0c1d 0x146c2464be38852 0x2f9e08d859897cb))) (q (q (w 0x16a59bc523166d 0x1d4c1c8839309b2 0x1f4e3e9875717d3 0x2fae1cf83a100b5) (w 0x1ad25f6c653091d 0xb925f7c05700aa 0x2fce1978bf1816e 0x150a528c1b514a1)) (q (w 0x5740c64bf58aa6 0x2fe6279859897ef 0x2fee21d8435131d 0x2ff630a86170f29) (w 0x2ffe5a487d7036d 0x1d2438f86230a69 0x3006117867a8c47 0xbfa1acc67506b1)))) (q (q (q (w 0x1d5a601c1e10796 0xe0c1aa4c058f06 0x30261c48354980f 0x164a605c1210b29) (w 0x1fec1c04c0d8bc2 0x107c24c43818f46 0x205c39288488933 0x26006800b0012)) (q (w 0x27fa005c725102d 0x314177400d8f02 0xdf45a843c18782 0x1e1c32987448ff7) (w 0x5660ac80dc9093 0x27fe18183ad143d 0xf7a41bc375106d 0x1c943fe4a1f8506))) (q (q (w 0x1ea401f4b51902e 0x303e2a684868f53 0x1512608c22f06b9 0x9041f44c138ab2) (w 0x305e1b982d5182b 0x14da60cc5070de5 0x1d3260dc5230b4e 0x138c2364c1d8b4e)) (q (w 0x149c38f44e38bea 0x99c1f445f58576 0x13ec33c426f84de 0x1b5c33c4c1f8b26) (w 0x1c6c4dd4c21895a 0x6a52fc1b314be 0x6d416e4c23948e 0xde43a54c2586e6))))))) (q (q (q (q (q (q (w 0x1b8c6004c278d3a 0x30ae32a87449853 0x297a616c56f1091 0xc8417f4a5f8142) (w 0x6b415982d8985f 0x30c63c18b1e85b3 0x263621d84351319 0x702618c0091861)) (q (w 0x30ce17282e9065a 0x8ca61ac1430829 0x1df43fe4c37849e 0x5040924c3993d6) (w 0x30f626884b09877 0x10261fc4d9088d 0x39c5c080418f4e 0x2840ba82d9184a))) (q (q (w 0x26660048998984b 0x16a4c5c0091315 0x244d4405b8012 0x282e0048a0a9353) (w 0x27724e4c0091391 0x2455349dd8012 0x2ba60048ae8954f 0x19a01dc0090075)) (q (w 0x2401b40678012 0x18e0048062806f 0x2132521c0091485 0x24032484d8012) (w 0x1ac600486b080cb 0x2c7a552c0091549 0x2401c4b1f8012 0xf6e00483da8073)))) (q (q (q (w 0x2dd23aac0090ea9 0x245f54b758012 0x2fa60048be897d7 0x1ee2004c0090fa5) (w 0x2ccc47a47d3851a 0x51c0134c41927a 0x5cc2d985ee9887 0xabc18182ec988b)) (q (w 0x2fe65fc8594988f 0x31262fa82b90f39 0x312e01180210c61 0x440078013101d) (w 0x4cc3dc487790ee 0x2cf42f685ef0a02 0x28fe34d8a3e989b 0x313e28d85630c09))) (q (q (w 0x1d5a5eacbd50c59 0x2772628c98b0742 0x314e3ab87530726 0x16525a3c529168d) (w 0x1c7a62ac5dd023e 0xcbc0234c578c4a 0xe3402d4c59865a 0x8c433f438d8716)) (q (w 0x27de4bc89f698b7 0xd5262ec6850cdd 0xe744c54c5f871e 0x318e153870e98c3) (w 0x31962468be3091d 0x372633c0b70a85 0x31a608080ff0122 0x18a2635c1230b31))))) (q (q (q (q (w 0x204c2364c6d8d22 0x31c634d874898df 0xd6a639c68b0c55 0x5bc2f74c758246) (w 0x31de257859282df 0x29ca63cc3670e95 0x29ce2c387490922 0x1d32145c28b0fa5)) (q (w 0x31ee1bd87d38b76 0xb5a63ec0150249 0x1a843a94c7f855e 0x320e216804a9903) (w 0x83410581a10385 0x321e35e8a5a990b 0x1eaa644c61114d9 0x6a41714c8b8d2a))) (q (q (w 0x184c516862b06be 0xa40d34c8d8d16 0x2e962e38ba4991f 0x112a121c2430525) (w 0x2b6429a44298852 0xc9e1938bf095b3 0x18aa5f8c0990a85 0x29d230bc6170322)) (q (w 0x2dc5774c918d22 0x2922649c32b0ad6 0x8c433d4a49875a 0x277e4ef8486992b) (w 0x70264bc38f0eb5 0x1e1c5974c998346 0x32761d98c469937 0xb9a64fc36d0e95)))) (q (q (q (w 0xc1c16b4ca18656 0x540134ca38142 0x288e0b88a22994b 0xe253cc30314f1) (w 0x29a44f040398022 0x329e056809693c3 0x4400780130091 0x25406b4ca994d2)) (q (w 0x30de0d18c3681af 0x672641c4f11905 0x1c845bb419d847e 0x107e20f843c847f) (w 0x292a21ec3211805 0x13ec5064a4b8c32 0x300e3098c5c941b 0x6ba01ec75d0079))) (q (q (w 0x844c641af8586 0x6ae3ae81aa931b 0x1b9a624c71b1891 0x16a372c6e500da) (w 0x2942373ca69027e 0x19944334a518d1e 0xf6161803c90cf 0x6aa0d7c75d035d)) (q (w 0x29a401c41ab83e2 0x82a62ec2810073 0x1141064cab808a 0x32be5be88a0995b) (w 0x122c24684d50895 0x202a659c4691963 0x29a40088013001e 0x32de0a383a8996b)))))) (q (q (q (q (q (w 0xaa265cca110b25 0x264265dc4eb099e 0x4024c8c525035a 0x252265ec0cd017e) (w 0x24ae56b892b0b4e 0x18a256bc61118d9 0x3c5ba4cbf8c22 0xeb44414b7594d2)) (q (w 0x25409248838616 0x229c64888f89983 0xadc4604cc391fa 0x15bc3024cc59186) (w 0x184c4314cc78a36 0x332612d835490c7 0x822665c491135d 0x2340874ccd83be))) (q (q (w 0x6145748712999f 0x1f2668ca690bfa 0x291c4684cd3849a 0xee415b82f499ab) (w 0x2e662758b9899af 0x11a66cc33715dd 0x265a66dca690402 0x195c38b4cdd838e)) (q (w 0x2f643da87aa99bf 0x338e0c3860c99c3 0x32aa672c1610b29 0x46c1ad4ce78cae) (w 0x17242e685bc99d3 0x1e8c3d6881b12f6 0x18ac51f8139048e 0x28b43458a1b0d9a)))) (q (q (q (w 0x5a467245bd8c26 0x1824381860699cb 0x33060af8cc08e07 0x8d2675c1150b29) (w 0x30aa255c0190956 0x2c7a615c3330f0e 0x1d4a676ca690efa 0x8ca628ca6918a2)) (q (w 0x33be33f867904fa 0x33c62ef89e312ed 0x150c2a38563088d 0x112c02c81c299e7) (w 0x18b267ac017002a 0x2eb267bc6110366 0x19ea5d6ca690026 0x286a67cca691316))) (q (q (w 0x29a41c64cfb8b62 0x29a40098b9e871b 0x33f61888b92973f 0x31ca67fc25b0385) (w 0x1a8433e4c738c26 0x340e12583809a03 0x262a4ccca691331 0x29a402d498b94d2)) (q (w 0x10e534804280b7 0x26a2023ca69008d 0x29a450549a994d2 0x272653489c89417) (w 0x2a4a4eeca6913b9 0x29a45744a9394d2 0x4e534801295d3 0x42007ca69001d))))) (q (q (q (q (w 0x29a4521401194d2 0x1ac653486b09487 0x2c7a552ca691549 0x29a41ed4b1f94d2) (w 0x1d56534875487b7 0x2fa25f5ca6917d5 0x29a40044be994d2 0x30c65348c308013)) (q (w 0x3162629ca6918a5 0x29a46304c5994d2 0x1b5c36c800e94d3 0x3416112835498c3) (w 0x314a60ac2471829 0x1dc46294d078efe 0x342e24987b89a13 0xe4c686c39100b5))) (q (q (w 0xe1c1c2805a9a1f 0x344e38286089a23 0x121a116c22d0021 0x1a0c5224d15808e) (w 0x34663558bea9a2f 0xb8a68dc7570ea6 0xdbc4c74d1d8376 0xd2415e82bf06e2)) (q (w 0x2f44302436f869a 0xe44573498f8c1e 0x46c253805a97a3 0x16a68fc5950b26) (w 0x2772690c397072a 0xe3c64b82e50166 0x349622f85509a47 0x712693c5670a85)))) (q (q (q (w 0x716105820904aa 0x4c0078011102d 0x34ae0a2807a9a53 0x1eba696c4af19dd) (w 0x96403e47db8fb6 0x1fd2697c7150e1a 0x212a698c00f0026 0x1c4a68cc7531a32)) (q (w 0xf0c1ab4d3384ea 0x34de25786789a6b 0xbfa69cc29b0405 0x1a1c52d4d3b83c2) (w 0x1dc63b88d1a9a7b 0x2c9a69fc0b71825 0x5d43d44b278212 0x6fc17547a982e6))) (q (q (w 0x350e2ac8c669a83 0x10ba666c1bb1999 0x351621f8489099e 0x14d46a3c5231271) (w 0x290c57489f69a93 0x2fe454a85989a97 0x14f44c885349a9b 0x82a4c8c9bb171e)) (q (w 0x105a6a7c2a70c9a 0x354e14d8d518796 0x34c25aec78b16b9 0xc941754d318022) (w 0x338e3c58ce29aab 0x355e02b8059074d 0x35660af809501b9 0x2ba4674c38d19d1))))))))) (q (q (q (q (q (q (q (q (w 0x290a6adc67b0d46 0xd6a6aec05b094e 0x2e7a6afc11b028e 0xe4c02d4d6180ce) (w 0x9840fe81a69ac7 0x46c02d81fd8372 0x32e45fc844506a6 0x177c394865d0cb6)) (q (w 0x35941a78bf89acb 0x359e687875a9acb 0x25a26b2c7211ac9 0x2f26b4c96f144e) (w 0x35ae17182e90656 0x164c6b6c5db1285 0x35c642b86309adf 0x1d6c3a983890f25))) (q (q (w 0x35be5088d6e9ae7 0x69c0d48d7112e5 0x35d632d866303be 0x1bc26bbc85d12c9) (w 0x984143886b16e6 0x35e60d4863096e7 0x215c6bb885716e6 0x35d4222805b1ad2)) (q (w 0xd4c6b2843118b6 0x2fe41a7875b0236 0x35e40d34b739ade 0x19064b988570c82) (w 0x10c432081fd0cb9 0x46c02d84ad0eb6 0xd4c1a78b73093e 0x1b9427e41fd97f2)))) (q (q (q (w 0x26d44b0464198b6 0x7b25b9c97712d2 0xbee03681a705f6 0x22f447781cf19e1) (w 0x1c9c6b8896f12c2 0xbec0d48029192e 0x190462d859906a6 0x135423b864f0cb2)) (q (w 0x112c508802b00b2 0x7f46b280190862 0x19060f681a685f7 0x16641a98cf18e4e) (w 0x11ac63480269adf 0x6241fc83ff0786 0x626036806b04c2 0x22fc4b18c9111ad))) (q (q (w 0x35c6523893c9923 0x35d64a089451922 0x259445c8b3b11d5 0x23526bbc97112ba) (w 0x35e64b088bd19ee 0x150c0c481bd1ae9 0x1c9423f84810cb2 0x164c24f844700b6)) (q (w 0xd4c6b28019002a 0x2fe41a7875b0236 0x6260fe82fb0e46 0x18a217dc32d05c5) (w 0x35d654c8d6590ae 0x25126bdc32d1a39 0x13cc62d8d7d9aea 0x1d6c21881890bb6))))) (q (q (q (q (w 0x7f43918bf9069e 0x1f43c787128313 0x2e9e5d3896683fb 0x25ca6bfca990c59) (w 0x1d6c6c0c96710ce 0x12b4223864b0862 0xd3c00c8593093e 0x1c4a6c1c18917f2)) (q (w 0x25ca1fcc3fd07f2 0x316c431c96710c6 0x360c279875b0862 0x22da6c1cbf9069e) (w 0x18b443388cf0366 0x1b46b74d859532 0x35fa6b7c6490caa 0x316c6b78d878352))) (q (q (w 0x194c324844709a2 0x62400c84311b06 0x35be50885988313 0x15c6c1c1250b31) (w 0x284400a80190896 0xb8a6c4c18900d6 0x27243ad4d8b8636 0x363e30c86389b1b)) (q (w 0x215c64f8b4f114d 0x364e15889ee9b23 0x150a6b2cd651ad1 0x4945fc4d9588fe) (w 0x6400a844700ae 0x24026cbc06b0312 0x4fc0924d9981c2 0x23e452388fc9b37)))) (q (q (q (w 0x36646cec0e11206 0x2fe46cd85429b33 0x365c23f806b002a 0x360a0c4c1891b12) (w 0x5842cb4d83802a 0x360e6c18d8982d2 0x2ac26cbc78b0e25 0x24644b8828f0d76)) (q (w 0x22fc4bb896312d6 0x284402b8d829563 0x234a6c1c0190896 0x9ec33d41ab8356) (w 0x1af46444d9f8506 0x237c498892d115a 0x21ac4bb4931925e 0x2574513895a90d7))) (q (q (w 0x25b451389669b43 0x3696325864f1b47 0x1d626d3cc5b1b01 0x173c2cc8793069e) (w 0x69c01486571286 0x8ac4f08da7192e 0x5a400883d7078a 0x25a4342896e87af)) (q (w 0x2a646b24da790ae 0x36a464b8c8e9b53 0x36941eb86590ca6 0x5a400889e10456) (w 0xac02c8c5b0b26 0x64218844b1422 0x69a1ebcd830312 0x360e13f8c8f8456)))))) (q (q (q (q (q (w 0x25ca6d2c76b0b25 0x35326d5c96718e6 0x542238057024a 0x35326d6c0690032) (w 0x36b423f85431b36 0x367c03483d7002a 0x36b60c48ce50022 0x1d6c6d5c1a91b55)) (q (w 0x446c18d4d069e 0x36be6d6818919ca 0x194c38984d5088d 0x16c0de82609b63) (w 0x36c46bd865f088a 0x36ce39180190e6a 0x25ba6dacd851af1 0x35926dbc969144a))) (q (q (w 0x359654c8db50caa 0x10c46d787231b66 0x46c13a827b0506 0x446a6834f0eb6) (w 0x36b40c483d719ca 0x62467280111b3e 0x15c02c83a48313 0x11f426a844c874b)) (q (w 0x113400b884487af 0x291c4b64dad8056 0x215e42b874a9b5f 0x4021fdc3fb0c1d) (w 0x25604a80d71b36 0x10c432586531b01 0x3f26d9c0691b5a 0x494660809305ee)))) (q (q (q (w 0x1794307813d00f6 0x164c1eb878d0e62 0x16646d6848108fe 0x1b459483d91422) (w 0x28442c9876b00d2 0x1e363968d8085ef 0xfea594c0931b35 0x364446943fb87fa)) (q (w 0x10c46b48b29104e 0x36040348dad0ca2 0x10c43c685e507f6 0x36b423f806d07ae) (w 0x193c6d443fb80d2 0x1dac17b83fb0f1b 0x36b42c984311b66 0x1a450881890b32))) (q (q (w 0xfee3b3875285ef 0x1dfc6c8c7310bc9 0x5046604d9b8e26 0x259c512896c9b67) (w 0x366c3978a259532 0xa0c03683d70862 0x164c1fd83d904ea 0x1c9c0348a1105ee)) (q (w 0x164c17b83fb07b2 0x1e0438943fb9422 0x36e61fb875a9b37 0x1d641fac3f50c1d) (w 0x36e43a94dbb8f06 0x255217bc2f707f6 0x24cc4b3897319f6 0x211422543fb8ba2))))) (q (q (q (q (w 0x1664422c013001e 0x28446dec9871b73 0x25144138d9c9b7f 0xc8c329864f0cb2) (w 0x164c2ed85d107f6 0x35bc6d68b29108a 0x36246df83e107ba 0x36246de4d9d9422)) (q (w 0xfcc3ac4dbd9422 0x1d621f9c7811b36 0x23f21f8c3fd07e2 0xff607088fb144e) (w 0xff61fe86511449 0xff4512c77d0ea5 0x13ec1f983f1140a 0x211423f8dbb0b26))) (q (q (w 0xf746b78dad1652 0x10c417b8d9d1b7a 0x28446c483d70312 0xfc63268d8085ef) (w 0xfce389873510c5 0x197c6b28d8705f5 0xfce1f98da30e46 0x368a1fec64b1afd)) (q (w 0x9840d483fd0f1a 0x10c41f9843f00b6 0xc0c48a43f387ae 0x1d6c1f943fd91da) (w 0x48c1a7811b00ca 0xa0c13d82750b32 0xfce17b8a110312 0x218232fc1cf1329)))) (q (q (q (w 0x1e3665a80710d16 0xfec6b2c00f173d 0xfee5088d891972 0x1f46b7c46b1b69) (w 0x13ec0e087350e26 0x113400980590b26 0x194c32a86490056 0x28446c483d70862)) (q (w 0x62417b83f307f6 0x36763918da89b37 0xfcc21883fb1b36 0x16641a7875a87e7) (w 0xbde17b8a1107e6 0x13442158d95088d 0x35340b08b290b26 0x135415643f385ee))) (q (q (w 0x1dac1f943fb88fa 0x366e07088fe87e7 0x1d041fb82e507e2 0x10c41fd871307f2) (w 0x1b454a859287e3 0x2a7c5948d4c87f3 0x1794389878f1b5b 0x17e438943fb87f6)) (q (w 0x2ca42a14dbb8bee 0x36ee6dd8dbd9a9a 0x9d41fc806d07f6 0x33941f983dd0506) (w 0x1b46c843fb85ee 0x35a43978d749b23 0x15946de4d758862 0xf641fd8d749b7f))))))) (q (q (q (q (q (q (w 0x192443143fb87e6 0x37043938d809b83 0x33946de4dc18862 0x36f429f83f09b7b) (w 0xf84036828304ea 0xfcc17b8ce51b82 0x9d46dd43f187f6 0xf8414183f907e2)) (q (w 0xbdc67283f31b82 0xfee218886287e3 0xf8403685e51b5a 0xfea6d6cce51aea) (w 0xf841fc8dad1b7e 0x33941f983f11aea 0x36441ec43f185ee 0x164c3b385f907ba))) (q (q (w 0xfdc2a1847f1412 0x1d6c6a687531652 0xf6617b8ce507e2 0xf7654a842b00cd) (w 0x1e321f8c72707f5 0x1c4c32d43f38026 0x1c8c6c343f78f1e 0x110c02d826110c6)) (q (w 0x36941ef827500ca 0xd4c672843107e2 0xf741a7875b0236 0xf640c48d4d0246) (w 0x176c1f943f185ee 0x1cd459a8d7c87e7 0x13b4221805b0e46 0x10c42f2884d09f6)))) (q (q (q (w 0x1c4391886687f3 0xfe42e88013196a 0xf141e483f307f6 0x1d6c1ee859307e2) (w 0x3534091834f0236 0x10c417b8ce507b2 0xac453142f78312 0x234c15883468793)) (q (w 0x348417443d991fe 0x238462088ae87e3 0x25d40d588ba87e7 0x2cec45e41ab91fe) (w 0xfe64b488ef12c2 0x1e3600784f318d5 0xf764ce83dd0b25 0x36e2431c2830cf1))) (q (q (w 0x28342c94a639422 0x28446c4886314c6 0x25cc6d7895e90c7 0xac416b4a6392ea) (w 0xfd2620c8ff11a6 0x367c17b43f58f12 0x28245948d949aeb 0x19e26bec5930b2a)) (q (w 0x1dac6be49f793ee 0x62417b886319ca 0x49402a8cee8ed7 0x2e7a6c3ca090b32) (w 0x361c22080670e4e 0x218c672876b07c2 0x1dae6ba818905ee 0x13ec5948d9513ed))))) (q (q (q (q (w 0x35f43b5800f17f2 0x62417b886319ca 0x2be4007476b9aea 0x27de00787fc90c7) (w 0x2be6141897900c9 0x361e329864f0dd1 0x4c01580670ffa 0x2be433c876d09f6)) (q (w 0x28446c48c6b0b26 0x2be63b582f70312 0x347c11487690cf5 0x2e7a3b4c2f70ed6) (w 0x19ec03280671b0e 0x164c1148a090ed2 0x62463b899d1a3e 0x1da6672876b05ee))) (q (q (w 0x6a648cc9112e1 0x32d43fe865318da 0x1ca465487530c22 0x177c4bc86791412) (w 0x62421887670eda 0x1da46ba878d05ee 0x19fa3b3cce50ed6 0x1db6504859906a6)) (q (w 0x193c00d8a471951 0x1fd44058d610ca6 0x6243b6844100ce 0x1da46ba878d05ee) (w 0x1d9c57c8ce50ed6 0xd3c0bb805a8313 0x6243ad83910726 0x1b41f041778ed6)))) (q (q (q (w 0xbde3c38b348313 0x34ca3b3cd2105c9 0x2ccc47647698506 0x1dae47f88bb12be) (w 0x1db61b683671189 0x19257cc01113ed 0xc741734c6d834e 0x62603581889a67)) (q (w 0x234a6b0c0e11205 0x2dd26bac8ff1502 0xd4c2cd4d8982ca 0x19fc25686e89b23) (w 0x36966cf82290cf6 0x15426d6c1230ff9 0x195c22340d781ae 0x36e632984469b5f))) (q (q (w 0x25926ddc5d109f9 0x256a4b2c95d0d8e 0x25964b286bf0d7a 0x1b7c14e87630e25) (w 0x30342c98125001e 0x15c26a8599130e 0x1ca450484470cc2 0x261e43389668dbf)) (q (w 0x2a52606c7070509 0x36f62c98d7d00d6 0x261e4b98431130d 0x3c0924dbf8e52) (w 0x32e66de8cb89b83 0x36fa6e1c29f0e25 0xebc48b4a4f949e 0x28242c94dbf9202)))))) (q (q (q (q (q (w 0x11fc23e86049b8b 0x20ac0ac80fc9b8f 0xee447741598202 0x7ec17f482b9202) (w 0x1cbc330831d1a66 0x34ce55688ec9203 0x24c480897511fe 0x21b4660835f1552)) (q (w 0x15c3ad8a0b0206 0x5dc50484470b32 0x37261fd8cb9149e 0x150c6e5c1631651) (w 0x39444f4dcd9a9a 0x3e447f8955122a 0x282c3ad8bf706be 0x1b40f482ff0602))) (q (q (w 0x33044ba87310bca 0x21b4049801502c6 0x28442cc844b00ae 0x1be460641e99b9a) (w 0x58c2ed8dc10ea6 0x5dc0f481eb0e66 0x192c52786570902 0x15c4368015046e)) (q (w 0x112c02c8a110b32 0x32e46e4847f1b9a 0x7a61fd8a3b07f6 0x18a17fcaa11989) (w 0x1b9c0498a4f96b6 0x334a550c5951afa 0x2a843b1871304e2 0x19ec2538a110a86)))) (q (q (q (w 0x11fc0f486d50cf2 0x2fde36f865708fa 0xa7c33d80110465 0x1dbc59a87130bc2) (w 0x1b7c23e8bf70eee 0x7a436a81771312 0x1b7e00a8cee8dab 0x164c3b7c59910da)) (q (w 0x112c508805700b2 0x198436986788eef 0x372c2cc49899412 0x2d6c3fe4bf78b26) (w 0x303605c80b100b6 0x16c11980af00c9 0x33141118d64998b 0x2e7a669c67b045a))) (q (q (w 0x111466986d918c2 0x1ddc2a18bf7095a 0x334e0f4898908fe 0x2a842ea8c0d1b35) (w 0x71c4cb895e981b 0x366c6e4c1bd034e 0x371c373809300c6 0x16a6e3c4450b2a)) (q (w 0x2c442680b91b92 0x1be46e385d51b36 0x334c60686b90cee 0x11142a18bf70e62) (w 0x2624325847f0eee 0x1cca606c6d503d2 0x165409f8cc10aa2 0x366c2ee87329b37))))) (q (q (q (q (w 0x334c5e08a110a86 0x192c23b847f181a 0x11de36a81e91312 0x45408f8a4f00b5) (w 0x13443b78dc48dab 0x36bc32b805700b2 0x25a0f4c1e908ee 0x8b433d447782ce)) (q (w 0x293e1b6834a8edf 0x303647983b311b1 0x334e2ea85d10021 0x36f26cdc4f51529) (w 0xff44694daf9b9a 0x371e52389129b7b 0xb8a6e4ca4711d5 0x8b46774dcf837e))) (q (q (w 0x284402c867f1782 0x2a82677c6e10896 0x33bc22285430c7e 0x7a4331865d08fe) (w 0x2d6c02d4dd187f6 0x2c405c863f109a 0x374439481ab0a86 0x11fc677872d088a)) (q (w 0xfec0f486630cba 0x1b8c0b18dc09ba3 0x371433c859900ae 0x19443708a09088e) (w 0x3756111867a9ba7 0x2a846ebc0690dd1 0x164c25685431afa 0x376e0dc81a69bb3)))) (q (q (q (w 0x25cc4af8ad712d9 0x374c0f48ddd8862 0x34c26e8c3fb1ba2 0x32d465480111846) (w 0x55c6be4c23801e 0x11fc23e8a110c0e 0x174c6e285930b2a 0x164c6be8a10996b)) (q (w 0x88c66285429bbf 0x2be4371876f0cf6 0x198c23f84450dc7 0x17440f48cef1ba6) (w 0x2be61fd8dd11bbe 0x331633c827d0cfd 0x374465a8af914c5 0x11f45ed4af983d2))) (q (q (w 0x17546e2859508fe 0x23aa57ccdd115f2 0x23d265ac8e9144e 0x25d465a872d155a) (w 0x35341af81030e5e 0x7a421887290eb6 0x1d8c3a94dd195f2 0x18e455688f89ba7)) (q (w 0x25d40e38965196a 0x1e4c1af8407050a 0x1cc46e087530eb6 0x1b940818a990bb6) (w 0x71c31c895e996b 0x1ccc4ba8c2f12ca 0x32d454c87530f26 0x330400a82371ba6)))))))) (q (q (q (q (q (q (q (w 0x15c02c8599024a 0x11fc6e6844b1422 0x10c46e8865b0cba 0x2be465c81e902ee) (w 0x3e419e8826846f 0x1cbc3c185ff0746 0x330400a87530eb6 0x11fc2408651024a)) (q (w 0x112c015805700b2 0x37342fc8752985f 0xe8c18e8d3a996b 0x1d4c3ad87830e66) (w 0x15c02c865d1982 0x32d42258845185e 0x173c54a859917ee 0x32e411b85d30ba2))) (q (q (w 0x8de57c81e902ee 0x35f439687290bc9 0x211611b86e119de 0x1e4a048c091006d) (w 0x1d4c6be8d8d0ec6 0x211432d8777088a 0x1d8e11b8af903d2 0x1642cc86df0249)) (q (w 0x8dc2258a1100ae 0x129c2e886e2824b 0x1d4c2fc854317ee 0x49411b87631afa) (w 0xc0462046df95f2 0x197467c8c5d0406 0x95c12d82510dbe 0x282402d8beb0902)))) (q (q (q (w 0x2645fb8147094e 0xd7c2fc85d10a86 0x4943ad87531afa 0x2be40f482370ec6) (w 0x17843b08aa0824b 0x1d4c0358a95094e 0x2844504847f0a86 0x8de57c81251782)) (q (w 0x1e4c2ea8bdb0b29 0x11fc23e8753046e 0x129c504875b1392 0x4940358bc1152a) (w 0x23b2092caf903d2 0x1f6c0db41e9856e 0x24ec2d88926846f 0x1b7e0a38c348bc3))) (q (q (w 0x238448483ad07e5 0x50457543ad91ea 0x1b8e1bb88f287e7 0x1d8647a85e11501) (w 0xd2c1a3826d0439 0x1bcc12286ee84db 0x10c19d8202848b 0x317463686e88697)) (q (w 0x17442c947638cf6 0x21542c94777895a 0x16546d985508fb7 0x95c1d348458b9e) (w 0x2bae18e82e29543 0x982116c22d0ec5 0x307a3b1c223052e 0x2d42a14af9895a))))) (q (q (q (q (w 0x1be437d860a97b7 0x17542ca86d502ae 0x59c0af8596983f 0x2dee5bd8902985f) (w 0x233e47d81af119d 0x30d647e81af11a1 0x105a620c56718cd 0x173c2c94c6d8e12)) (q (w 0x1db437188c2996b 0xb8c19780bc8dc7 0x17844a24cb985d2 0x243c58688cc8bc3) (w 0x1a445a74cef916a 0x330e66188c2969f 0xba267cc7210249 0x20644784d3b97ee))) (q (q (w 0x240c4b188bf1232 0x331457c8a7c9afb 0x231440c88c094fb 0x36ce0d788cd1146) (w 0x23cc47d86bf1a79 0x229c47c890311fa 0x23ee0358b2891e7 0x23f65fb8d4d152a)) (q (w 0x23ce6be8db311e5 0x73c18683b905d9 0x228c44888c11207 0xbb269ec1af119a) (w 0x23bc41581cf060a 0xbfc4b088bd11aa 0x35f665a89469057 0x7040d1867f1afd)))) (q (q (q (w 0x1641d28d3b0352 0x258c56b89709a77 0x1d2c1fc4ad792ee 0x35fe1af8a7d1b4e) (w 0x2b5c6bf8bf705c9 0x284469d87270652 0x194c2258cf90862 0x494015864f0cb2)) (q (w 0x2ac447983f88897 0x284467c8a7d0e4e 0xac32786590ca6 0x330a1fcc44b024a) (w 0x23ce17f882b1a7a 0x183c0c387271afa 0xf5c67c83f90f12 0x1964329847f1422))) (q (q (w 0x112c092802b0c9e 0x1964327844b1b32 0x33e4092802b0ca6 0x112e39a898e87f3) (w 0x150c05c8c6708fa 0x2ac609283f90aca 0x1e24208825505c5 0x16c55883291a42)) (q (w 0x15942a181770172 0x2ac61fc8445024a 0x330a56bcc9112ed 0x2b5c393882b1b66) (w 0x33e409286591562 0x22fc5a788d69057 0x61c479897712e2 0x20ac3c487270c1e)))))) (q (q (q (q (q (w 0x10c423e86591562 0x4941fc856519f2 0x20ae5048bf688fb 0xfe42b2854308fa) (w 0x194c415447d824a 0xfe42b2854308fa 0x193c415447d824a 0xfe42b2854308fa)) (q (w 0x21545ad447d824a 0x33e46ec8725109a 0x2e402d80b108fa 0x1114092847f0a86) (w 0xfe42a188fd07f2 0x1afc644482b88fe 0x25bc45e88ef11e7 0x20ac6cc4ab192c2))) (q (q (w 0x49432c8cf908fa 0x19c0318c2288fb 0x2fdc2a1406780ca 0x250256bc73b1057) (w 0x21ac5a7c9451ae2 0x2b5e5048ad690d7 0x11f609283f908fa 0x23d2429c06d10a5)) (q (w 0x194c56b4cc381c2 0xfe609283f908fa 0x230a06ccc2f01b1 0x233c61a88a716a6) (w 0x1c8c1fc447d81c2 0x1cd43a943f9824a 0x49609283f91187 0x164a1fccc8f0021)))) (q (q (q (w 0x17542cb48cf8ba6 0x316c3fe4ad78242 0x24fc59d88e0985f 0x360261ac93d115e) (w 0x325c6358c2f985e 0x323e21881251422 0x79600881e507f1 0xfe456282730e25)) (q (w 0x18fc33c4cf98022 0x323e5e38c8e9a77 0x205a69ecc5b1b51 0x193c69e80670e56) (w 0x10c40158c8f0ca6 0x4945088c6b192e 0x17442fc8cf88057 0xba407982e28bf3))) (q (q (w 0x193e2a4859281e7 0x16c1aa82250ff9 0x34f62228c8f871a 0xa741aa82df0405) (w 0x6ec008822b03b6 0x6ec0ef83f885bf 0x34f432d4d718ffa 0x34f46b682de9a7b)) (q (w 0x111402186611782 0x2c464784d10b26 0x5dc63385430172 0x2c43fe81250056) (w 0x245216fc02b0a86 0x2f1c16f4c8f8766 0x2404467873285bf 0x31045048c6b01b2))))) (q (q (q (q (w 0xb7c23f853f0aa6 0x233e0bb802b024a 0x17e269ecd710cc5 0xe0c19e45f99b56) (w 0x17e40e0882705d2 0x233c69e864d1312 0x154c06c85d11202 0x31ac64b81771882)) (q (w 0x135402c8a091782 0x49429f8dc5088e 0x36601582df08fe 0x198a2fcc383064d) (w 0x6ec650482783fa 0x179403685f9104e 0x193c39485790c7e 0x30bc3fe8bc1192e))) (q (q (w 0x31ac02c84d501b2 0x14fc50484471b8a 0xac21882df08fe 0x19a06cc125192e) (w 0x194c1c6805b1a0a 0xe0c22542df888a 0x112e008822b06aa 0x1e140e0846b131d)) (q (w 0x174422580670caa 0x37145e0805909aa 0x325c16f8a09088e 0x5dc3908c41024a) (w 0x15942a180b10172 0x364391802b01b2 0x2e439082de8897 0x2aec03e42df8162)))) (q (q (q (w 0x195439a873d1b62 0x2f042f2806d09f6 0x2e4566844700b2 0x28243908c5b1b52) (w 0x5dc2a182df1b8a 0xac64b844b18ce 0x213406c8431024a 0xb7c6e287210e4a)) (q (w 0x49406c8c9702ee 0xac2a180b10896 0x36439d80d90e46 0x366118835c8057) (w 0xa1216fc1ff0509 0x2ea45ea41fb83f6 0x8940d3444b8366 0xfe40f38010834f))) (q (q (w 0x368a29fcd6d03cf 0x1af437845798862 0x164014853e8c9f 0x193463587fd088e) (w 0x37145048bc10056 0x14fe09285790c96 0x1ff22bccc6b0ff9 0x51c1ab473d933a)) (q (w 0x1644114805b0a86 0x15e433d84d11422 0x198c23f873d0c7e 0x18fe29f812502ee) (w 0x18fc3288a091a75 0xe443ad463f8a7e 0x192c32689888cc7 0x44090835c8e7b))))))) (q (q (q (q (q (q (w 0x30a439e863f0462 0x4940bb853f0dc2 0x134408d805a8a7f 0x15e231fc5930b2a) (w 0x1cf609283dd12b2 0x8941aa839114c5 0x35b400848278c7e 0xd7c1aa822b109b)) (q (w 0x233e2188d6910ae 0x1ccc0ed82df03c9 0x35cc2e885cf0022 0x233c372865d06a2) (w 0x209c4ac8bc10b32 0x49429f873d1536 0x2f04467875b02ee 0x1cf40bb882712b2))) (q (q (w 0x79629f8a9b024a 0x259c4b989ad1229 0xd541c8838511a6 0xac0bb863f044a) (w 0x25da16fc1250e7a 0x261a372c96b10ce 0x112c45d453f8a7e 0x10c41af838911a6)) (q (w 0x14fc092802b0eb6 0x21340ed82848897 0x2fa41a886f90e0e 0x2f0429f844b0eb6) (w 0x5dc16f89590b32 0x7960f2873d024a 0x1ff43588ac50021 0x5dc1aa899d04b6)))) (q (q (q (w 0x16540908593095a 0x7940928d1f0452 0x16641a8867e85bf 0x1ff423b878c8897) (w 0x8a4117805b028e 0x112c2c880d906ba 0x14fe2c8835688ef 0xb7c09281770af2)) (q (w 0x7940928177157e 0x112c26884768af3 0x4940bb82df0af2 0x33dc03741e583ca) (w 0x192402484310056 0x28246358655006a 0x2afc0f281250ca6 0x19a037c177024a))) (q (q (w 0x79429f8c6b0e46 0x1bc0bb8125157e 0x2822037c1e50e42 0x2b9c68f42df9b0e) (w 0x4940bb875b00de 0x150c0a38bde80df 0x28445048d1108fe 0x49401584d10b22)) (q (w 0x1bc092844b02ee 0x19ea225c1e51186 0xb7e256806505be 0x49416f81e70459) (w 0x1c842688db9095a 0x347c090835104b6 0x112c4ce85930b2a 0x1be0f2812500de))))) (q (q (q (q (w 0xd43938b3b101d 0x31ac03887f50092 0x24fa01ac6490caa 0x19246da40498d8e) (w 0x21820f3c4310caa 0x1c4405801b0d0e 0x6e4ac8c6b0862 0x442ed872310d5)) (q (w 0x79c00d83550456 0x1c844ac8bc10862 0xf74682863e83cf 0xac0bb875b03ce) (w 0x79e03781e5024a 0x1c844ac80350035 0xd63c38cf88037 0xa401a806d19e1))) (q (q (w 0x36e402c84d50752 0x46c5e086550c92 0x6c4ac859906a2 0x49401581e503ce) (w 0x215c6db401b80de 0x1c8c218801b1532 0x7940f3806f06be 0x33c200dc1e51186)) (q (w 0x96c0368dc50cb2 0x18fc54a83510e46 0x6c2c9859507ba 0x794092806f03ce) (w 0x2be466280128037 0x13ec389402b9782 0x9341aa403589da 0x1f401a406f806a)))) (q (q (q (w 0x7ec13041258026 0x1cb42f241e58442 0x7ee6b6801283cf 0xfea116cc8f11d9) (w 0xb7e00d842b0056 0x46c16f866300b5 0xd4600d842b0b32 0x75a1eec75b05bd)) (q (w 0x1ebc3f1879d0bea 0x26ec5288c45035a 0x234c48a8955136a 0x25d44af89211266) (w 0x211c434888912ce 0x35b400982631a0e 0x19840f883dd0712 0xd4425c843f0886))) (q (q (w 0x2f042e0841b1532 0x10ac16f8c970056 0x110c68643518036 0x1b40f343dd8eb6) (w 0x2f041a88d0703f6 0x79e00d842b05be 0x35cc0fdc5cf1285 0x7920f3c2df03ce)) (q (w 0xe4414a87590eca 0x196c32e843f00b6 0x177c00987291a12 0xb7c5e0817703ce) (w 0x6c21585990236 0x2f0461d875a83cb 0x5c0f282df0b32 0x181a0f2c01b0856)))))) (q (q (q (q (q (w 0x7942c941e79a26 0xd520f2c01b0856 0x30d437242959a22 0x173c32a84310e4e) (w 0x10ac3908cc50c92 0x17542e8801303ca 0x7943c287530036 0xe3439a806e85bf)) (q (w 0x192432a85e51b6a 0xb7c0bb84310e4a 0x7945e087210056 0x166408d844300b6) (w 0x35ba037c01b0856 0x113402c81c10862 0xac03786550032 0x1924329801b0856))) (q (q (w 0x1cd4092417783ca 0x1c9432a85e500da 0x2f0439082df02ee 0x113402c801b0856) (w 0x28ac0f2865300de 0xfcc436406f83ca 0x113402b8bcc824b 0xac0378dae82ef)) (q (w 0x79439d801b0856 0x794329801702ee 0x1be00d842b00de 0x5de1aa82710821) (w 0x18a216fc4311b39 0x1bc16f43519532 0x6c215802b03ca 0xe0c194817680df)))) (q (q (q (w 0xfce2b281e685bf 0x164a1fdc56d18cd 0x10ac0f288c300de 0x11f46b0401b8036) (w 0x25ac32f88f080df 0xdc2a841e5917e 0x30d44a3444b8076 0x11f62898dba88ef)) (q (w 0x11fe45681cf11bd 0x363a29fc38d1971 0x24f449f88e1039e 0x25fc5bd4579915e) (w 0x24541bb88d28b23 0x4c090859a8bbf 0x257c52589668c7f 0x1b961be874c8d0f))) (q (q (w 0x3002383c55f19c5 0x120c30447298db2 0x128c02d44838c16 0x1cf62ca85930236) (w 0x35923acc45b085d 0x25d23b2cd9f02d2 0x15242a0422d845a 0x166433a835a8f1b)) (q (w 0xdb415883448feb 0x203e08c85949017 0x1652413c0b90a8d 0x2c42a3484d8baa) (w 0x21ae22d803a90c3 0xd52436cccb0b25 0x173c30248c38786 0x233e3c5851b0ab6))))) (q (q (q (q (w 0x240628d855b0c09 0x25fe0ab813d00f5 0xb76051837505b9 0x139e273842308ad) (w 0x4e42728b390931 0x28b44d784c7048e 0x261e50d8c7310ce 0x18a24c4c77f1a31)) (q (w 0x32624d6c43b0d36 0x29c400d49af849e 0x16d46384a718862 0x1f4e1bf87d29577) (w 0x3202566c4a709b5 0xc431d4ae78efe 0x1a8c56640318066 0x2be6114805a8067))) (q (q (w 0x2ce602d81850905 0x1e2c59c86a51669 0x132c3144b358a36 0x73436889969753) (w 0x1a8c00d8032839b 0xd5408d8af8979b 0x30061c68af986ae 0xa7c1e28cd10829)) (q (w 0x9c433e4c2f8db2 0x2d620fec1fd0e26 0x2d9443f4b598b76 0x31c65f5875a9877) (w 0x323e57c8bd11ac5 0x3266253851709b5 0x3c5d64ca18d42 0x1cc03a83ee975b)))) (q (q (q (w 0x145c22284da80eb 0x2be66888af89997 0x3652671c82700b5 0x1d62678c8270172) (w 0x4845cf4cf9895e 0x12b4118872906b6 0x267463b85930ffa 0x20645b64b9f871a)) (q (w 0x34264e988fe9a0b 0x2e7c682cd0511fd 0x316c6d64d0d8b82 0x6c64c8d0c9a27) (w 0x2e7c2e887649933 0x1d9628d8bcd1802 0x25ec23681710be1 0xf541e98d64973f))) (q (q (w 0x13743678c8911da 0x14c3d68815173e 0x21a442381cd18f6 0x7f25cfc5b11112) (w 0x48453f41fd8f1e 0x7f436b86d91aca 0x300402c84a70a2e 0x25542d889ad173e)) (q (w 0x184423786ed0eca 0x22ec4b989150362 0x22ec48a8c991a0a 0x29b447641fd9266) (w 0x1b646b2817f1482 0x2cd415286b90dae 0x2f34690878b1672 0x1b646e147658a36)))))))))) (q (q (q (q (q (w 0x1d942ea85d11aca 0x35923b2c51b0f16 0x308453fc3c5078e 0x8bc6108012966b) (w 0xd542538d130242 0xe0c59a8c01130a 0x25ec5b287ac9673 0x211c2e385c9039a)) (q (w 0x23fc4d6888910d2 0x1d944aa81b11672 0x24cc330861103fa 0x2e7e4af88bb12e6) (w 0x11b64aa846d0bd9 0x11b25afca6d16bd 0x211c5b28053102a 0x18444d685b11112))) (q (q (w 0x2d7a236c9550362 0x11bc376846d0d9e 0x23fc5cf89430c22 0x24cc0fe87651672) (w 0x257c30888bb0cc2 0x1efc4a141fd92e6 0x7f600d866103fa 0x2dac48a8a7911d9)) (q (w 0x234c0d989730bbe 0x2afc2538d1088db 0x11b445d476598b6 0x11b4467894288db) (w 0x3a467c1fd0cc2 0x27441ae85dd045e 0x1ff455fc123133a 0x2cd43b2894319f2)))) (q (q (q (w 0x11b446780e111fe 0x7f60fe801b0cc2 0x12b436b8d910cf9 0x11b61ea83d31aca) (w 0x1d963588d370ff9 0x1b5c36c8c0b1ac9 0x233e236899d0eca 0x1b1c59acc8916d9)) (q (w 0x22ec59cc95f12ce 0x211c4c3868696bf 0x257c4b386c71112 0x7f60fe8b5e96d7) (w 0x23b411681cf188d 0x2db645d891512be 0x234c5b6846d191d 0x198400d8ca118e2))) (q (q (w 0x30846b2446d83fa 0x2db4647816907a6 0x328463888d308da 0x11b633081fd0036) (w 0x23fc5868c7111a5 0x328445d891508da 0x282c33081fd0036 0x2cd445d41fd83fa)) (q (w 0x257c0fe89670d8e 0x11b61c687f483fb 0x25520fdc1fb1a3d 0x1a0c49981fb1472) (w 0x29d446941fb92e6 0x2ba40fd8cf10feb 0x22ec4af86610d4a 0x22ec59c81fd0d06))))) (q (q (w 0xc041d5876a83f7 0xe5c5208419082a 0x22ec4af81850fea 0xe5e47f8c79122a) (w 0x38451c8cf11265 0x1984574839712aa 0x7f438086fd0d06 0x2d7c0fd88ff12e6)) (w 0x7f43508b5e83f7 0x6fc13041fb83f6 0x7f61c582a30452 0x19c5190065))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089733908562725355524),(4,9445872513348911407301),(5,136902218104978),(6,76473450290568017609162921),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,129758010237125),(18,13423149193),(19,810733705035423890),(20,98967590600869),(21,1062978719374196931),(22,145140366901257),(23,1252017190694215698),(24,6913015815),(25,8892389113150192591044),(26,9445818463006825767088),(27,106663500767378),(28,113261375971486),(29,109414427410578),(30,1008898684031033397),(31,145138219417609),(32,215509111209993),(33,13423018121),(35,11275534473),(36,1053959969072603239),(37,1035941177416278210),(41,15089778950057228369924),(45,13691617436),(48,14794640053176776130566),(49,106663500832914),(50,106664373272722),(51,76776087785532469634416786),(55,76775645036649803769348264),(56,1053948976305422442),(58,35738289111057),(59,7584202769),(60,1004420376862843026),(61,864779649745649816),(62,864788446912544936),(63,1067476271016558792),(72,106663500767381),(74,4381461043700678010813453266247816),(79,4611938249146934468633),(82,10182836931263069331474),(83,10182981046451145187346),(93,1080978823360118984),(94,954848893111279762),(95,954862087519248530),(99,9335065933273479258269),(107,67103352950434545473380504),(108,1058450378587398298),(109,963870386017198226),(110,963870386419851410),(112,1144037462735388731),(114,38386973733881741037731865),(121,977384485380456601),(146,633892704849857214972859474066),(149,105556941905961),(157,27808651428806301539606548),(168,1270064574820999191),(172,35893496849265984064577872120484364424),(183,436900847075713049),(187,77378373754336014912389295),(196,1144028117624897718),(197,1008894837821505688),(198,1008911880453079196),(206,1342132618984276011),(211,842268249215500451),(213,9372063014105919160488),(215,1080956278068961333),(216,68726389317673),(219,10773132750418941878306),(224,94569275629730),(225,98967590576290),(226,594281343638898662748470952072),(229,60480052076579),(230,69825900961833),(235,10846928735012546469922),(236,10847144907794660253730),(242,76775423441502948278804583),(243,8892380105951139266720),(244,136351656140851),(245,1035927981128999074),(246,1035927981531660455),(247,1035927981531652258),(253,628948502250169395357303505023),(254,72846488553432927601795241),(278,1144050657680343103),(283,1541591888941272553707278082113540),(287,2039934),(289,11216124833512066236456),(290,62129789599789),(297,1067456478330593434),(308,252231819058356271),(310,737844302162181460226912567322),(311,292766964886396967),(324,68727060521013),(325,18776927656597554358921924727409786884),(328,11215908654132681343016),(329,11216124826914795126824),(330,918840439607877802),(340,1080987069898670284),(341,1342104578082299938),(342,1008921229322191048),(352,119988027662287466500734994),(364,30789882634260),(366,3136239257296285499421),(367,77380439803184168775884975),(379,75264524673640661775818925),(381,1121499673456353444),(383,102266796671027),(403,959372836119945369),(421,41210124826677110246101892497390469272),(424,128658296373316),(428,71637525696216612669448346),(436,436900846606327881),(439,20770729060696013753853394523672068100),(448,1541621604640814286542195166150660),(454,112162871140533),(466,1135019818925662394),(470,69521130699098120485404728),(477,118479416146543790858043398),(478,572013782826934307),(480,4685725226541284319257),(484,292768064599400474),(491,128107333427397),(492,9150422829050836254746),(493,140754468716763),(494,76473265913203121821540508),(504,918840439003709588),(505,75264524651116617264701600),(506,75263934278735717098578109),(507,2832537686050141112142395418012787935484051632),(508,7600900822769125843102),(509,136903493329049),(510,1116998272918429749),(526,1468216364308684869),(527,1459212463790161989),(530,3136320322089578283044),(532,116561924382917),(542,869295345141883030),(547,112163609419970),(548,1035945575865450695),(549,8191327264457073377426),(550,116561924391109),(555,1468216364308684866),(562,963883583378350274),(563,1035945575462789314),(564,1035945575865442498),(565,1121502422638174372),(566,71637525768281903221612698),(569,508960089911664710),(571,9371999958215456899240),(573,72846562344929316084162736),(574,72846562295390820097409222),(575,7822239234750920949799),(577,9445782428162425692320),(588,12175256455500821782597),(596,986402131136774339),(597,7637866384454172639403),(605,118780540864369113610452996),(607,817073675336435017756311044138),(609,53332622811168),(625,831929559901820997195992203296),(627,1468225710895726663),(644,12396644407632502292552),(645,9187383865151929393302),(654,1153058407294771353),(655,2089281327771555914135819929124868),(656,2398355985748178935833),(662,14757800629119163580434),(665,2064508),(671,616558220159672806966648078482),(700,8634112172070324732014),(712,9371810782839703068731),(734,172884213834883292638738531170358724182020),(751,1116998272784769085),(752,1135030265762709597),(762,53881774465043),(764,959372836052836505),(779,7248076835),(783,58829576888370),(785,563000536661114930),(799,67103463590368790980288686),(800,69519950026403812748853411),(807,572019282331656240),(815,508965588677615657),(817,139104060137645),(821,118211795427476),(835,1117021365884411974),(855,138554573168874),(856,1071985916682657955),(874,589330793994154389098380648603),(879,9445602264932790018197),(880,1062978720179642575),(881,864793395117137981),(882,68725651185709),(883,112161730027669),(890,563012082338439216),(897,8892398120349648748704),(899,72846082666531905810735257),(916,1085497268340482223),(926,999919526887252140),(938,1153060608599883932),(940,968384984049549507),(944,8265105231902852227125),(945,71335294196275858717909156),(946,614090199279737355898476519570),(947,918840439205175444),(948,9445818463005819003055),(950,864790092890742843),(951,8781713157804248031390),(952,140204713058485),(955,129207717552335),(966,122609976647876),(970,14351864145614343290884),(971,414377900465627161),(972,14499438098204019703812),(973,1541621601013594069809542570573828),(974,14647012050793696116740),(975,14794586003383372529668),(976,14942159955973048942596),(977,14794631044877875544068),(978,15089787958356128956422),(980,1967581918086851471303006681636868),(981,14315015698961427202052),(982,14499483139698522718212),(983,14610163604140780027908),(984,14351972259497553444882),(985,14942204997467551956996),(986,3186987),(987,14351918195407746891782),(988,1582216129875072045039775274549252),(989,3219749),(990,72844901930781155104465056),(991,118211795820740),(992,3252501),(994,3350805),(996,3252503),(998,3186971),(1001,68725181423645),(1002,1541621599501957116888347532460036),(1004,3219755),(1005,628946084324729675706699268298),(1007,3350821),(1009,3252519),(1011,3219787),(1012,3318091),(1014,562982392571437081),(1021,68727060471853),(1022,136352462291090),(1025,3187015),(1028,3187019),(1029,562984042241630250),(1031,122060488810643),(1035,117660764618898),(1036,463906499706937385),(1038,130857655943341),(1040,1058466322244468931),(1041,292766965087772713),(1042,8670956121723435049160),(1043,117111143178397),(1045,986407079945781434),(1046,1342130966160039973),(1047,8744621485983115149468),(1048,1121528256999678005),(1051,3136239257296285614109),(1053,17613853160288775911932482322849480708),(1054,136905372803077),(1055,77380107905920324871979168),(1056,9298240007917838893258),(1057,436900845263757333),(1058,68010158000122906161946810),(1060,9187564034978299257016),(1061,139104395993276),(1062,123709756268698),(1063,563003285842649141),(1065,1144037465621446831),(1066,76775645059171102991573206),(1067,131957099831356),(1068,572013784102199369),(1070,7248633924),(1072,117111143178387),(1073,8670969634168966987923),(1074,50583642480708),(1075,126452226678852),(1077,968384434159239314),(1078,999919522189000811),(1079,4169450608248899780682),(1083,927841590474686518),(1087,21103076649220553042591711637287256068),(1089,4612122903329330618393),(1093,136354543116441),(1121,869298094726373546),(1127,614091105974102068521571147959),(1137,136903828127798),(1145,572019281995685929),(1149,113811936993429),(1150,1053962722549907605),(1152,9445818456959444771017),(1153,38387195067786278404956185),(1154,3136239259495308869657),(1173,1008926177526521949),(1176,594281949503887124852529684564),(1190,16711991398),(1193,508967237542584389),(1196,128657827389637),(1202,1080992568865448047),(1212,1071986469458452675),(1213,14462598659850004201478),(1214,1582191371073917402547305542893572),(1215,105563922063512),(1216,68726725025845),(1217,68727060570165),(1218,869299194237984922),(1219,569490201061903514474324819972),(1220,139104395993269),(1221,139104127639708),(1222,210470662604424519479910858758),(1223,77379554463061318086918296),(1224,133405975679152409471949807607724906692612),(1225,1062978719374139562),(1226,62129588461606),(1227,7382818854),(1228,1139541013624758459),(1229,3800308533151081578537),(1230,122060489056403),(1231,120409342337178),(1232,986391685037809818),(1233,81919790981202),(1234,140754468577483),(1235,130306826412186),(1236,130305752391836),(1237,60480320782378),(1238,68726054101069),(1239,11476992165),(1240,62129789820970),(1241,1071985917487964323),(1242,69826169856038),(1243,3579091739247529959449),(1244,7248601124),(1245,53881774612516),(1246,562982392772861988),(1247,17614096474918247351157474233877225490),(1248,1153060608667033781),(1249,54),(1250,6912770084),(1251,68725987041340),(1252,139101912703165),(1253,77380144655277889508679840),(1254,563003285440069652),(1255,118761551667395),(1256,1058466323385409690),(1257,68725651284027),(1258,1139515171880214682),(1259,77380144655278989221634208),(1260,9371950397727291392174),(1261,118761551667401),(1262,139104396091548),(1263,534852968530378137405884260450),(1264,113262516822174),(1265,69826572509222),(1266,7382818886),(1267,69826572509254),(1268,843781),(1269,140754468479157),(1270,5),(1271,4611965274043435073562),(1272,869297544769216676),(1273,68725986992133),(1274,77380144655278989020307616),(1275,9150512908747482087582),(1276,70124486727690471777525896),(1277,9445818463007429755055),(1278,72241877839983394625495176),(1279,292766415063523360),(1280,9445818456959042117839),(1281,50583239729188),(1282,1139516820946329748),(1283,68010047216050380687458440),(1284,13624737989),(1285,16980517057),(1286,1058468521871622306),(1287,136355617038435),(1288,14228742341),(1289,17780331217934466373546237974989029380),(1290,59380540809289),(1291,3136216739298148761625),(1292,68725651284021),(1293,8389484636),(1294,441399497625870377),(1295,9372022455321329320094),(1296,279253966913970198),(1297,16118471665027722502496899308154044420),(1298,139104932954305),(1299,7584178244),(1300,4685765759488022167590),(1301,139104932995308),(1302,8389484604),(1303,7181344845),(1304,1724210337328127398455371941068804),(1305,16118775923460139257683014268722659332),(1306,463924642386993193),(1307,16980082797),(1308,68726725288021),(1309,139104396083425),(1310,68726658138172),(1311,68726054035529),(1313,1085498367852232860),(1314,508967238280945737),(1315,69827377897575),(1316,292766415130648598),(1317,69826169856070),(1318,9445872513348911407290),(1319,4611951759945816686618),(1320,7181082669),(1321,16980475965),(1322,62129588314185),(1323,131404995027042),(1324,50583239802953),(1325,508967238280683561),(1326,436900847075991577),(1327,3136275286093304504345),(1328,12684599388),(1329,1144052860462170342),(1330,60480052191267),(1331,270246767524986921),(1332,1139541013624791229),(1333,508960090515800137),(1334,495452590436704297),(1335,3136198723250170396697),(1336,128107803091042),(1337,71939756799786716026855506),(1338,59380540547113),(1339,65289853013548929068187684),(1340,292766964819337252),(1341,62129588461638),(1342,76775645045663053291151562),(1343,1117005970239119547),(1344,68725651234869),(1345,571989592027619350),(1346,572019282264465481),(1347,6912884786),(1348,129758144053359),(1349,68727060938832),(1350,11073847399),(1351,270248416993779748),(1352,62129789739085),(1353,1139543212782231701),(1354,128656686538949),(1355,136350716567589),(1356,15705358435),(1357,2089208),(1358,255),(1359,136903627808916),(1360,9298010295745849467036),(1361,7084401006900703273116),(1362,8892402629444485013660),(1363,7822248249101095469202),(1364,923343489412317364),(1365,131957302050973),(1366,571990141984759834),(1367,72846562326919315621159088),(1368,76171182108804999719936124),(1369,557140121141952939102823506070),(1370,123156108107928),(1371,16711843924),(1372,455613016590922014532788084834),(1373,8389402701),(1374,1736788),(1375,8670956121172135600275),(1376,8560118009301034106919),(1377,68726725288027),(1378,131403384914083),(1379,855787295844130979),(1380,8560262138230790037575),(1381,116560313409685),(1382,8707921669113823994052),(1383,671069333585567794),(1384,77379480572492335677833375),(1385,9445818464106941358256),(1386,633898146602654643770208157857),(1387,1013430326239125663),(1388,59379802611780),(1389,1117024664621342920),(1390,418867204697006109),(1391,68725651185693),(1392,68725986730013),(1393,1067481766225600674),(1394,1071986469458534605),(1395,139104396075233),(1396,132507057873052),(1397,846777347407683748),(1398,1067482319001313434),(1399,65289410679062857581273236),(1400,9445818460807802511536),(1401,77378373745326615895974041),(1402,140754468479163),(1403,65289632134584929007206536),(1404,8670956115125022998715),(1405,65289410679062857581273238),(1406,139104395731131),(1407,3578961118364319522841),(1408,8633891473697612832933),(1409,959372835851509917),(1410,8560293671679284551816),(1411,1117015867520950365),(1412,279255616248537126),(1413,1144037465285902431),(1414,35738087759913),(1415,15436791907),(1416,53332018872397),(1417,16711680064),(1418,16711860326),(1419,16711860323),(1420,58830784970802),(1421,12064467880474358890500),(1422,9187487407804271468585),(1423,140754468823233),(1424,53881573171253),(1425,6510329873),(1426,1703910586891928834940339568640004),(1427,15121510078609214046209153087049875460),(1428,102265185853589),(1429,2039862),(1430,2318613),(1431,9445854489604351598745),(1432,9445746397715736567961),(1433,3800308534800416170025),(1435,436899197338689561),(1437,572015983460802601),(1438,563003286044123209),(1439,118211795779737),(1440,53882177216562),(1441,118761551651016),(1442,65289853013548929068187689),(1443,14647124667723489001476),(1444,14351949740946371952644),(1445,1376296),(1446,16913473660),(1447,1135039062929490047),(1448,13020446866),(1449,62129588052009),(1450,382838407678042141),(1451,423388948615307290),(1452,68725181472797),(1453,1071986469458256035),(1454,8892344072205176938656),(1456,16712073328),(1457,59379332751396),(1458,68725986779165),(1459,8191340691134322532402),(1460,633901773380068448352520855602),(1461,9150639029325103341658),(1463,16644915299),(1464,1947341606001797778061369811271684),(1465,9372081025208846090278),(1466,113261375897751),(1467,17047691390),(1468,2080894),(1469,9371810782839703584831),(1470,3578961118364252413977),(1471,14499523693536048365572),(1472,65300292897131373037521799907802923012),(1473,1835104),(1474,118211795853513),(1475,8855473082259450224692),(1476,117570471193480834744107012),(1477,1474612),(1478,563003285439995957),(1479,50583239565331),(1480,118780098097457755651620868),(1481,270246767524782099),(1482,2039815),(1483,382838407476576285),(1484,123159329726664),(1485,1801489334609272867),(1486,14757800599428658323474),(1488,136903762026520),(1489,16710549521),(1490,572010484292198432),(1491,1117021365884412015),(1492,53882311516228),(1493,8389042221),(1494,927837192025522216),(1495,8389091373),(1496,562984042241605677),(1497,1070562369525483363074759698381384218103119876),(1498,3579091738697908314141),(1499,13221372011),(1500,508953492304863273),(1501,91882531750312419407544360),(1502,98966449619093),(1503,130857723322443),(1504,14698496159),(1505,9445746396066469306528),(1506,123709488275652),(1507,2031847),(1508,17),(1509,4685909879624168808473),(1510,8892389117548239126733),(1511,5503361059),(1512,1139539911093215405),(1513,71032472549158379721228440),(1514,306277763768557604),(1515,486421748863377444),(1516,1342104577746755623),(1517,118761551274137),(1518,104466155413658),(1519,76169411041232688092774554),(1520,9445818456959042003104),(1521,1035945575865442501),(1522,72846340934460285912662152),(1523,120410080764061),(1524,1153060606049755323),(1525,139101912670389),(1526,75264524574546076341141640),(1527,138554371817629),(1528,14497259541),(1529,1121513417821560985),(1530,123709488275604),(1531,120410080755861),(1532,14698537114),(1533,1724175665335251888982071854546948),(1534,1751954682080706564),(1535,1724210330074572507794143667339268),(1536,8670956115124821647541),(1537,62129789821002),(1538,139103321989308),(1539,869299194237984938),(1540,1139516821349032106),(1541,122060489056415),(1542,7084387493899240202298),(1543,552186547448575603512116961416),(1544,1058450378587496602),(1545,968391031027605652),(1546,292768064398008357),(1547,2398355983549021437997),(1548,508967237542551600),(1549,68725584338964),(1550,68725584339004),(1551,4888645093211584370189178985005215),(1552,1085497268340744399),(1553,628949711139081997844359790750),(1554,132043682873273779149883330227832245764100),(1555,8389140525),(1556,1062978720179380399),(1557,1121528812863496361),(1558,9187564039926101582008),(1559,5192893616666457123424463413010607),(1560,139103993340097),(1561,9187325324954648723604),(1562,8634112172070324732031),(1563,102266259726501),(1564,9334926305739763105938),(1565,172884213550857751922164101174232837308420),(1566,981897982089142466),(1567,130305551278274),(1568,123709353795737),(1569,851279295821291666),(1570,436900846606229533),(1571,292768064330965030),(1572,119989023840512291612180484),(1573,884741),(1574,1393928620086824383383787193400215114419847172),(1575,9445818456959444754633),(1576,140754468823221),(1577,140754468872379),(1578,120410952949907),(1579,59928887050277),(1580,136901614280841),(1581,1062978718233223331),(1582,131405465313438),(1583,1139515171880214698),(1584,1085498917607686291),(1585,77380144857966264442167465),(1586,574473699433001613256558190728),(1587,118761551470745),(1588,534854781291855223646099546248),(1589,120410080764051),(1590,633898146491870578942523408544),(1591,14462751801482010001480),(1592,139104060276917),(1593,8389484580),(1594,986391685037899923),(1595,129207516225731),(1596,68726725025851),(1597,68725181521949),(1598,837759151493054619),(1599,270246767659229204),(1600,140754468872427),(1601,126457461932231),(1602,70124486750212318741995656),(1603,4685981960860928057385),(1604,60480052191273),(1605,117269973957713831009583108),(1606,101167217483883),(1608,76775645018611214795653245),(1609,7859218298442515480729),(1610,1071986469458370723),(1611,139104060137653),(1613,9187564043775398912153),(1614,571992890495377446),(1615,68726724976693),(1617,3136216738748392947737),(1618,810737553594581141),(1619,959351393294139539),(1620,1035941175671111782),(1621,70125113957525223174881433),(1622,70125113957525223174865049),(1623,623967723556206429639910318133),(1624,70125667485961969869537416),(1625,4706088545755149233812123208401032),(1626,123709756727498),(1627,9298023808193998979221),(1628,75263454537274165730443410),(1629,131956429430987),(1630,35893517129199707563795977033854673032),(1631,7248601156),(1632,102265051635863),(1633,9371954913421211107496),(1634,129758144315567),(1635,9445854494552758141129),(1636,855786745148817573),(1637,8892393610151810646217),(1638,70126220762172394527023240),(1639,10404224894390134603803),(1640,5192893617573520432040601749684385),(1641,1013432526403125411),(1642,8855247873140889280564),(1643,571989591960371222),(1644,75263602169766953224446100),(1645,101716705083529),(1646,11208081511),(1647,77380144848943669944123561),(1648,188184417019269368620473516036),(1649,959378883970769068),(1650,14698406047),(1651,72845197051658138817970329),(1652,8080592741425252483229),(1653,122060488827037),(1654,139104932946113),(1655,8486367064002170503227),(1657,1013427027838517396),(1658,954871434978828435),(1659,56629412667433),(1660,8670956121172873871555),(1661,68726658179157),(1662,292766964684890131),(1663,103915929772194),(1664,9335137999664885350570),(1665,2210970833029067331860461986643972),(1667,139104395993275),(1668,1116994970558627905),(1669,145655974592827369775372087065332959723524),(1671,139101912670395),(1672,112163139592379),(1674,65289669010057028514939032),(1675,1067415241476546633),(1677,140754468872373),(1678,846777897163497635),(1679,1058467972921122988),(1680,112163139592373),(1681,9335137971623916118169),(1682,8191327264457946112150),(1683,123709353566356),(1684,117661570023582),(1685,864795043109781656),(1686,71335294313373298058428578),(1687,633898146676441610717519790248),(1688,1144027566728003710),(1689,9150404785515134410778),(1690,869298094726373530),(1692,58337459986447837458366600),(1695,968391031027835033),(1696,6936804533563641110676),(1697,118211795656857),(1698,8560212598639050645640),(1699,119861129420883),(1700,981902372685652036),(1701,8892402629445357707420),(1702,128657558904986),(1703,72846303896839356083912840),(1704,77378373727311667630825632),(1705,77378373727311667563667616),(1706,7121289988698977632404),(1707,1135019818724311220),(1708,117659959255191),(1709,72846562340426815028764842),(1710,8892402629446632571036),(1711,986391134141128853),(1714,136353267695774),(1715,139104060276923),(1717,64080005230591513344573586),(1721,76776124715054914449703099),(1722,1116994974249885788),(1723,76775645036653102035697776),(1724,9298194940031231033412),(1725,1121499673456353443),(1728,1135043461244567620),(1729,860290344910356643),(1730,8634112153377687183428),(1732,113262516879511),(1733,869298094457921700),(1734,139104060276929),(1737,562984042241630234),(1739,72846562344933714600403120),(1741,131407344656581),(1743,129758144225455),(1744,1080992568865243204),(1746,5152326321881675633140641840980141),(1747,138554573144173),(1758,1116998272919437369),(1759,9298023806541174374463),(1762,122060489162949),(1763,8855301916336417726528),(1764,8855256880340144021558),(1765,122608030015637),(1766,70730388681719761126072506),(1767,846777897163530409),(1770,1071986469458272429),(1771,9372026984762097385631),(1773,779216205366214819),(1774,1135043461647220933)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2466517,get4 s2466517 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2466517 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d6c6ed86b919b9 0xe5e674805a8717 0x1c061cb84a70cfd 0x18fa3b5c11b0b35) (w 0x1fd62578c210e52 0x182a520c4a718b5 0x5fc4e54b35828a 0x61c20c4b398f16)) (q (w 0x31846ea4b5f8662 0x16543bb811f001e 0xbac43180bc823f 0x348459c8b5f0ec6) (w 0x15402c83250f16 0x9823b1c1bf0546 0x33ca0dcc1b9044e 0x165463b8c1f1652))) (q (q (w 0x2a04465486380b2 0x295c52148cb91ee 0x1dba47bc4af085e 0x646964a578db2) (w 0x308452b80109673 0x1eaa5b6cceb14af 0x4bc5ce4b9f9756 0x1b441a6834500c2)) (q (w 0x6440c989970ebe 0x18638e852717fe 0x4f6305813d0b29 0x35aa5ceca090a8d) (w 0x16f448e4c1f837e 0x1b1c365888510be 0x1704345886d1896 0x203c3fe45bd8a5e)))) (q (q (q (w 0xce019805b16da 0x8a463a81b90ff9 0x7f635281fc8373 0x7ec2e0880f9a3e) (w 0x182c0ad8bdc90bf 0x295c37c86fb0242 0x26744aa87fd16b6 0x28c2442c7f50b62)) (q (w 0x2db629e85350146 0xe1448a88851431 0x234c0fd82a30372 0x10e44c848858fea) (w 0x16c43088bab1323 0x347a625c611135a 0x4f45744885910a 0x221409ec6fd0dfe))) (q (q (w 0x217c4698c4b12aa 0x222443488470b82 0x7ec32b892112be 0x18b242fc93312e6) (w 0x63c3ee8885836e 0x31ec3fe869b0f66 0x1d8c48a811f18f2 0x222442381f118ee)) (q (w 0x195c49089330872 0x47e11c82c311fe 0x13a41b7815500c1 0x6440c989970ebe) (w 0x47a030cbff0a4a 0x7ec4af86110b82 0x15ec53080f2831f 0x164c6608c830aa2))))) (q (q (q (q (w 0x25544a185b10b2a 0x195c02a81bf031e 0x24cc4b985c103f6 0x6c01940f390be) (w 0x26ec03085348067 0x285434e84390c22 0x18630889ad0b62 0x3cc019cb390065)) (q (w 0xb0c03089550b82 0x25cc499885f11fe 0x22244af86571242 0x7ec0f8884710d2) (w 0x1844aa813d0afa 0x17040f8857d0586 0x257c4448869108e 0x25cc0fd86571242))) (q (q (w 0x18642f88ff1266 0x21a40d68b490e3d 0x211c3d582b10c22 0x16e431688890fa6) (w 0xdb421c86110e9a 0x1844698bab11fe 0x195c490893310be 0x1864b9895f03f6)) (q (w 0x754101831d11d9 0x1edc3688997038e 0x222443488470f56 0x2aec5b285c90b8e) (w 0x25544a18d3f0086 0xa8c43181bf0036 0x257c32b82390d4a 0x18440788ff12e6)))) (q (q (q (w 0x338a079c1fb0b82 0x3cc2c98dc5094e 0x1842e081fb0cae 0x71c609834a81e7) (w 0xb5c62389430132 0xabc48a822d07fa 0x23b41af838504b6 0x6c46787f50372)) (q (w 0x195c68f86a50546 0x27ba09ec8d30b82 0x16d42ca8c3b0206 0x21a442385c11aea) (w 0x234c47f82b11112 0x1a9443189550b8e 0x327a0c7c5c10472 0x4643fe8a570d06))) (q (q (w 0x164c253805b022a 0x23fc0c7859518ee 0x18407988d3027a 0x1864b985c103f6) (w 0x259a079c4391b01 0x18407989330b7a 0x7ec32b892112e6 0x3ce28c8bcc80c3)) (q (w 0xc943c58d210821 0x2ebc61d413d854e 0xd2e2e78d1e831f 0xbac0ba832b113d) (w 0xd7c09980991a06 0x16c43a685ef0a7a 0x6a44a1834b12aa 0x211c4dd89ad0c52)))))) (q (q (q (q (q (w 0x248430884391112 0x7f419f82c30cae 0x47c019413392e6 0x2646aa40338b9e) (w 0x1d3429e891506be 0xcc4aa85b113a6 0x18a40d486831286 0x195c49084391376)) (q (w 0x4cc499861111fe 0x109a019c9731266 0x1c7c15a879d08a6 0x1ebc4048b49093a) (w 0x2eac3e981ad0f56 0x10e430889bb135a 0x184442c803311a6 0x257c49089731266))) (q (q (w 0x15f442388691112 0x199403081fb0cae 0x209c236801a8067 0x30041cb805b06a6) (w 0x2f9c47b406183fa 0x27841fc411f895e 0x347c4dc85dd0352 0x19ec25680550d06)) (q (w 0x4ce11889b3154a 0x36437b812114ad 0x32d45048bc485d7 0x7ec32b80331286) (w 0x2ba42578be68697 0xd4e35887650ffa 0xfdc46986831301 0x29fc14e8061122a)))) (q (q (q (w 0x27444fb84a7055a 0x1ff40918c5518d6 0x47c1a586570266 0x25cc4af861114e2) (w 0x302a030c1fb0066 0x1b5c36c8d6502d2 0xbac1a9406180c2 0x47c0308abf0ffa)) (q (w 0x250c4af861114e2 0x47e51f818e80c3 0x14b402e80050439 0x202c38f808f0222) (w 0x4ce3e882b11b26 0x2ba43fe82270715 0x2fdc47b84a700b6 0x234c2a388610172))) (q (q (w 0x1ecc3d187ef0266 0x29c451f8baf16ca 0x14bc332857d023e 0x222443488470066) (w 0x25cc4af861110b2 0x25540fd86571242 0xce03088ff0696 0x21f436389871495)) (q (w 0x25ca030c93f106a 0xce2be803316d6 0x6e208fc80709cd 0xa8c35087f50722) (w 0x1c7c5c8862c8267 0x4646ea805a831f 0x1b5452b8d650ffa 0x129c2568c810df2))))) (q (q (q (q (w 0x1a8463b85950b26 0x347a0dcc0330b82 0xebc1e441338266 0x234c3c0891505d7) (w 0x40c2538c711902 0x4cc47f85950b26 0x4ce0fd80330d42 0x1d4a1a5c6a11acd)) (q (w 0x6c1a58acd0e0a 0xda44aa434b8d42 0x207c4a1869f0b9e 0xac40d6871f1692) (w 0xd4e1248869108e 0x31c462887051599 0x18a21b4c6a10036 0xd4e21c89bb06a6))) (q (q (w 0x1ff444f8091194d 0x16c47b8bcb16b6 0x1dfc0a3810312aa 0x151c1d783c90df2) (w 0x1d6c48a8aa90ea6 0x234c1a989331416 0x4cc1a588ff06d2 0x6e44af89210c22)) (q (w 0x1bb433286a10036 0xcc3a381fb0cae 0x6e65ec84be8267 0x6b44c88a330e3d) (w 0x341c019434b8562 0x16cc670867286a7 0x234c2c98b6d0922 0x644341868f192e)))) (q (q (q (w 0x26d451789bb10ba 0x2a6419f835312aa 0x1b1c4448869108e 0x24cc21c896712be) (w 0x195c01981331242 0xeec5b4435383f6 0x2174343868308aa 0x262446982b1031e)) (q (w 0x222443488470efe 0x24cc21c896712be 0x2e2438f418f9242 0xd2c0db8bff0fae) (w 0x644347845306d3 0x26ec42e8687136a 0x23fc0c78955145e 0x211c54c81f106a6))) (q (q (w 0x259c4af888910d2 0x4cc49089330872 0x63e0fd86570066 0x1eac3da88090371) (w 0x325c4698b6d0b66 0x22244348847067e 0xd4c1b488fe86a7 0x114c4a185cf12aa)) (q (w 0x1a1c0c886830d1e 0x216451789bb10ba 0x24cc21c818f136a 0x2a6401981f10afa) (w 0x24844448869108e 0x257c36381fb0cae 0x250a0c7c13312ce 0x150464b8bbd0ab2))))))) (q (q (q (q (q (q (w 0x34ca1a9c5950a8e 0xd4c47f89430e62 0x282437e875b06be 0x16542c983db0206) (w 0xcc0c781fb0cae 0x1bf400d878c83f7 0x15246e6435398a6 0x7ec4a183530f1a)) (q (w 0xce0198133031e 0x4ce19281bf0405 0x10520c7c4250e3d 0x34520fdcd11078a) (w 0x13f21a9c5fb030e 0x1b6466843698dee 0xda426d436f853e 0x9ec1ab4369893e))) (q (q (w 0x1bfc59a89dc8717 0xd2e1a5862c8777 0x1c02019c03312e9 0x29021fbc1c10346) (w 0x15ac63344258d46 0x127604480a688db 0x251226dca930ea5 0xb92273c941148e)) (q (w 0x34e2274c143028a 0x373c02d44fd83b6 0x15ee0198a628a5b 0x112a2dec1bf00b5) (w 0x1b9c08c82e90376 0x2fac63886a91316 0x165465a8cf9094e 0x2b3208cc55b0b9e)))) (q (q (q (w 0x2fac3a885fb8a2a 0x60c577469f98a2 0x1b562b8832b0166 0x262c00d869f0eb5) (w 0x46c57683968d3f 0x1e4c36a869e872f 0x6a4315469f98a2 0x1be6546895e8def)) (q (w 0x1a7c4b386851571 0x25b435f86110af6 0x1974022832b12be 0x1be234fc0330cb6) (w 0x1bf63ad82e30d06 0x1974195869f0732 0x250a34fc0330af6 0x31443c98a710232))) (q (q (w 0x18442bd865b0cba 0x1be208cc95f0066 0xcc4b689670d0a 0x12643f487dc8df3) (w 0x130460a84e1036e 0x1a1c532866f0dde 0x8b418586290c56 0x257c35f861111da)) (q (w 0x13064b38685122a 0xcc32e86f915d5 0x12445fb82e68d0f 0xe3c315866f0352) (w 0x257c35f86110d0e 0xc742bd89670d0a 0x1a7c44f81190982 0x15f40f882c312da))))) (q (q (q (q (w 0x1bf208cc0330cba 0x197408c8399064a 0x1d6a08cc57b0066 0x29c44ef431d9316) (w 0x1bbc27f86110d7e 0x1a1e3ad857a8983 0x15c434386830981 0x1afc32d865d008a)) (q (w 0x1a7e019896d12be 0x15ec34f87930ead 0x21144a1469f8066 0x17ec68789e7089e) (w 0x13fc37746f98036 0x1d444c581830c1e 0x1afc2b886f90d06 0x75c4168a788df3))) (q (q (w 0x9ac3d087e50fde 0xf641a2808f032e 0x1c7c4f189e70846 0x211c47f83af0562) (w 0x108e30888d310d2 0x1e4c21189990ea5 0x245434f835f0df2 0x196c332895f12da)) (q (w 0x15ec019865d03e2 0x114260469f8232 0x257c4b2865b0cba 0x25b434f89670d0a) (w 0x15844a1469f8066 0xcc32d869f0df3 0x31a46a98b748d3f 0x120c5e185d10baa)))) (q (q (q (w 0x1e0c0c38571140e 0x303a37ec331008a 0xaa42cc85951422 0x2fdc66080fc8e03) (w 0x27241ce84a70b32 0x1c02382c75b0712 0x3fc05a813f13a2 0x1a9c4c581810202)) (q (w 0xcc402287048e03 0x158432e857b0d3e 0x158438080330cb6 0x1a7c37e8331008a) (w 0xcc32e865b0af6 0x6940f746fd9286 0x2a34101427984f2 0x26d432781c7050e))) (q (q (w 0x124460147018d0a 0x1bf438089668e0b 0x1a7c198895f12da 0xcc32d865d008a) (w 0x1bf61148c748d3f 0x35323a8c4a714f9 0x108c48a475f977a 0x1d6c618835f1a1e)) (q (w 0x196c00d85fb0cca 0x25b408c865d03e2 0x17ee2bd895f0066 0x2454211c3610845) (w 0x156c68f80c711fe 0x250c33288d30b9e 0x196c2fd898b0d52 0x4642bd865d03e2)))))) (q (q (q (q (q (w 0x31e4af803312da 0xcc2bd87930ea5 0x1d444e445fb818e 0x17ec2bd80330d0e) (w 0x26e44c686288bf7 0x1d464cc87568d0f 0x24543a8842311fd 0x1994469896d0f26)) (q (w 0x166453f83588847 0xd6608d894313a2 0x2c8429386110d0d 0x2224434835911fe) (w 0xd6609486830c22 0x15543df84810981 0x120649989430d7e 0x262c2118a6906b2))) (q (q (w 0x196c06385fb0d06 0x234c2bd865d03e2 0x257c019896d0232 0x250c3828cb4818f) (w 0xd664b3895f0d7e 0x2e3c4c6871d106d 0xc4456c89b90f2e 0xa445c087f08847)) (q (w 0x193c1338a510c2e 0x22244348847136a 0xf8c24089550d0a 0x31c1ac896c8983) (w 0x2c6c22b43598066 0x39c25d80408af7 0x284327828d0846 0x1a144448869108e)))) (q (q (q (w 0x12044aa81750622 0x1a144af81f1122a 0x227c063835912ce 0x25b408c88d30d3e) (w 0xcc32e865b08de 0x259c34283590982 0x25b4469889f018e 0x7c408c869f12be)) (q (w 0xce019865b0cba 0x134c020cbf70a8d 0x1d4c1c78beb09b2 0x99c37840c78eae) (w 0x25d208cc6c1132e 0x33401b40338066 0x108e2f688ca86b3 0xca015c4af0055))) (q (q (w 0x6cc43944818e56 0x120624089428983 0x30822fdc5b10e99 0x55c594465d95d2) (w 0x1a7e150840e8d0f 0x3fa382c3250ecd 0x21023b1c15b02ca 0x18644374765895a)) (q (w 0x1e363b088c88ecf 0x26fa263c4c71751 0xfa41f58265029a 0x1e5e0a0805a829b) (w 0x2aac3ad47a184b6 0x24f435d89408fbb 0x22e23f2c9411806 0x1fa648988eb1032))))) (q (q (q (q (w 0x12023fac30511a5 0x1b1c492480f8e42 0x1244a3481f923e 0xfcc34385428093) (w 0x219a1f9c5950aca 0x251449f89270872 0x194c39283f31236 0x10e46c246878902)) (q (w 0xee41868b329083 0x3841948c8c908b 0x203c343872511ea 0x2422343c4810caa) (w 0x1a2c47a868718f2 0x1c9449f84810e4a 0x1a1e2408b4d0902 0x18dc43a86cf0f71))) (q (q (w 0x1202407c031146a 0x21f43dc485f8e4a 0xc40e6880f08aa 0x73c66b480f8c22) (w 0x17242f7814f11c2 0x17845b28baf101e 0x24ec41e8a3f115e 0x194c48d86550c22)) (q (w 0x217c47a8727029f 0x17ec493480f8902 0x20f649d890906ce 0x3fc63481650825) (w 0x2262430c1870ae6 0x218e45788e1108a 0xca4690872710c2 0x79a437c785004a)))) (q (q (q (w 0x299a0f3c1870ae6 0x1fb446448738626 0x19540f388af1132 0x31a40b28c6c83cf) (w 0x61c2b980ff0c1a 0x194c32a8025066a 0x21bc0f347ed8f0a 0x194c39280f30caa)) (q (w 0x120439288f50902 0x21be40c88e083cf 0x1c9c0f388af1212 0x1954343880f0e4a) (w 0x120439288f50902 0x242441188c883cf 0xfec4314687915e 0x1c8432a80e10e4e))) (q (q (w 0x23d424081e707e6 0x5620f3c4810e4a 0x56605b832f0ada 0x2ddc0f38b4d0901) (w 0x12020f3c4810e42 0x139c0f383f3929a 0x203e390894683cf 0x251a0f3c48103ce)) (q (w 0x1202411c941148e 0x1c940f348cb8e4e 0x15942a041e78902 0x259435d896a919f) (w 0x2496273894691ef 0x7ba4b5c06b1bad 0x40c556498784fe 0x26660d6814c9323)))))))) (q (q (q (q (q (q (q (w 0x26fe18283131125 0x346a0f3c1e707e5 0x23cc47049d18ef2 0x250439388af128e) (w 0x12040f389d110be 0x27be3428c8693bf 0x27aa4fbc68514b5 0x1dec1ed4a338efa)) (q (w 0x29c64e88940946b 0x64415b8bff0e3d 0x26ec47086290492 0x18e44f4891b0872) (w 0x1afc3088031124e 0x646161894711ea 0x217c5384a7f94e2 0xfca538c48103ce))) (q (q (w 0x7c40c843f393be 0x196442f893d0323 0x12044658a7107e6 0x24ea42fccc307e7) (w 0xd2a465c91b148a 0x23d441a887d10b6 0x246c34a86930872 0x249c49d88c91196)) (q (w 0x29121a5c6110d7e 0x1df458f868312ca 0x251a465c6ed144a 0x24f44a089df8696) (w 0x217c32c865514e3 0x148242fc3f30902 0x1c9442f4a8d86c2 0x26942c9485f8902)))) (q (q (q (w 0x2ea55cc7571392 0x165c30584ad0906 0xe8c3598141028a 0xeec12f8ab91552) (w 0x217c3bd87570ea6 0xeee24081e707e6 0xeea1f9c9650af1 0x23121ddc4810e42)) (q (w 0x2262241c8a314b6 0x23d449d890916fa 0x6c4c588fc8af3 0x150c2ca8541027e) (w 0x79c1dd8a4d0e82 0xdb453341e78902 0x245c6df8cae8777 0x268c172459792ee))) (q (q (w 0x58420947418e3a 0x217e17280ef1652 0x2f6049813f0179 0x1c3438b82770dd5) (w 0x134c28b813f893e 0x2f41728d21094e 0x133c09f49a38aee 0x217c69084a709a6)) (q (w 0x1d142ca85931346 0x1e1c0f383290e4a 0x232454088f4827f 0x1c9409f85e1128a) (w 0x23d44e98908827f 0x4fe4a285e1027e 0xb9417383a50f41 0x1c9409f43a5817a))))) (q (q (q (q (w 0x1c844a68725124a 0x1e865d88bb2827f 0x217e3b68a171131 0x225618183071129) (w 0x2254449890511b5 0xbfc464876d10be 0x1e143a285730aba 0x217c1d2859490bf)) (q (w 0x249c3c287450ae6 0x79c3c287450aba 0x105a1d2c727027e 0xa0413f87150c02) (w 0x82c10681a103de 0x21144574601854e 0x218c4a3485f91c2 0x10c300855d0e42))) (q (q (w 0x1e143a285730ade 0x157449e81e7027e 0x4fc0f387850e8a 0x106412e8ad490c7) (w 0x8340d08cff0386 0x22ba44ac2a70416 0x1c9c431487390e6 0xc4c52f43a5874a)) (q (w 0x15741d288f490c7 0x4fc3c281e70e8a 0x241419688c8827f 0xadc390894710be) (w 0x226448488e106ce 0x1e1428d8604874b 0xcbc19b86868abb 0x2adc4848367074a)))) (q (q (q (w 0x1c844b143a5827e 0x23d41d2893c8d0f 0x22ba1d2c7250e4e 0xbfc47a88c90776) (w 0xc8c19483330e4a 0x4fe09f8301074a 0x121421684f108d1 0x139c40743239422)) (q (w 0x123a09fc93d027e 0x15bc022850b0c06 0x164c2ca8a111ab2 0x1e242b98b2e874b) (w 0x4fe392813e8777 0x2512216c56f0ab9 0x19fa09fc725027e 0x1d12278ccc5186e))) (q (q (w 0xcbc3a2485f866e 0x15cc42f494d8ae6 0x268e2ba8cd890bf 0x232250bc7cd0221) (w 0x1de41ed45798af2 0x1de46404a5f827e 0x23d42c885789573 0x2b363428a44957f)) (q (w 0x24f2498c931126d 0xf6c09f49df93be 0x24f4380893e87b7 0x1144ef47019282) (w 0x1bc19b89410e02 0x15e61d7857880df 0xfca1a5c34b1279 0x134c35943f38322)))))) (q (q (q (q (q (w 0x1df43938abe89a7 0x1c8409f83db0ef6 0x134c2c947018e4a 0x277e52f813f0eb6) (w 0x238444c830b01c9 0xd7c56ac9091276 0x251c3bd89df15b3 0x1c8409f83db0efa)) (q (w 0x278c1968ac093bf 0x9644a0893d186a 0x277c02c8c7104ba 0x297c0f3894711ea) (w 0x1c9c09f87210e02 0x251c03782598e4a 0x1c841ed813f0ef6 0x32ec191406f94be))) (q (q (w 0xfcc191c5750b26 0x96403789471282 0x297c39083db0ef6 0x1c9c49e81e7027e) (w 0x15e4484406f8e4a 0xd94518871e84b3 0x2994548861106c6 0x24ec4708ad5056e)) (q (w 0x20d443e885b1212 0xd8e49e86bf124e 0x297c4a0872711ea 0x4fc037880f19da) (w 0x1be52f81e70646 0x23820f3c34b1281 0x1afc53f861114da 0x1bc0f387271282)))) (q (q (q (w 0x297c09f8721101e 0x4fc51a8725127a 0x4fe042826c80df 0x18e20f3c06f1285) (w 0x18e2137c6c104de 0x17ba0e8c6c103a2 0xcc4656434b82e2 0xfce2158c3c87b7)) (q (w 0x12aa215c4bd0931 0xcfc2c8449980da 0x12f61588a4e8957 0x4ca2bcc63311ed) (w 0xf1416f41338542 0xdbe2ff836e85bf 0x331a0e8c61d03a1 0x743d445918f0e))) (q (q (w 0x17fe0098c22803b 0x5da04ac15f0129 0x845ff415f878a 0x18763f683ba82ef) (w 0x347a1a9c5fd06a5 0xe5c02d470180aa 0x1ea63c58894872f 0x30923f6cb231899)) (q (w 0x1bb42bc480f8622 0x76039801c8af3 0x26e244ac3771209 0x1c3a47bc695036a) (w 0x20f447a49df8caa 0x28d626b82a89463 0x1d5a2cbc59712ad 0x1de4393894715b2))))) (q (q (q (q (w 0xc0c47045978b2e 0x1fc38a828707d2 0x5042cc84f30dd6 0x1d4c3ab836113ba) (w 0x14742558ab91212 0x165c4a287790e4e 0x1c8442980e10caa 0x23d40f38a310586)) (q (w 0xc0c18888928b2f 0xb0c12c89469127 0x59c0ae850a84b3 0x11432c8b050bca) (w 0x964538850b8aea 0x165c161872101c2 0x251212cc8f503ce 0x21222cbca0b0ec2))) (q (q (w 0x15ea3b0c3350aea 0x279c377861709c2 0x289434188cb13c6 0x149c292878d128a) (w 0x24ec4a086bf1642 0x251c41a885b124e 0x9642cb872111ea 0x1c3a12cc93d0586)) (q (w 0x2b4203fc71500fe 0xa9c57885e502d2 0x9622bdc7870666 0x132c3d04259961e) (w 0xd844e983af18f2 0x21ec4198937126a 0x277a2cbc2b1120e 0x146c4fd478d853a)))) (q (q (q (w 0x1e723d0c7850ca6 0xd1416d87af0326 0x149c29285311762 0xd842dc85bb0e3e) (w 0x24244a289d3075e 0x21f44a3883510b6 0xac42f4857d0b2e 0xccc3d48c2a8b2f)) (q (w 0x1a0c53a88ae8b73 0x16ee2b787a11856 0x16ec02185b910e5 0xac41618d291132) (w 0x21cc44c45bb86da 0xdb415885bb0caa 0xa7c1e586de8b77 0x3fc0658b75017e))) (q (q (w 0x19540128c690202 0x61c19a85730ec2 0x3192065c7890776 0x146c61586df808e) (w 0x32c2dd47a18ade 0x174c41182c30b2e 0x9644a285d50ba2 0x15bc5f040cb83ce)) (q (w 0x246c21c83508b2f 0x1a0c35089270b2e 0x1d4c12f83a3028a 0x16ee3bd87570586) (w 0xce63a287270671 0x268c3d4c9051131 0xac44a38909035e 0x1ea448441af924e))))))) (q (q (q (q (q (q (w 0x2ec30785730562 0x51c2dd8927035e 0xb0c55483a3028a 0x1d4c3ab825f06be) (w 0x5c09240bb8ef6 0x19641a9859908d2 0x183c1fa84010e8a 0x24fa092c5d10ade)) (q (w 0x6be48d894114aa 0x136426b8927024a 0x33b450589c909a6 0x1d4c3ab825f0176) (w 0x174c2e880cb0ef6 0x24f447a81e704b2 0xccc32c87448177 0x2ee58780ba8197))) (q (q (w 0x20f44a241259286 0x79c4e888c883cf 0x1c7c530874083cf 0xd8c285819084b3) (w 0x25044708819115e 0x1bc46489471212 0x1c9c09281e70e42 0x1d320c8c93d11ea)) (q (w 0x104c1af89450bc2 0xca4037816902ba 0x28e20aec7871466 0x25140a7870d0d06) (w 0x1e1c51989471276 0x179427d84ed124e 0x1c9c037872102ba 0x28cc492414f91ea)))) (q (q (q (w 0x2324390814f02bb 0x250c0c88125127a 0x82413981ee824b 0xadc38f414f841a) (w 0x1c9c43788ae8323 0x1e1449f86d90f1a 0x31e427386830d16 0x251c48489451a52)) (q (w 0x1bc2e985d10baa 0x2994146817683cf 0xadc58c864f1372 0x250449f88e114b6) (w 0x2594393885b1212 0x1d4c6288683128e 0x249c0f389d10ef6 0x24f4464806f0ba6))) (q (q (w 0x1d1462c8c6483cf 0x9ce3c2856f0a36 0x31a20f3c1e711e9 0x3cc56943538ae6) (w 0x1b641b784191a42 0x25146948061053e 0x1e242ea857d128e 0x174451985d30652)) (q (w 0x642030c93d00de 0x372447743638c22 0x1840ae893c87eb 0x1972030c06f0ba6) (w 0x1c7a037c4ad0ed6 0x2864484415d855e 0x23244a285e10803 0x16ee3bc8c5289a7))))) (q (q (q (q (w 0x251a269c12509a6 0x12bc31f45d3969e 0x197639085d28c7f 0x142c191476b89a6) (w 0x20d440788988647 0xc8c49d885b10fa 0xc8e48d81f10cb2 0x1e5401682b514dd)) (q (w 0xb743d687ab0f4e 0x72c4e281f5086a 0xc3c0d9828f1772 0x20d447b8323115e) (w 0x251c35f885b10fa 0x1c844938941127a 0x33f401f41cb89a6 0x1eac3d3835f0f2a))) (q (q (w 0x2db42d984bb0eb6 0x11cc23a81ad08a6 0x10e428386111376 0x1a0c3498695143a) (w 0x184435f81cb148a 0x24f449d89471282 0x1dac41a887d10b6 0x242449384d30e42)) (q (w 0xabc514403f9192 0x22b418788df08fe 0xa3e08d835c8397 0x25c216ecbdd0469) (w 0x1a9c1cb41e583ca 0x2f42187c1bf192e 0xc3c0e0825d1b4a 0xc3c39c82e2861f)))) (q (q (q (w 0xfda187c38f18a2 0x46c4c58cb91b4a 0xe3c62f8d7b06b6 0x25da191c231002a) (w 0x96c63a43979562 0x356a1fbc9af0382 0xe32239c6d9045e 0x44090835b084a)) (q (w 0x8c42398d5b0dae 0x7960f28962884b 0x274418789d10645 0x87c02e802e861f) (w 0xbd4514819f0616 0x1c74292879d03a6 0x3122191c7c90766 0x14ec38f847f886a))) (q (q (w 0x1ed404c81a90646 0x1ebc3d58c3305c6 0x17d43a68c7b06be 0xc8e308869b0d3a) (w 0x11fe38f847f0a69 0xcb40fe83231471 0x216c43e8835067e 0x24f449386651276)) (q (w 0x11fc3d7432391c2 0x26b45148c7b0e3a 0x22bc0d88309039e 0x109439388e10646) (w 0x17844a284e70c22 0x20d401f8125061e 0x24f4493885b10fa 0xb8a187c9471212)))))) (q (q (q (q (q (w 0xe3c30c831f0dee 0x1bdc17d431f8d0a 0x2504342831f186a 0x49401f89d1071e) (w 0xc3c49f8619128e 0x33ec4a2403f927a 0x249c187893f007e 0x62a01fc7211276)) (q (w 0x106401c82ad19ce 0xe1409087290e2e 0x165402c80550d4a 0xccc2bd806f1a3e) (w 0x1be3c382a70caa 0x2bd2187cb01135d 0x494273831f8efa 0xc8e4a3893d007e))) (q (q (w 0x22bc0d98305031d 0x1c9c47082af00de 0x24f43088927024a 0x24fa1c2c03f0646) (w 0x2514493838519f6 0x24ec01f83231416 0x7043528992870b 0x1bc1fb8817135e)) (q (w 0x246a037c46b084a 0xd6c50a80bd0ec2 0x1bc49f830f0d16 0xe0c19482df05ca) (w 0x25141c288c908d6 0x49419187871416 0x1c8449e8927007e 0x1be3a88752807f)))) (q (q (q (w 0x2442092c25f0751 0xb7e48788a91676 0x2292187c3031441 0x230447488eb16a6) (w 0xc0c18488a28647 0x256c64488b6870b 0x20dc428898c8753 0x296c315885d055e)) (q (w 0x1d46bb86850906 0x2a641d485f50766 0x22d203ac9650646 0x1d21fbc95d13ee) (w 0x1d619182df070a 0x279448783f712b5 0x322446c42df92ca 0x13541544323914e))) (q (q (w 0x1e6a154c48d0916 0x99c2d981f3003a 0x26ec12284750be6 0x141c60c8a6b0872) (w 0x1dc4f48a910c22 0x99e1578894803b 0x35e223ac1c3029d 0x134e49a89230872)) (q (w 0x2372273c2af14cd 0x247440f88ab1912 0x1c3413b807c8a17 0xe2c1ad42778e2e) (w 0x7860f0820a8717 0x1c9401f457b853a 0x17860f7820a807f 0x22f447781cf16e5))))) (q (q (q (q (w 0x335446a46f792c2 0x1ea394c8cd11ae 0x182c3028ad70ae6 0xe4c68784d7134a) (w 0x1dec3ab875315ea 0x1a4035863e8ea3 0x267406c80628c7f 0x239a06cc63f0242)) (q (w 0x21321fac8f107ea 0x371c487463f8242 0x1e361578ca28ed7 0x18223d4c0430419) (w 0x1f263c481870ae6 0x174c407c77b00dd 0x6bc493481f807e 0xcd443041af903e))) (q (q (w 0x61c1a9481f8f12 0xa5c0fd4353866a 0x79c03088c883f7 0xfc0d780618176) (w 0x88439e80648177 0x16520d7c99d0456 0x1c520f3c60b12fe 0x5e45ef422184ea)) (q (w 0x5e64ce80db02d6 0x242446482671131 0x341c4708945124e 0x1e1432a885f0e4e) (w 0xd52115c03f0176 0x1cf440b4267824a 0x267455381bf0376 0x195442f822b065a)))) (q (q (q (w 0xa5e01f80bb0f0a 0x1c5240bc25d0385 0x1d1410585f70502 0x34a414e822b065a) (w 0x10c14b85d10baa 0xfc3c2865510be 0x2cec038422b8176 0x1ac06c86ea80e3)) (q (w 0x93412b8354852f 0x1754694407d80fa 0x1c04574429d8ba2 0x11f6233847c8dd7) (w 0x2b8c4d480190022 0x32a403888768e03 0x1812038cbad0026 0x139a0f3c1e70ae6))) (q (q (w 0x235c45f8377070a 0x14fa273c91911e2 0x1e140f3453f84ba 0x144c31f8d2883cf) (w 0xfc05d829d03ce 0x1ac441080648c7f 0x49456381ea8d63 0x16c14c870f050a)) (q (w 0x1e140d785950236 0x79c28c87271a0e 0xa41fc4125807e 0x1b441086a500ca) (w 0x2104493402980d2 0xa6637580658a16 0x134c09282750e1e 0xfc68387850e4e))))))))) (q (q (q (q (q (q (q (q (w 0x49631f822b0176 0x7ac00c84b30b25 0x1c9c03681af050a 0x1c2428c83d70d62) (w 0x2ec01f899d03ce 0x18fc03684490456 0xa643b441af824a 0x19ec03241e787a6)) (q (w 0x9ec26981e70dfe 0x1e1409281af07a6 0x8ac05d803f1a0e 0xa3c57441258c7e) (w 0x79e5f78266835f 0x6be11781af0cf5 0x6bc393806509a5 0x2ec01f81af9a0e))) (q (q (w 0xe2a0f5c63f0456 0x3e456580bf028e 0xd7c3a5407980f2 0x1a0c19c807918ea) (w 0x1c5438785fd0bee 0x341c26980250f0a 0x11340144079807e 0xd7c63a806501e6)) (q (w 0x1b422486830e96 0x241c0e588c68053 0x21042854065925a 0x1e401480650cf6) (w 0x9fc13d84d309ce 0x4940f583d304ea 0x8ac05d803f1a0e 0x30d427340298c7e)))) (q (q (q (w 0xa436c872709a6 0x8ac05d803f1a0e 0x26bc65c40298c7e 0xd5c1aa811b0246) (w 0x18fc239847680cb 0x2ec11580290e4e 0xccc3008c2a8053 0x217c02140798f0a)) (q (w 0x4963c286550b72 0x34a428986eb0e19 0x11f20e5c29d01b2 0x1ad40f5c73d093e) (w 0x144c38a870d054a 0x72c06d8ab31a52 0xeec393829d133a 0x72e01f8d070f0a))) (q (q (w 0xd4a079c0f315f1 0x16a115c61d0baa 0x182c233818506d2 0x1e1417b801b0e7a) (w 0x1640f542678a26 0x247c59d88aa83d7 0xa5213ac91d11ba 0x99c5f7870103d6)) (q (w 0x267406d8ab31a52 0x1c9c079822b053a 0xa409280250396 0x36e05d803f1a0e) (w 0x164a079c84104e9 0xa7414b8d2909ea 0x251a06dc03f01b6 0x4940d740f381e6))))) (q (q (q (q (w 0x2ec01480db007e 0x6bc36c80f2835f 0x4944a28727124e 0xfc683802901b6) (w 0xffc30540db8176 0x99c28985d10e2a 0x249c07986d70dd6 0x4942698d29053a)) (q (w 0x36c1e383c3078a 0x2ec01f8d070f0a 0x61c05e40db8052 0x3ce1c189850826) (w 0xeec40f86550049 0x26bc32a8078835f 0x6bc02180bd06b6 0xca417280f30786))) (q (q (w 0xa406d846b0706 0x18401f80bb0f0a 0x175406c4029807e 0x343c28a898e80f3) (w 0x15bc3bd87570726 0x4400780708177 0x14742e885d51a62 0x3e3bd875100de)) (q (w 0x7141d28cd303dd 0x1964022885f066e 0x2d3c6484071807e 0x1c406dc39701b3) (w 0x1c9c014803f001e 0x17540908178801f 0x34ac30340718176 0xd5c4bf860681e7)))) (q (q (q (w 0x17fc2e8850f01e6 0x2ec393856f00e2 0x3e01f8029001e 0x22fa038c0751261) (w 0x1c44b188d714ea 0x1d4c037851d0d06 0x1c9c01f80290ef6 0x31943018c6880e3)) (q (w 0x1964022885f066e 0x1c406d80758ade 0x1b43938029007e 0x174a007c00f00d2) (w 0xa400780718176 0x29d445e400f807e 0x234205dc96111aa 0x1d2c3b583770906))) (q (q (w 0x2ee6d389650176 0x1d8c1ef806d00e9 0x1d62b78045066e 0xe1406dc2af1335) (w 0x245c47788d5117a 0x1c401f40f392c2 0x36407940718052 0x1c403a83ab101e)) (q (w 0xfc014800f0e4e 0x343c1a789a681b3 0x5e63bd87570ea6 0x5e407980bb1921) (w 0x1c9c038807501b2 0xa401f800f0756 0xf7c2ea8d1e801f 0x174a038cd9f1b4a)))))) (q (q (q (q (q (w 0x196419687450ef6 0x3c01f80290ade 0x23bc32f896880eb 0x2ee4b0896f117a) (w 0x19a06cc6190ce1 0x129c6358a410056 0x19c341874a80cf 0xe341cb8857072e)) (q (w 0x3c032835f071e 0x1a02032c72700ea 0x2b5c50f83df04f6 0x1bf429f4067894e) (w 0x19c1c686b700aa 0x19e01f880f00e2 0x1dec038c38f0ead 0x291c64488b881e7))) (q (q (w 0x25943b583a907ee 0x3cc05d81e507ea 0x1d4393806500ce 0x1c52007c03f001e) (w 0x194c1008d290db2 0xce407a859680cb 0x1744632806500cf 0x1d1428d8079085a)) (q (w 0x15bc00786530f0a 0xf7a032c03f0052 0x175403aca1f0442 0x1c9c28d8065085a) (w 0xa400786530f0a 0x9f40f34065807e 0x80469487150e2e 0x175463280670ca6)))) (q (q (q (w 0x341c28d842d0ba2 0x3c32987850e8a 0x19401f80290ade 0x17540ad860c80cb) (w 0x17442ae406780ea 0x1c9c033806504e6 0x3c3c286530a36 0x3e01f80290ade)) (q (w 0x196007831f0ba5 0x15bc06583bb0dbd 0x143c30240678f12 0x17442c840758ba2) (w 0x1943b086530f42 0x18401f8029001e 0xa6392800f807e 0xfe3c2865510bd))) (q (q (w 0x18632c83371955 0x300a014c7210051 0x1a9433d40658d7a 0x1c8c01440798452) (w 0x3ce16e835c8177 0x151a0adc9a518d5 0x31c3ab80091886 0x260048540818f)) (q (w 0x1a020bcccef11f1 0x50c2a141af9412 0xfaa0c6cc69031a 0x1a2c4b941c582e6) (w 0x7e413041cb92ce 0x1d5a0f3c2a1081e 0x2aac41741eb97d2 0x104c550841683f3))))) (q (q (q (q (w 0x83412e87108443 0x6fc106422b8546 0x159c59842678546 0x1354138871084e7) (w 0x9c650484470cfa 0x198a13ac775163d 0x141c545427b8d52 0x100c2048c6884fb)) (q (w 0xa3e1988afa850b 0x104214ac64b0901 0x1d4a076c41501da 0x115a0fcc75703f2) (w 0x5141d342979006 0x105c6888d2104be 0xd9c5b342998822 0xb7621c8920853b))) (q (q (w 0x1bc217bc1d5132d 0x8d2146c28d0d12 0x6840f74235849e 0xbda19cc3db0343) (w 0x2cb4052434f8d82 0x1fac40681b886d3 0xe5e185889e8373 0x20521d2c2dd1265)) (q (w 0xe9e28481b70fbe 0x2dc21d4c77b0ea5 0xdfc38f87af168e 0x286c51684c70592) (w 0x31cc0d68a510c26 0x2bbc2a5894286ff 0x101428e83bb81ee 0xeea1fbc045080e)))) (q (q (q (w 0xeee19880451346 0x153c234801701b9 0x1b41408ad30552 0x123200bc2fd03de) (w 0x78c32280390a1a 0x5e02280eb002e 0x3f42b0851d1285 0x5ec1728409002e)) (q (w 0xb9c0dd81f7030e 0xeec02283310e0a 0x5c1fb820a802f 0x5e19882e5008a) (w 0x3740dd81dd0411 0x350402d40eb806e 0x60426a81f79a42 0x114577848d0916))) (q (q (w 0x278420742098662 0x1b4034829b0416 0x103c17c81ee85fb 0x254217cc2fd0416) (w 0x1be217ec92b0b3a 0xa6c10543bb8aea 0x1a7c02d41e383c6 0x123424584d51a42)) (q (w 0x18c577845d0166 0xeec064816502f6 0x19441988045199a 0x1cbc39680dc80c7) (w 0x2dd423082090156 0x11432881e300c6 0xbe2031c3bb0662 0x10fc690805b0542))))))) (q (q (q (q (q (q (w 0x117c65840c98122 0x6ec4fc801101d6 0xa6c0f040eb8032 0x116422d8b7501ba) (w 0x3ac04880c90916 0x2dc05580b301d2 0x18c1dd8331008a 0x19744a14017802e)) (q (w 0x1ef426b875b0123 0x53c0df82e100b6 0x1140358c6502ca 0x2cc0688063019e) (w 0xcc400b817b15de 0x6465940c98776 0x3440bd8c930192 0xeec022801700d6))) (q (q (w 0xe646b5401780c6 0xbf429b40c98376 0x19644a140cf9a8e 0x298a075c01701bb) (w 0x196403186570e56 0x259a0f0c0eb002e 0x8264b6895f132a 0x10bc26784eb0969)) (q (w 0x60457742f987ae 0x2ce19880b305fb 0x16c01b843f15ed 0xe0c1ad82290462) (w 0xf5e5ba83e108be 0xdc21f84a50eb1 0x80c09981bb00b6 0x1cac1eb829b04fe)))) (q (q (q (w 0x49c0698331008a 0x196424083bb0166 0x3440668063002e 0xbe424340d381d6) (w 0x16c207843f01a6 0xb8c07481bf03fe 0x32401b845b140a 0x33405981e10732)) (q (w 0x196424080eb08da 0x1141dd8063002e 0x28d43ad40178662 0x122c24386570a1a) (w 0x307c02d4037887e 0x30e41cc8a07006e 0x2ac05b80b30192 0x114198801701fa))) (q (q (w 0x1dd43be8732806f 0x116c22e839901da 0x1164009843d0536 0x2cc0648c3902f6) (w 0xcc407e80ab016e 0x18e00b828f008a 0x25d44b689e712bd 0x18c1e789e100c2)) (q (w 0x4c14d845d089e 0x30e4147817b08b2 0x2ac05b80b30192 0x5c022833101fa) (w 0x339c13f800c80c3 0x1164009829b00c2 0xe64147817b006e 0x2dc05980c91872))))) (q (q (q (q (w 0xcc400b80fd0156 0x2a742f2400d808a 0x53c6a285bc806f 0x1cac39285e30066) (w 0x64009843d0e5a 0x19643fe4033806e 0x3f405580b71962 0x1860228331002e)) (q (w 0x460dd84fd0021 0x281c059803300c1 0x5c147817b0022 0x4443580450662) (w 0x3f40558a07006e 0xa3c0bd80450662 0x37742434033802e 0x13b432b86510cb2))) (q (q (w 0x1140198b0509ee 0x35ec2f04033801a 0x1c9c28e8285081a 0xcc402289430cb2) (w 0x1b400b828f02f6 0x6fc15083da80c3 0x1184246850d00b6 0x18405980450ca2)) (q (w 0x18601980171a4a 0x18e2a8845b0895 0x6fc02d85170121 0x4c21e8c65029e) (w 0x44031803b08ba 0x34019806102f6 0xcc407e80ab0166 0x37400b828f008a)))) (q (q (q (w 0x5ec030801100c6 0x3f40558033051e 0x3600b80450662 0xaa426a826700b5) (w 0xee06e8c650916 0x19440f180131961 0x11419880fd016e 0x18400b828f02f6)) (q (w 0x18c006803b001a 0x5ec01980610022 0x281c059828f0156 0x5c198804501fa) (w 0xce4105400d8776 0x70a008c331008a 0xcc46a783db03be 0x4e022800d054e))) (q (q (w 0x255a00bc92b0845 0x2c2c00b8935019e 0x5e24484ff19ca 0x5c32184790455) (w 0x3dc04c80bf19ea 0x1e043c5856b0ac2 0x1d8c0b283c707a2 0x93c12d81e70832)) (q (w 0x5ec009805504ba 0xa9c6a783db0072 0x11419881e3001a 0x5e1bb82d68027) (w 0x8da019c6210e3d 0x1bc430b824103e6 0x11544be40399372 0x1a4c645403b88a6)))))) (q (q (q (q (q (w 0x18e687835680c3 0xd5a059c3b3061d 0x242205bcbdd196e 0x2fe44c893b14ba) (w 0x3265bd84ab1819 0x24e2066cd47124d 0x34e49d89450b42 0x3fa06ec5650a85)) (q (w 0x13644e440e982ce 0x3b6043862281d7 0x2941658bfd0e3d 0x1eac3d187c301da) (w 0x14d412581350992 0x3b62918c1d0e92 0x32e3c4856f0195 0x3de24a86c90cdd))) (q (q (w 0x181207ec4f90919 0x832093cc65160a 0x1c2c67381338342 0x634035806918ca) (w 0x15b4022851d066e 0x6363298be482cb 0x5e18182af002d 0x34a20c6c56f0319)) (q (w 0x1c6c53641a18e4a 0x7860e782ed0387 0xb8a0d0c1a11ac9 0x2e42a141e3935e) (w 0x150c26c86e683cf 0x79c4c541f38a82 0x8ae26c854083ff 0x24f2038c73900e1)))) (q (q (q (w 0x6a439187251372 0x325c341807105c6 0x1c9458a4071871e 0x93e03683de8483) (w 0x1d6a133c4410a81 0x1fa213fc05b0456 0x18cc4b283230dde 0x1aa40f282df1592)) (q (w 0x1d5c3ad87430d06 0x6f417183290c66 0x99c0058d7b008e 0x9fc0588bf300e2) (w 0x2e39085430172 0x22c20f2c7250199 0x275a13fc90b161a 0x4d459242858662))) (q (q (w 0x6b400182d905aa 0xaa63a689728537 0x22bc48d8863124d 0x1b6c0d042d99132) (w 0x4cc10542df8dba 0x19542b687270086 0x61c2b8828e8267 0x34441e3841485f3)) (q (w 0x2c0c690852c8647 0x1c8c5e34339864a 0xf3e35e896c8777 0xd521e8c3c70341) (w 0x9740e043d7878e 0x25cc684891487ef 0xffe30d8b4087f3 0x62a206c23106b5))))) (q (q (q (q (w 0x33c493441589d2 0x26745a840cf9276 0x34441ab442398ee 0x2be0578b50885b) (w 0xd6c1aa816107bd 0xb1413781d682c3 0x75e0cc8237055e 0xe647b86950071)) (q (w 0x18b411b82c903ad 0xe43d78bfb0fc6 0x66430885a50b52 0x26c450982aa83af) (w 0x203424d86850c9e 0x234272879d0fd6 0x6645ab858700ee 0x1afc4f3871f0062))) (q (q (w 0x10ec011852313c6 0x3042018c611086a 0x13d433f407787a6 0x1ac127426f8cf6) (w 0x1b5c36c81a0849f 0xb2627a83f2858b 0x3542169c2d30a71 0x1e2c20c442f853e)) (q (w 0x13c41734419830e 0x25e04b8b5085cf 0x10c61f801908e9 0x15a42a3873f0ada) (w 0x1c7a21dc7230a86 0x2a6421d800f019a 0xbfc39087230e4a 0x314c35686a10e4e)))) (q (q (q (w 0x1de43ab8a931a36 0x1c9423b443b9456 0x1a8439387230e42 0x150a21dc43b1456) (w 0x23d221fc75709b6 0x2384457893d1032 0x16ec50587251212 0x10ee21d86490caa)) (q (w 0x112649e89b5127d 0x229a21dc7270875 0x1254685444b81c2 0x2e1c1d981e0889b) (w 0x18cc46288a311ae 0x343c0ad80c683c3 0x2ec00487570ada 0x179467280f2818f))) (q (q (w 0x48c4ce8bf910a6 0x32fc6d040f3953a 0x150421887230d0a 0x310c3ee415b8876) (w 0x540794027804e 0x15b45db8547004e 0x1c421d815b0aae 0x250200ac0c70ef6)) (q (w 0x24fc39280150876 0x1cdc2a140158e4a 0x9e00a8a4d11fa 0x51c12d82e10745) (w 0x5439b8a4c818f 0x5605d80270a82 0x9e06e875f119d 0x3ce44e830711c9)))))))) (q (q (q (q (q (q (w 0x174a0adc0151699 0x2a74229c7230e4a 0x24222dc01508ab 0x1b403f40918e46) (w 0x1e1c15385690266 0x1fe32a83331856 0x2ec19b832d004d 0x2ec2b287850e8a)) (q (w 0x1b9a013c45b0caa 0x15042a18d4d088a 0x17142958bb488bb 0x1edc3ca80530556) (w 0xaae3ff88010f6a 0x542a180b50639 0x1c844b8445f8ada 0x119e08587b888c3))) (q (q (w 0xabc30883051689 0x94392815888d3 0xd4c07487c882b3 0x3a63928335030e) (w 0x20fa19acb6112d9 0x16741a54353830a 0x226c60e88a08697 0x2045a8446b912e)) (q (w 0x24e0498b508103 0x2d42091c12316a1 0x2b45a840ab8156 0x2a60548b50815b) (w 0x2d4206ac0d516a1 0x45c5a8411d823a 0x2c60588b50822f 0x3a239cced0029)))) (q (q (q (w 0x186407b400f953a 0x11d654e8a7c81ef 0x592138c6d904e1 0x1d7455f41658ec2) (w 0xe6028803888ef 0x14638c871d031d 0x5ba076c0ed1835 0x51c4c5416f8b92)) (q (w 0x6b40288bce831f 0x1c6c31a82f080a3 0x8340228a0885e3 0x31c1d1801b04ae) (w 0x15042a1882b1316 0x2f6c19b801508be 0x3ac3a943378ada 0x1594075c5410eae))) (q (q (w 0x1c9447a445f8ef6 0x1d8401280e888f3 0x326a23ec5651856 0x1e2c14244838ada) (w 0x11e447f4285830e 0x17bc2628a228913 0xa9402d448b8bda 0x34842098411030a)) (q (w 0xf340d0448d8f16 0x1a2c49f43cb8796 0x127e16f8710879b 0x3b2019c2b90065) (w 0x1c941e644ab8b4e 0x2ec013807e8967 0x175c2ec81a0896b 0xf1c09083568993))))) (q (q (q (q (w 0x133e2d68ade86af 0x1e2c153851b19bd 0x1d1c25981ca89a7 0x120c32a81588967) (w 0x6c46741598e4e 0x1d1466d812689b7 0x194c28d856f0e2e 0x13a63ff841e89cf)) (q (w 0x13ae3c285650e89 0x2302276c7d90fe1 0x13d64df8891061a 0x150227ec2831b11) (w 0x135602d860509aa 0x2334460838503c1 0x1b920f0c75d118a 0xc09f43858b42))) (q (q (w 0x4844d0413f814e 0x166427981a08a13 0x13ce284838b0b2a 0x1182284c6d30cf5) (w 0x1c842bc446192ca 0x142c4b286868a17 0x2faa230c72308c2 0x233c3ab83a909b2)) (q (w 0x7ac0fc43a98ef6 0x7ae3bd845f119e 0x11c3918725024d 0x146c3c286530ade) (w 0x1b427c8d2e824f 0x3c469341f997c6 0x1d1428d81f9031a 0x1c9439181270ade)))) (q (q (q (w 0x2fb20fcc7850ca6 0x146c0fc854501e2 0x15bc32987850e8a 0x3d430740f1824e) (w 0x194c3a2812717da 0x7e63c2851b0ade 0x165c07a84290319 0x15bc32987850e8a)) (q (w 0x3c60fc80f1024e 0x3c402c84d904ed 0x194c3c2851b03f2 0x1c8c3928c6481e3) (w 0xf4c0d040f58ade 0xa2093c35507aa 0x2b1437440098012 0x9de0bf832283f3))) (q (q (w 0x150405a898b07b9 0x11b401443238a86 0xdee1bd874c87a7 0x1b6433d82231ab9) (w 0x96c0a3805a8447 0xd2e2e2834a84b7 0xf565e080370b25 0x121c24784630901)) (q (w 0x193424043dd8ac2 0x220405d88888853 0x117e540852f0b4e 0x1c7a231c64d18c5) (w 0xc1c438446d8b02 0x1c9c43a847d091f 0x21d42b6848e8a17 0x142c01e87271856)))))) (q (q (q (q (q (w 0x221a01ec721111a 0x15a43d4448f8512 0x195419982a70ada 0x6a4260850b9856) (w 0x2224247803d137a 0x2e8a01ec45f10f6 0x21e4444807313fe 0x260c5b0403d807a)) (q (w 0x252401f846a80e7 0x9fe1b6874704fe 0x307413f85090051 0xac42978b8d120a) (w 0xb5a13fc3e306da 0x15b404c845f9126 0x1b5c1f985410a8e 0xdb4393867b0cfe))) (q (q (w 0x202c10780730966 0xac44c08683075e 0xcfc2b6847687e7 0x2640b2845e88d7) (w 0x17542358543104a 0x1c9c392867b058a 0xf8c1b682b10586 0x83c03985090caa)) (q (w 0x40c2cc86831016 0xfcc158829d1b26 0xa761d789810966 0x20a45b885e90895) (w 0xcfc1f9857d053a 0x2ec43ae803d0586 0x2c346c981310996 0x83c03984b304fe)))) (q (q (q (w 0x260434183af1016 0x24a214ec2b11432 0x24b4014861108da 0x12cc13f8509053a) (w 0x202c6c9820f00e6 0x26041d78a190d06 0x79438f40738562 0x252a0f2c2b10c22)) (q (w 0xdb40f2892d183a 0x44205dc0bb0e46 0x9fe41681e580ba 0x229214ec3071505) (w 0x9fa1f9c8db0a16 0xee40c8880b011e 0x9fc39383f284ff 0x1e8c3f787d104da))) (q (q (w 0x6cc0d686250f66 0xf415881a90042 0x132c57089c700e6 0x1d3405d8bab0cca) (w 0x6ba13fcc9f06da 0x2f0427d8c7d0466 0x15c02c83d50b32 0x111c50482711b8a)) (q (w 0x2a7c2a1801b0ad2 0x9fc16d80990a8e 0x2ec158833f0056 0x12cc1b686831062) (w 0xc1c471401b993e 0xac454782db027e 0x22c20d7c52f06da 0x6bc0d481b30a16))))) (q (q (q (w 0x1ecc3d187ef0f86 0x2eac00d88391216 0x20c405d8073007a 0x1d342658ae1138e) (w 0x327c259866506da 0x6cc28588b28037 0x120c07941af8352 0x2c7445986550e4e)) (q (w 0x6c48681af151e 0x2ec039836d1062 0x2294183888e8037 0xb5a079c2c309ea) (w 0x11f407981af97e2 0xdb415887271856 0x2c4c00d80bb0aca 0xa2448940f380e6))) (q (q (w 0xb22039c0f300e6 0x19fc33d88cf09b6 0x83c64f88570d06 0x1c8c1fa83b91016) (w 0xdb43a383010e8a 0x1c9c07985650eba 0x6c03987890176 0x15941b682b1035e)) (q (w 0x6e11f801b0176 0x16045a381930979 0x85c084846680e7 0x21a401e880b1b26) (w 0x25f205dc01b108e 0xa62079c869108e 0x2a6a0d7c4111aae 0x2338036))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,15089733908562725355524),(4,9445872513349649653976),(5,42041886280965782456978485365628641383),(6,905329640121639065),(7,1121522765751042260),(8,4706088541220902511881684694409369),(9,596757225156414555084433989785),(10,139104932937947),(11,562985691240636436),(13,136897586749493),(14,279807698139001524460280422439),(18,13423149193),(19,1121524965176991913),(20,136904634491092),(21,129758144454851),(22,145140366901257),(23,1252017190694215698),(24,314470925933343371231345942597),(25,58829375463459),(26,9445818463006825767088),(27,1008928926440472734),(28,279807698138767307039261720580),(29,17115291237433247915540746219387142148),(30,68723436593169),(31,1121528813467279513),(32,986405429940093114),(33,13423018121),(35,11275534473),(36,1144042962574762087),(37,1035941177416278210),(40,46733002711075),(41,15089778950057228369924),(45,13691617436),(48,14315182367881767813124),(49,1139522868662984858),(50,69826572542026),(51,5050894465009030978569448900337857),(55,140754468823227),(56,139104932552885),(57,65965474822311260083556640471126163460),(58,9445746396066469241033),(59,1058448729051619482),(60,1085498367852109997),(61,864779649745649816),(62,7084405511049885106344),(63,616566986126437288467179774121),(64,13020446739),(72,138555177173206),(73,106663500800149),(74,534846318811117921241675260040),(75,873787398487720084),(79,4611938249146934468633),(82,10182836931263069331474),(83,10182981046451145187346),(84,873787398689071253),(85,873797844385079445),(86,959373384130699413),(87,959373384130732181),(88,959373385405841557),(89,571992890495377430),(91,76169411041232688092758165),(93,2535566147130806304988207738429484),(94,116558635663509),(95,8265105220905453994076),(99,864795044787560597),(100,1144019870952112191),(101,1121520015763841193),(102,119861130461267),(103,9298167939327275466772),(105,1135030266031161437),(106,968380584794800279),(107,67103352950434545473380504),(108,495455339820146730),(109,3800308533151081603113),(110,136904298897556),(112,1144037462735388731),(114,38386973733881741037731865),(116,75263934278727470022860936),(117,1153060607325020353),(118,309512818472886445774477508612),(120,9187564039926101573800),(121,614041835974208503625103327248),(122,75264192573685146551132296),(123,486447590541058127),(126,72241877984116177035141256),(139,873801142919995547),(140,62129655570479),(142,873801142920011931),(143,1837520880340107335),(145,986394983572717723),(146,75264524615074074403963049),(147,927844889882189994),(149,105556941905961),(153,41377109999037996752905982617736036521),(157,27808651428806301539606548),(158,72846082585455016682102953),(159,405662441885756638095698957451146920394773),(166,1182062007975449688065839053446145451065827346),(167,574473698252265855907775398024),(168,1270064574820999191),(172,75264524561030878875525273),(173,136904902926460),(174,53881573138485),(175,9445602263834016809135),(176,76773873942032803559751850),(178,338961285152716278373193213731963214831769),(183,572010485164269593),(187,210474893807931214330339803142),(188,8486367067301511233638),(196,1144028117624897718),(197,1008894837821505688),(198,9187564039926101622920),(199,1139541013624758421),(200,53881573171255),(206,1342132618984276011),(208,13825851550),(211,842268249215500451),(213,9372063014105919160488),(215,5192920851950603571354472107376816),(216,68726389317673),(219,10773132750418941878306),(220,65799017121358527802902271251141984295),(224,94569275629730),(225,495452587550990377),(226,3578961118364319547421),(229,138555110015085),(230,69825900961833),(232,62129319567395),(235,84566687701788347079669338729704894707868267897208836),(236,10847144907794660253730),(240,594280739175979851533096312884),(241,846777897163514024),(242,10404369007379052978194),(243,118761551470749),(244,136351656140851),(245,76473745650166571187478708),(246,1035927981531660455),(247,1035927981531652258),(249,1067471873238204571),(251,61662338072320388378099860),(252,76775645059171101783130275),(253,77378779596215884843425952),(254,8892389092256921264297),(255,9335119983615833448629),(260,1117024664688574502),(272,5192920838652308857113610638590108),(273,8892393622247377854620),(277,130306625151181),(278,1144050657680343103),(281,140196121632821),(282,1053937981793280162),(283,1541591888941272553707278082113540),(288,2039910),(289,11216124833512066236456),(290,62129789599789),(295,1144028117692047542),(297,1067456478330593434),(300,55617265986631460559954002),(301,112162870960277),(307,118761551634627),(308,252231819058356271),(310,737844302162181460226912567322),(311,129758144356522),(313,9445746397715535241369),(314,140204713009345),(315,77379554409009875885883551),(316,126456052408487),(317,139103993028781),(318,563012083211051081),(322,8892344059559786389657),(324,68727060521013),(325,18776927656597554358921924727409786884),(326,508967238213574701),(327,65289410719595254227607702),(328,11215908654132681343016),(329,11216124826914795126824),(330,1117025214377189577),(331,1751943140833026114),(333,13958435557536798704387263746931818500),(334,4685738737340367708182),(340,138555108851772),(341,243202733820328651448662172066333514453707729506713604),(342,1008921229322191048),(352,119988027662287466500734994),(354,132507192090782),(361,3136315825087289139237),(364,7896161336631128948789),(366,136352864313413),(367,132507192058014),(371,71335294236807156456661140),(373,571992890763812890),(376,3800475174583698645014),(379,60480052191279),(380,8301940162808614428822),(381,1121499673456353444),(382,534850852614991881575043637396),(383,102266796671027),(391,292768064330965014),(398,139103993036956),(399,139104932602043),(401,76473229033234569377570969),(403,959372836119945369),(410,1966192),(411,5132066190059984538305297040875673),(412,959378883769442473),(421,436899197338787871),(423,62129319632943),(424,128658296373316),(425,633897843965299301351253614749),(427,986394433884217503),(428,968380583385440407),(433,56630352240695),(436,10441091348295003054098),(439,72846451614928575923609761),(445,68725651283997),(447,309517352129172953714269405188),(448,1541621604640814286542195166150660),(450,563003285842599981),(453,103366643802266),(454,112162871140533),(459,1116976274834137143),(466,136353670561861),(467,15952379017738504635807383276040265762),(468,1139547610023633077),(470,69521130699098120485404728),(477,231),(478,572013782826934307),(480,4685725226541284319257),(484,292768064599400474),(485,113262651236535),(486,128657222770797),(487,1117024657506951275),(488,927847638929727662),(489,9187514497031665524889),(490,1008926727417217226),(491,869298094726267039),(492,9150422829050836254746),(493,70125113998057619821199513),(494,614084456107209328228954218632),(504,918840439003709588),(507,130303403532450),(508,1135043458425634908),(509,136903493329049),(510,1116998272918429749),(511,56630956286002),(512,963875881762914357),(518,1058449279075770522),(522,8264970106869923430552),(524,72846082535912671599263897),(526,1468216364308684869),(527,1459212463790161989),(529,1058467972921122978),(530,8892389109849510027427),(532,1117025214377189545),(533,1486237360290619461),(534,918840439607877786),(535,77380144655275690619691168),(541,16980582641),(542,869295345141883030),(543,1153060609002766549),(547,112163609419970),(548,1053968771004227622),(549,9371954898027645567016),(550,17780270328602092265278209970992627716),(553,139654890201328),(554,16913473776),(555,1468216364308684866),(557,136905305702619),(558,8634062633576015929516),(560,136905305702511),(561,77380144857966264375058601),(562,963883583378350274),(564,7969952763191696465961),(566,441403896880316443),(569,139104932815041),(570,8855500134100697309386),(571,554661822215587239718452134015),(572,16711630906),(573,72846562344929316084162736),(575,982954013269756257299236700164),(576,136355080093915),(577,9187564043775197585561),(580,1523770),(581,148379230773752369461927583727104236240900),(582,72846082585455016682127541),(588,932356736383549611),(590,10182981076687983411221),(591,72846488539946319787458718),(596,986402131136774339),(597,37782289553197740387778564),(601,15704498285),(602,616566986126455306164626792617),(605,118780540864369113610452996),(607,817073675336435017756311044138),(609,53332622811168),(611,6577430605),(612,123710025162926),(615,68725584076829),(617,8892393616748611903657),(618,77379554490087315307069596),(625,831929559901820997195992203296),(627,5192913425520880278843218493776024),(628,1747442839941873733),(629,9187564043776003055800),(630,2498859),(632,1062978718233215141),(633,120409141239962),(638,131405465510039),(655,2089281327771555914135819929124868),(656,2398355985748178935833),(665,2064508),(701,72846340749794557503545480),(715,9445854494552757969056),(745,1144052859925217494),(751,1116998272784769085),(762,53881774465043),(764,959372836052836505),(765,68725986992188),(783,58829576888370),(800,69519950026403812748853411),(807,572019282331656240),(821,118211795427476),(847,58337681405931763935813792),(855,138554573168874),(874,8301940156211544694937),(880,1062978720179642575),(881,864793395117137981),(890,563012082338439216),(891,76776087758510871064936572),(897,8892398120349648748704),(899,72846082666531905810735257),(916,9372081028507381432372),(928,6936804533558204604467),(938,1153060608599883932),(944,1121528811856863385),(945,7969853728537095381128),(946,76171182144862937220243660),(947,508966138702258250),(950,864790092890742843),(951,8781713157804248031390),(952,140204713058485),(955,129207717552335),(966,382838957366747161),(970,14351864145614343290884),(971,112162871017627),(972,14499438098204019703812),(973,1541621601013594069809542570573828),(974,14647012050793696116740),(975,14794586003383372529668),(977,14794631044877875544068),(978,15089787958356128956422),(981,14315015698961427202052),(982,14499483139698522718212),(983,14610163604140780027908),(984,14351972259497553444882),(985,14942204997467551956996),(986,3186987),(987,14351918195407746891782),(989,3219749),(990,72844901930781155104465056),(991,118211795820740),(992,3252501),(994,3350805),(998,3186971),(1001,68725181423645),(1002,1541621599501957116888347532460036),(1004,3219755),(1005,628946084324729675706699268298),(1010,1080990368768286794),(1011,3219787),(1014,170157302256692429612278710131862196502532),(1018,1116991667460038697),(1021,68727060471853),(1028,3187019),(1029,562984042241630250),(1035,130304208838818),(1038,130857655943341),(1043,117111143178397),(1046,1342130966160039973),(1051,3136239257296285614109),(1053,17613853160288775911932482322849480708),(1057,436900845263757333),(1058,4685936897923129614361),(1060,9187564034978299257016),(1061,139104395993276),(1063,563003285842649141),(1065,1144037465621446831),(1066,76775645059171102991573206),(1068,572013784102199369),(1070,7248633924),(1074,50583642480708),(1075,126452226678852),(1078,999919522189000811),(1087,21103076649220553042591711637287256068),(1089,4612122903329330618393),(1090,88255200699979741742301218),(1093,136354543116441),(1121,869298094726373546),(1127,136904298897604),(1145,572019281995685929),(1147,62129319616557),(1149,113811936993429),(1150,1053962722549907605),(1152,9445818456959444771017),(1153,38387195067786278404956185),(1190,9445854489604955480217),(1193,508967237542584389),(1196,128657827389637),(1202,1080992568865448047),(1205,1144046262788341919),(1212,1071986469458452675),(1213,14462598659850004201478),(1215,105563922063512),(1216,68726725025845),(1218,869299194237984922),(1219,1035932929870848162),(1220,139104395993269),(1221,139104127639708),(1223,77379554463061318086918296),(1224,698127765257805879),(1226,62129588461606),(1227,7382818854),(1228,9683451969334883844635356245950851693538835652626),(1229,3800308533151081578537),(1231,120409342337178),(1234,140754468577483),(1237,60480320782378),(1238,68726054101069),(1239,11476992165),(1240,62129789820970),(1241,1071985917487964323),(1242,69826169856038),(1243,3579091739247529959449),(1244,7248601124),(1245,53881774612516),(1248,1153060608667033781),(1249,54),(1250,6912770084),(1252,139101912703165),(1253,77380144655277889508679840),(1254,563003285440069652),(1255,118761551667395),(1257,68725651284027),(1258,1139515171880214682),(1260,9371950397727291392174),(1261,118761551667401),(1262,139104396091548),(1264,113262516822174),(1265,69826572509222),(1266,7382818886),(1267,69826572509254),(1269,140754468479157),(1270,5),(1271,572019282264203305),(1272,869297544769216676),(1273,68725986992133),(1274,77380144655278989020307616),(1275,508967238213574697),(1278,72241877839983394625495176),(1280,9445818456959042117839),(1281,50583239729188),(1282,1139516820946329748),(1284,13624737989),(1285,16980517057),(1286,1058468521871622306),(1287,136355617038435),(1288,14228742341),(1289,17780331217934466373546237974989029380),(1290,59380540809289),(1291,14351972229807048187922),(1292,68725651284021),(1293,8389484636),(1299,7584178244),(1300,4685765759488022167590),(1302,8389484604),(1303,7181344845),(1307,16980082797),(1308,68726725288021),(1309,139104396083425),(1310,68726658138172),(1311,68726054035529),(1313,1085498367852232860),(1314,508967238280945737),(1315,69827377897575),(1316,292766415130648598),(1317,69826169856070),(1318,9445872513348911407290),(1320,7181082669),(1321,16980475965),(1323,8892393622247377756318),(1324,50583239802953),(1326,436900847075991577),(1329,1144052860462170342),(1330,60480052191267),(1332,1139541013624791229),(1334,495452590436704297),(1337,71939756799786716026855506),(1339,65289853013548929068187684),(1340,292766964819337252),(1341,62129588461638),(1344,68725651234869),(1346,572019282264465481),(1347,6912884786),(1348,129758144053359),(1349,68727060938832),(1350,2398355985198423121945),(1351,270248416993779748),(1352,62129789739085),(1354,128656686538949),(1355,136350716567589),(1356,15705358435),(1358,255),(1361,7084401006900703273116),(1362,8892402629444485013660),(1366,571990141984759834),(1367,72846562326919315621159088),(1370,123156108107928),(1371,16711843924),(1373,8389402701),(1374,1736788),(1377,68726725288027),(1381,116560313409685),(1382,508967238213836873),(1383,671069333585567794),(1389,1117024664621342920),(1390,418867204697006109),(1392,68725986730013),(1394,1071986469458534605),(1395,139104396075233),(1396,132507057873052),(1399,65289410679062857581273236),(1401,77378373745326615895974041),(1404,8670956115125022998715),(1406,139104395731131),(1407,3578961118364319522841),(1409,959372835851509917),(1411,1117015867520950365),(1412,279255616248537126),(1413,1144037465285902431),(1415,15436791907),(1416,53332018872397),(1417,16711680064),(1419,16711860323),(1420,58830784970802),(1423,140754468823233),(1427,15121510078609214046209153087049875460),(1428,102265185853589),(1429,2039862),(1435,436899197338689561),(1437,572015983460802601),(1438,563003286044123209),(1439,118211795779737),(1441,118761551651016),(1442,65289853013548929068187689),(1443,14647124667723489001476),(1444,14351949740946371952644),(1445,1376296),(1450,382838407678042141),(1451,423388948615307290),(1452,68725181472797),(1454,8892344072205176938656),(1455,77379554359467530467483801),(1456,16712073328),(1457,59379332751396),(1458,68725986779165),(1463,16644915299),(1464,1947341606001797778061369811271684),(1467,17047691390),(1468,2080894),(1471,14499523693536048365572),(1473,1835104),(1474,118211795853513),(1477,1474612),(1478,563003285439995957),(1479,50583239565331),(1481,270246767524782099),(1482,2039815),(1483,382838407476576285),(1484,123159329726664),(1485,1801489334609272867),(1486,117111613096084),(1487,117270416530940167951876100),(1488,136903762026520),(1490,572010484292198432),(1491,1117021365884412015),(1493,8389042221),(1495,8389091373),(1501,91882531750312419407544360),(1502,98966449619093),(1503,130857723322443),(1504,14698496159),(1508,17),(1511,5503361059),(1513,71032472549158379721228440),(1514,306277763768557604),(1515,486421748863377444),(1516,1342104577746755623),(1517,118761551274137),(1518,104466155413658),(1521,1035945575865442501),(1525,139101912670389),(1528,14497259541),(1530,123709488275604),(1532,14698537114),(1533,1724175665335251888982071854546948),(1534,1751954682080706564),(1538,139103321989308),(1539,869299194237984938),(1540,1139516821349032106),(1547,2398355983549021437997),(1548,508967237542551600),(1549,68725584338964),(1550,68725584339004),(1555,8389140525),(1556,1062978720179380399),(1557,1121528812863496361),(1558,9187564039926101582008),(1559,5192893616666457123424463413010607),(1560,139103993340097),(1562,8634112172070324732031),(1567,130305551278274),(1568,123709353795737),(1570,436900846606229533),(1571,292768064330965030),(1575,9445818456959444754633),(1576,140754468823221),(1579,59928887050277),(1581,1062978718233223331),(1582,131405465313438),(1585,77380144857966264442167465),(1588,534854781291855223646099546248),(1591,14462751801482010001480),(1592,139104060276917),(1596,68726725025851),(1597,68725181521949),(1599,270246767659229204),(1601,126457461932231),(1602,70124486750212318741995656),(1604,60480052191273),(1610,1071986469458370723),(1611,139104060137653),(1614,571992890495377446),(1615,68726724976693),(1618,810737553594581141),(1629,131956429430987),(1630,35893517129199707563795977033854673032),(1631,7248601156),(1636,855786745148817573),(1637,8892393610151810646217),(1639,10404224894390134603803),(1650,14698406047),(1651,72845197051658138817970329),(1654,139104932946113),(1657,1013427027838517396),(1659,56629412667433),(1660,8670956121172873871555),(1663,103915929772194),(1664,9335137999664885350570),(1667,139104395993275),(1671,139101912670395),(1672,112163139592379),(1675,1067415241476546633),(1678,846777897163497635),(1679,1058467972921122988),(1680,112163139592373),(1681,9335137971623916118169),(1690,869298094726373530),(1697,118211795656857),(1699,119861129420883),(1700,981902372685652036),(1701,8892402629445357707420),(1702,128657558904986),(1707,1135019818724311220),(1710,8892402629446632571036),(1711,986391134141128853),(1715,139104060276923),(1721,76776124715054914449703099),(1722,1116994974249885788),(1729,860290344910356643),(1733,869298094457921700),(1734,139104060276929),(1737,562984042241630234),(1739,72846562344933714600403120),(1741,131407344656581),(1743,129758144225455),(1758,1116998272919437369),(1765,122608030015637),(1773,779216205366214819)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2466517 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x315a11fc82d1015 0x1d3464f82b100e6 0x7940ce407386da 0x4440a9880b1b26) (w 0xac4298809d0e3e 0x1f4c1b6874d193e 0xa2400d896c833b 0x9b42d3819c83cb)) (q (w 0x1f443e187ef027e 0x2eac5e787a30f66 0x132c00f803d0562 0xdb43a68137193e) (w 0x12cc332836d05b6 0x2e7a09fc2b1193e 0x4fc04d886917fa 0x7c00d803d0e3e))) (q (q (w 0x1d3409b8c9f0996 0x26e158836d05b6 0xf43e18bab0f45 0xdb43a68c9f0996) (w 0x68406a843c827f 0x16545fc8a57006e 0x253c2f4814b0056 0x40c2c08b710222)) (q (w 0x1eaa01bc7a30fa2 0x2fd44a140d58f62 0x1406a857d160e 0x1ecc3f7803704da) (w 0x23b448a88bb1756 0xc1c18883131266 0x14c4044813f014e 0xf425986650136)))) (q (q (q (w 0x26400f8a8f0036 0x327c265868303ca 0xdb416d874d026e 0x10c2bd40898562) (w 0x6bc0bf84d30342 0x26e15383cb082e 0x1a0c38686d70965 0x356289878b193e)) (q (w 0x1a0c24086e10965 0x1c4c15388ba827f 0x2ec4b382c50366 0x4fc4a785ad10fe) (w 0x1d3434184cb0492 0x8401e836d193e 0x21a426e806b0112 0x1e2c28980d50036))) (q (q (w 0x3562148a968177 0x28f209fc1b30111 0x1fac3d7826d0b5a 0x1c7c51f8b47164e) (w 0x6d40d683ff0c22 0x195c326892112be 0x3544a7813f1176 0xf41b682b110d2)) (q (w 0x4fe04480210036 0x1e7438f85290221 0x1e8c3d786250fa2 0x31740a5869b0042) (w 0x318c2698043040e 0x21a43c581a90d06 0x33ca0cec8bb054e 0x21a4010879d0836))))) (q (q (q (q (w 0x1f3c1e08110835f 0x26425c85ab035e 0x64c11e819d0e9e 0x23b455683b91016) (w 0x2e4c16b80a11266 0x2ec09f889f013e 0xac401e801b0112 0x185438f41af86da)) (q (w 0x1ebc5b8879d0b02 0x8f40ce874f035e 0x2ab41dc880b0326 0x224010803d11da) (w 0x21a409f80bb0bd2 0xb5c0508b93013e 0x6c44f836d0562 0x1e2c190809a813f))) (q (q (w 0x23b4183809e8137 0xb0c19f88bb0136 0x227c09f80bb0e8e 0x26e04481b30036) (w 0x1f4455681510539 0x132c124803d0f46 0x8464f836d0e9a 0x20401b409f8112)) (q (w 0x6b4516802b04da 0xc8410281dd0396 0xa9c38f809f11da 0x1fbc0d988bb0c4a) (w 0x3545c68ae10f66 0x227c58389550afa 0x840d4803d0562 0x132c04482490d06)))) (q (q (q (w 0x26c64f836d0e9a 0x6c4b6801b0e8e 0x54c11f402b8512 0x9b4047811100ba) (w 0x1e8c3e882b1145a 0xf401087b30fde 0x9241b6874d0996 0x88201bc089193e)) (q (w 0xc043c581870756 0x4c456e8955068e 0xb0c19f81290b6e 0x25b41b687470562) (w 0x1272047c01b0512 0xc5c16b871f0a62 0xac41dc81b30c4a 0x1fe43e180df07c6))) (q (q (w 0xf4015808f0f46 0xdb43a684cb0492 0x26e0448021193e 0x189403980370e3d) (w 0x1ebc00d88690562 0x2241248021007a 0x327c1b6874d0996 0x23c04d880b0326)) (q (w 0xac044836d0e9a 0x1c7c2c080368057 0x364c0c981310c4a 0xac448a83af1016) (w 0x327c1b6874d0112 0x8cc4ba801b0056 0x2ef4279402b8036 0xf60378a4c806f)))))) (q (q (q (q (q (w 0x1d2c0d4835f05f5 0x46c27940738c56 0x23e4ed805a8113 0x17ba04dc32513e1) (w 0x45c02d409f89c6 0xa9c1988ce68143 0x8340ef8cfe8177 0x251206ac4070416)) (q (w 0x318a00dc4790036 0x1e0458f41118cae 0x1ac0938160822f 0x129402d412780d2) (w 0x8c4114811d0226 0x292c210866e8227 0x286c24d411d8d8e 0x50c033898e8253))) (q (q (w 0x159428d859700ea 0x1d63c2802901ba 0xa42b2877b0011 0xa65ca88688013) (w 0x3760bd80d101f5 0x22ec4ba88f311d9 0x23b207dc96d12be 0x4c647f895f06c6)) (q (w 0x183209fc1e911fd 0x3fc0a1c6fb02ce 0x1e142b9832f129a 0x50c3a2415182fa) (w 0x5f43c2857301fe 0x3e405b83ac81ff 0x5f40b4816702c6 0x1ccc2b9802501d2)))) (q (q (q (w 0x3e43c2860881f3 0x5f40a880ff0602 0x94392843b0e42 0x1d8407840f98ae6) (w 0x360c1aa40ff807e 0x50e390872702c2 0xb120a8cd4b119d 0x3e6393872301f2)) (q (w 0x28220a9c019187d 0x58e2a385430ad2 0xa9c36c85690265 0x1fe03f8c2b0666) (w 0x2220bec27b00b5 0x15a400540898726 0x15a44ed8bea8017 0x1aa40f9400b8016))) (q (q (w 0x150450484750b32 0x10ec00a803d0e6e 0x563928723001e 0x6843b284ad0fb5) (w 0x1c8c57c83c5078e 0x24a01ec7210e4a 0x13644d985470952 0x11d41ea885509ee)) (q (w 0x16425385991a3e 0x1c8c0078721007a 0x5422a403d8e4a 0x4cc02189fc833b) (w 0x12d419982a70906 0x582099c6551856 0x214c1af86e3041e 0x4cc0398a2d01b2))))) (q (q (q (q (w 0x11240e788af10da 0x3c5958b770e4e 0x12449f8a99033a 0x544a283cd0e42) (w 0x1263918725127a 0x1664279814702c5 0x3c03c8d5d0236 0x1c42039c7250e46)) (q (w 0x2e6412687130e6a 0x4ce352881d0cf6 0x1a0c4a2876d0e95 0x1cec070870d00fe) (w 0x28242a088270e6e 0x1cc23c80151732 0x1c94391800f0e42 0x1240ce81331aba))) (q (q (w 0x1040a98a0c8267 0x4cc1ea85930cf2 0x1c94391800f00e6 0x2322020c049033a) (w 0x16c4138d5f0036 0x129c504867702c6 0x1c94391800f1782 0x12402082c5002a)) (q (w 0xb8c0704015833a 0x1c5c151825504ae 0x1c8439b873b0e7e 0x1c8c00784790a82) (w 0x16415686a50e4a 0x28240ce86d7002a 0xd7200ac0490082 0x19dc00a8121133e)))) (q (q (q (w 0x6740248041058a 0x12402086d707aa 0xf5200ac725033a 0xca4424401b952a) (w 0x1b8c01b85428083 0x12cc2b4874b06be 0x1c8c007801502b6 0x3f438a40378e4a)) (q (w 0x62c0fd81a10a22 0x38423c8d1106ae 0xa943c38c2b008e 0x15402c8721006e) (w 0x1c8c007856908ba 0x5422d86530e4a 0x1c4412e81a6806f 0x144422c84f90246))) (q (q (w 0x89466481a68093 0x12424284410246 0x93c0f6807d17ba 0x1c84393806d0a22) (w 0x1c94391800f0ad2 0x6c2a040498ca6 0x1d8407084890092 0x1c84393803702ca)) (q (w 0x116c329856908ba 0x1c94391800f002a 0x8940de81428037 0x110447e8093071a) (w 0x1642a085431a9a 0x1c8c007856908ba 0x10400a801b0e4a 0x542b4845b0036))))))) (q (q (q (q (q (q (w 0x6e3928723001e 0x15a419488490ba5 0x1c8c392800f002a 0x174a01bc72108e6) (w 0x3c00d872100fe 0x10623987250e46 0x13cc5de86530905 0x11e46888543007a)) (q (w 0x11cc01b804101c2 0x15a44ed801b0e42 0x1c94391800f002a 0x48467280b6806f) (w 0x38423c8073058a 0xdc00d87210876 0x3c00a85690a86 0x5f201ec7250e46))) (q (q (w 0x11a422540418112 0x2cac390872302f2 0xf42e9804103c2 0x6c3908b770e4e) (w 0x3c00a856913b6 0xf601b87250e46 0x15a4024cbf1002d 0x23244a289091656)) (q (w 0x1c940078015006e 0xcdc23b40738e46 0x1c9c01e80730082 0x276c00d872116ee) (w 0x1c8c00780150ad2 0x31c201ec0370e4a 0xc2c44c404183fe 0x71c15b82ed1626)))) (q (q (q (w 0x10946ed84790192 0x2e4058805b044e 0x2cac2a085430882 0x1043c8872707a6) (w 0x1c8401b801b13b6 0x196401e832d0e8a 0x1c8c00780150ad2 0x88c32040378e4a)) (q (w 0x16c5748227037a 0x150c22080b90162 0x10401b85d30a82 0x15a400d89db007a) (w 0x3c3908727002a 0x290a00ac7250e46 0x28240f38bc1058a 0x1594023818d17a6))) (q (q (w 0x3c467877717c6 0x352a00dc7250e46 0x6c5ed80ff01f2 0x1c8c0078565119e) (w 0xcb45e9401b8e4a 0xfc32a84eb00ea 0x1c8c00785650036 0x2422a401b8e4a)) (q (w 0x6e00a801b0e46 0x9c37b84b306a1 0x10c400487210e4e 0x3c00a88cf0036) (w 0x147a004c7250e46 0x2f24509400f9792 0x2f243d540158052 0x9e5e487ac8037))))) (q (q (q (q (w 0x14a01bcbc90f5d 0x2f243d9403d9792 0x1065e487a2807f 0x14e0148bc90f49) (w 0x1ce5e480290f6d 0x1d60148bc912f5 0x1e7203ec0290f29 0xa43cc40898052)) (q (w 0x2de014879e8127 0x12ea003c029000d 0xa45a440f99792 0x4ce0148b7e81fb) (w 0x2d1a0a1c0290fd9 0xa45fe41538052 0xa45e48b2682b7 0x58e014817682c3))) (q (q (w 0xa2a0b2cbc90701 0x11fa0bbc0291792 0x2f243cd41798052 0x6765e482368317) (w 0x69e5e4802906fd 0x6be0148bc917f5 0xee0148bc90075 0x1820decbc90535)) (q (w 0x2f240eb40619792 0x2f2401c41d78052 0xa45e480ec8073 0x2f24014844c81db) (w 0xa45e482aa83bb 0xa45e4848a83bf 0xa45e484aa83c3 0x7965e487d48053)))) (q (q (q (w 0xea079cbc901e5 0xf0417883bf0186 0x246c44c830d05da 0x299431e871b106a) (w 0x7aa061c1cf0c72 0xea43a98757031e 0x63e2b285430ef6 0x174a0f4c22b00b5)) (q (w 0x1c843928723031e 0x251400b88c8831f 0x33dc45740178876 0x24f448488c91856) (w 0x150c2188099002e 0x2cac39287230a82 0x22ba00bc18f0aca 0x1c940f5cc2b08d2))) (q (q (w 0x251446484011656 0x3d20f6c43b0e4a 0x146c0c68aaf09f2 0x1ae40a840f58ca6) (w 0x2ddc3928c89186a 0x15940f38b2b0e42 0x63c0788727002e 0x54639288af0e46)) (q (w 0x7ce32a832d09d5 0x5fc20280350bcd 0xe545ae84d503d2 0x2439087251a42) (w 0x15940f3818f0f0a 0x271421888ce806b 0xca401a82e30352 0x63c00b81f302a2)))))) (q (q (q (q (q (w 0x5e3928723127a 0x73c18481c31451 0x6a01ac6bf115e 0x75c4f1415180e6) (w 0x1afc38f85f51a92 0x249c41a80cd1282 0x63e30889091272 0x10ec4a285a70a69)) (q (w 0x249c0668439031e 0x1c845bb891b1272 0x1c9400480171656 0x169c52c418f83e2) (w 0xd44a0843b128a 0x1c845bb89391212 0x24066818f124e 0x246c3928b2b002e))) (q (q (w 0x1c94391893d0e4a 0x11e454c8190806b 0x2cac391807118a2 0x1c940048017019a) (w 0xabc464418f8ef6 0x70e0668a990e3e 0x70c03782ff150d 0x33459587270e46)) (q (w 0x9043928009002e 0x6a0c7c18f0ef6 0x3fc27341c380fa 0x1a0c1bb87290f0a) (w 0x1c8c2d387490e9a 0x63c01a87210e4a 0x3fe0c78725128a 0x194c078832d0e89)))) (q (q (q (w 0x2d82078c56f0f0a 0x3fc0788945148e 0x90401a8725031e 0x1c94484872116ee) (w 0x2adc00487251272 0x30b42294035802e 0x15cc07440f18652 0x3fe00b8ab681d3)) (q (w 0x3a601a872701d1 0x2400b80cd14b1 0x246c4a285a70e4a 0x3fc00487251272) (w 0x3c6390803501e2 0x1c8c45781250ba5 0x3c401a87210e4a 0x3fc06588ae81ff))) (q (q (w 0x1832065c0350e4a 0x3d403384f70816 0x194c28d8c2d031a 0x11c2e9856f0f12) (w 0xd439087250e46 0x174a023c0cb03e2 0x1c9439180470ec2 0xb62023c721006a)) (q (w 0x3a400b81f10e4a 0x32c02381f1004a 0x9639280f11192 0xc7c4f582ff0e3d) (w 0x2400b80cd0e4e 0x30c454c87890e4a 0x5e3918035004a 0x9638f8725162d))))) (q (q (q (q (w 0x1f9403e8a4509d1 0x14ac5328a270d0a 0x24e449e893f07fe 0x11845b088351276) (w 0x1c8c0128d4719da 0x1c9400480171656 0xdd40e240358876 0x26dc0b8802e808f)) (q (w 0x6c282859f0be2 0x1f405b87cb008e 0xc3c18181d3182e 0xffc29583b3193a) (w 0x24e449e89091282 0x19e46488351276 0x1c7a05bc0b70fa1 0x1c8c5958067161e))) (q (q (w 0x2400b8b0b16ee 0x10ec01a87210e4a 0x10ec393800a80cf 0x32e1af80e48017) (w 0x1a0c44c875b0616 0x2c35f891b148a 0x25043908b2b16ee 0x1c423c872507f6)) (q (w 0x24f449d8b130876 0x1c9400b872300ce 0x334012400b806a 0x2e39280090016) (w 0xadc23c80711191 0x1c94595800b055e 0xefc0ea82ec8017 0xf041c2874d0286)))) (q (q (q (w 0x226448d8307055e 0x20d4391893d01a6 0x2c4a28b2b1616 0x2449c80171276) (w 0x963908b770e4a 0x249c2b481ed0ba5 0x24e41618025166e 0x240698723127a)) (q (w 0x2c39080171276 0x19ea012c7251132 0x1d34341835f03c6 0x30c22486b90e92) (w 0x30ac42488af039e 0x34c391893d1656 0x1c845bb80170012 0x2324194800b128a))) (q (q (w 0x30a01ac725004a 0xb8c45789af1512 0x1a0c1e6835f00fe 0x2cac2bb87490e9a) (w 0x240698723127a 0x25143908b77002e 0x9446483290016 0x962033c0350e4a)) (q (w 0x15a40668927161e 0x34c391803500ce 0x2c4a280170012 0x1c9401288c90652) (w 0x1c940058090804b 0x2e840f54025804a 0x1c8c392893d1656 0x249a01ac02501be)))))))) (q (q (q (q (q (q (q (w 0x2322033c83501da 0x1d840338159006a 0x5c00480d31272 0x37c392800b128a) (w 0x1c9439185d3004a 0x33a012c7210016 0x1d341af82e50132 0x34c50c88c9065e)) (q (w 0x240128909002e 0xfec392800b128a 0x5c0698a191192 0x251400480251212) (w 0x34c05f87250016 0x9400487251616 0x2600b87210016 0x23b2005ca170035))) (q (q (w 0xda00bc8bb0fea 0x163c2c581530b46 0xd61e78966804b 0xe2a033c4b30e91) (w 0x6ec04d4071871a 0xd6230803480ff 0x1afc31b84e50ecd 0x5c40bb40918c32)) (q (w 0x30e3558cca817f 0x262a066c3991809 0x2c42a140cf97b6 0x396404801a81a7) (w 0x1a4025801903dd 0x84c0ee404b80d6 0xc344cd40e9842e 0x3c6361807481db)))) (q (q (q (w 0x144c28c82770341 0x77c20f40f59b2e 0x1d9c06c8a910de2 0xcc417e40ff8d76) (w 0x30c40704125816a 0x2e144e4414384ea 0x50e0a18125063a 0x13c40d28adb0409)) (q (w 0x110c26880ad0cfe 0x15042a184071392 0xcc458f8ced0eb6 0x564070848882b3) (w 0x9d46188ced1ae6 0x33b447f40e1819e 0x33b46b985590286 0x156406782751862))) (q (q (w 0x25d2070c55901c2 0x250a0a1c27519da 0x56650580e119da 0x100c32d8c850355) (w 0x1a0c143875b0736 0x141c35f8a450de6 0x25544b6892112be 0x33b46188a0b0086)) (q (w 0x50c0ac8b1f04ea 0x1afc68b8d7282b3 0x25544b6892112be 0x30c4505814302b2) (w 0x1d6a0a1c27519da 0xfc20acc1430732 0xce41fb41778172 0x5dc2a384470032))))) (q (q (q (q (w 0x5644c586a70172 0x28c0e141438286 0x4b42c4409d813a 0x24ba0acc5a90a6e) (w 0x1c7c291858500ca 0x17ba0bbc2b105d6 0x5d4014418d8b86 0x4b408740298bde)) (q (w 0x27cc014418f810a 0x20c17740298b62 0x696044880c8107 0x43a0d5c3b707d5) (w 0x5cc2f741c5856a 0x77e3c089c083bb 0x146428983cb0919 0xcc457941e38636))) (q (q (w 0x7b6212842283d7 0xbb20f7c00912bd 0x2c620eac1d50762 0x7ee49981f38a46) (w 0x1d9c07b849701fd 0x7fe00488ec81ff 0x150c22280af00b5 0x4d40b240af8a82)) (q (w 0x5961538418826b 0x18ac103c2cf0e95 0x2d7469083268417 0x150a110c1870ace) (w 0x273c069422385c2 0x1504268867e844b 0x9a02cc05903d2 0xc9420841e98d36)))) (q (q (q (w 0xf141e84233854e 0x128424c80a0846f 0x8bc11481130342 0x99c06940a18cf2) (w 0x2be13380ae81a7 0xba417283250381 0xf9c0fa41138706 0xb6501809f005a)) (q (w 0x104123824b0c5d 0x1c6429380a50f86 0x20a04fc5350a7a 0x244a74083810e) (w 0x7060138c6e810f 0x6c09b837505ad 0x6a09bc4c30bde 0xa8c13041f59522))) (q (q (w 0x125c24981c2847b 0x6ae0b881aa8387 0x6a11fcae500b5 0x25e42a042418f9a) (w 0x13ec27786068493 0x3fe53280fe8497 0x8d2077c0ef0829 0x3a433741a38346)) (q (w 0x167c2c540e98ce2 0x5cc05f4025804a 0x8d60b08024817f 0x259c08681090385) (w 0x436004884711fe 0x70a050c0a10cf5 0x244a1424d856a 0x23b41cb8914849f)))))) (q (q (q (q (q (w 0x90408742558012 0x16340aa8cce821f 0x80457741558b0e 0xf7445d87170156) (w 0xb414a8cf90ac2 0x204c3138431074a 0x1094013809f0f4e 0x5b41f284ff098a)) (q (w 0x234c3418379113e 0x1d3452e85ef0bda 0xa40438a190e92 0x12240ee88470dda) (w 0x2449985b113a6 0x234c0f684888053 0x24cc2d88a1913a6 0x170c04385c112e6))) (q (q (w 0x244aa8a9d16f2 0x25544b9824f0052 0x2454e83e30f1e 0xb600486608053) (w 0x1cca04fc0090cb5 0x2444f40ab8012 0x776004892082db 0x259a0f6c0090675)) (q (w 0x243c942018012 0x95e00489148483 0x283a12cc0090679 0x246b942618012) (w 0x9c60048d7484cf 0x298a13ac00907b1 0x241fe42778012 0x9fe00485de84f7)))) (q (q (q (w 0x72a116c0090459 0x2416e41cb8012 0xa2600483a4850f 0xaa2104c0090411) (w 0x241fc428b8012 0xa660048b6e852b 0x222a098c0090261 0x24079429b8012)) (q (w 0x4fe004813e81e7 0x5a07dc00901f5 0x246de40178012 0x7ee00481fa853b) (w 0xd12004c009174d 0x65c0a642a386c2 0x11c1f4808b0476 0x2cc5148275068a))) (q (q (w 0x2e2c12b81ff06c2 0xbfc14e84891706 0x115c2708bba8117 0x149409987f1100a) (w 0x27b455e8131003a 0x765bc81ef0d7e 0x259419a89b10401 0x65e2cd8086829b)) (q (w 0x7da13ac593010d 0x15ac09241f7864a 0x86010819c824b 0x4a011c023035d) (w 0xf5c09340138ca2 0x7e00f809c824f 0x10fa047c563011d 0x15c1a9409d8efe))))) (q (q (q (q (w 0x5662918158833b 0x6f206ac40301a9 0x13401c40018002 0x13625380868073) (w 0x21a0d7c4af010d 0x12b404341bd8bb6 0xaa62e78086854b 0x21a155c5d1010d)) (q (w 0x177404342ad8baa 0xb3e25180868593 0x21a090c121010d 0x454043411b8236) (w 0x48e0918086822b 0x21a16bc595010d 0x15f425b40878b32 0xb762be84b085b3))) (q (q (w 0x552050cc950141 0xacc00041558e3a 0xe602780388003 0x13e0c189dd0ea5) (w 0x60e0ff83091695 0xb862d3852314e5 0x201c04981d100a5 0xcd2029c457100a)) (q (w 0x432049c2010d0a 0x582086c489057a 0xf2400a82190a52 0x561d782b1068a) (w 0xac400a846d0791 0x1a3430989ed1716 0x95c24483af0d1e 0x1144213401596f2)))) (q (q (q (w 0x5840a980750866 0x19b410b82190216 0x9c3098345068e 0x746346868f006e) (w 0xaf61f682170525 0x162c085810902a1 0x42636586cd0cce 0x161c10c85290469)) (q (w 0x16141a642e38ce6 0x43438f42f18e3a 0x1c741a6410d8b12 0x9c03a810b0b1e) (w 0x19a433381090b46 0x4262e186cb0d9a 0x2fac0ee82d90185 0x1d400a81d109ba))) (q (q (w 0x106c08583430682 0x8d4012875b004e 0xb8c10b82190b46 0x24c30986830ce6) (w 0x1a3c084833f0396 0x170c4f682010d1a 0x2de412b83af1706 0xd7c1a44015953a)) (q (w 0xbc408685830eb6 0x184c34180150cda 0x170c0e582010d1e 0x95c1d7833f1706) (w 0x6aa00aca9d16f2 0x11c013807514a6 0x2e2c397827a8187 0x95c4f68b8b0186))))))) (q (q (q (q (q (q (w 0x2e0c5bc8683192e 0x30c397822c8187 0x54244868f0d1a 0x2436581cb157a) (w 0x80454e8b790d9a 0xfb409582928187 0x1d41db81710356 0x9c1af8b8b0fe6)) (q (w 0x168c3ad8c97007e 0x542084c25713da 0x782085c17302e2 0x1a144f686830212) (w 0x72c100868f0d1a 0x2a745bc85c304ae 0x2af400a84891706 0x2e14687835a8213))) (q (q (w 0x19cc081820f049e 0x17c428081dd0b16 0x43610084950b86 0x4342958173021d) (w 0x12244f685870b16 0x8042e1849500be 0xb6c18880a680bf 0xc159819305aa)) (q (w 0x2e2c3e187ef0436 0x325c020803f06be 0x19cc02f85a30eb6 0x27b43418109092a) (w 0x804347868d0c26 0x2e0c54e8b7904ae 0x72c55e80150912 0x71438f405f8186)))) (q (q (q (w 0x19cc10a8153004a 0x93438f402580ba 0x184c012857f179e 0xdc5c587d10b46) (w 0x27b42d18c970082 0x2de42e184890402 0x95c52e8b82804b 0x4360a980368213)) (q (w 0xa740ae8001008e 0x7fc12b89ed1716 0x93a087cc970003 0x184c087812b8e62) (w 0x95c1da84890402 0x17c0128a5d16f2 0x1a0c2e180150186 0x2de4347868d1706))) (q (q (w 0x72c55e8201153a 0x2bfc5c1401584ae 0x4ac11640259716 0xfaa012c257004a) (w 0x2164116829d0216 0x98c39681ef0e62 0x9d40de82c90342 0x2e142a081dd1412)) (q (w 0x184c5c189ed0ab2 0x276a02fc25716f2 0xa7463f40c38ad6 0x93a085cb8b03fe) (w 0x343c012816d00be 0x1d6c1af8201192e 0x43e4c88086804b 0x31c423d81411545))))) (q (q (q (q (w 0x13445048d9b05ae 0x23ec16b414192b2 0x21a0a8c959152a 0x270a0e2c2751b96) (w 0x12241af8103155a 0xb5c2a4824e83a3 0x7140a8854103a2 0x43c4e1415196f2)) (q (w 0x5442a385430282 0x1d6c1af80250912 0x1a3c3468683002a 0x80454e8b790126) (w 0x72c50581cb157a 0x4ac09f40158126 0x74c0cf4025867e 0x8640a8c1ad0283))) (q (q (w 0x2ec085419f8c26 0x27940e3803b03ba 0x4140b68217132e 0xdac556878d068a) (w 0x67c07e801f0036 0x27b45c58b3b1696 0xee438f868f0d1a 0x7fc30985f50c3e)) (q (w 0xee5328162803f 0xd120a0c2190281 0x6c1b28173057a 0x50409980fd0fe2) (w 0x77c12b8c890076 0xee438f801f0586 0x7bc004812b03fe 0x2de43098b8313da)))) (q (q (q (w 0x24c54e8015004a 0x1a14346868f0396 0x95a00fc6830402 0x3f40ef801b188a) (w 0x1a0c5c189ed0e3e 0xee452983448077 0x184c341803b0432 0xee0ff868f0d1a)) (q (w 0x52c5cb800b0699 0x724584400b85be 0x5060ff8b4b002e 0x29e20cfc78108c5) (w 0x5040cf825706c2 0x6b40c885230016 0x184c4f680030432 0xe5c581ff0772))) (q (q (w 0x7fc1dc82a304ad 0xd141b5801a8017 0x27b430f85f500fa 0x2e2c0ff83b90c26) (w 0xbc17a41418006 0x1e34182810503b2 0x6c1b58b55155a 0x4cc07e87c70fc2)) (q (w 0x50410b871f0a4e 0xee401d8b8b0006 0x184c4f6868303fe 0x18cc5bc868f0d1a) (w 0x14ec3138b968007 0x1e043a9403b8146 0x682082c3af04ae 0xa0a0c2c9037a)))))) (q (q (q (q (q (w 0x54012801f0e5e 0x8040e58093153a 0x12fc1b280e48007 0x864079401f868a) (w 0x187c293801f042e 0xebc1dd80090e3e 0x184c4f681df04ae 0x17242e180250402)) (q (w 0x7e5bc8b830b8e 0x3cc01381ad172d 0x149c072c9ed00ea 0x184c366871f0c3e) (w 0x2e5c0d68132833f 0xee07c80270076 0x12fa0e3c36b0689 0x14940e3803d1022))) (q (q (w 0x1d410b871f0c26 0x2e2c082819f0076 0x170c2e485c7003e 0x27b434180250006) (w 0x1a3c34686131706 0x2a745bc80930396 0x1c7a001c0150402 0x6e200fc2010c26)) (q (w 0x27b44cb81d30112 0x149c30981f30d1e 0x139452540258a4a 0x2243f58bd91356) (w 0x7bc10089ed03a6 0x2de429285270012 0x8043478025132e 0xeec00481ef0006)))) (q (q (q (w 0x5400f8a9d16f2 0x325c5c5401f9386 0x1a40d18126804b 0xd6c1c581a28077) (w 0x1a61dd81ee807b 0x72c00180250911 0x8c29c40038d06 0x965c185370b66)) (q (w 0xb1c051802317a9 0xad401282cb059a 0x80434780030566 0xe00f871d002a) (w 0x5638e85c30b11 0xbb200fc0bd0079 0x73c0ff82570306 0x2d2c3ae81ff045a))) (q (q (w 0x72c51d8092804b 0x2de201ec0030d06 0xc1c0b64093953a 0x48415682d6820b) (w 0x67e2a9824e824f 0xb5a0d1c3550911 0x46c04341b98246 0x7263c1860e838f)) (q (w 0x1b4288849f0021 0x4a0e5c657054e 0xa9c14080110db6 0x121a0e8c0bb0cae) (w 0x2b2c0438a111976 0x182080c5610202 0x1cb4232406180fa 0x76603682830c8e))))) (q (q (q (q (w 0x9d20efc04d04e9 0xb5a0f0c2a50556 0xa9433c41f38236 0x7ae1ce81ea842b) (w 0x85e150825f16bd 0x16a10dc561051d 0x1e0c0e4819d09ae 0x2a40d78086833b)) (q (w 0x2a608d840d0292 0x85c35984d70391 0x1a7c35b41498f06 0x182430380d50a2a) (w 0x31a43b181670ca2 0x1140c3857105f2 0xeec13b40d58e5a 0x2542a682d682cf))) (q (q (w 0x93c2b0821b0202 0x4940c080450152 0x148c5438068812b 0x49455e8095055e) (w 0x2e2c180898b14d2 0xa7400b81ff02ce 0x6b40d2842a812b 0x24465f862b00ca)) (q (w 0x1494127872d03de 0x2172080c9ed0a4e 0x6962a081258862 0x1a0c0808abd0ad6) (w 0x46411d80fe835b 0x193c39681ef029a 0x6b4291824f144e 0x80401a829902ba)))) (q (q (q (w 0x1a0c0ff8b83012a 0x11bc19a8b8b13da 0x524357409596f2 0x35413b40ff830e) (w 0x2542b880ff1862 0x25600b829d0602 0x25206ac61103dd 0xb4c5b14095953a)) (q (w 0x52639682768233 0x4620a6c6a90339 0xa640708abd0512 0x2e2c15786830e3e) (w 0x93c04a81dd03fe 0x93c54e8149053a 0x93c54e81488233 0x157c0a680fe8293))) (q (q (w 0xd452240ff830e 0x2e0c54e8b790d06 0x5c127814901fe 0x2540ee8335053a) (w 0x536144862881ff 0x1c640a480ff01c2 0x254341829d0232 0x81c3184095849e)) (q (w 0x7fc0828b8a81c3 0x41639681ee81ff 0x195c642825d0419 0x1e040f54119808a) (w 0x2cfa0a4c2a713ba 0xa9c08c82890862 0xa7400b80ff012a 0x7ba0cec24f0602))))))))) (q (q (q (q (q (q (q (q (w 0x33fc00c81d9197e 0x2a741f089e1040a 0x34440b485130dfe 0x1a0c5ae87030c1e) (w 0x1e2c14281870232 0x67414d82a70832 0xc0414e8017012a 0x2174100411981fe)) (q (w 0x2a20b4c19d0d06 0xd7c1b684891586 0x5a457481810e96 0x2e0c2998b8b0d06) (w 0x3fc04a81490232 0x72a04ac29d002e 0x1bd2009c01300d6 0x7943f8805d0522))) (q (q (w 0x37c0f88b3d004e 0xcd40ee8b8313da 0x14cc19a83e30ff6 0x1a5c34c81e480bb) (w 0x1742f585c90e92 0xcd44f680df07c6 0x14cc5708b830a66 0x1b14078405d9706)) (q (w 0x30a410a81a080d7 0x1afc03581ef0296 0x122454586b9006a 0x2e0c28385330056) (w 0x9a054c33503ba 0x16d42d080a90ff6 0x14cc4f68ae10be2 0xcd40ee8b830a0e)))) (q (q (q (w 0x1a6464f84888153 0x16d416b80270142 0x10b2078c9ed0b6e 0x2a0424480a1046e) (w 0x19e4152804d01e2 0xcd435c803500d6 0x1ae2e485c30b82 0x1ac19a827d03b9)) (q (w 0x5c5c1805d0152 0x2e2c04a80ff053a 0x93a02ecb790a66 0x159c61486070992) (w 0x38410582890532 0x13fc3a5836d0912 0x1a4437785330d22 0xcd45c5809504ee))) (q (q (w 0xa7402e81870a66 0x1afc034405d81fe 0xcd45bc805d00d3 0x13b410e405d953a) (w 0xf413282910cca 0x1ae37786f3048a 0x174054c0950ea5 0x3c61a7818a81c3)) (q (w 0x3c42d789530a79 0xd341a2812f05a2 0x3064122806b157a 0x1bbc01e814314ca) (w 0x7c414e83e30772 0x2e2c15789ed002e 0x141c0f786bf03fe 0x99c244406b83ba))))) (q (q (q (q (w 0x3843c18b8300d6 0x17419a8095053a 0x1761dd8a9d16f2 0x86a035c72b16f1) (w 0x1162b08045197a 0x2e1402284090eb5 0x254180824f00ae 0x2a407f801700ba)) (q (w 0x148c5434045853a 0xa740228d8c80af 0x1d740b34045812a 0x68a022c093008a) (w 0x1e042998cff0056 0xf6c13c81db130e 0x74405d81110022 0x25407f80130cae))) (q (q (w 0xa7402282a71716 0x18641054011802e 0x7bc01e82011716 0x4c57e85328027) (w 0x14ca009c045053a 0xac022829d1416 0x1cb45c580130912 0x1762d0828a8027)) (q (w 0x24e5c185330592 0x24c0b5805d0241 0x122411b840f06be 0x1b5c015817b01a2) (w 0x45c5c18533058a 0x1c7c532810c80bb 0x24e56186110d36 0x1b44054c21f02a1)))) (q (q (q (w 0xdc04987ef02a6 0x184438f884f007e 0x6d43154093855e 0x184455d80930d3a) (w 0x24e29989ed099e 0x19e205dc6d105ed 0xa244e640d1835e 0x25c04c80ad157a)) (q (w 0x122464a83590246 0x445c580ff0056 0xa7402281170a66 0x174049809501a2) (w 0xa9c5c581ff1706 0x7bc08b866516f2 0x3fc02280130e5a 0x176180829d002e))) (q (q (w 0x96c02586fb0409 0x3742a887071aae 0x1b5c27e85d9078e 0xa140b282a7058a) (w 0xac244404b8abe 0x14646888b8b012f 0x1740b2804b1b2e 0x4c08b85330e5a)) (q (w 0xa9c04a80ff0602 0x4400b829d008a 0x4e12780118e56 0x46c0688aa50245) (w 0x1160508984802f 0x10a025cd1d0161 0x17610182050cae 0x9d204ac2610cf5)))))) (q (q (q (q (q (w 0x26943cb40a1854a 0x1d5c12f827505ae 0x10440d40b18ea6 0x28540ee40d18b7e) (w 0x51c3ad40dd957a 0x1acc070c05b0a86 0x29e04180a681e3 0x95407fcd43049d)) (q (w 0x9043ab410d8256 0x1d5c4ee82408223 0x4661628d00822f 0x277405c81250a8d) (w 0x5d41f5835f0eb6 0xf41008d4302da 0x4345c181ff0766 0x4be4c4824f04ae))) (q (q (w 0x12240b980e9021d 0xd7c1c783eb0356 0x1d5c5c183b313da 0x1d7414c810d0482) (w 0x95c0328491007a 0xd419a820103fe 0x154c0d240e9825e 0x3a4127803d0402)) (q (w 0x1222035c24f00d6 0x5b464b875b0196 0x2e0c3508257021a 0x1dc45bc806b15ce) (w 0x2a7412040cb81fe 0x3a6065806b18a2 0x92a07fcbf5049d 0x1cb40fc896b00f6)))) (q (q (q (w 0x15041128a090cf2 0x2fac063824f0aa6 0x2e418e898b071e 0x3a43b980cb01fe) (w 0x96203dc06b18a2 0x2e417482e50376 0xe8404740c7863a 0x158c06980c7073e)) (q (w 0x310403580e900f6 0x89402d406b81d2 0x1ae095806a80f7 0x1d6a063c117192d) (w 0xb5a065c11113ba 0x2e72074c08712b2 0x289c10040ff977a 0x53c5a5410d866a))) (q (q (w 0x1cb40f7809f01b6 0x4c61f8019102e 0x665c581ff0086 0x643ad835f0a41) (w 0x5b40ff825703da 0x154c2a0806b1716 0x27200cc22d049e 0x6600c824f0aa6)) (q (w 0x2ba021cbbd01d1 0x15618e840d00aa 0x51c1c88ca5015d 0x1d6a02acbbd00aa) (w 0x27668780f104a6 0x27404fca8d0911 0x15404f409d970a 0x93c5fa8bbd013a))))) (q (q (q (q (w 0x7fc116816d1716 0x642b1806b04ae 0x183c0a2884a80ab 0x1543bf851b131e) (w 0x16200cc0190ac6 0x2d0c13a40558462 0x19fa04ec2a900b3 0xe8c128809f9412)) (q (w 0x93c0928b3e815f 0x111a06dc201007a 0x2cfc05a80ad00aa 0x159c191824f0cd6) (w 0xc744c580ae80ab 0x93c3358b3f016a 0x6403580db00aa 0x30c0678d6680ab))) (q (q (w 0xb5c4b58b28815f 0x9bc16e82a90e5a 0x262c113867f0cf6 0x2e1402d8567015e) (w 0x1efc22080ad016a 0x1efc218810d0cd6 0x2b602a8019049e 0x1dfc28d804f0c1d)) (q (w 0x642b38055015a 0xb1200cc12b153a 0x21c00bc0170242 0x156407f404f809a) (w 0x15602c82d704ea 0x1662f784c301a1 0x464350804d1acd 0x2b6037822f0482)))) (q (q (q (w 0x18ba057c47110b9 0x151c02c8431036a 0x2bc07380991086 0x14bc18881750be6) (w 0x6d425c805e80b3 0x32c317835f1a1e 0x19ac59f80b50862 0x5b202fc06b1716)) (q (w 0xa645c1805f00b2 0x7745c5803d0402 0x17043a389ed04ae 0x1541648141015a) (w 0x15600c824f00d6 0x4dc1f7826900e5 0x3142908373174a 0x7fc11682af0166))) (q (q (w 0x5d418885c313da 0x1660b6873104ae 0x1ac5c581dd049e 0x17e02a80191706) (w 0x124c281859f0999 0xabc60b8001086e 0x95c00981ff045a 0x17c06f87311716)) (q (w 0xf410082991706 0x1ac00c852f03ba 0x77202fc055049e 0x2e0c0358b8b00b2) (w 0x92404040598032 0x6c130815b192a 0x305c4f6852f0002 0x2e2c0ff8047055e))))))) (q (q (q (q (q (q (w 0x8f2000c01304ae 0x2d1453b8b4b0352 0x343c0708229012a 0x8b415780010972) (w 0x904350801303fe 0x645c18b8b00de 0x17c02c855901be 0x1cc4127806b00aa)) (q (w 0x19aa000cb79049e 0xd84290816d159e 0x95c5c5848903fe 0x400982ff0192) (w 0x93c398806b049e 0x15639880128003 0x150c68780b50195 0x150a02cc56b0186))) (q (q (w 0x1ac02c87bf0086 0x1cc40ff40438aaa 0x74c0e1866e80b3 0x14ac39681ef0012) (w 0xabc64e815d182e 0x4c11681ff008e 0xf45c5825713da 0xa6402187310402)) (q (w 0x93c00c8b8300d6 0x1a843ad40438002 0x343c021806f0482 0x400c824f170a) (w 0x1cc4085401996f2 0x12241b085430132 0x1ac5c582570032 0x2a74000824f0aaa)))) (q (q (q (w 0x6615482748003 0x80401e828710b9 0x62021c001157a 0x7ec3b380478922) (w 0x13408d817c80bf 0x1ae154801905ae 0x16c0dc811b0819 0x9d402681af1a1e)) (q (w 0x48416b40818552 0xab40d040ad8342 0x640268c70815f 0x2d63418cbe8167) (w 0x1cc409f40c3992e 0x1a0c05985230e3e 0xa1c02180c3197e 0x18441278001157a))) (q (q (w 0x1dba061c3bb03de 0x68409183550506 0x6bc1c882290242 0x20415482d70142) (w 0x75c29d40198032 0x265c15a82cd0366 0x1afc291871f1376 0x2d400c40818c22)) (q (w 0xb5c08182eb0912 0x30c5c580810552 0x27b402183bb03de 0xcd45bc81dd04ae) (w 0x93c0008abd050e 0xa343ec8bd88033 0x115c40282090ce2 0x7bc0488a4b023a))))) (q (q (q (q (w 0xcfc23782570402 0x1cb44b28a99066a 0x2de401e8019049e 0x137c0c983a68087) (w 0x18ac4d886ef051a 0xb0c03289ef145e 0x80401e846f0bd2 0xa6401a8abd066a)) (q (w 0x400c8b7904ae 0x1940bb80468103 0xa6424480811716 0x95c1008b79066a) (w 0x10e0008043049e 0x11e12a86d50305 0x1961f7824307d5 0x2062e584e50b0d))) (q (q (w 0x30e5bc86bf0209 0x14c3eb84351109 0x18a2029c61100e6 0xc4210810700c2) (w 0x14c2e6858716ae 0x75c01c82af0102 0x278c532871f0bea 0x184447980bb13ce)) (q (w 0x148c06183bb03de 0x10c127846f00d6 0x2de412b89ed0032 0x7fc0008abd066a) (w 0x113c154855080a7 0x29244f385230182 0x1cb40f786110e3e 0x7fc0298489027e)))) (q (q (q (w 0x95c00c824f0ab6 0x455e833516f2 0x1c7a029c24f0e62 0x325c3088523027e) (w 0x1cb44c581ef0166 0x10c00c8011008e 0x455e8257049e 0x46127873100a6)) (q (w 0xaa405840199a0e 0x4fc12781fb0efe 0x441dd81ef0032 0x4457382010002) (w 0xe3c06340118256 0xdd409d40198022 0x6dc5ec842b0146 0x1f643f3802701f2))) (q (q (w 0x107405f88050f76 0x27dc378828d0326 0x29ec4ca80d90ece 0x24442e8a2f0c56) (w 0x2e0c12b89ed159a 0xf40008abd066a 0x18640088b79006a 0x10e10083bb03de)) (q (w 0x11e19a806916f1 0xd14548826b01c9 0x149429388f713c6 0xebc15883610e3e) (w 0x9043aa40538c22 0x7cc68780430022 0x2e2c029848903be 0x170c2e385c918a2)))))) (q (q (q (q (q (w 0x10c1208b790b82 0xcd40088b8304ae 0x7bc0238001157a 0x90403740538776) (w 0x22a030c0430022 0x18424483af0e62 0x19941208b7918a2 0x93c00882570086)) (q (w 0x4b4210883a80c3 0x2a4401c81990102 0x278c4f3853b0b0e 0x2a1c00a808d0062) (w 0x14c030859d0a46 0x27b4021866516f2 0x2af419a80111706 0xeec0f780470002))) (q (q (w 0x14dc0c78b568063 0x10e1958d228073 0x83c1ad811b0031 0x1c7c09f80d9071e) (w 0x7bc004824f0e62 0xc10082990776 0x7fa00cc01116f2 0x645c5873102ba)) (q (w 0x1fc200cc299049e 0x75403281d30266 0x5b412a817505da 0x7fc38e825713da) (w 0x8640b189b8808f 0xb0c02184890426 0xbc0b880648087 0x74c09987c70fe2)))) (q (q (q (w 0x4c1878c4703aa 0x11c06f80431716 0x7fc0128c8901b2 0x27b401886ed045a) (w 0x2de40088b8304ae 0x455e85270e3a 0x7bc00c824f0e62 0x4400183bb0012)) (q (w 0x63a00ccb790402 0x14dc3e78b570696 0x27b40ff819102f2 0x148c5bc85c304ae) (w 0x2e0c55e872f0b3a 0x3ca012c0010022 0x10d40e0819b0422 0x3dc06c834b0bda))) (q (q (w 0x5640468b110a6a 0x2458c8a15002a 0x170c10089ed03de 0x1bb4012859d0a46) (w 0xa64018800304ae 0x455e801916f2 0xe2001c0111706 0x1a8464b40158a46)) (q (w 0x963508c708033 0x1343ad835f021d 0x1a8400c8489004a 0x7fc5bc80310006) (w 0x1a8400b82d68033 0x18c6cf89d8804b 0xc43508017004a 0xc350804f0006))))) (q (q (q (q (w 0x17d44cc40258062 0x29e441b8c17155a 0xd84005820f012a 0x4c15780250912) (w 0x8b40ff80191716 0xc400186a10cca 0x455e8b7904ae 0x20c1b4400b8256)) (q (w 0x148c0ac8537002a 0x26418082e48033 0xf7c0a585370032 0x42408189d50716) (w 0x1674291838f0b12 0x8b40ff84890b86 0xb0c5c18b79157a 0x6600580110002))) (q (q (w 0x961308bbf0b0d 0x170c2ce852302ba 0x2de455e81ff1716 0x940c8402f9706) (w 0x7fc2e1859d0a46 0x645c18b79157a 0x1a840088001005e 0x6600580310006)) (q (w 0x126c05287c51021 0x42421a808509be 0x14d45888b570b0e 0x19942f681590a6e) (w 0x16742e182c30006 0x148c5bc80111706 0xe0058001157a 0x10d45e780b70029)))) (q (q (q (w 0xd2c5c785230a6a 0x562ce85c3067e 0xac439780d50e3d 0x2e0c4f680150912) (w 0x2af42918b791716 0x2c00c800304ae 0x654e80010022 0x1e0c0754003819a)) (q (w 0x2e1419c400b8002 0x8dc60440118002 0xc740e382a50cea 0x5600083890eb6) (w 0x9d416b8c8301ad 0x27c400f8a048033 0x2b200fc0010732 0x2d2012c1410142))) (q (q (w 0x27243df875b0862 0x50c017c001170a 0xc6000872d03de 0x23dc5aa80fd03e9) (w 0xee417681d30e3e 0x184402b80150912 0x1afc1578b8313da 0x1cb419a8b7903de)) (q (w 0x2af45c5801303fe 0x772018c7310062 0xe65c18335150a 0x80439681ef005e) (w 0x572017c03116f2 0x1cb40f780570202 0xf45c581ff055e 0x8040178abd0532)))))))) (q (q (q (q (q (w 0x1cc419a8b790062 0x154c005402f8e56 0xabc02f400b805e 0xf45c5833503fe) (w 0x2c0f7802f0402 0x4618872d0e62 0xe001800b805e 0x1afc0ee8a371489)) (q (w 0x41cc8a9d16f2 0x1d02017c1ef066a 0x72018c0570b3a 0x29942928007023e) (w 0x1c7c2fa89e713c6 0x27b40ff813f0176 0x7bc30886bf157a 0x54003c73116f2))) (q (q (w 0x7bc017846f0062 0x7c41f18abd0e5a 0xc5c18325066a 0x40058399153a) (w 0x1cb40088142802b 0x560058001002a 0x3400f872d000d 0x7c41f18a4503ba)) (q (w 0xc5c18325066a 0x2a745bc8035007a 0x1e00a80010016 0x80400380110071) (w 0x2a740018b79002a 0x282c00040038016 0x3ea001c24f0006 0x282c09580030776)))) (q (q (q (w 0x104a000ca9d0002 0xe11b81a102fe 0x2404307836f0991 0x25fa003c55b0a36) (w 0x240430382d70f16 0x2e154855b0a36 0x4608d8ae9002d 0x93c5c582af00b1)) (q (w 0xdf40da8bd6802b 0x22200ec69d002f 0x149c292803700a2 0x2e2c3e989ed150e) (w 0x42998611135a 0x45c58533003a 0xeec55e81ef002a 0x540958012802b))) (q (q (w 0x5614f81a08027 0x763c58c2f0991 0x52003c78b000d 0xb14386870f0a26) (w 0x6200ac02d0f16 0xaa41398c4f0e62 0x7438140198aa6 0x154c5748185070e)) (q (w 0x1d2c123862a803b 0xa940cb401f8d3a 0xbe351804e805b 0x2a2018c011085a) (w 0xdc01f81530fde 0x6201ac2af0c22 0x1a740f440198f16 0x2e2c04b85328073))))) (q (q (q (q (w 0x6f401640438002 0xb60188011046e 0x19945bc809300b1 0x10c01680011706) (w 0x2f6433840319716 0x12443374047936a 0x1fbc023404f84ea 0x2aec5708047807e)) (q (w 0x240158a510c22 0x18cc018803d0402 0x2e0c5c5853313da 0x14ca018c00116f2) (w 0x413b40518002 0x15e000829480a7 0x412000c0010051 0x1cb402940298062))) (q (q (w 0xa612780290063 0x8b40858aff014d 0x94008807703fe 0x286402085a10f86) (w 0x14bc5d58abb15c2 0x9fc12b8b8b13da 0xf44c0405980a2 0x2e2c009804300b2)) (q (w 0x2e0c014805104ae 0xeec0294029849e 0x62014ca9d0052 0xd438f40438e5a) (w 0x7fc15780bb006b 0x27b42d6802b0e62 0x14434d869d0cca 0x14202cc1ef0c22)))) (q (q (q (w 0x184401a405f84e2 0x133c01ac0bb055e 0x7bc332805113da 0x17c39881ff067e) (w 0x1a6c34e8b8b00b2 0x14434883350086 0x16639680130052 0xd2015c02b00a1)) (q (w 0x1444f685ab0b5a 0x1cc40ff87490cca 0xac028801703de 0xa45c580430e5a) (w 0x2de401880590026 0x1440d38200802f 0x14bc5c589ed0bd2 0x93c00b80130052))) (q (q (w 0x1b436b80f4802f 0x7fc2a980488057 0x4c398825700a2 0x4e5c580170052) (w 0x93a00bc079047d 0x1822009ca9d0026 0x17640bf878b0aa6 0x93c02a80128053)) (w 0x49c0f081a08027 0x5843da826c8063 0xd62d585ad0036 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1085496717846675521),(1,633893309792395880102490472622),(3,8892389113149924122817),(4,128658296529007),(5,8892344071655152353370),(6,905329640121639065),(7,255039224581488759049782706180),(8,1085496715363180634),(9,180),(10,4888645093211473689714290628821150),(11,72846562344939212091383964),(12,72846267147483442123907162),(13,1747438439814627332),(14,596758736461348602051422593211),(15,8389410861),(16,22971509232241996432949276),(17,3136257265096450080786),(18,1058464122482835546),(19,1769956437951479812),(20,8892344071655957995679),(21,5192893616969057522224491069399216),(22,8892389107650889474138),(23,1085496716571402330),(24,1058469620040974426),(25,58829375463459),(26,170158797617902800043248466466654117969924),(27,1783467236833591300),(28,1769983380348436484),(29,9371999935123900637343),(30,1917037),(31,1823999633479925764),(32,1805985234970443780),(34,71939794188725254859743413),(35,172881721471543969528889964308157448814596),(37,64382458077957500022628501),(38,129206375243866),(39,8190849824066861023322),(40,124),(41,17047617766),(43,12886425692),(45,13691617436),(46,72844569826326987182211224),(50,752701396206816400304110895136),(51,15704498268),(56,918837140468916378),(57,213860246470686),(58,215509513912350),(60,1085498367852109997),(61,7969952806080502579356),(62,1751936541212688388),(63,869297544567791779),(64,4685887375921226833991),(67,13557252186),(71,1013427027637010588),(77,869297544567791780),(78,8302007728900606066778),(79,1062978718099087530),(82,10182836931263069331474),(85,139653413519542),(87,1013432525530710106),(93,69825901027375),(94,116558635663509),(105,972894630990749858),(110,116561655201895),(118,3800308532600990146585),(119,67707852614109071773253781),(126,1751946989861617668),(137,7121285485099551572116),(138,87421711769690),(148,99740992218599386073620546),(149,183),(152,126456320933970),(154,188186231035255650212670251012),(158,72846082585455016682102953),(159,12483739699),(166,116561655201890),(170,85232664893609171287957532),(175,9445602263834016809135),(178,72846082535912671599206553),(182,1245208),(183,572010485164269593),(196,1144028117624897718),(198,572010485164761120),(207,15101272277),(216,68726389317673),(222,122609976598618),(225,264946674236677399775751061508),(226,111063157874778),(230,69825900961833),(238,1638472),(239,129207516110938),(241,8892344068356080853173),(243,118761551470749),(247,1884262),(251,7527140876318724554900),(254,8892389092256921264297),(255,1490998),(256,1917034),(272,8892344070555104092313),(273,972894630185443493),(274,972894631259185314),(277,130306625151181),(278,139650863120447),(281,77380144655278989490167977),(283,113262651236539),(295,214),(298,105565331324985),(299,1572928),(314,14899822682),(324,14228717637),(331,1751943140833026114),(340,123710025162842),(341,123710025097306),(352,119988027662287466500734994),(354,132507192090782),(359,112713566543962),(363,14899429466),(368,8781708593723964350549),(371,71335294236807156456661140),(412,959378883769442473),(445,68725651283997),(453,103366643802266),(454,112162871140533),(477,231),(478,572013782826934307),(511,56630956286002),(535,77380144655275690619691168),(580,1523770),(611,6577430605),(762,53881774465043),(764,959372836052836505),(765,68725986992188),(990,72844901930781155104465056),(992,3252501),(998,3186971),(1028,3187019),(1058,4685936897923129614361),(1068,572013784102199369),(1074,50583642480708),(1075,126452226678852),(1089,4612122903329330618393),(1121,869298094726373546),(1152,9445818456959444771017),(1153,38387195067786278404956185),(1218,869299194237984922),(1224,698127765257805879),(1238,68726054101069),(1239,11476992165),(1253,77380144655277889508679840),(1264,113262516822174),(1270,5),(1274,77380144655278989020307616),(1280,9445818456959042117839),(1290,59380540809289),(1308,68726725288021),(1324,50583239802953),(1326,436900847075991577),(1334,495452590436704297),(1358,255),(1370,123156108107928),(1373,8389402701),(1374,1736788),(1377,68726725288027),(1396,132507057873052),(1409,959372835851509917),(1412,279255616248537126),(1428,102265185853589),(1437,572015983460802601),(1445,1376296),(1451,423388948615307290),(1452,68725181472797),(1454,8892344072205176938656),(1458,68725986779165),(1468,2080894),(1473,1835104),(1485,1801489334609272867),(1495,8389091373),(1539,869299194237984938),(1549,68725584338964),(1550,68725584339004),(1555,8389140525),(1568,123709353795737),(1581,1062978718233223331),(1582,131405465313438),(1596,68726725025851),(1597,68725181521949),(1604,60480052191273),(1610,1071986469458370723),(1680,112163139592373),(1690,869298094726373530),(1697,118211795656857),(1733,869298094457921700),(1739,72846562344933714600403120)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2466517 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x172021c2c30025 0x5fc5008d9718ba 0x27d428c822b0446 0xc942a9813d0466) (w 0x12600982a70442 0x4c0df81bb00f5 0x61c2af860880ab 0x306a02cc2a90f16)) (q (w 0x17e0218c1d026a 0x4c02681c505cd 0x18e15f807c80c3 0x2c2417780c5001d) (w 0x1340fb400f856e 0xb5c13a80bd022a 0x18c01a40698026 0xd62d685ab0036))) (q (q (w 0x182031c3390025 0x4c581833915d2 0x1ae6a1801280c3 0x61c0b28b5d1a41) (w 0xce2036c0130abe 0x6244f0817f16ba 0x79c02a804900ba 0x1b4153878b0aa6)) (q (w 0xaac05740498026 0x61c217860b00ab 0x17600981e30f16 0x1c2037cc410025) (w 0x440438031009a 0xc9400940318026 0x1c61c18012809b 0x4a03bc0430149)))) (q (q (q (w 0x10c18c407b85ca 0x2164c280128107 0x4a043c0b90025 0x272c00940898636) (w 0x2463de80128117 0x4a049c0430581 0x34840094095871a 0x2662fc8012812f)) (q (w 0x82050c1fd0025 0x3400940218086 0x10e0f38012801b 0x4a051cd8b0025) (w 0x301c009409b8136 0x1fe03f8012814b 0x4a053c2210025 0x34c00940a98226))) (q (q (w 0x2be1198012815b 0x4a058c2250025 0x12c00940b381de 0x4e02280128097) (w 0x1c7a022cab50121 0x840208b9b032a 0x4e4315801f098e 0x8bc052401f8e96)) (q (w 0x2ba40154041878a 0x22c1538003030a 0x16c114809e8007 0x28a015c0b1015a) (w 0x22e03888c3135e 0x7401480070029 0x2541c58024802b 0x2aa008c02f0022))))) (q (q (q (q (w 0x2c04e401d8116 0x2a404380168017 0x1e40098c95046e 0x5e05e807a8027) (w 0x4c054808715d1 0x2c4031402580f2 0x134001402980fe 0xe3c5804100e2)) (q (w 0x182020c2cf04e9 0x7c3a44061809a 0x7bc3088061007a 0x1444f681f10a5e) (w 0x186035824e803f 0x2d2c043c90302da 0x12245bc81ef003e 0x7e095813f03fe))) (q (q (w 0x27b45ac8baf0035 0xef4039409580a2 0x1c7c04a816f01fa 0x16c430880bb135a) (w 0x252039c05113da 0x5b204ac0511576 0x2e0c55e800d00e6 0x14f40b78076801b)) (q (w 0x9c01b80750f82 0x2ec34e852706e2 0x216455d8a590bf6 0x18440ee8289142a) (w 0x1444f68abd0b62 0x254367829680e7 0x1c7c536863b0a4a 0x11bc0068b4b039e)))) (q (q (q (w 0x4fc00f8abd00e6 0x2de4244812b03fe 0x365c181ef0c22 0xf0c69a80450115) (w 0x93a00fc09900e2 0x1040488237037a 0x2c4025803b0166 0x26c031807b005e)) (q (w 0x34038804d00fe 0x76008801c805f 0x2d2c00e8b3b0401 0x7bc00f81ff005e) (w 0x19a00ec00d16f2 0x2af42d8824f005a 0x1445c1800d003a 0x3400c824e801b))) (q (q (w 0x2ca404b807a8033 0xaa416b81df00d2 0x34127804d00da 0x1e2c480401d8032) (w 0x18440a682a9005b 0xf400c800d03de 0x5b200ec24f003a 0x93c0f78059108a)) (q (w 0x4ac0ff801d1696 0x760068b790912 0x22469a805d002d 0xa24433401780e2) (w 0x1541278051005a 0x1c43c5804d02be 0x2d2a017c0310402 0x5c0ff802f1676)))))) (q (q (q (q (q (w 0x6400e80310402 0x360f78b79001a 0x63200bc06700a1 0x2c2417a808301c6) (w 0x6c3fb807d03a6 0x2aec5b28baf0072 0xee429585291586 0x4ac0ff813f0262)) (q (w 0x2de41f181ef03e2 0x12240068b830b42 0x21a00cc05113da 0x2d2c09581ff027e) (w 0x12245bc81ef0032 0x148c09581308033 0x3400c801d957a 0x2140ab80908033))) (q (q (w 0x1fc01282c5078e 0x1a0c561402580e2 0x29b435c801300a2 0x7c0ff80251696) (w 0x17a009cb830c22 0x2af451c8abb0d3a 0x5c00c833f0026 0xf8c0f78b830b42)) (q (w 0x4e02889ed001a 0x5e398804d0091 0xee400b80ed1695 0x2de439881ff027e) (w 0x29c0b6848903de 0x77200bc24f0026 0x7200ccabd14b2 0xa200bc00d002e)))) (q (q (q (w 0x175c016401d833e 0x8dc00e80dd049e 0x7bc00180af007a 0x7fa001c0710f16) (w 0x7639882011676 0x93c0f78b4b002a 0x4c00b800316f2 0x2d2c003801c802b)) (q (w 0x169c00c400783de 0x1c0288abd0a46 0x4c00b800316f2 0xe127800d002a) (w 0x95c244888303fd 0x184095805102da 0xf463c40079706 0x1c000400d80a2))) (q (q (w 0xc12b8489001a 0x93c2a9800a800f 0xd2005c00700de 0x15c17681d307fe) (w 0xebc1b3808f0472 0x7fc5bc82570912 0x4e4f68051027e 0x21642958529001d)) (q (w 0x12241d786110262 0x7bc0ff8b7904ae 0x95400981dd13da 0x7bc2a980430e62) (w 0x1c037816d0cca 0xc12b8489001a 0x3072005c24f0016 0x2af412b848906ce))))) (q (q (q (q (w 0x264416b400d80a2 0x95c2448b7906ce 0x1c02882a903fe 0xc095800b001a) (w 0x16c40334007849e 0x95c0358abd0002 0x60288b830006 0x80401e8009009d)) (q (w 0x18b2005c2a90062 0xae463d80210046 0x1a7434d871f0bea 0x7fc0f886110e92) (w 0x2af42d385230e62 0x2de4037800b00a2 0xc12b81ef0c22 0x2de2006c001000e))) (q (q (w 0x1c0f786110016 0x142000c0010017 0x31ec013400f85c2 0x26b400785cd00ea) (w 0x1b3c02889ed0c22 0x7fc64486b90012 0x1ac55e80010e62 0x345a581b1039a)) (q (w 0xc12b81ef16f2 0x994032400180a2 0xfc3f9867107de 0x1d2409c83790b6a) (w 0x80401e800907d6 0x4402889ed16f2 0x1bb43988255045a 0x5d400381ef0c22)))) (q (q (q (w 0x95c000816d1706 0x632006c1f10006 0x5d45bc800d0b42 0x95c000816d1706) (w 0x11a006c0510006 0x1444f685b70b6a 0x8040f7861100ce 0x1445bc8009007a)) (q (w 0x2e0c003833f0022 0x345a581ef0362 0x170c52e400d80a2 0x2de45c1800d0b42) (w 0x40b6800304ae 0x2e005800d80a2 0x16c2688c5b0055 0x154c021854115d2))) (q (q (w 0x31ec0118864801f 0x1a7438f85f50572 0x1442d385230e92 0x4e1bd80508023) (w 0x2af4398801103fd 0x3a008c2570c22 0x309c0e140158142 0x15fc38f80330576)) (q (w 0x243a4866f0b5a 0x7fc00a8201007a 0x18445bc80110e62 0x1c001825703de) (w 0x1444f6800b001a 0x2403c800e8023 0x1cc40ff8c890d72 0x445a5800d000e))))))) (q (q (q (w 0x18da004cb7903de 0x4a2006c6cf0102 0x5540468093000a 0x20242e6871f16ae) (w 0x6c01b80750f9a 0x7340d88013004e 0x148c2d3800d135a 0x164f680510c22)) (q (w 0x9c03a80c505e5 0x141d981cf0026 0x148c2d389ad001a 0x73418a8009157a) (w 0x2c0088b4b0362 0x18445bc800102da 0xcfc001825703de 0x93c02889ed000e))) (w 0x14c1dd824f0e56 0x3bb153a 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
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
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u145 := (R Z3479 u207 207)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3623 u207 207)
  have u164 := (R Z3652 u206 206)
  have u166 := (R Z3671 u206 206)
  have u170 := (R Z3707 u206 206)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2466517 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3641,(R u1 Z6 1),(R u1 Z6 1)⟩,Z994,Z1625,Z2479⟩,⟨⟨Z368,Z3997,Z368,Z368⟩,(R u71 Z1155 71),Z1841,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z579,Z4088,Z579,Z579⟩,Z1375,Z2016,Z2898⟩,⟨Z777,Z1502,Z2283,Z3305⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3823,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1032,(R u1 Z1653 1),(R u57 Z2506 57)⟩,⟨⟨Z437,Z4030,Z437,Z437⟩,Z1200,Z1881,Z2781⟩,⟨⟨Z622,(R Z4110 u60 60),Z622,Z622⟩,Z1406,Z2061,(R u123 (R u121 Z3026 121) 123)⟩,⟨(R u65 Z821 65),Z1526,Z2332,Z3325⟩⟩,⟨⟨⟨Z163,Z3930,Z163,Z163⟩,(R u6 Z1069 6),Z1721,(R u123 Z2629 123)⟩,⟨⟨Z474,Z4048,Z474,Z474⟩,Z1237,(R u6 Z1918 6),Z2813⟩,⟨⟨(R u70 Z667 70),(R Z4128 u43 43),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1436,(R (R (R Z2164 u105 105) u110 110) u122 122),Z3095⟩,⟨(R Z894 u114 114),Z1553,Z2382,Z3415⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3968,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1105,Z1778,(R Z2697 u114 114)⟩,⟨⟨Z528,(R Z4067 u43 43),Z528,Z528⟩,Z1312,(R u7 Z1965 7),Z2844⟩,⟨⟨(R u71 Z726 71),Z4156,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1482,Z2258,(R u123 Z3242 123)⟩,⟨Z929,Z1586,Z2424,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1001,Z1629,(R Z2484 u110 110)⟩,⟨⟨(R u1 Z377 1),(R Z4009 u60 60),(R u1 Z377 1),(R u1 Z377 1)⟩,Z1168,Z1848,Z2757⟩,⟨⟨Z590,(R Z4092 u43 43),Z590,Z590⟩,Z1380,Z2033,Z2904⟩,⟨Z786,Z1511,(R (R Z2299 u61 61) u173 173),Z3309⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3905,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1039,(R u65 Z1670 65),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178)⟩,⟨⟨Z448,Z4035,Z448,Z448⟩,Z1210,Z1889,Z2788⟩,⟨⟨Z633,Z4114,Z633,Z633⟩,Z1414,(R u57 Z2081 57),(R u123 (R u121 Z3036 121) 123)⟩,⟨Z845,Z1533,Z2336,Z3353⟩⟩,⟨⟨⟨Z189,(R Z3934 u60 60),Z189,Z189⟩,(R u6 Z1076 6),(R Z1743 u114 114),Z2678⟩,⟨⟨Z501,(R Z4053 u43 43),Z501,Z501⟩,Z1274,(R u6 Z1924 6),Z2818⟩,⟨⟨(R Z682 u110 110),Z4132,(R Z682 u110 110),(R Z682 u110 110)⟩,(R (R Z1452 u61 61) u157 157),(R u123 Z2202 123),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z900,Z1564,Z2392,Z3425⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3973 u60 60),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1118 7),Z1796,Z2704⟩,⟨⟨Z554,Z4072,Z554,Z554⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1978 7),Z2857⟩,⟨⟨(R u71 Z732 71),Z4160,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1486,Z2263,(R u123 Z3255 123)⟩,⟨Z947,(R (R Z1609 u64 64) u160 160),Z2435,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3670,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1008,Z1635,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u65 Z396 65),Z4016,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1184,Z1852,(R u50 Z2764 50)⟩,⟨⟨(R Z602 u5 5),Z4097,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1387,Z2043,Z2908⟩,⟨(R u1 Z795 1),Z1516,Z2317,Z3314⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3913,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1048,Z1693,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178)⟩,⟨⟨Z457,Z4039,Z457,Z457⟩,(R u57 Z1223 57),(R Z1900 u69 69),(R Z2801 u114 114)⟩,⟨⟨(R u6 Z642 6),Z4119,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1418,Z2124,(R u123 (R u121 Z3041 121) 123)⟩,⟨(R u50 Z858 50),Z1539,Z2341,Z3376⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3945,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1091 70),Z1747,Z2683⟩,⟨⟨Z507,Z4059,Z507,Z507⟩,Z1281,(R u70 Z1938 70),Z2824⟩,⟨⟨(R u7 Z697 7),Z4138,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1462,(R Z2218 u105 105),Z3199⟩,⟨Z911,Z1570,Z2410,Z3446⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3979,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1139 71),Z1812,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z567,Z4076,Z567,Z567⟩,(R (R Z1346 u59 59) u155 155),(R u71 Z1997 71),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z749,Z4164,Z749,Z749⟩,Z1491,Z2267,Z3292⟩,⟨Z951,Z1614,(R (R Z2459 u64 64) u176 176),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3703,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1022,Z1639,(R u57 Z2499 57)⟩,⟨⟨Z421,(R Z4022 u43 43),Z421,Z421⟩,Z1193,(R Z1874 u5 5),Z2768⟩,⟨⟨Z613,Z4101,Z613,Z613⟩,(R Z1401 u60 60),Z2051,(R u57 Z2926 57)⟩,⟨(R u1 Z806 1),Z1520,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3319⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3921,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1057,(R u50 Z1707 50),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z466,Z4044,Z466,Z466⟩,(R u57 Z1231 57),Z1905,Z2806⟩,⟨⟨(R u6 Z653 6),(R Z4123 u43 43),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1422,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u123 Z3085 123)⟩,⟨Z872,Z1547,Z2346,Z3384⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3953,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1099 70),Z1773,Z2693⟩,⟨⟨Z522,Z4063,Z522,Z522⟩,(R (R Z1293 u58 58) u154 154),(R u70 Z1950 70),Z2836⟩,⟨⟨(R u71 Z717 71),Z4146,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1478 u125 125),Z2253,(R (R Z3208 u110 110) u125 125)⟩,⟨Z921,Z1582,Z2415,Z3489⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3989,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1148 71),Z1830,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z575,Z4084,Z575,Z575⟩,Z1365,(R u71 Z2003 71),Z2890⟩,⟨Z769,Z1496,Z2274,Z3301⟩,⟨Z979,Z1618,Z2467,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3642,(R u1 Z15 1),(R u1 Z15 1)⟩,Z998,Z1626,Z2481⟩,⟨⟨(R u1 Z370 1),Z3999,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1156 71),Z1842,Z2753⟩,⟨⟨Z580,Z4089,Z580,Z580⟩,Z1376,Z2022,Z2899⟩,⟨Z778,Z1508,Z2285,Z3306⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3854,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1034,(R u1 Z1655 1),(R u50 Z2547 50)⟩,⟨⟨Z440,Z4032,Z440,Z440⟩,Z1202,Z1883,Z2782⟩,⟨⟨Z625,Z4111,Z625,Z625⟩,Z1408,(R u57 Z2070 57),(R u123 (R u121 Z3027 121) 123)⟩,⟨(R u65 Z824 65),Z1528,Z2333,Z3327⟩⟩,⟨⟨⟨Z164,Z3931,Z164,Z164⟩,(R u6 Z1071 6),Z1724,Z2639⟩,⟨⟨Z477,Z4049,Z477,Z477⟩,Z1269,(R u6 Z1920 6),Z2814⟩,⟨⟨(R u70 Z670 70),(R (R Z4129 u43 43) u60 60),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1445,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3096⟩,⟨(R Z896 u114 114),Z1561,Z2385,Z3417⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3970,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1110,Z1780,(R Z2699 u114 114)⟩,⟨⟨Z533,Z4068,Z533,Z533⟩,(R (R Z1317 u89 89) u122 122),(R u7 Z1967 7),Z2845⟩,⟨⟨(R u71 Z727 71),Z4157,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1483,Z2260,(R u123 Z3243 123)⟩,⟨Z931,Z1587,Z2432,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1002,Z1630,(R Z2485 u110 110)⟩,⟨⟨(R u1 Z379 1),(R Z4010 u60 60),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1172,Z1849,(R u50 Z2758 50)⟩,⟨⟨Z596,Z4093,Z596,Z596⟩,Z1381,Z2034,Z2905⟩,⟨Z787,Z1512,(R (R Z2300 u61 61) u173 173),Z3310⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3906,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1041,(R u65 Z1673 65),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178)⟩,⟨⟨Z450,Z4036,Z450,Z450⟩,Z1213,Z1890,Z2793⟩,⟨⟨(R u6 Z635 6),Z4115,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1415,(R u57 Z2083 57),(R u123 (R u121 Z3037 121) 123)⟩,⟨Z847,Z1534,Z2337,Z3372⟩⟩,⟨⟨⟨Z190,Z3936,Z190,Z190⟩,(R u6 Z1077 6),(R Z1744 u114 114),Z2679⟩,⟨⟨Z503,Z4055,Z503,Z503⟩,Z1275,(R u6 Z1925 6),Z2820⟩,⟨⟨Z686,Z4134,Z686,Z686⟩,(R (R Z1453 u61 61) u157 157),(R u123 Z2206 123),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z902,Z1565,Z2396,Z3427⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z3974 u60 60),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1122 7),Z1797,Z2707⟩,⟨⟨Z560,Z4073,Z560,Z560⟩,(R Z1321 u122 122),(R u71 Z1988 71),Z2858⟩,⟨⟨Z735,Z4161,Z735,Z735⟩,Z1487,Z2264,(R u123 Z3256 123)⟩,⟨Z948,(R (R Z1610 u64 64) u160 160),Z2439,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3690,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1013,Z1636,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u65 Z399 65),Z4017,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1186,Z1860,(R u50 Z2765 50)⟩,⟨⟨Z609,Z4098,Z609,Z609⟩,Z1389,Z2045,Z2909⟩,⟨(R u1 Z798 1),Z1517,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3315⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3917,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1051 u69 69),(R u50 Z1696 50),Z2594⟩,⟨⟨Z459,Z4040,Z459,Z459⟩,(R u57 Z1225 57),(R Z1901 u69 69),(R Z2802 u114 114)⟩,⟨⟨(R u6 Z647 6),(R Z4120 u60 60),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1419,Z2126,(R u123 Z3050 123)⟩,⟨(R u50 Z860 50),Z1541,Z2342,Z3378⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3946,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1093 70),Z1749,Z2690⟩,⟨⟨Z510,(R Z4060 u60 60),Z510,Z510⟩,Z1283,(R u70 Z1941 70),Z2833⟩,⟨⟨(R u7 Z700 7),Z4143,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1468,Z2250,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨Z913,Z1571,Z2411,Z3470⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3981,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1142 71),(R (R (R Z1820 u44 44) u52 52) u164 164),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z569,Z4077,Z569,Z569⟩,(R (R Z1347 u59 59) u155 155),(R u71 Z1999 71),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z755,(R Z4165 u60 60),Z755,Z755⟩,Z1492,Z2268,Z3293⟩,⟨Z952,Z1615,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3550⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3746,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1025 u5 5),Z1640,(R u57 Z2502 57)⟩,⟨⟨Z424,Z4023,Z424,Z424⟩,Z1194,(R Z1875 u5 5),(R u50 Z2770 50)⟩,⟨⟨Z616,(R Z4103 u43 43),Z616,Z616⟩,Z1402,Z2054,(R u57 Z2927 57)⟩,⟨(R u1 Z809 1),Z1522,(R (R Z2328 u105 105) u125 125),Z3320⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3923,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1060 6),(R u50 Z1710 50),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z468,(R Z4045 u60 60),Z468,Z468⟩,(R u57 Z1232 57),(R u6 Z1909 6),Z2807⟩,⟨⟨(R Z656 u142 142),(R Z4124 u43 43),(R Z656 u142 142),(R Z656 u142 142)⟩,Z1424,(R (R Z2142 u58 58) u170 170),(R u123 Z3086 123)⟩,⟨Z873,Z1549,Z2348,Z3386⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3959 u43 43),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1100 70),Z1774,(R Z2694 u114 114)⟩,⟨⟨Z524,Z4064,Z524,Z524⟩,(R (R Z1294 u58 58) u154 154),(R Z1952 u110 110),Z2838⟩,⟨⟨(R u71 Z720 71),Z4153,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1479 u89 89) u125 125),Z2254,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨Z925,Z1583,Z2419,Z3491⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3993,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1150 71),Z1836,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z576,Z4085,Z576,Z576⟩,(R u123 Z1366 123),(R u71 Z2004 71),Z2891⟩,⟨Z771,Z1497,Z2275,Z3302⟩,⟨Z981,Z1619,Z2468,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3644,(R u1 Z17 1),(R u1 Z17 1)⟩,Z999,Z1627,(R Z2482 u110 110)⟩,⟨⟨(R u1 Z373 1),Z4003,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1158,Z1846,(R u50 Z2754 50)⟩,⟨⟨Z583,Z4090,Z583,Z583⟩,Z1377,Z2025,Z2902⟩,⟨Z781,Z1509,Z2294,Z3307⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3866,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1035,(R u1 Z1659 1),(R u50 Z2548 50)⟩,⟨⟨Z442,Z4033,Z442,Z442⟩,Z1204,Z1884,Z2783⟩,⟨⟨(R Z627 u69 69),Z4112,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1412,(R u57 Z2072 57),(R u123 (R u121 Z3028 121) 123)⟩,⟨(R u65 Z830 65),Z1531,Z2334,Z3328⟩⟩,⟨⟨⟨Z187,Z3932,Z187,Z187⟩,(R u6 Z1073 6),Z1730,(R u123 Z2640 123)⟩,⟨⟨Z480,Z4050,Z480,Z480⟩,Z1271,(R u6 Z1921 6),Z2815⟩,⟨⟨(R u70 Z673 70),(R Z4130 u43 43),(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1450 u61 61) u157 157),(R (R Z2167 u105 105) u122 122),(R Z3104 u122 122)⟩,⟨(R Z897 u114 114),Z1562,Z2386,Z3420⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3971,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1113 7),Z1794,Z2700⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4069,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1971 7),Z2853⟩,⟨⟨(R u71 Z729 71),Z4158,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1484,Z2261,Z3245⟩,⟨Z935,Z1599,Z2433,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3665,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1003,Z1633,Z2486⟩,⟨⟨(R u1 Z385 1),Z4013,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1178,Z1850,(R u50 Z2759 50)⟩,⟨⟨Z599,Z4094,Z599,Z599⟩,Z1383,Z2038,Z2906⟩,⟨Z789,Z1513,(R (R Z2301 u61 61) u173 173),Z3312⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3908,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1043,(R u65 Z1679 65),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178)⟩,⟨⟨Z451,Z4037,Z451,Z451⟩,Z1214,Z1892,Z2794⟩,⟨⟨(R u6 Z638 6),Z4117,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1416,(R Z2086 u43 43),(R u123 (R u121 Z3039 121) 123)⟩,⟨(R u50 Z854 50),Z1535,Z2339,Z3373⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3938,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u70 Z1086 70),(R Z1745 u114 114),Z2680⟩,⟨⟨Z504,Z4057,Z504,Z504⟩,Z1277,(R Z1926 u166 166),Z2821⟩,⟨⟨(R u7 Z688 7),Z4136,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1454 u61 61) u157 157),Z2214,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z905,Z1566,Z2398,Z3441⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3976,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1124 7),Z1798,Z2710⟩,⟨⟨Z565,(R Z4074 u60 60),Z565,Z565⟩,(R (R Z1344 u59 59) u155 155),(R u71 Z1993 71),Z2859⟩,⟨⟨Z739,(R Z4162 u60 60),Z739,Z739⟩,Z1488,Z2265,Z3257⟩,⟨Z949,(R (R Z1611 u64 64) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3696,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1017,Z1637,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R u65 Z405 65),Z4019,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1190,Z1866,(R u50 Z2766 50)⟩,⟨⟨Z610,(R Z4099 u60 60),Z610,Z610⟩,Z1392,Z2048,Z2910⟩,⟨(R u1 Z800 1),Z1518,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3317⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3919 u43 43),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1053 u69 69),(R u50 Z1701 50),Z2610⟩,⟨⟨Z460,Z4042,Z460,Z460⟩,(R u57 Z1226 57),(R Z1902 u69 69),(R Z2804 u114 114)⟩,⟨⟨(R u6 Z650 6),Z4121,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1420,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u123 Z3083 123)⟩,⟨(R u50 Z863 50),Z1543,Z2343,Z3380⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3948,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1095 70),Z1752,Z2691⟩,⟨⟨Z516,Z4061,Z516,Z516⟩,(R (R Z1291 u58 58) u154 154),(R u70 Z1944 70),Z2834⟩,⟨⟨(R u7 Z701 7),(R Z4144 u60 60),(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1476 u89 89) u125 125),Z2251,(R (R Z3206 u122 122) u125 125)⟩,⟨Z916,Z1572,Z2412,Z3472⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3985,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1144 71),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2736⟩,⟨⟨Z570,(R Z4080 u43 43),Z570,Z570⟩,(R (R Z1348 u59 59) u155 155),(R u71 Z2000 71),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z758,(R Z4166 u60 60),Z758,Z758⟩,Z1493,Z2269,Z3294⟩,⟨(R (R Z977 u52 52) u148 148),Z1616,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3557⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3756,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1027 u5 5),(R u1 Z1644 1),(R u57 Z2503 57)⟩,⟨⟨Z431,Z4024,Z431,Z431⟩,Z1196,(R Z1876 u5 5),(R u50 Z2771 50)⟩,⟨⟨Z618,Z4107,Z618,Z618⟩,Z1403,Z2059,(R u57 Z2928 57)⟩,⟨(R u1 Z811 1),Z1523,Z2330,Z3321⟩⟩,⟨⟨⟨Z161,Z3927,Z161,Z161⟩,(R u6 Z1063 6),Z1715,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z469,Z4046,Z469,Z469⟩,(R u57 Z1234 57),(R u6 Z1912 6),Z2808⟩,⟨⟨(R u70 Z661 70),(R Z4126 u43 43),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1426,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u123 Z3087 123)⟩,⟨Z876,Z1550,Z2351,Z3390⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3960 u43 43),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1102 70),Z1775,(R Z2695 u114 114)⟩,⟨⟨Z526,Z4065,Z526,Z526⟩,(R (R Z1295 u58 58) u154 154),Z1958,Z2839⟩,⟨⟨(R u71 Z721 71),Z4154,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1480 u89 89) u125 125),Z2255,Z3211⟩,⟨Z926,Z1584,Z2421,Z3495⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3995 u43 43),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1152 71),Z1837,(R Z2750 u125 125)⟩,⟨⟨Z577,Z4086,Z577,Z577⟩,(R u123 Z1368 123),Z2005,Z2896⟩,⟨Z772,Z1499,Z2276,Z3303⟩,⟨Z984,Z1620,Z2470,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3651,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1000,Z1628,(R Z2483 u110 110)⟩,⟨⟨(R u1 Z376 1),Z4007,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1163,Z1847,Z2755⟩,⟨⟨Z584,Z4091,Z584,Z584⟩,Z1378,Z2028,Z2903⟩,⟨Z784,Z1510,(R (R Z2297 u61 61) u173 173),Z3308⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3868,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1037,(R Z1661 u161 161),(R u50 Z2560 50)⟩,⟨⟨Z443,Z4034,Z443,Z443⟩,Z1207,Z1886,Z2787⟩,⟨⟨(R Z628 u69 69),(R Z4113 u43 43),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1413,(R u57 Z2074 57),(R u123 (R u121 Z3029 121) 123)⟩,⟨(R (R Z840 u89 89) u113 113),Z1532,Z2335,Z3352⟩⟩,⟨⟨⟨Z188,(R Z3933 u60 60),Z188,Z188⟩,(R u6 Z1074 6),(R Z1742 u114 114),(R Z2643 u113 113)⟩,⟨⟨(R Z496 u43 43),Z4052,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1272,(R u6 Z1923 6),Z2817⟩,⟨⟨(R u70 Z676 70),(R Z4131 u43 43),(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1451 u61 61) u157 157),(R (R (R Z2168 u105 105) u110 110) u122 122),Z3158⟩,⟨Z898,Z1563,Z2390,Z3424⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3972,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1116 7),Z1795,Z2703⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4071,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1976 7),Z2854⟩,⟨⟨(R u71 Z730 71),(R Z4159 u60 60),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1485,Z2262,Z3247⟩,⟨Z937,Z1601,Z2434,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1004,Z1634,(R Z2487 u110 110)⟩,⟨⟨(R u1 Z386 1),Z4015,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1181,Z1851,(R u50 Z2760 50)⟩,⟨⟨(R Z601 u5 5),Z4096,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1386,Z2042,Z2907⟩,⟨Z792,Z1514,(R (R Z2302 u61 61) u173 173),Z3313⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3910,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1045,(R (R Z1687 u105 105) u113 113),(R (R (R u50 Z2566 50) u58 58) u178 178)⟩,⟨⟨Z454,(R Z4038 u43 43),Z454,Z454⟩,(R u57 Z1220 57),Z1895,(R Z2800 u114 114)⟩,⟨⟨(R u6 Z641 6),Z4118,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1417,Z2117,(R u123 (R u121 Z3040 121) 123)⟩,⟨Z856,Z1538,Z2340,Z3375⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3939,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1089 70),Z1746,Z2681⟩,⟨⟨Z506,Z4058,Z506,Z506⟩,Z1280,(R u70 Z1935 70),Z2823⟩,⟨⟨(R u7 Z691 7),(R Z4137 u60 60),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1457,(R u123 Z2216 123),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨Z907,Z1569,Z2409,Z3445⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3978,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1127 7),Z1799,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z566,Z4075,Z566,Z566⟩,(R (R Z1345 u59 59) u155 155),(R u71 Z1994 71),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z746,Z4163,Z746,Z746⟩,Z1490,Z2266,(R Z3261 u125 125)⟩,⟨Z950,(R (R Z1612 u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3697,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1019,Z1638,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4021,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1191,Z1869,Z2767⟩,⟨⟨Z612,Z4100,Z612,Z612⟩,(R Z1400 u60 60),Z2049,Z2911⟩,⟨(R u1 Z804 1),Z1519,(R (R Z2326 u110 110) u125 125),Z3318⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3920 u43 43),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1055 u69 69),(R u50 Z1705 50),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z463,Z4043,Z463,Z463⟩,(R u57 Z1229 57),(R Z1904 u69 69),(R Z2805 u114 114)⟩,⟨⟨(R u6 Z651 6),Z4122,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1421,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u123 Z3084 123)⟩,⟨Z866,Z1544,Z2345,Z3382⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3950,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1097 70),(R Z1768 u43 43),Z2692⟩,⟨⟨Z521,Z4062,Z521,Z521⟩,(R (R Z1292 u58 58) u154 154),(R u70 Z1947 70),Z2835⟩,⟨⟨(R u71 Z714 71),Z4145,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1477 u89 89) u125 125),Z2252,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨Z919,Z1575,Z2413,Z3488⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3986,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1146 71),Z1828,Z2742⟩,⟨⟨Z574,Z4082,Z574,Z574⟩,(R u123 Z1355 123),(R u71 Z2002 71),Z2886⟩,⟨⟨Z760,Z4167,Z760,Z760⟩,Z1494,Z2271,Z3299⟩,⟨Z978,Z1617,Z2466,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3810,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1028 u5 5),(R u1 Z1647 1),(R u57 Z2505 57)⟩,⟨⟨Z433,(R Z4029 u60 60),Z433,Z433⟩,Z1198,Z1880,Z2777⟩,⟨⟨Z619,Z4108,Z619,Z619⟩,Z1405,Z2060,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R Z814 u145 145),Z1525,Z2331,Z3323⟩⟩,⟨⟨⟨Z162,Z3928,Z162,Z162⟩,(R u6 Z1067 6),Z1720,(R u123 Z2625 123)⟩,⟨⟨Z472,Z4047,Z472,Z472⟩,(R u57 Z1235 57),(R u6 Z1915 6),Z2811⟩,⟨⟨(R u70 Z664 70),(R Z4127 u43 43),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1428,Z2158,(R u123 Z3088 123)⟩,⟨Z882,Z1552,Z2354,Z3412⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3967,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1103 70),Z1777,(R Z2696 u114 114)⟩,⟨⟨Z527,Z4066,Z527,Z527⟩,Z1307,(R u7 Z1962 7),Z2841⟩,⟨⟨(R u71 Z723 71),(R Z4155 u60 60),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1481,Z2256,Z3231⟩,⟨Z928,Z1585,Z2422,Z3496⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3996 u43 43),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1153 71),Z1839,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z578,(R Z4087 u60 60),Z578,Z578⟩,(R Z1369 u89 89),Z2011,Z2897⟩,⟨Z775,Z1500,Z2281,Z3304⟩,⟨Z990,Z1621,Z2471,Z3632⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
